// v2n5.c = core/v2core_sc_h.c + mandatory --box MODE (zf, omA, omB, s2..s6) enforcing header, root box and round list. Made by n5/mkver.py.
// v2core_sc_h.c = v2core_sc.c + command-line hardening and echo of command line / root box (BLIND_READ_T_v2 N3). Tree walk and leaf rules untouched.
// v2core_sc.c = v2core.c + header flag bit 2 (X0: every phase X_i = 0, xl=xh=0) + root modes 'dil4' and 'sc4'.
// v2core.c : SECOND, independent verifier for RIF1 / RIF2 box certificates (language C, not a port of verify_core.rs).
// Written from the written specification (the TIGHTENING SPEC, the leaf rules and the stream layout in the header of
// verify_core.rs / gen_core.c), with a DIFFERENT design:
//   * traversal: iterative, explicit stack of undo frames (verify_core.rs recurses);
//   * arithmetic: every operation on __int128 goes through overflow-checked builtins (any overflow = REJECT, so no
//     "numbers are small enough" assumption is shared), AND every final leaf inequality is re-evaluated in a second arithmetic
//     (320-bit unsigned big integers, schoolbook) in a different algebraic form (all terms moved to non-negative sides, the
//     cascade recurrence is checked as the inequality (P_i - 2 Lnum) Q >= 2 P_{i+1} S instead of as a rounded division);
//     the two verdicts must agree or the leaf is rejected as an arithmetic disagreement;
//   * header: the declared header is ENFORCED against command-line expectations (n, K, J, E, mu, flags, magic, root box).
// Statement certified by a complete accepted tree (all residue-free):  for every omega=(1<=omega_2<=...<=omega_n) in the root box
// (ratio constraints included) and every X in T^{n-1} there are (j,k) in J x {0..K} (respecting a declared pair list) and
// tau in [l,1-l] with ||j X_i + (k+tau) omega_i|| >= l for i=2..n, l = (2^E+mun)/(7*2^E).
// usage: v2core [--n N] [--K K] [--J a,b,c] [--E E] [--mun M] [--flags F] [--rif 1|2] [--root core|any] [--quiet] [file|-]
#include <stdio.h>
#include <stdlib.h>
#include <string.h>
#include <stdint.h>
#include <stdarg.h>
typedef __int128 I; typedef long long ll; typedef unsigned long long ull;
#define INF ((ll)0x7fffffffffffffffLL)
#define MAXN 8
static const I CAP = ((I)1) << 56;
static FILE *in; static int quiet = 0;
static ull nodes, leaves, cascade, empties, resid, maxdepth, leafF[8], leafFC[8], leafM[9], jkhist[16][4];
static int x0; static int n, E, Kh; static unsigned jmask; static ll mun; static int flags, isv2, pl, klist[4]; static I S, LN;
static ll wl[MAXN + 1], wh[MAXN + 1], xl[MAXN + 1], xh[MAXN + 1], rlb[MAXN + 1], rub[MAXN + 1];

static void reject(const char *fmt, ...) __attribute__((noreturn));
static void reject(const char *fmt, ...) { va_list ap; va_start(ap, fmt); printf("V2 REJECT (after %llu nodes, %llu leaves): ", nodes, leaves); vprintf(fmt, ap); printf("\n"); va_end(ap); fflush(stdout); exit(1); }

// ---- checked 128-bit arithmetic ----
static I ADD(I a, I b) { I r; if (__builtin_add_overflow(a, b, &r)) reject("int128 overflow in add"); return r; }
static I SUB(I a, I b) { I r; if (__builtin_sub_overflow(a, b, &r)) reject("int128 overflow in sub"); return r; }
static I MUL(I a, I b) { I r; if (__builtin_mul_overflow(a, b, &r)) reject("int128 overflow in mul"); return r; }
static I FDIV(I a, I b) { if (b <= 0) reject("division by non-positive"); I q = a / b; if ((a % b != 0) && (a < 0)) q--; return q; }   // floor
static I CDIV(I a, I b) { if (b <= 0) reject("division by non-positive"); I q = a / b; if ((a % b != 0) && (a > 0)) q++; return q; }   // ceil
static I MINI(I a, I b) { return a < b ? a : b; }
static I MAXI(I a, I b) { return a > b ? a : b; }

// ---- 320-bit unsigned big integers (second arithmetic) ----
#define NL 5
typedef struct { uint64_t w[NL]; } Big;
static Big bfrom(I v) { if (v < 0) reject("bigint from negative"); Big b; memset(&b, 0, sizeof b); b.w[0] = (uint64_t)(v & 0xFFFFFFFFFFFFFFFFULL); b.w[1] = (uint64_t)((unsigned __int128)v >> 64); return b; }
static Big bmul(Big a, Big b) {
  Big r; memset(&r, 0, sizeof r);
  for (int i = 0; i < NL; i++) { unsigned __int128 c = 0; if (!a.w[i]) continue;
    for (int j = 0; j < NL; j++) {
      if (i + j >= NL) { if (b.w[j] && a.w[i]) reject("bigint overflow"); continue; }
      c += (unsigned __int128)a.w[i] * b.w[j] + r.w[i + j]; r.w[i + j] = (uint64_t)c; c >>= 64; }
    if (c) reject("bigint overflow"); }
  return r; }
static Big badd(Big a, Big b) { Big r; unsigned __int128 c = 0; for (int i = 0; i < NL; i++) { c += (unsigned __int128)a.w[i] + b.w[i]; r.w[i] = (uint64_t)c; c >>= 64; } if (c) reject("bigint overflow"); return r; }
static int bigcmp(Big a, Big b) { for (int i = NL - 1; i >= 0; i--) { if (a.w[i] < b.w[i]) return -1; if (a.w[i] > b.w[i]) return 1; } return 0; }
static Big B(I v) { return bfrom(v); }
static Big BM(I a, I b) { return bmul(B(a), B(b)); }
static Big BM3(I a, I b, I c) { return bmul(BM(a, b), B(c)); }

// ---- stream readers ----
static int rd8(void) { int c = fgetc(in); if (c == EOF) reject("unexpected end of stream"); return c; }
static ll rd64(void) { unsigned char b[8]; if (fread(b, 1, 8, in) != 8) reject("unexpected end of stream (i64)"); ull v = 0; for (int i = 7; i >= 0; i--) v = (v << 8) | b[i]; return (ll)v; }
static int rd32(void) { unsigned char b[4]; if (fread(b, 1, 4, in) != 4) reject("unexpected end of stream (i32)"); unsigned u = 0; for (int i = 3; i >= 0; i--) u = (u << 8) | b[i]; return (int)u; }

// ---- tightening, per the written spec ----
typedef struct { I lo[MAXN + 1], hi[MAXN + 1]; int fin[MAXN + 1]; I q[MAXN + 1]; } Tig;   // fin[i]=1 iff hi[i] finite
static int tighten(Tig *t) {          // returns 0 if the box is provably empty
  t->lo[1] = S; t->hi[1] = S; t->fin[1] = 1;
  for (int i = 2; i <= n; i++) { t->lo[i] = wl[i]; if (wh[i] == INF) { t->fin[i] = 0; t->hi[i] = 0; } else { t->fin[i] = 1; t->hi[i] = wh[i]; } }
  I rl[MAXN + 1], ru[MAXN + 1]; int ruf[MAXN + 1];     // rl_i = max(RL_i,S) (i>=3, rl_2=S), ru_i finite flag
  for (int i = 2; i <= n; i++) { rl[i] = S; ruf[i] = 0; ru[i] = 0; if (i >= 3) { rl[i] = MAXI(rlb[i], S); if (rub[i] != INF) { ruf[i] = 1; ru[i] = rub[i]; } } }
  for (int i = 2; i <= n; i++) {                               // F pass
    if (ruf[i] && rl[i] > ru[i]) return 0;
    I c = FDIV(MUL(t->lo[i - 1], rl[i]), S); if (c > CAP) c = CAP; if (c > t->lo[i]) t->lo[i] = c;
    if (ruf[i] && t->fin[i - 1]) { I h = CDIV(MUL(t->hi[i - 1], ru[i]), S); if (h <= CAP && (!t->fin[i] || h < t->hi[i])) { t->hi[i] = h; t->fin[i] = 1; } }
  }
  for (int i = n; i >= 3; i--) {                               // B pass
    if (t->fin[i]) { I h = CDIV(MUL(t->hi[i], S), rl[i]); if (!t->fin[i - 1] || h < t->hi[i - 1]) { t->hi[i - 1] = h; t->fin[i - 1] = 1; } }
    if (ruf[i]) { I c = FDIV(MUL(t->lo[i], S), ru[i]); if (c > t->lo[i - 1]) t->lo[i - 1] = c; }
  }
  for (int i = 2; i <= n; i++) if (t->fin[i] && t->lo[i] > t->hi[i]) return 0;
  for (int i = 3; i <= n; i++) { I q = rl[i]; if (t->fin[i - 1]) { I c = FDIV(MUL(t->lo[i], S), t->hi[i - 1]); if (c > q) q = c; } t->q[i] = q; }
  return 1;
}

// ---- leaf rules ----
// ---- N_5 statement table (mandatory --box) ----
typedef struct { const char *name; int n, K; ull klist; int w2num, w2den; int capped; int num[6], den[6]; int a_num, a_den, b_num, b_den; } Box;
static ull kbits(int a, int b) { ull m = 0; for (int k = a; k <= b; k++) m |= 1ULL << k; return m; }
static Box bx; static int have_box = 0;
static void set_box(const char *nm) {
  memset(&bx, 0, sizeof bx); bx.name = nm;
  if (!strcmp(nm, "zf")) { bx.n = 6; bx.K = 1; bx.klist = 3; bx.w2num = 10; bx.w2den = 3; bx.capped = 1; int u[6] = {39, 28, 15, 80}, d[6] = {1, 1, 2, 11}; for (int i = 0; i < 4; i++) { bx.num[i] = u[i]; bx.den[i] = d[i]; } }
  else if (!strcmp(nm, "omA") || !strcmp(nm, "omB")) { int A = nm[2] == 'A'; bx.n = 5; bx.K = A ? 3 : 5; bx.klist = A ? 0xEULL : ((1ULL << 1) | (1ULL << 2) | (1ULL << 5)); bx.w2num = 39; bx.w2den = 1; bx.capped = 1; int u[6] = {28, 15, 80}, d[6] = {1, 2, 11}; for (int i = 0; i < 3; i++) { bx.num[i] = u[i]; bx.den[i] = d[i]; }
    bx.a_num = A ? 9 : 10; bx.a_den = A ? 2 : 3; bx.b_num = A ? 8 : 9; bx.b_den = A ? 1 : 2; }
  else if (strlen(nm) == 2 && nm[0] == 's' && nm[1] >= '2' && nm[1] <= '6') { int a = nm[1] - '0'; bx.n = 5; bx.K = 6 * a - 6; bx.klist = kbits(a, 6 * a - 6); bx.w2num = 12; bx.w2den = 5; bx.a_num = 7 * a - 6; bx.a_den = 1; bx.b_num = 7 * a + 1; bx.b_den = 1; }
  else reject("unknown --box %s", nm);
  have_box = 1;
  // every listed round r must give lambda = (r+tau)/z1 inside round 0 or round 1 of the unit runner, for all tau in [1/7,6/7], z1 in [alpha,beta] (not for zf, where k IS the round)
  if (bx.a_den) for (int r = 0; r < 64; r++) if ((bx.klist >> r) & 1) { int ok = 0; int kmax = bx.name[0] == 's' ? 0 : 1;
      for (int kap = 0; kap <= kmax; kap++) if ((ll)(7 * r + 1) * bx.b_den >= (ll)(7 * kap + 1) * bx.b_num && (ll)(7 * r + 6) * bx.a_den <= (ll)(7 * kap + 6) * bx.a_num) ok = 1;
      if (!ok) reject("round list entry %d is not admissible on the z1 interval", r); }
}
static void leaf(int kind, int m, int j, int k, ll T1, ll T2, const int *nn) {
  Tig t; if (!tighten(&t)) reject("leaf inside an empty box");
  if (m < 1 || m > n) reject("leaf m=%d out of range", m);
  int f = n - m;
  if (j < 1 || j > 15 || !((jmask >> j) & 1)) reject("dilation j=%d not in J", j);
  if (k < 0 || k > Kh) reject("k=%d outside 0..K", k);
  if (k > 63 || !((bx.klist >> k) & 1)) reject("round k=%d not in the list of box %s", k, bx.name);
  if (pl && (j > 3 || k != klist[j])) reject("pair (j=%d,k=%d) not in the declared pair list", j, k);
  I t1 = T1, t2 = T2;
  if (t1 < LN || t2 > SUB(S, LN) || t1 > t2) reject("tau interval [%lld,%lld] not inside [l,1-l]", T1, T2);
  I len = SUB(t2, t1);
  if (kind == 'L') {
    if (f > 3) reject("union-bound leaf with %d fast runners", f);
    if (f >= 1) {
      I c = SUB(S, MUL(MUL(2, f), LN)); if (c <= 0) reject("union bound: 1-2fl <= 0");
      I lhs = MUL(MUL(len, c), t.lo[m + 1]); I rhs = MUL(MUL(MUL(2, f), LN), MUL(S, S));
      int ok1 = lhs > rhs; int ok2 = bigcmp(BM3(len, c, t.lo[m + 1]), BM3(MUL(MUL(2, f), LN), S, S)) > 0;
      if (ok1 != ok2) reject("ARITHMETIC DISAGREEMENT (union bound)");
      if (!ok1) reject("union bound fails");
    }
  } else if (kind == 'C') {
    if (f < 1) reject("cascade leaf needs a fast runner");
    if (!isv2) reject("cascade leaf in a RIF1 certificate");
    I P = MUL(2, LN);                                          // P_n >= S * N_n
    for (int i = n - 1; i >= m + 1; i--) {
      I Q = t.q[i + 1]; if (Q < S) reject("internal: ratio lower bound below 1");
      I c = SUB(S, MUL(2, LN));
      int s1 = MUL(P, S) <= MUL(c, Q); int s2 = bigcmp(BM(P, S), BM(c, Q)) <= 0;
      if (s1 != s2) reject("ARITHMETIC DISAGREEMENT (cascade side condition)");
      if (!s1) reject("cascade side condition fails at runner %d", i + 1);
      I Pn = ADD(MUL(2, LN), CDIV(MUL(MUL(2, P), S), Q));
      // second form: Pn is a valid upper bound iff (Pn - 2 Lnum) Q >= 2 P S
      int u2 = bigcmp(BM(SUB(Pn, MUL(2, LN)), Q), BM3(2, P, S)) >= 0;
      if (!u2) reject("ARITHMETIC DISAGREEMENT (cascade P chain)");
      P = Pn;
    }
    int l1 = MUL(len, t.lo[m + 1]) >= MUL(P, S); int l2 = bigcmp(BM(len, t.lo[m + 1]), BM(P, S)) >= 0;
    if (l1 != l2) reject("ARITHMETIC DISAGREEMENT (cascade length)");
    if (!l1) reject("cascade length fails");
  } else reject("bad leaf kind");
  for (int i = 2; i <= m; i++) {
    if (!t.fin[i]) reject("slow runner %d has unbounded omega", i);
    if (nn[i] < 0) reject("negative n_%d", i);
    I ni = nn[i], ji = j, ki = k;
    I a = MUL(MUL(ni, S), S), lowerL = ADD(a, MUL(S, LN));                       // S^2 n + S Lnum
    I vmin = ADD(MUL(MUL(ji, xl[i]), S), MUL(ADD(MUL(S, ki), t1), t.lo[i]));
    I vmax = ADD(MUL(MUL(ji, xh[i]), S), MUL(ADD(MUL(S, ki), t2), t.hi[i]));
    I upperR = MUL(MUL(ADD(ni, 1), S), S);                                        // S^2 (n+1)  ;  need vmax + S*Lnum <= upperR
    int o1 = lowerL <= vmin, o2 = ADD(vmax, MUL(S, LN)) <= upperR;
    Big bmn = badd(BM3(ji, xl[i], S), BM(ADD(MUL(S, ki), t1), t.lo[i]));
    Big bmx = badd(badd(BM3(ji, xh[i], S), BM(ADD(MUL(S, ki), t2), t.hi[i])), BM(S, LN));
    int p1 = bigcmp(badd(BM3(ni, S, S), BM(S, LN)), bmn) <= 0, p2 = bigcmp(bmx, BM3(ADD(ni, 1), S, S)) <= 0;
    if (o1 != p1 || o2 != p2) reject("ARITHMETIC DISAGREEMENT (slow runner %d)", i);
    if (!o1) reject("slow runner %d: lower end below n+l", i);
    if (!o2) reject("slow runner %d: upper end above n+1-l", i);
  }
  leaves++; leafF[f]++; leafM[m]++; if (kind == 'C') { cascade++; leafFC[f]++; } if (j <= 15 && k <= 3) jkhist[j][k]++;
}

// ---- iterative tree walk ----
typedef struct { int kind; int idx; ll v; ll old; int state; } Fr;       // kind: 0 omega,1 X,2 ratio
#define MAXST 4096
static Fr st[MAXST]; static int sp;
static ll *arr(Fr *f, int side) {   // side 0 = the bound that the LEFT child changes (upper), 1 = the one the RIGHT child changes (lower)
  if (f->kind == 0) return side == 0 ? &wh[f->idx] : &wl[f->idx];
  if (f->kind == 1) return side == 0 ? &xh[f->idx] : &xl[f->idx];
  return side == 0 ? &rub[f->idx] : &rlb[f->idx];
}
static void walk(void) {
  sp = 0;
  for (;;) {
    int tag = rd8(); nodes++; if ((ull)sp > maxdepth) maxdepth = sp;
    if (tag == 'S') {
      int cc = rd8(); ll v = rd64(); if (v < 0 || v > (1LL << 52)) reject("split value out of the safe range");
      if (sp >= MAXST - 1) reject("tree deeper than %d", MAXST);
      Fr *f = &st[sp];
      if (cc >= 32) { int i = cc - 32; if (!isv2 || i < 3 || i > n) reject("bad ratio coordinate"); f->kind = 2; f->idx = i; }
      else if (cc >= 16) { int i = cc - 16; if (i < 2 || i > n) reject("bad X coordinate"); f->kind = 1; f->idx = i; }
      else { int i = cc; if (i < 2 || i > n) reject("bad omega coordinate"); f->kind = 0; f->idx = i; }
      ll *hiP = arr(f, 0), *loP = arr(f, 1);
      if (!(*loP < v && v < *hiP)) reject("split value not strictly inside the box");
      f->v = v; f->old = *hiP; f->state = 0; *hiP = v; sp++;     // descend into the left child (upper bound := v)
      continue;
    }
    if (tag == 'L' || tag == 'C') {
      int m = rd8(), j = rd8(), k = rd8(); ll T1 = rd64(), T2 = rd64(); int nn[MAXN + 1] = {0};
      if (m < 1 || m > n) reject("leaf m out of range");
      for (int i = 2; i <= m; i++) nn[i] = rd32();
      leaf(tag, m, j, k, T1, T2, nn);
    } else if (tag == 'E') { Tig t; if (tighten(&t)) reject("claimed-empty box is not empty"); empties++; }
    else if (tag == 'R') resid++;
    else reject("bad node tag %d", tag);
    // leaf of the walk finished: unwind finished right children, switch left -> right
    for (;;) {
      if (sp == 0) return;
      Fr *f = &st[sp - 1]; ll *hiP = arr(f, 0), *loP = arr(f, 1);
      if (f->state == 0) { *hiP = f->old; f->old = *loP; *loP = f->v; f->state = 1; break; }   // now the right child (lower bound := v)
      *loP = f->old; sp--;
    }
  }
}

static int parse_J(const char *s) { int m = 0; char *c = strdup(s), *p = strtok(c, ","); while (p) { m |= 1 << atoi(p); p = strtok(NULL, ","); } return m; }
int main(int argc, char **argv) {
  int eN = -1, eK = -1, eE = -1, eFl = -1, eRif = -1; int eJ = -1; ll eMu = -1; int rootcore = 0, rootdil4 = 0, rootsc4 = 0; const char *path = "-";
  printf("V2 CMD:"); for (int a = 0; a < argc; a++) printf(" %s", argv[a]); printf("\n");
  int npath = 0, nroot = 0; const char *rootname = "none";
  for (int a = 1; a < argc; a++) {
    const char *o = argv[a];
    if (!strcmp(o, "--quiet")) { quiet = 1; continue; }
    if (o[0] == '-' && o[1]) {
      if (strcmp(o, "--n") && strcmp(o, "--K") && strcmp(o, "--J") && strcmp(o, "--E") && strcmp(o, "--mun") && strcmp(o, "--flags") && strcmp(o, "--rif") && strcmp(o, "--root") && strcmp(o, "--box")) reject("unknown option %s", o);
      if (a + 1 >= argc) reject("option %s needs a value", o);
      const char *v = argv[++a];
      if (!strcmp(o, "--box")) { if (have_box) reject("--box given twice"); set_box(v); continue; }
      if (!strcmp(o, "--root")) { const char *rv = v; if (!(!strcmp(rv, "core") || !strcmp(rv, "dil4") || !strcmp(rv, "sc4") || !strcmp(rv, "any"))) reject("unknown --root value %s", rv); if (nroot++) reject("--root given twice"); rootname = rv; rootcore = !strcmp(rv, "core"); rootdil4 = !strcmp(rv, "dil4"); rootsc4 = !strcmp(rv, "sc4"); continue; }
      if (!v[0] || strspn(v, !strcmp(o, "--J") ? "0123456789," : "0123456789") != strlen(v)) reject("bad value %s for %s", v, o);
      if (!strcmp(o, "--n")) eN = atoi(v); else if (!strcmp(o, "--K")) eK = atoi(v); else if (!strcmp(o, "--J")) eJ = parse_J(v);
      else if (!strcmp(o, "--E")) eE = atoi(v); else if (!strcmp(o, "--mun")) eMu = atoll(v); else if (!strcmp(o, "--flags")) eFl = atoi(v); else eRif = atoi(v);
      continue;
    }
    if (npath++) reject("more than one input path");
    path = o;
  }
  if (!have_box) reject("--box is mandatory");
  in = strcmp(path, "-") ? fopen(path, "rb") : stdin; if (!in) { printf("V2 cannot open input\n"); return 3; }
  static char buf[1 << 20]; setvbuf(in, buf, _IOFBF, sizeof buf);
  int ncert = 0, incomplete = 0; ull tn = 0, tl = 0, tc = 0, te = 0, tr = 0, tmd = 0, tF[8] = {0}, tFC[8] = {0};
  for (;;) {
    int c0 = fgetc(in); if (c0 == EOF) break;
    char mg[4]; mg[0] = (char)c0; for (int i = 1; i < 4; i++) mg[i] = (char)rd8();
    if (!memcmp(mg, "RIF2", 4)) isv2 = 1; else if (!memcmp(mg, "RIF1", 4)) isv2 = 0; else reject("bad magic");
    if (eRif >= 0 && isv2 != (eRif == 2)) reject("header: expected RIF%d", eRif);
    n = rd8(); E = rd8(); Kh = rd8(); jmask = rd8(); jmask |= (unsigned)rd8() << 8; mun = rd64(); flags = rd8();
    if (n < 2 || n > MAXN) reject("n out of range"); if (E < 1 || E > 40) reject("E out of range");
    if (eN >= 0 && n != eN) reject("header n=%d, expected %d", n, eN);
    if (eK >= 0 && Kh != eK) reject("header K=%d, expected %d", Kh, eK);
    if (eE >= 0 && E != eE) reject("header E=%d, expected %d", E, eE);
    if (eJ >= 0 && (int)jmask != eJ) reject("header J mask 0x%x, expected 0x%x", jmask, eJ);
    if (eMu >= 0 && mun != eMu) reject("header mun=%lld, expected %lld (level differs)", mun, eMu);
    if (eFl >= 0 && flags != eFl) reject("header flags=%d, expected %d", flags, eFl);
    x0 = (flags & 2) != 0;
    pl = flags & 1; klist[0] = 0; klist[1] = (flags >> 2) & 3; klist[2] = (flags >> 4) & 3; klist[3] = (flags >> 6) & 3;
    if (pl && jmask != 0xE) reject("pair list requires J={1,2,3}");
    if (mun < 0) reject("negative mun");
    S = MUL(7, ((I)1) << E); LN = ADD(((I)1) << E, mun); if (mun > S / 7) reject("mu out of range");
    for (int i = 2; i <= n; i++) {
      wl[i] = rd64(); wh[i] = rd64(); xl[i] = 0; xh[i] = x0 ? 0 : (ll)S;
      if ((I)wl[i] < S) reject("root omega_%d below 1", i);
      if (wl[i] > (1LL << 52) || (wh[i] != INF && wh[i] > (1LL << 52))) reject("root omega out of the safe range");
    }
    for (int i = 3; i <= n; i++) { rlb[i] = (ll)S; rub[i] = INF; }
    if (isv2) for (int i = 3; i <= n; i++) { rlb[i] = rd64(); rub[i] = rd64();
      if ((I)rlb[i] < S) reject("root ratio %d below 1", i);
      if (rlb[i] > (1LL << 52) || (rub[i] != INF && rub[i] > (1LL << 52))) reject("root ratio out of the safe range"); }
    // root box enforcement for the final theorem:  B subset root  and root subset [1, ceil(12/5)] x ratio caps (B' is the rounded-up box)
    if (rootcore) {
      if (n != 5 || !isv2) reject("--root core needs n=5, RIF2");
      if (x0) reject("--root core does not allow the X0 (zero-phase) flag");
      if ((I)wl[2] < S || wh[2] == INF || (I)wh[2] > CDIV(MUL(12, S), 5)) reject("root omega_2 range not inside [1, ceil(12S/5)/S]");
      for (int i = 3; i <= 5; i++) if (wl[i] != (ll)S || wh[i] != INF || rlb[i] != (ll)S) reject("root omega_%d / ratio lower bound is not the chamber default", i);
      if (rub[3] < 28 * (ll)S) reject("ratio cap 3 below 28");
      if (MUL(2, rub[4]) < MUL(15, S)) reject("ratio cap 4 below 15/2");
      if (MUL(11, rub[5]) < MUL(80, S)) reject("ratio cap 5 below 80/11");
      // the generator emits the caps exactly; accept only exactly the intended rounded-up caps (so the stated box is B', not larger)
      if (rub[3] != 28 * (ll)S || MUL(2, rub[4]) != MUL(15, S) || rub[5] != (ll)CDIV(MUL(80, S), 11)) reject("ratio caps are not exactly (28, 15/2, ceil(80S/11)/S)");
    }
    // root boxes of the self-contained Delta_4 statements.  dil4: n=4, omega_2..4 in [1,inf), all ratio bounds default, X in the full torus (flags may be 0).
    // sc4: n=5 (omega_1 = unit runner, omega_2 = z_1 in [1, ceil(48/5 S)/S], omega_3..5 = z_2..z_4 in [1,inf)), X0 flag set, K=0, J={1}.
    if (rootdil4 || rootsc4) {
      if (!isv2) reject("--root dil4/sc4 needs RIF2");
      if (rootdil4 && (n != 4 || x0)) reject("--root dil4 needs n=4 and no X0 flag");
      if (rootsc4 && (n != 5 || !x0 || Kh != 0 || jmask != 2u)) reject("--root sc4 needs n=5, X0 flag, K=0, J={1}");
      for (int i = 2; i <= n; i++) { if ((I)wl[i] != S) reject("root omega_%d lower bound is not 1", i); if (i > 2 || rootdil4) { if (wh[i] != INF) reject("root omega_%d upper bound is not infinity", i); } }
      if (rootsc4 && (I)wh[2] != CDIV(MUL(48, S), 5)) reject("sc4: root omega_2 upper bound is not ceil(48S/5)");
      for (int i = 3; i <= n; i++) if (rlb[i] != (ll)S || rub[i] != INF) reject("root ratio %d is not the chamber default", i);
    }
    {
      if (!isv2 || n != bx.n || Kh != bx.K || jmask != 2u || E != 30 || mun != 0 || flags != 2) reject("box %s: header (n,K,J,E,mun,flags) differs", bx.name);
      if (!x0) reject("box %s: zero phases required", bx.name);
      I w2max = CDIV(MUL(bx.w2num, S), bx.w2den);
      if ((I)wl[2] < S || wh[2] == INF || (I)wh[2] > w2max || wl[2] >= wh[2]) reject("box %s: omega_2 range not inside the root", bx.name);
      for (int i = 3; i <= n; i++) {
        if ((I)wl[i] != S || wh[i] != INF || (I)rlb[i] != S) reject("box %s: omega_%d / ratio lower bound not default", bx.name, i);
        if (bx.capped) { if ((I)rub[i] != CDIV(MUL(bx.num[i - 3], S), bx.den[i - 3])) reject("box %s: ratio cap %d differs", bx.name, i); }
        else if (rub[i] != INF) reject("box %s: ratio %d must be unbounded", bx.name, i);
      }
      printf("V2 BOX %s omega_2 %lld %lld\n", bx.name, wl[2], wh[2]);
    }
    if (ncert < 3) {
      printf("V2 ROOT cert %d mode=%s X_i=[0,%lld]/S", ncert + 1, rootname, (ll)(x0 ? 0 : S));
      for (int i = 2; i <= n; i++) { printf(" omega_%d=[%lld,", i, wl[i]); if (wh[i] == INF) printf("INF]"); else printf("%lld]", wh[i]); }
      for (int i = 3; i <= n; i++) { printf(" ratio_%d=[%lld,", i, rlb[i]); if (rub[i] == INF) printf("INF]"); else printf("%lld]", rub[i]); }
      printf("  (units 1/S, S=%lld)\n", (ll)S);
    }
    nodes = leaves = cascade = empties = resid = maxdepth = 0; memset(leafF, 0, sizeof leafF); memset(leafFC, 0, sizeof leafFC); memset(leafM, 0, sizeof leafM); memset(jkhist, 0, sizeof jkhist);
    ll w2l = wl[2], w2h = wh[2];
    walk(); ncert++; if (resid) incomplete++;
    if (!quiet || ncert <= 3) printf("V2 cert %d %s n=%d K=%d J=0x%x E=%d mun=%lld flags=%d level=%s root omega_2=[%lld,%s%lld]/S nodes=%llu leaves=%llu cascade=%llu empties=%llu residues=%llu maxdepth=%llu\n", ncert, isv2 ? "RIF2" : "RIF1", n, Kh, jmask, E, mun, flags, mun == 0 ? "1/7 exactly" : "above 1/7", w2l, w2h == INF ? "INF" : "", w2h == INF ? 0LL : w2h, nodes, leaves, cascade, empties, resid, maxdepth);
    tn += nodes; tl += leaves; tc += cascade; te += empties; tr += resid; if (maxdepth > tmd) tmd = maxdepth; for (int q = 0; q < 8; q++) { tF[q] += leafF[q]; tFC[q] += leafFC[q]; }
  }
  if (!ncert) { printf("V2 no certificate read\n"); return 3; }
  printf("V2 TOTAL certs=%d nodes=%llu leaves=%llu cascade=%llu (by #fast f=0..4: %llu %llu %llu %llu %llu; cascade: %llu %llu %llu %llu %llu) empties=%llu residues=%llu maxdepth=%llu\n", ncert, tn, tl, tc, tF[0], tF[1], tF[2], tF[3], tF[4], tFC[0], tFC[1], tFC[2], tFC[3], tFC[4], te, tr, tmd);
  if (incomplete) { printf("V2 INCOMPLETE: %d certificate(s) contain residue marks (all other leaves accepted)\n", incomplete); return 2; }
  printf("V2 ACCEPT: every leaf of every certificate re-derived in two arithmetics and accepted; all trees complete\n"); return 0;
}
