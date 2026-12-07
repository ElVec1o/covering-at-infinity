// gen_n5_fast.c = gen_n5.c with identical output stream and identical sampling results; only speed changes:
//  (a) window scans are memoised per node and extended runner by runner (win_longest), (b) good_exists merges the per-runner
//  sorted interval streams lazily instead of building and qsorting all of them (same cap 8190, same boolean).
// gen_n5.c = core/gen_sc.c + --kmin (k ranges over KMIN..K) + --tightq (exact pre-splits at the tight point). Made by n5/mkgen.py.
// gen_sc.c (= gen_slab.c + option --x0: all phases X_i fixed to 0 (header flag bit value 2), for the z-space statement F>=L on S^4 [self-contained Delta_4]).
// gen_slab.c (= gen_core.c + option --slab LO:HI : omega_2 root interval in integer units 1/S, only with --core; nothing else changed).
// gen_core.c : CORE certificate generator (RIFFORD_D5 Step 2).  Derived from shift/gen_pl.c (copied, not edited there).
// Adds, in NEW mode (default; --legacy reproduces gen_pl byte for byte with a RIF1 header):
//   * ratio constraints  RL_i <= omega_i/omega_{i-1} <= RU_i  (i=3..n) as extra box data and split coordinates 32+i,
//   * cascade leaves 'C' (CL lemma: N_f=2l, N_i=2l+2N_{i+1}/q_i, side condition N_{i+1}/q_i <= 1-2l; f=n-m fast runners, any f>=1),
//   * stage-based splitting: threshold splits of omega_{m+1} at T=N/|I|, ratio splits for the fast tail, slow coordinates only for runners <= m.
// Certificate = pre-order stream.  Header RIF2: "RIF2" n E K Jmask(2) MUN(8) flags(1) { wl_i wh_i (i=2..n) } { RL_i RU_i (i=3..n) }.
// Tags: 'S' coord val (coord i: omega_i, 16+i: X_i, 32+i: ratio omega_i/omega_{i-1};  left: <= val, right: >= val) | 'L' union-bound leaf (f<=3)
//       | 'C' cascade leaf (f>=1) | 'E' empty | 'R' residue.   Leaf payload: m j k T1(8) T2(8) n_i(4 each, i=2..m).
#include <stdio.h>
#include <stdlib.h>
#include <string.h>
#include <math.h>
#include <stdint.h>
#include <time.h>
typedef long long ll; typedef __int128 LL;
#define INF ((ll)0x7fffffffffffffffLL)
#define MAXN 8
#define CAPV (((LL)1) << 56)
static int n, K, E, NJ, JJ[16], Jmask; static int KMIN = 0, TIGHTQ = 0;
static int PL = 0, KLv[16]; static int X0 = 0, SLOWFIX = 0;
static unsigned long long KMASK = 0; static int TO_A = -1, TO_B = -1;
#define KOK(j,k) ((!PL || (k) == KLv[j]) && (!KMASK || ((KMASK >> (k)) & 1)))
static ll S, Lnum, MUN;
static double ld;
static int UNSOUND = 0;             // 1 union const/3 ; 2 slow level -0.02 ; 3 cascade ignores side condition ; 4 cascade N_f = l instead of 2l ; 5 ratio lower bounds inflated by 10%
static ll LnumSlow;
static int LEGACY = 0, CASC = 1;
static double GEO = 2.0;
static double WX = -1, WO = -1, UNB = 0.02, THETA = 0; static int VIAB = 0; static double VSLACK = 1.3;
static double VSL2 = 2.0;           // stage viability slack (new mode)
static int MAXDEPTH = 200;
static ll NODECAP = 0;
static double SECCAP = 0;
static FILE *out = NULL;
static ll nodes, leaves, leavesC, empties, residues, maxdepth_seen, leafm[MAXN], leafj[16], leafk[64], leaff[MAXN], leaffC[MAXN];
static double done_frac;
static int samp_per_leaf = 0; static ll samp_tests, samp_bad;
static int resprint = 0, resprinted = 0, resneg = 0, resnegprinted = 0; static ll resscanned = 0, resnegfound = 0;
static int evalpt = 0, evalstart = 0; static ll probe_n = 0; static int stop_all = 0, stop_global = 0; static ll capped = 0, box_n0 = 0;
static clock_t t_start;
static ll RLg[MAXN + 1], RUg[MAXN + 1];   // current ratio constraints (i = 3..n), units 1/S
static uint64_t rs = 88172645463325252ULL;
static inline uint64_t rnd64(void) { rs += 0x9E3779B97F4A7C15ULL; uint64_t z = rs; z = (z ^ (z >> 30)) * 0xBF58476D1CE4E5B9ULL; z = (z ^ (z >> 27)) * 0x94D049BB133111EBULL; return z ^ (z >> 31); }
static inline double U(void) { return (rnd64() >> 11) * (1.0 / 9007199254740992.0); }

static void w8(int v) { if (out) fputc(v, out); }
static void w64(ll v) { if (out) fwrite(&v, 8, 1, out); }
static void w32(int v) { if (out) fwrite(&v, 4, 1, out); }

// ---------- point evaluator (doubles) ----------
static int cmpd(const void *a, const void *b) { double x = *(const double *)a, y = *(const double *)b; return (x > y) - (x < y); }
typedef struct { double a, b; } Iv;
static int cmpiv(const void *a, const void *b) { double x = ((const Iv *)a)->a, y = ((const Iv *)b)->a; return (x > y) - (x < y); }
// union of the intervals ((c-l-ph)/om, (c+l-ph)/om) meeting (t0,t1): per runner they are sorted in c, so merge them lazily.
// The cap of 8190 intervals (taken in runner order) of the original is kept.
static int good_exists(int nn, const double *om, const double *ph, double l, double t0, double t1) {
  double cc[MAXN], nxt[MAXN]; long left[MAXN]; int cnt = 0;
  for (int i = 0; i < nn; i++) {
    double c0 = floor(ph[i] + t0 * om[i] - l) - 1, c1 = ceil(ph[i] + t1 * om[i] + l) + 1;
    double f = c0; while (f <= c1 && !((f + l - ph[i]) / om[i] > t0)) f += 1.0;
    double g = c1; while (g >= f && !((g - l - ph[i]) / om[i] < t1)) g -= 1.0;
    long q = g >= f ? (long)(g - f) + 1 : 0; if (q > 8190 - cnt) q = 8190 - cnt;
    cnt += (int)q; left[i] = q; cc[i] = f; nxt[i] = q ? (f - l - ph[i]) / om[i] : 1e308;
  }
  double cur = t0;
  for (;;) {
    int bi = -1; double a = 1e308;
    for (int i = 0; i < nn; i++) if (left[i] && nxt[i] < a) { a = nxt[i]; bi = i; }
    if (bi < 0 || a >= cur) return cur <= t1;
    double hi = (cc[bi] + l - ph[bi]) / om[bi]; if (hi > cur) cur = hi;
    cc[bi] += 1.0; if (--left[bi]) nxt[bi] = (cc[bi] - l - ph[bi]) / om[bi];
  }
}
static double Fpt(const double *om, const double *X) {
  double best = 0, ph[MAXN];
  for (int a = 0; a < NJ; a++) {
    for (int i = 0; i < n; i++) { double u = JJ[a] * (i == 0 ? 0.0 : X[i]); ph[i] = u - floor(u); }
    double lo = best, hi = 0.5;
    double t0p = PL ? KLv[JJ[a]] : 0, t1p = PL ? KLv[JJ[a]] + 1.0 : K + 1;
    if (!good_exists(n, om, ph, lo + 1e-12, t0p, t1p)) continue;
    for (int it = 0; it < 40; it++) { double mid = 0.5 * (lo + hi); if (good_exists(n, om, ph, mid, t0p, t1p)) lo = mid; else hi = mid; }
    if (lo > best) best = lo;
  }
  return best;
}
static double Fscan(const double *om, const double *X) {
  double best = 0; double wm = 1; for (int i = 0; i < n; i++) if (om[i] > wm) wm = om[i];
  long N = (long)((K + 1) * 20000.0 * (wm < 50 ? wm : 50)); if (N > 40000000) N = 40000000;
  for (int a = 0; a < NJ; a++) {
    for (long q = 0; q <= N; q++) { double t = (PL ? KLv[JJ[a]] : 0) + (PL ? 1.0 : K + 1.0) * q / N; double mn = 1;
      for (int i = 0; i < n; i++) { double u = JJ[a] * (i == 0 ? 0.0 : X[i]) + t * om[i]; double d = fabs(u - floor(u + 0.5)); if (d < mn) mn = d; }
      if (mn > best) best = mn; }
  }
  return best;
}

// ---------- tightening ----------
static int tighten_old(const ll *wl, const ll *wh, ll *tl, ll *th) {
  tl[1] = S; th[1] = S;
  for (int i = 2; i <= n; i++) tl[i] = wl[i] > tl[i - 1] ? wl[i] : tl[i - 1];
  th[n] = wh[n];
  for (int i = n - 1; i >= 2; i--) th[i] = wh[i] < th[i + 1] ? wh[i] : th[i + 1];
  for (int i = 2; i <= n; i++) if (tl[i] > th[i]) return 0;
  return 1;
}
// NEW tightening (exact spec shared with verify_core.rs):  F pass then B pass, floors for lower bounds, ceils for upper bounds, CAPV clamp.
static ll Qlo[MAXN + 1], Qhi[MAXN + 1];     // ratio lower / upper effective bounds (i=3..n), Qhi may be INF
static int tighten2(const ll *wl, const ll *wh, ll *tl, ll *th) {
  LL lo[MAXN + 1], hi[MAXN + 1]; int hinf[MAXN + 1];
  lo[1] = S; hi[1] = S; hinf[1] = 0;
  for (int i = 2; i <= n; i++) { lo[i] = wl[i]; if (wh[i] == INF) { hinf[i] = 1; hi[i] = 0; } else { hinf[i] = 0; hi[i] = wh[i]; } }
  for (int i = 2; i <= n; i++) {
    LL rl = S, ru = -1;
    if (i >= 3) { rl = RLg[i] > S ? RLg[i] : S; if (RUg[i] != INF) ru = RUg[i]; if (ru >= 0 && rl > ru) return 0; }
    LL c = lo[i - 1] * rl / S; if (c > CAPV) c = CAPV; if (c > lo[i]) lo[i] = c;
    if (ru >= 0 && !hinf[i - 1]) { LL h = (hi[i - 1] * ru + S - 1) / S; if (h <= CAPV && (hinf[i] || h < hi[i])) { hi[i] = h; hinf[i] = 0; } }
  }
  for (int i = n; i >= 3; i--) {
    LL rl = RLg[i] > S ? RLg[i] : S; LL ru = RUg[i] == INF ? -1 : RUg[i];
    if (!hinf[i]) { LL h = (hi[i] * S + rl - 1) / rl; if (hinf[i - 1] || h < hi[i - 1]) { hi[i - 1] = h; hinf[i - 1] = 0; } }
    if (ru >= 0) { LL c = lo[i] * S / ru; if (c > lo[i - 1]) lo[i - 1] = c; }
  }
  for (int i = 2; i <= n; i++) if (!hinf[i] && lo[i] > hi[i]) return 0;
  tl[1] = S; th[1] = S;
  for (int i = 2; i <= n; i++) { tl[i] = (ll)lo[i]; th[i] = hinf[i] ? INF : (ll)hi[i]; }
  for (int i = 3; i <= n; i++) {
    LL rl = RLg[i] > S ? RLg[i] : S; LL q = rl;
    if (!hinf[i - 1]) { LL c = lo[i] * S / hi[i - 1]; if (c > q) q = c; }
    if (UNSOUND == 5) q = q + q / 10;
    Qlo[i] = (ll)q;
    if (RUg[i] == INF) Qhi[i] = INF; else Qhi[i] = RUg[i];
    if (!hinf[i]) { LL c = (hi[i] * S + lo[i - 1] - 1) / lo[i - 1]; if (Qhi[i] == INF || c < Qhi[i]) Qhi[i] = (ll)c; }
  }
  return 1;
}

// ---------- exact leaf checks ----------
static int exact_base(const ll *tl, const ll *th, const ll *Xl, const ll *Xh, int m, int j, int k, ll T1, ll T2, int *nn) {
  LL s = S, lns = LnumSlow;
  if (T1 < Lnum || T2 > S - Lnum || T1 > T2) return 0;
  for (int i = 2; i <= m; i++) {
    if (th[i] == INF) return 0;
    LL vmin = (LL)j * Xl[i] * s + (s * k + T1) * (LL)tl[i];
    LL vmax = (LL)j * Xh[i] * s + (s * k + T2) * (LL)th[i];
    LL nf = vmin / (s * s); if (vmin < 0) nf--;
    int ok = 0;
    for (LL c = nf - 1; c <= nf + 1; c++) {
      if (s * s * c + s * lns <= vmin && vmax <= s * s * (c + 1) - s * lns) { nn[i] = (int)c; ok = 1; break; }
    }
    if (!ok) return 0;
  }
  return 1;
}
static int exact_union(const ll *tl, int m, ll T1, ll T2) {
  LL s = S, ln = Lnum; int f = n - m;
  if (f == 0) return 1;
  LL cst = 2 * (LL)f * ln * s * s; if (UNSOUND == 1) cst /= 3;
  LL lhs = (LL)(T2 - T1) * (s - 2 * (LL)f * ln) * (LL)tl[m + 1];
  return lhs > cst;
}
// cascade rule:  P_n = 2 Lnum; for i=n-1..m+1:  side: P_{i+1} S <= (S-2Lnum) Q_{i+1};  P_i = 2 Lnum + ceil(2 P_{i+1} S / Q_{i+1});  final (T2-T1) tl_{m+1} >= P_{m+1} S
static int exact_casc(const ll *tl, int m, ll T1, ll T2) {
  LL s = S, ln = Lnum; int f = n - m; if (f < 1) return 0;
  LL P = UNSOUND == 4 ? ln : 2 * ln;
  for (int i = n - 1; i >= m + 1; i--) {
    LL q = Qlo[i + 1];
    if (UNSOUND != 3 && !(P * s <= (s - 2 * ln) * q)) return 0;
    P = 2 * ln + (2 * P * s + q - 1) / q;
  }
  return (LL)(T2 - T1) * (LL)tl[m + 1] >= P * s;
}

// ---------- double-level helpers ----------
#define MAXW 16384
typedef struct { double a, b; } Win;
static int last_m = -1, last_j = -1, last_k = -1;
static double Lcap_of(const ll *tl, int m) {
  double c = 1.0 - 2.0 * ld;
  for (int i = 2; i <= m; i++) { double w = (1.0 - 2.0 * ld) / ((double)tl[i] / S); if (w < c) c = w; }
  return c;
}
static double Lreq_of(int f, double Of) { double c = 2.0 * f * ld; if (UNSOUND == 1) c /= 3; return c / (Of * (1.0 - 2.0 * f * ld)); }
// CL value N_{m+1} with ratio array Q (units); sets *sok = side conditions hold.  Q[i]==INF -> huge.
static double casc_Nd(int m, const ll *Q, int *sok) {
  double l = ld, N = UNSOUND == 4 ? l : 2 * l; *sok = 1;
  for (int i = n - 1; i >= m + 1; i--) {
    double q = Q[i + 1] == INF ? 1e18 : (double)Q[i + 1] / S;
    if (UNSOUND != 3 && N > (1 - 2 * l) * q * (1 + 1e-12)) *sok = 0;
    N = 2 * l + 2 * N / q;
  }
  return N;
}
// memo: one slot per (box|centre, j, k); holds the intersection after runners 2..level and the longest window for every level.
// node_gen must be bumped whenever the box arrays change (every node).
typedef struct { uint64_t gen; int level, dead, ng; Win *G; double a[MAXN + 1], b[MAXN + 1]; } Slot;
static Slot slots[2][16][64]; static uint64_t node_gen = 1; static int win_kind = 0; static Win *Hbuf = NULL;
static int win_longest(const ll *tl, const ll *th, const ll *Xl, const ll *Xh, int m, int j, int k, double *ra, double *rb) {
  if (j < 0 || j >= 16 || k < 0 || k >= 64) { fprintf(stderr, "FATAL: memo range j=%d k=%d\n", j, k); exit(9); }
  Slot *s = &slots[win_kind][j][k];
  double l = (double)LnumSlow / S;
  if (s->gen != node_gen) {
    if (!s->G) s->G = malloc(MAXW * sizeof(Win));
    if (!Hbuf) Hbuf = malloc(MAXW * sizeof(Win));
    if (!s->G || !Hbuf) { fprintf(stderr, "FATAL: memo alloc\n"); exit(9); }
    s->gen = node_gen; s->level = 1; s->dead = 0; s->ng = 1;
    s->G[0].a = ld; s->G[0].b = 1.0 - ld; if (UNSOUND == 2) { s->G[0].a = l; s->G[0].b = 1.0 - l; }
  }
  while (s->level < m && !s->dead) {
    int i = s->level + 1, ng = s->ng; Win *G = s->G, *H = Hbuf;
    if (th[i] == INF) { s->dead = 1; break; }
    double xlo = (double)Xl[i] / S, xhi = (double)Xh[i] / S, olo = (double)tl[i] / S, ohi = (double)th[i] / S;
    if (j * (xhi - xlo) + (k + l) * (ohi - olo) > 1.0 - 2 * l) { s->dead = 1; break; }
    double vlo = j * xlo + k * olo, vhi = j * xhi + (k + 1) * ohi;
    int n0 = (int)floor(vlo) - 1, n1 = (int)floor(vhi) + 1;
    if (n1 - n0 > MAXW - 2) { s->dead = 1; break; }
    int nh = 0, p = 0;
    for (int c = n0; c <= n1 && p < ng; c++) {
      double wa = (c + l - j * xlo) / olo - k, wb = (c + 1 - l - j * xhi) / ohi - k;
      if (!(wa <= wb)) continue;
      while (p < ng) {
        double a = G[p].a > wa ? G[p].a : wa, b = G[p].b < wb ? G[p].b : wb;
        if (a <= b && nh < MAXW) { H[nh].a = a; H[nh].b = b; nh++; }
        if (G[p].b < wb) p++; else break;
      }
    }
    s->G = H; Hbuf = G; s->ng = nh; s->level = i;
    if (nh == 0) { s->dead = 1; s->level = i - 1; break; }
    int bi = 0; for (int q = 1; q < nh; q++) if (H[q].b - H[q].a > H[bi].b - H[bi].a) bi = q;
    s->a[i] = H[bi].a; s->b[i] = H[bi].b;
  }
  if (s->level < m) return 0;
  *ra = s->a[m]; *rb = s->b[m]; return 1;
}

// ================= OLD (legacy) leaf search and splitting: verbatim from gen_pl.c =================
static int exact_ok_old(const ll *tl, const ll *th, const ll *Xl, const ll *Xh, int m, int j, int k, ll T1, ll T2, int *nn) {
  LL s = S, ln = Lnum, lns = LnumSlow;
  if (T1 < Lnum || T2 > S - Lnum || T1 > T2) return 0;
  int f = n - m;
  if (f > 0) {
    LL cst = 2 * (LL)f * ln * s * s; if (UNSOUND == 1) cst /= 3;
    LL lhs = (LL)(T2 - T1) * (s - 2 * (LL)f * ln) * (LL)tl[m + 1];
    if (!(lhs > cst)) return 0;
  }
  for (int i = 2; i <= m; i++) {
    if (th[i] == INF) return 0;
    LL vmin = (LL)j * Xl[i] * s + (s * k + T1) * (LL)tl[i];
    LL vmax = (LL)j * Xh[i] * s + (s * k + T2) * (LL)th[i];
    LL nf = vmin / (s * s); if (vmin < 0) nf--;
    int ok = 0;
    for (LL c = nf - 1; c <= nf + 1; c++) {
      if (s * s * c + s * lns <= vmin && vmax <= s * s * (c + 1) - s * lns) { nn[i] = (int)c; ok = 1; break; }
    }
    if (!ok) return 0;
  }
  return 1;
}
static int try_combo_old(const ll *tl, const ll *th, const ll *Xl, const ll *Xh, int m, int j, int k, double Lreq, int f, ll *oT1, ll *oT2, int *nn) {
  Win G[MAXW], H[MAXW], Wn[MAXW]; int ng = 1;
  double l = (double)LnumSlow / S;
  G[0].a = ld; G[0].b = 1.0 - ld; if (UNSOUND == 2) { G[0].a = l; G[0].b = 1.0 - l; }
  for (int i = 2; i <= m && ng > 0; i++) {
    if (th[i] == INF) return 0;
    double xlo = (double)Xl[i] / S, xhi = (double)Xh[i] / S, olo = (double)tl[i] / S, ohi = (double)th[i] / S;
    if (j * (xhi - xlo) + (k + l) * (ohi - olo) > 1.0 - 2 * l) return 0;
    double vlo = j * xlo + k * olo, vhi = j * xhi + (k + 1) * ohi;
    int n0 = (int)floor(vlo) - 1, n1 = (int)floor(vhi) + 1;
    if (n1 - n0 > MAXW - 2) return 0;
    int nw = 0;
    for (int c = n0; c <= n1; c++) {
      double a = (c + l - j * xlo) / olo - k, b = (c + 1 - l - j * xhi) / ohi - k;
      if (a <= b) { Wn[nw].a = a; Wn[nw].b = b; nw++; }
    }
    int nh = 0, p = 0, q = 0;
    while (p < ng && q < nw) {
      double a = G[p].a > Wn[q].a ? G[p].a : Wn[q].a, b = G[p].b < Wn[q].b ? G[p].b : Wn[q].b;
      if (a <= b && nh < MAXW) { H[nh].a = a; H[nh].b = b; nh++; }
      if (G[p].b < Wn[q].b) p++; else q++;
    }
    memcpy(G, H, nh * sizeof(Win)); ng = nh;
  }
  if (ng == 0) return 0;
  int bi = 0; for (int p = 1; p < ng; p++) if (G[p].b - G[p].a > G[bi].b - G[bi].a) bi = p;
  double len = G[bi].b - G[bi].a;
  if (f > 0 && len < Lreq) return 0;
  ll T1 = (ll)ceil(G[bi].a * S) + 2, T2 = (ll)floor(G[bi].b * S) - 2;
  if (f == 0 && T1 > T2) { T1 = T2 = (ll)floor(0.5 * (G[bi].a + G[bi].b) * S); }
  if (T1 < Lnum) T1 = Lnum; if (T2 > S - Lnum) T2 = S - Lnum;
  if (T1 > T2) return 0;
  if (!exact_ok_old(tl, th, Xl, Xh, m, j, k, T1, T2, nn)) return 0;
  *oT1 = T1; *oT2 = T2; return 1;
}
static int find_leaf_old(const ll *tl, const ll *th, const ll *Xl, const ll *Xh, int *pm, int *pj, int *pk, ll *T1, ll *T2, int *nn) {
  int i0 = n + 1; for (int i = 2; i <= n; i++) if (th[i] == INF) { i0 = i; break; }
  int mmax = i0 - 1 < n ? i0 - 1 : n;
  int mmin = n - 3 > 1 ? n - 3 : 1;
  if (last_m >= mmin && last_m <= mmax) {
    int m = last_m, f = n - m; double Of = f > 0 ? (double)tl[m + 1] / S : 0;
    double Lreq = f > 0 ? Lreq_of(f, Of) : 0;
    if (f == 0 || (1 - 2 * f * ld > 0 && Lcap_of(tl, m) >= Lreq))
      if (try_combo_old(tl, th, Xl, Xh, m, last_j, last_k, Lreq, f, T1, T2, nn)) { *pm = m; *pj = last_j; *pk = last_k; return 1; }
  }
  for (int m = mmax; m >= mmin; m--) {
    int f = n - m; double Of = f > 0 ? (double)tl[m + 1] / S : 0, Lreq = 0;
    if (f > 0) { if (1 - 2 * f * ld <= 0) continue; Lreq = Lreq_of(f, Of); if (Lcap_of(tl, m) < Lreq) continue; }
    for (int a = 0; a < NJ; a++) for (int k = 0; k <= K; k++) {
      int j = JJ[a]; if (!KOK(j,k)) continue;
      if (try_combo_old(tl, th, Xl, Xh, m, j, k, Lreq, f, T1, T2, nn)) { *pm = m; *pj = j; *pk = k; last_m = m; last_j = j; last_k = k; return 1; }
    }
  }
  return 0;
}
static int viable_center_old(const ll *tl, const ll *th, const ll *Xl, const ll *Xh, int m) {
  ll ctl[MAXN + 1], cth[MAXN + 1], cXl[MAXN + 1], cXh[MAXN + 1];
  for (int i = 2; i <= m; i++) { ctl[i] = cth[i] = (tl[i] + th[i]) / 2; cXl[i] = cXh[i] = (Xl[i] + Xh[i]) / 2; }
  int f = n - m; if (f > 0) ctl[m + 1] = tl[m + 1];
  double Lreq = f > 0 ? VSLACK * Lreq_of(f, (double)tl[m + 1] / S) : 0; ll T1, T2; int nn[MAXN + 1];
  for (int a = 0; a < NJ; a++) for (int k = 0; k <= K; k++) if (KOK(JJ[a],k) && try_combo_old(ctl, cth, cXl, cXh, m, JJ[a], k, Lreq, f, &T1, &T2, nn)) return 1;
  return 0;
}
static void choose_split_old(const ll *tl, const ll *th, const ll *Xl, const ll *Xh, int *coord, ll *val) {
  int i0 = n + 1; for (int i = 2; i <= n; i++) if (th[i] == INF) { i0 = i; break; }
  int mb = i0 - 1 < n ? i0 - 1 : n;
  int forced = 0;
  if (i0 <= n) {
    int fneed = n - mb;
    if (fneed > 3) forced = 1;
    else {
      double Of = (double)tl[i0] / S;
      if (1 - 2 * fneed * ld <= 0) forced = 1;
      else if (Lcap_of(tl, mb) < Lreq_of(fneed, Of)) forced = 1;
    }
  }
  int bc = -1; double bs = -1;
  if (!forced && VIAB) {
    for (int m = (n - 3 > 2 ? n - 3 : 2); m <= mb && bc < 0; m++) {
      int f = n - m; double Of = f > 0 ? (double)tl[m + 1] / S : 0;
      if (f > 0 && (1 - 2 * f * ld <= 0 || Lcap_of(tl, m) < Lreq_of(f, Of))) continue;
      if (m < n && !viable_center_old(tl, th, Xl, Xh, m)) continue;
      double bm = -1; int cm = -1;
      for (int i = 2; i <= m; i++) {
        double sx = WX * (double)(Xh[i] - Xl[i]) / S, so = WO * (double)(th[i] - tl[i]) / S;
        if (Xh[i] - Xl[i] >= 2 && sx > bm) { bm = sx; cm = 16 + i; }
        if (th[i] - tl[i] >= 2 && so > bm) { bm = so; cm = i; }
      }
      if (cm >= 0) { bc = cm; bs = 1e9; }
    }
  }
  if (!forced && bc < 0 && THETA > 0) {
    for (int m = (n - 3 > 2 ? n - 3 : 2); m <= mb && bc < 0; m++) {
      int f = n - m; double Of = f > 0 ? (double)tl[m + 1] / S : 0;
      if (f > 0 && (1 - 2 * f * ld <= 0 || Lcap_of(tl, m) < Lreq_of(f, Of))) continue;
      double bm = -1; int cm = -1;
      for (int i = 2; i <= m; i++) {
        double sx = WX * (double)(Xh[i] - Xl[i]) / S, so = WO * (double)(th[i] - tl[i]) / S;
        if (Xh[i] - Xl[i] >= 2 && sx > bm) { bm = sx; cm = 16 + i; }
        if (th[i] - tl[i] >= 2 && so > bm) { bm = so; cm = i; }
      }
      if (cm >= 0 && bm >= THETA) { bc = cm; bs = bm; }
    }
  }
  if (!forced && bc < 0) {
    for (int i = 2; i <= mb; i++) {
      double sx = WX * (double)(Xh[i] - Xl[i]) / S;
      double so = WO * (double)(th[i] - tl[i]) / S;
      if (Xh[i] - Xl[i] >= 2 && sx > bs) { bs = sx; bc = 16 + i; }
      if (th[i] - tl[i] >= 2 && so > bs) { bs = so; bc = i; }
    }
  }
  if (i0 <= n && bs < UNB) { bc = i0; }
  if (bc < 0) { *coord = -1; return; }
  *coord = bc;
  if (bc >= 16) { int i = bc - 16; *val = Xl[i] + (Xh[i] - Xl[i]) / 2; }
  else if (th[bc] == INF) { ll v = (ll)((double)tl[bc] * GEO); if (v <= tl[bc]) v = tl[bc] + 1; *val = v; }
  else *val = tl[bc] + (th[bc] - tl[bc]) / 2;
}

// ================= NEW leaf search =================
// tail requirement (current lower-bound ratios, O = tl[m+1]); returns via Lc (cascade) and Lu (union), 1e30 if unavailable
static void tail_need(int m, const ll *tl, double *Lc, double *Lu) {
  int f = n - m; double O = (double)tl[m + 1] / S; *Lc = 1e30; *Lu = 1e30;
  if (CASC) { int sok; double N = casc_Nd(m, Qlo, &sok); if (sok) *Lc = N / O; }
  if (f <= 3 && 1 - 2 * f * ld > 0) *Lu = Lreq_of(f, O);
}
// best-case tail requirement (largest omega_{m+1}, largest ratios)
static double best_need(int m, const ll *th) {
  int f = n - m; double O = th[m + 1] == INF ? 1e18 : (double)th[m + 1] / S; double best = 1e30;
  if (CASC) { int sok; double N = casc_Nd(m, Qhi, &sok); if (sok) { double L = N / O; if (L < best) best = L; } }
  if (f <= 3 && 1 - 2 * f * ld > 0) { double L = Lreq_of(f, O); if (L < best) best = L; }
  return best;
}
static int try_combo2(const ll *tl, const ll *th, const ll *Xl, const ll *Xh, int m, int j, int k, ll *oT1, ll *oT2, int *nn, int *otype) {
  int f = n - m; double a, b;
  if (m == 1) { a = ld; b = 1.0 - ld; } else if (!win_longest(tl, th, Xl, Xh, m, j, k, &a, &b)) return 0;
  double len = b - a; int tryC = 0, tryU = 0;
  if (f > 0) {
    double Lc, Lu; tail_need(m, tl, &Lc, &Lu);
    tryC = CASC && len >= Lc * (1 - 1e-9); tryU = len >= Lu * (1 - 1e-9);
    if (!tryC && !tryU) return 0;
  }
  ll T1, T2;
  if (m == 1) { T1 = Lnum; T2 = S - Lnum; }
  else {
    T1 = (ll)ceil(a * S) + 2; T2 = (ll)floor(b * S) - 2;
    if (f == 0 && T1 > T2) { T1 = T2 = (ll)floor(0.5 * (a + b) * S); }
    if (T1 < Lnum) T1 = Lnum; if (T2 > S - Lnum) T2 = S - Lnum;
  }
  if (T1 > T2) return 0;
  if (!exact_base(tl, th, Xl, Xh, m, j, k, T1, T2, nn)) return 0;
  if (f == 0) { *oT1 = T1; *oT2 = T2; *otype = 0; return 1; }
  if (tryC && exact_casc(tl, m, T1, T2)) { *oT1 = T1; *oT2 = T2; *otype = 1; return 1; }
  if (tryU && f <= 3 && exact_union(tl, m, T1, T2)) { *oT1 = T1; *oT2 = T2; *otype = 0; return 1; }
  return 0;
}
static int find_leaf2(const ll *tl, const ll *th, const ll *Xl, const ll *Xh, int *pm, int *pj, int *pk, ll *T1, ll *T2, int *nn, int *type) {
  int i0 = n + 1; for (int i = 2; i <= n; i++) if (th[i] == INF) { i0 = i; break; }
  int mmax = i0 - 1 < n ? i0 - 1 : n;
  if (last_m >= 1 && last_m <= mmax && last_k >= KMIN && last_k <= K) {
    int m = last_m, f = n - m, okq = 1;
    if (f > 0) { double Lc, Lu; tail_need(m, tl, &Lc, &Lu); double mn = Lc < Lu ? Lc : Lu; if (mn > Lcap_of(tl, m) * (1 + 1e-9)) okq = 0; }
    if (okq && try_combo2(tl, th, Xl, Xh, m, last_j, last_k, T1, T2, nn, type)) { *pm = m; *pj = last_j; *pk = last_k; return 1; }
  }
  for (int m = mmax; m >= 1; m--) {
    int f = n - m;
    if (f > 0) { double Lc, Lu; tail_need(m, tl, &Lc, &Lu); double mn = Lc < Lu ? Lc : Lu; if (mn > Lcap_of(tl, m) * (1 + 1e-9)) continue; }
    for (int a = 0; a < NJ; a++) for (int k = KMIN; k <= K; k++) {
      int j = JJ[a]; if (!KOK(j, k)) continue;
      if (try_combo2(tl, th, Xl, Xh, m, j, k, T1, T2, nn, type)) { *pm = m; *pj = j; *pk = k; last_m = m; last_j = j; last_k = k; return 1; }
      if (m == 1) goto next_m;
    }
    next_m:;
  }
  return 0;
}

// longest window over allowed (j,k) of slow runners 2..m for the given box arrays (m==1: 1-2l)
static double box_window(const ll *tl, const ll *th, const ll *Xl, const ll *Xh, int m) {
  if (m == 1) return 1.0 - 2 * ld;
  double best = 0;
  for (int a = 0; a < NJ; a++) for (int k = KMIN; k <= K; k++) {
    int j = JJ[a]; if (!KOK(j, k)) continue;
    double wa, wb; if (win_longest(tl, th, Xl, Xh, m, j, k, &wa, &wb) && wb - wa > best) best = wb - wa;
  }
  return best;
}
static double centre_window(const ll *tl, const ll *th, const ll *Xl, const ll *Xh, int m) {
  if (m == 1) return 1.0 - 2 * ld;
  ll ctl[MAXN + 1], cth[MAXN + 1], cXl[MAXN + 1], cXh[MAXN + 1];
  for (int i = 2; i <= m; i++) { if (th[i] == INF) return 0; ctl[i] = cth[i] = (tl[i] + th[i]) / 2; cXl[i] = cXh[i] = (Xl[i] + Xh[i]) / 2; }
  win_kind = 1; double r = box_window(ctl, cth, cXl, cXh, m); win_kind = 0; return r;
}
// stage-based split choice (NEW mode)
static int  last_stage = 0;
static int FORCE_SLOW = 0, FORCE_TAIL = 0, STAGE_FORCE = 0; static double TSL = 1.15; static int TMAX = 10, cur_tcnt = 0, last_was_tail = 0, NOTAIL = 0;
static void choose_split2_in(const ll *tl, const ll *th, const ll *Xl, const ll *Xh, const ll *wl, const ll *wh, int *coord, ll *val) {
  int i0 = n + 1; for (int i = 2; i <= n; i++) if (th[i] == INF) { i0 = i; break; }
  int mmax = i0 - 1 < n ? i0 - 1 : n;
  int stage = -1;
  if (STAGE_FORCE > 0) stage = STAGE_FORCE;
  else for (int m = 1; m <= mmax; m++) {
    int f = n - m; double Wc = centre_window(tl, th, Xl, Xh, m);
    if (f == 0) { if (Wc > 0) { stage = m; break; } continue; }
    double Lb = best_need(m, th);
    if (Wc > 0 && Wc >= VSL2 * Lb) { stage = m; break; }
  }
  if (stage < 0) stage = mmax;
  last_stage = stage;
  int f = n - stage; double Wb = box_window(tl, th, Xl, Xh, stage);
  int tail = 0; if (f > 0) { double Lb = best_need(stage, th); if (!FORCE_SLOW && !NOTAIL && Wb > 0 && (FORCE_TAIL ? Wb >= Lb : Wb >= TSL * Lb)) tail = 1; }
  last_was_tail = tail;
  *coord = -1;
  if (!tail) {
    if (stage >= 2) { double Wc0 = centre_window(tl, th, Xl, Xh, stage); if ((SLOWFIX && stage == n) ? (Wc0 > 0 && Wb >= 0.97 * Wc0) : (Wb >= 0.97 * Wc0)) return; }   // slow refinement cannot gain anything more
    double bs = -1; int bc = -1;
    for (int i = 2; i <= stage; i++) {
      double sx = WX * (double)(Xh[i] - Xl[i]) / S, so = WO * (double)(th[i] - tl[i]) / S;
      if (Xh[i] - Xl[i] >= 2 && sx > bs) { bs = sx; bc = 16 + i; }
      if (th[i] - tl[i] >= 2 && so > bs) { bs = so; bc = i; }
    }
    if (bc < 0) return;
    *coord = bc;
    if (bc >= 16) { int i = bc - 16; *val = Xl[i] + (Xh[i] - Xl[i]) / 2; } else *val = tl[bc] + (th[bc] - tl[bc]) / 2;
    return;
  }
  // tail split: threshold on omega_{stage+1}, else ratio coordinate, else omega_{stage+1} midpoint
  double Tmin = 1e30; { double Lc, Lu; (void)Lc; (void)Lu;
    double Wm = Wb - 6.0 / S; if (Wm < 1e-12) Wm = 1e-12;   // window is shrunk by 2 units at each end when a leaf is finalised
    if (CASC) { int sok; double N = casc_Nd(stage, Qlo, &sok); if (sok && N / Wm < Tmin) Tmin = N / Wm; }
    if (f <= 3 && 1 - 2 * f * ld > 0) { double T = Lreq_of(f, 1.0) / Wm; if (T < Tmin) Tmin = T; } }
  int c1 = stage + 1;
  if (Tmin < 1e29) {
    double Tu = Tmin * (double)S; if (Tu < 4e18) { ll v = (ll)ceil(Tu * (1 + 1e-9)) + 2; if (v > tl[c1] && (th[c1] == INF || v < th[c1]) && v > wl[c1] && (wh[c1] == INF || v < wh[c1])) { *coord = c1; *val = v; return; } }
  }
  int bi = -1; double bw = 1e-9;
  for (int i = stage + 2; i <= n; i++) {
    double lo = (double)Qlo[i] / S, hi = Qhi[i] == INF ? 1e18 : (double)Qhi[i] / S; if (hi <= lo) continue;
    double w = Qhi[i] == INF ? 1e9 : log(hi / lo);
    if (w > bw) { bw = w; bi = i; }
  }
  if (bi > 0) {
    double lo = (double)Qlo[bi] / S, hi = Qhi[bi] == INF ? 1e18 : (double)Qhi[bi] / S;
    double mid = Qhi[bi] == INF ? 2 * lo : sqrt(lo * hi);
    ll v = (ll)llround(mid * (double)S);
    if (v <= Qlo[bi]) v = Qlo[bi] + 1; if (Qhi[bi] != INF && v >= Qhi[bi]) v = Qhi[bi] - 1;
    if (v > Qlo[bi] && (Qhi[bi] == INF || v < Qhi[bi]) && v > RLg[bi] && (RUg[bi] == INF || v < RUg[bi])) { *coord = 32 + bi; *val = v; return; }
  }
  // fallback: omega_{stage+1}
  if (th[c1] == INF) { ll v = (ll)((double)tl[c1] * GEO); if (v <= tl[c1]) v = tl[c1] + 1; if (v > wl[c1] && (wh[c1] == INF || v < wh[c1])) { *coord = c1; *val = v; } return; }
  if (th[c1] - tl[c1] >= 2) {
    double lo = (double)tl[c1], hi = (double)th[c1]; ll v = (ll)llround(sqrt(lo * hi)); if (v <= tl[c1]) v = tl[c1] + 1; if (v >= th[c1]) v = th[c1] - 1;
    if (v > wl[c1] && (wh[c1] == INF || v < wh[c1])) { *coord = c1; *val = v; }
  }
}

static void choose_split2(const ll *tl, const ll *th, const ll *Xl, const ll *Xh, const ll *wl, const ll *wh, int *coord, ll *val) {
  int i0 = n + 1; for (int i = 2; i <= n; i++) if (th[i] == INF) { i0 = i; break; }
  int mmax = i0 - 1 < n ? i0 - 1 : n; int order[MAXN + 2], no = 0, isv[MAXN + 2];
  for (int m = 1; m <= mmax; m++) { int f = n - m; double Wc = centre_window(tl, th, Xl, Xh, m); isv[m] = f == 0 ? Wc > 0 : (Wc > 0 && Wc >= VSL2 * best_need(m, th)); }
  for (int m = 1; m <= mmax; m++) if (isv[m]) order[no++] = m;
  for (int m = 1; m <= mmax; m++) if (!isv[m]) order[no++] = m;
  *coord = -1;
  for (int q = 0; q < no; q++) {
    STAGE_FORCE = order[q]; NOTAIL = cur_tcnt >= TMAX; FORCE_SLOW = 0; FORCE_TAIL = 0; choose_split2_in(tl, th, Xl, Xh, wl, wh, coord, val);
    if (*coord < 0) { FORCE_SLOW = 1; choose_split2_in(tl, th, Xl, Xh, wl, wh, coord, val); FORCE_SLOW = 0; }
    if (*coord < 0) { FORCE_TAIL = 1; choose_split2_in(tl, th, Xl, Xh, wl, wh, coord, val); FORCE_TAIL = 0; }
    if (*coord >= 0) break;
  }
  STAGE_FORCE = 0; FORCE_SLOW = 0; FORCE_TAIL = 0; NOTAIL = 0;
}

// ---------- sampling soundness test of a leaf (new mode: respects ratio constraints) ----------
static void sample_leaf(const ll *tl, const ll *th, const ll *Xl, const ll *Xh, int m, int j, int k) {
  for (int s = 0; s < samp_per_leaf; s++) {
    double om[MAXN], X[MAXN], ph[MAXN];
    om[0] = 1.0; X[0] = 0.0;
    double prev = 1.0;
    for (int i = 2; i <= n; i++) {
      double lo = (double)tl[i] / S, hi = th[i] == INF ? lo * (1 + 4 * U()) + 20 * U() : (double)th[i] / S;
      if (!LEGACY && i >= 3) {
        double rl = (double)(RLg[i] > S ? RLg[i] : S) / S; if (prev * rl > lo) lo = prev * rl;
        if (RUg[i] != INF) { double h2 = prev * (double)RUg[i] / S; if (h2 < hi) hi = h2; }
      }
      if (lo < prev) lo = prev; if (hi < lo) hi = lo;
      double v = lo + (hi - lo) * U(); if (U() < 0.2) v = (U() < 0.5) ? lo : hi;
      om[i - 1] = v; prev = v;
      if (i <= m) { double xl = (double)Xl[i] / S, xh = (double)Xh[i] / S; double x = xl + (xh - xl) * U(); if (U() < 0.2) x = (U() < 0.5) ? xl : xh; X[i - 1] = x; }
      else X[i - 1] = U();
    }
    for (int i = 0; i < n; i++) { double u = j * X[i]; ph[i] = u - floor(u); }
    int g = good_exists(n, om, ph, ld - 1e-9, (double)k, (double)k + 1.0);
    samp_tests++; if (!g) samp_bad++;
  }
}

// ---------- DFS ----------
static void report_residue(const ll *tl, const ll *th, const ll *Xl, const ll *Xh, int depth);
static void dbg_stage(const ll *tl, const ll *th, const ll *Xl, const ll *Xh);
static void solve(ll *wl, ll *wh, ll *Xl, ll *Xh, int depth, double vol, int tcnt) {
  if (stop_all) { w8('R'); capped++; return; }
  nodes++; node_gen++;
  if (NODECAP && nodes - box_n0 > NODECAP) { stop_all = 1; w8('R'); capped++; return; }
  if ((nodes & 0xFFFFFF) == 0) fprintf(stderr, "PROGRESS nodes=%lld leaves=%lld residues=%lld maxdepth=%lld sec=%.0f\n", nodes, leaves, residues, maxdepth_seen, (double)(clock() - t_start) / CLOCKS_PER_SEC);
  if ((nodes & 0xFFFF) == 0 && SECCAP > 0 && (double)(clock() - t_start) / CLOCKS_PER_SEC > SECCAP) { stop_all = stop_global = 1; w8('R'); capped++; { ll tl0[MAXN + 1], th0[MAXN + 1]; int ok0 = LEGACY ? tighten_old(wl, wh, tl0, th0) : tighten2(wl, wh, tl0, th0); node_gen++; if (ok0) { fprintf(stderr, "STOPBOX depth=%d om:", depth); for (int i = 2; i <= n; i++) fprintf(stderr, " [%.6g,%s%.6g|X %.5g w%.3g]", (double)tl0[i] / S, th0[i] == INF ? "inf " : "", th0[i] == INF ? 0.0 : (double)th0[i] / S, 0.5 * (double)(Xl[i] + Xh[i]) / S, (double)(Xh[i] - Xl[i]) / S); fprintf(stderr, " Q:"); if (!LEGACY) for (int i = 3; i <= n; i++) fprintf(stderr, " [%.6g,%.6g]", (double)Qlo[i] / S, Qhi[i] == INF ? -1.0 : (double)Qhi[i] / S); fprintf(stderr, "\n"); if (!LEGACY && getenv("DBG")) dbg_stage(tl0, th0, Xl, Xh); } } return; }
  if (depth > maxdepth_seen) maxdepth_seen = depth;
  ll tl[MAXN + 1], th[MAXN + 1];
  int ok = LEGACY ? tighten_old(wl, wh, tl, th) : tighten2(wl, wh, tl, th);
  if (!ok) { w8('E'); empties++; done_frac += vol; return; }
  int m, j, k, nn[MAXN + 1], type = 0; ll T1, T2;
  int found = LEGACY ? find_leaf_old(tl, th, Xl, Xh, &m, &j, &k, &T1, &T2, nn) : find_leaf2(tl, th, Xl, Xh, &m, &j, &k, &T1, &T2, nn, &type);
  if (found) {
    w8(type ? 'C' : 'L'); w8(m); w8(j); w8(k); w64(T1); w64(T2); for (int i = 2; i <= m; i++) w32(nn[i]);
    leaves++; if (type) leavesC++; leafm[m]++; leafj[j]++; leafk[k]++; leaff[n - m]++; if (type) leaffC[n - m]++; done_frac += vol;
    if (samp_per_leaf) sample_leaf(tl, th, Xl, Xh, m, j, k);
    return;
  }
  int coord; ll val;
  if (depth >= MAXDEPTH) goto residue;
  int last_tail_flag = 0;
  cur_tcnt = tcnt; if (LEGACY) choose_split_old(tl, th, Xl, Xh, &coord, &val); else { choose_split2(tl, th, Xl, Xh, wl, wh, &coord, &val); last_tail_flag = last_was_tail; }
  if (coord < 0) goto residue;
  w8('S'); w8(coord); w64(val);
  if (coord >= 32) {
    int i = coord - 32; ll old = RUg[i]; RUg[i] = val; solve(wl, wh, Xl, Xh, depth + 1, vol / 2, tcnt + last_tail_flag); RUg[i] = old;
    old = RLg[i]; RLg[i] = val; solve(wl, wh, Xl, Xh, depth + 1, vol / 2, tcnt + last_tail_flag); RLg[i] = old;
  } else if (coord >= 16) {
    int i = coord - 16; ll old = Xh[i]; Xh[i] = val; solve(wl, wh, Xl, Xh, depth + 1, vol / 2, tcnt + last_tail_flag); Xh[i] = old;
    old = Xl[i]; Xl[i] = val; solve(wl, wh, Xl, Xh, depth + 1, vol / 2, tcnt + last_tail_flag); Xl[i] = old;
  } else {
    int i = coord; ll old = wh[i]; wh[i] = val; solve(wl, wh, Xl, Xh, depth + 1, vol / 2, tcnt + last_tail_flag); wh[i] = old;
    old = wl[i]; wl[i] = val; solve(wl, wh, Xl, Xh, depth + 1, vol / 2, tcnt + last_tail_flag); wl[i] = old;
  }
  return;
residue:
  w8('R'); residues++;
  report_residue(tl, th, Xl, Xh, depth);
}
static void centre_point(const ll *tl, const ll *th, const ll *Xl, const ll *Xh, double *om, double *X) {
  om[0] = 1; X[0] = 0; double prev = 1;
  for (int i = 2; i <= n; i++) { double lo = (double)tl[i] / S, hi = th[i] == INF ? lo * 2 : (double)th[i] / S; double c = 0.5 * (lo + hi); if (!LEGACY && i >= 3) { double rl = (double)(RLg[i] > S ? RLg[i] : S) / S; if (c < prev * rl) c = prev * rl; } if (c < prev) c = prev; om[i - 1] = c; prev = c; X[i - 1] = 0.5 * ((double)Xl[i] + (double)Xh[i]) / S; }
}
static void dbg_stage(const ll *tl, const ll *th, const ll *Xl, const ll *Xh) {
  fprintf(stderr, "   DBG X centres:"); for (int i = 2; i <= n; i++) fprintf(stderr, " %.9f", 0.5 * (double)(Xl[i] + Xh[i]) / S); fprintf(stderr, "\n");
  for (int m = 1; m <= n; m++) {
    int f = n - m; double Wc = centre_window(tl, th, Xl, Xh, m), Wb = box_window(tl, th, Xl, Xh, m);
    double Lb = f > 0 ? best_need(m, th) : 0, Lc = 0, Lu = 0; if (f > 0) tail_need(m, tl, &Lc, &Lu);
    fprintf(stderr, "   DBG m=%d f=%d Wc=%.5f Wb=%.5f Lbest=%.5f Lcur_casc=%.5f Lcur_union=%.5f Lcap=%.5f\n", m, f, Wc, Wb, Lb, Lc, Lu, Lcap_of(tl, m));
  }
  for (int i = 3; i <= n; i++) fprintf(stderr, "   DBG Q[%d] lo=%.6f hi=%.6f\n", i, (double)Qlo[i] / S, Qhi[i] == INF ? -1.0 : (double)Qhi[i] / S);
}
static void report_residue(const ll *tl, const ll *th, const ll *Xl, const ll *Xh, int depth) {
  int showres = 0;
  if (resprinted < resprint) { resprinted++; showres = 1; }
  if (!showres && resneg > 0 && resscanned < 30000) {
    double om[MAXN], X[MAXN]; centre_point(tl, th, Xl, Xh, om, X);
    resscanned++; if (Fpt(om, X) < ld) { resnegfound++; if (resnegprinted < resneg) { resnegprinted++; showres = 1; } }
  }
  if (showres) {
    double om[MAXN], X[MAXN]; centre_point(tl, th, Xl, Xh, om, X);
    fprintf(stderr, "RESIDUE depth=%d  omega=(1", depth);
    for (int i = 2; i <= n; i++) { double lo = (double)tl[i] / S; fprintf(stderr, ",%.6f[%.6f,%s", om[i - 1], lo, th[i] == INF ? "inf" : ""); if (th[i] != INF) fprintf(stderr, "%.6f", (double)th[i] / S); fprintf(stderr, "]"); }
    fprintf(stderr, ")  X=(0"); for (int i = 2; i <= n; i++) fprintf(stderr, ",%.6f[w=%.2e]", X[i - 1], (double)(Xh[i] - Xl[i]) / S);
    double F = Fpt(om, X); double Fs = Fscan(om, X);
    fprintf(stderr, ")  centre F=%.6f (dense scan %.6f) margin_vs_level=%.6f\n", F, Fs, F - ld);
    if (!LEGACY && getenv("DBG")) dbg_stage(tl, th, Xl, Xh);
  }
}

// ---------- exact pre-splits for the tight point z=(2,3,4,5,6) (n=6, zero phases, level exactly 1/7) ----------
static void emit_exact(ll *wl, ll *wh, ll *Xl, ll *Xh, ll T) {   // one leaf m=n, j=1, k=0, tau=T for the whole box
  ll tl[MAXN + 1], th[MAXN + 1]; int nn[MAXN + 1];
  nodes++;
  if (!tighten2(wl, wh, tl, th)) { w8('E'); empties++; return; }
  if (!exact_base(tl, th, Xl, Xh, n, 1, 0, T, T, nn)) { fprintf(stderr, "FATAL: exact leaf fails\n"); exit(9); }
  w8('L'); w8(n); w8(1); w8(0); w64(T); w64(T); for (int i = 2; i <= n; i++) w32(nn[i]);
  leaves++; leafm[n]++; leafj[1]++; leafk[0]++; leaff[0]++;
}
// box B6 (lambda = 6/7) : 6 z_i/7 in [i-1+1/7, i-1+6/7]
static void b6(ll *wl, ll *wh, ll *Xl, ll *Xh, int i, int side, int depth) {
  if (i > n) { emit_exact(wl, wh, Xl, Xh, S - Lnum); return; }
  int mm = i - 1;   // integer part of 6 z/7 at z = i
  ll a = (ll)(((LL)(7 * mm + 1) * S + 5) / 6), b = (ll)(((LL)(7 * mm + 6) * S) / 6);
  if (side == 0) {
    if (a > wl[i]) {
      if (wh[i] != INF && a >= wh[i]) { solve(wl, wh, Xl, Xh, depth, 1.0, 0); return; }
      nodes++; w8('S'); w8(i); w64(a); ll o = wh[i]; wh[i] = a; solve(wl, wh, Xl, Xh, depth + 1, 0.5, 0); wh[i] = o;
      o = wl[i]; wl[i] = a; b6(wl, wh, Xl, Xh, i, 1, depth + 1); wl[i] = o; return;
    }
    b6(wl, wh, Xl, Xh, i, 1, depth); return;
  }
  if (wh[i] == INF || b < wh[i]) {
    if (b <= wl[i]) { solve(wl, wh, Xl, Xh, depth, 1.0, 0); return; }
    nodes++; w8('S'); w8(i); w64(b); ll o = wh[i]; wh[i] = b; b6(wl, wh, Xl, Xh, i + 1, 0, depth + 1); wh[i] = o;
    o = wl[i]; wl[i] = b; solve(wl, wh, Xl, Xh, depth + 1, 0.5, 0); wl[i] = o; return;
  }
  b6(wl, wh, Xl, Xh, i + 1, 0, depth);
}
// omega-form (n=5): tight omega=(1,3/2,2,5/2,3). Witness A: s = TO_A + 2/7 (TO_A even), valid for omega_5 <= 3; B: s = TO_B + 5/7 (TO_B odd), valid for omega_5 >= 3.
static void leaf_at(ll *wl, ll *wh, ll *Xl, ll *Xh, int k, ll T) {
  ll tl[MAXN + 1], th[MAXN + 1]; int nn[MAXN + 1]; nodes++;
  if (!tighten2(wl, wh, tl, th)) { w8('E'); empties++; return; }
  if (!KOK(1, k) || !exact_base(tl, th, Xl, Xh, n, 1, k, T, T, nn)) { fprintf(stderr, "FATAL: exact omega leaf fails k=%d\n", k); exit(9); }
  w8('L'); w8(n); w8(1); w8(k); w64(T); w64(T); for (int i = 2; i <= n; i++) w32(nn[i]);
  leaves++; leafm[n]++; leafj[1]++; leafk[k]++; leaff[0]++;
}
static void iv_of(int r, int t, int i, ll *lo, ll *hi) {   // s = p/7, p = 7r+t ; omega_i in [(7M+1)/p, (7M+6)/p], M = floor(p(i+1)/14)
  ll p = 7 * r + t, M = p * (i + 1) / 14;
  *lo = (ll)(((LL)(7 * M + 1) * S + p - 1) / p); *hi = (ll)(((LL)(7 * M + 6) * S) / p);
}
// restrict coordinate i to [a,b] (b = INF allowed), solving the outside parts, then call the next step
static void carve(ll *wl, ll *wh, ll *Xl, ll *Xh, int i, int depth) {
  if (i > n) {   // split omega_5 at 3
    ll three = 3 * S;
    nodes++; w8('S'); w8(n); w64(three);
    ll o = wh[n]; wh[n] = three; leaf_at(wl, wh, Xl, Xh, TO_A, 2 * Lnum); wh[n] = o;
    o = wl[n]; wl[n] = three; leaf_at(wl, wh, Xl, Xh, TO_B, 5 * Lnum); wl[n] = o;
    return;
  }
  ll al, ah, bl, bh; iv_of(TO_A, 2, i, &al, &ah); iv_of(TO_B, 5, i, &bl, &bh);
  ll a, b; if (i < n) { a = al > bl ? al : bl; b = ah < bh ? ah : bh; } else { a = al; b = bh; }
  if (a >= wh[i] || b <= wl[i]) { solve(wl, wh, Xl, Xh, depth, 1.0, 0); return; }
  ll keep_l = wl[i], keep_h = wh[i];
  if (a > wl[i]) {
    nodes++; w8('S'); w8(i); w64(a); wh[i] = a; solve(wl, wh, Xl, Xh, depth + 1, 0.5, 0); wh[i] = keep_h; wl[i] = a; depth++;
  }
  if (wh[i] == INF || b < wh[i]) {
    nodes++; w8('S'); w8(i); w64(b); ll h = wh[i]; wh[i] = b; carve(wl, wh, Xl, Xh, i + 1, depth + 1); wh[i] = h;
    ll l = wl[i]; wl[i] = b; solve(wl, wh, Xl, Xh, depth + 1, 0.5, 0); wl[i] = l;
  } else carve(wl, wh, Xl, Xh, i + 1, depth);
  wl[i] = keep_l; wh[i] = keep_h;
}
static void solve_root(ll *wl, ll *wh, ll *Xl, ll *Xh) {
  if (TO_A >= 0) {
    if (n != 5 || !X0 || MUN != 0) { fprintf(stderr, "--tighto needs n=5, --x0, level 1/7\n"); exit(9); }
    // only if the slab meets the carve box in omega_2
    ll al, ah, bl, bh; iv_of(TO_A, 2, 2, &al, &ah); iv_of(TO_B, 5, 2, &bl, &bh);
    if ((al > bl ? al : bl) < wh[2] && (ah < bh ? ah : bh) > wl[2]) { carve(wl, wh, Xl, Xh, 2, 0); return; }
    solve(wl, wh, Xl, Xh, 0, 1.0, 0); return;
  }
  if (!TIGHTQ) { solve(wl, wh, Xl, Xh, 0, 1.0, 0); return; }
  if (n != 6 || !X0 || MUN != 0) { fprintf(stderr, "--tightq needs n=6, --x0, level 1/7\n"); exit(9); }
  ll six = 6 * S;
  if (wl[n] < six && (wh[n] == INF || six < wh[n])) {
    nodes++; w8('S'); w8(n); w64(six);
    ll o = wh[n]; wh[n] = six; emit_exact(wl, wh, Xl, Xh, Lnum); wh[n] = o;
    o = wl[n]; wl[n] = six; b6(wl, wh, Xl, Xh, 2, 0, 1); wl[n] = o;
  } else solve(wl, wh, Xl, Xh, 0, 1.0, 0);
}

// Knuth probe
static ll root_wl[MAXN + 1], root_wh[MAXN + 1], root_RL[MAXN + 1], root_RU[MAXN + 1];
static double probe_once(ll *wl, ll *wh, ll *Xl, ll *Xh, int *res_flag, int *depth_out) {
  double w = 1.0; int d = 0, tc = 0; *res_flag = 0;
  for (;;) {
    ll tl[MAXN + 1], th[MAXN + 1];
    node_gen++;
    int ok = LEGACY ? tighten_old(wl, wh, tl, th) : tighten2(wl, wh, tl, th);
    if (!ok) { *depth_out = d; return 0.0; }
    int m, j, k, nn[MAXN + 1], type; ll T1, T2;
    int found = LEGACY ? find_leaf_old(tl, th, Xl, Xh, &m, &j, &k, &T1, &T2, nn) : find_leaf2(tl, th, Xl, Xh, &m, &j, &k, &T1, &T2, nn, &type);
    if (found) {
      *depth_out = d;
      static int hp = 0; if (w > 1e9 && hp < 8 && getenv("DBGP")) { hp++; fprintf(stderr, "HEAVY w=%.3e depth=%d leaf m=%d j=%d k=%d type=%d om:", w, d, m, j, k, type); for (int i = 2; i <= n; i++) fprintf(stderr, " [%.6g,%s%.6g|x%.3g w%.2g]", (double)tl[i] / S, th[i] == INF ? "inf" : "", th[i] == INF ? 0.0 : (double)th[i] / S, 0.5 * (double)(Xl[i] + Xh[i]) / S, (double)(Xh[i] - Xl[i]) / S); fprintf(stderr, " Q:"); for (int i = 3; i <= n; i++) fprintf(stderr, " [%.6g,%.6g]", (double)Qlo[i] / S, Qhi[i] == INF ? -1.0 : (double)Qhi[i] / S); fprintf(stderr, "\n"); }
      return w;
    }
    int coord; ll val;
    if (d >= MAXDEPTH) { *res_flag = 1; *depth_out = d; return 0.0; }
    cur_tcnt = tc; if (LEGACY) choose_split_old(tl, th, Xl, Xh, &coord, &val); else { choose_split2(tl, th, Xl, Xh, wl, wh, &coord, &val); tc += last_was_tail; }
    if (coord < 0) { static int rp = 0; if (getenv("DBGR") && rp < 6) { rp++; fprintf(stderr, "PRES w=%.2e d=%d om:", w, d); for (int i = 2; i <= n; i++) fprintf(stderr, " [%.7g,%.7g]", (double)tl[i] / S, th[i] == INF ? -1.0 : (double)th[i] / S); fprintf(stderr, " Q:"); for (int i = 3; i <= n; i++) fprintf(stderr, " [%.6g,%.6g]", (double)Qlo[i] / S, Qhi[i] == INF ? -1.0 : (double)Qhi[i] / S); fprintf(stderr, "\n"); } *res_flag = 1; *depth_out = d; return 0.0; }
    int right = (int)(rnd64() >> 63);
    if (coord >= 32) { int i = coord - 32; if (right) RLg[i] = val; else RUg[i] = val; }
    else if (coord >= 16) { int i = coord - 16; if (right) Xl[i] = val; else Xh[i] = val; }
    else { int i = coord; if (right) wl[i] = val; else wh[i] = val; }
    w *= 2.0; d++;
  }
}

static void header(const ll *rl, const ll *rh) {
  if (!out) return;
  fwrite(LEGACY ? "RIF1" : "RIF2", 1, 4, out); w8(n); w8(E); w8(K); w8(Jmask & 255); w8((Jmask >> 8) & 255); w64(MUN); w8((PL ? (1 | (KLv[1] << 2) | (KLv[2] << 4) | (KLv[3] << 6)) : 0) | (X0 ? 2 : 0));
  for (int i = 2; i <= n; i++) { w64(rl[i]); w64(rh[i]); }
  if (!LEGACY) for (int i = 3; i <= n; i++) { w64(root_RL[i]); w64(root_RU[i]); }
}
static ll parse_units(const char *s, int *isinf) {
  if (!strcmp(s, "inf")) { *isinf = 1; return INF; }
  *isinf = 0; double x = atof(s); return (ll)llround(x * (double)S);
}
static void set_core_root(ll *rl, ll *rh) {   // CORE box B' (superset of B by rounding up), n=5
  rl[2] = S; rh[2] = (ll)(((LL)12 * S + 4) / 5);
  for (int i = 3; i <= n; i++) { rl[i] = S; rh[i] = INF; root_RL[i] = S; }
  root_RU[3] = 28 * S; root_RU[4] = (ll)(((LL)15 * S) / 2); root_RU[5] = (ll)(((LL)80 * S + 10) / 11);
}
static void load_root(ll *wl, ll *wh, ll *Xl, ll *Xh) {
  for (int i = 2; i <= n; i++) { wl[i] = root_wl[i]; wh[i] = root_wh[i]; Xl[i] = 0; Xh[i] = X0 ? 0 : S; }
  for (int i = 3; i <= n; i++) { RLg[i] = root_RL[i]; RUg[i] = root_RU[i]; }
}
static void print_summary(const char *tag, double sec) {
  fprintf(stderr, "%s n=%d K=%d J=%d.. level=1/7+%lld/%lld nodes=%lld leaves=%lld (cascade %lld) empties=%lld residues=%lld maxdepth=%lld done_frac=%.10f stopped=%d capped_unvisited=%lld sec=%.2f\n", tag, n, K, JJ[NJ - 1], MUN, S, nodes, leaves, leavesC, empties, residues, maxdepth_seen, done_frac, stop_all, capped, sec);
  fprintf(stderr, "leaf m histogram:"); for (int m = 1; m <= n; m++) fprintf(stderr, " m%d=%lld", m, leafm[m]);
  fprintf(stderr, "\nleaf f(#fast) histogram (all/cascade):"); for (int f = 0; f < n; f++) fprintf(stderr, " f%d=%lld/%lld", f, leaff[f], leaffC[f]);
  fprintf(stderr, "\nleaf j histogram:"); for (int a = 0; a < NJ; a++) fprintf(stderr, " j%d=%lld", JJ[a], leafj[JJ[a]]); fprintf(stderr, "\nleaf k histogram:"); for (int k = KMIN; k <= K; k++) fprintf(stderr, " k%d=%lld", k, leafk[k]); fprintf(stderr, "\n");
}

int main(int argc, char **argv) {
  if (argc < 6) { fprintf(stderr, "usage: gen_core n K Jcsv mu E [options]\n"); return 1; }
  n = atoi(argv[1]); K = atoi(argv[2]);
  { char *p = strtok(strdup(argv[3]), ","); NJ = 0; Jmask = 0; while (p) { JJ[NJ++] = atoi(p); Jmask |= 1 << atoi(p); p = strtok(NULL, ","); } }
  double mu = atof(argv[4]); E = atoi(argv[5]); S = 7LL * (1LL << E);
  MUN = (ll)floor(mu * (double)S);
  ll rl[MAXN + 1], rh[MAXN + 1]; for (int i = 2; i <= n; i++) { rl[i] = S; rh[i] = INF; }
  for (int i = 3; i <= n; i++) { root_RL[i] = S; root_RU[i] = INF; }
  const char *outname = NULL; int core = 0; ll slabLo = -1, slabHi = -1; int cells = 0; int cn[5] = {0}; ll cseed = 1, cper = 0; double cgeo = 0;
  for (int a = 6; a < argc; a++) {
    if (!strcmp(argv[a], "-o")) outname = argv[++a];
    else if (!strcmp(argv[a], "--mun")) MUN = atoll(argv[++a]);
    else if (!strcmp(argv[a], "--maxdepth")) MAXDEPTH = atoi(argv[++a]);
    else if (!strcmp(argv[a], "--nodecap")) NODECAP = atoll(argv[++a]);
    else if (!strcmp(argv[a], "--seccap")) SECCAP = atof(argv[++a]);
    else if (!strcmp(argv[a], "--unsound")) UNSOUND = atoi(argv[++a]);
    else if (!strcmp(argv[a], "--samp")) samp_per_leaf = atoi(argv[++a]);
    else if (!strcmp(argv[a], "--res")) resprint = atoi(argv[++a]);
    else if (!strcmp(argv[a], "--resneg")) resneg = atoi(argv[++a]);
    else if (!strcmp(argv[a], "--evalpt")) { evalpt = 1; evalstart = a + 1; break; }
    else if (!strcmp(argv[a], "--geo")) GEO = atof(argv[++a]);
    else if (!strcmp(argv[a], "--wx")) WX = atof(argv[++a]);
    else if (!strcmp(argv[a], "--wo")) WO = atof(argv[++a]);
    else if (!strcmp(argv[a], "--unb")) UNB = atof(argv[++a]);
    else if (!strcmp(argv[a], "--theta")) THETA = atof(argv[++a]);
    else if (!strcmp(argv[a], "--probe")) probe_n = atoll(argv[++a]);
    else if (!strcmp(argv[a], "--viab")) { VIAB = 1; VSLACK = atof(argv[++a]); }
    else if (!strcmp(argv[a], "--vsl")) VSL2 = atof(argv[++a]);
    else if (!strcmp(argv[a], "--tsl")) TSL = atof(argv[++a]);
    else if (!strcmp(argv[a], "--tmax")) TMAX = atoi(argv[++a]);
    else if (!strcmp(argv[a], "--legacy")) LEGACY = 1;
    else if (!strcmp(argv[a], "--x0")) X0 = 1;
    else if (!strcmp(argv[a], "--kmin")) KMIN = atoi(argv[++a]);
    else if (!strcmp(argv[a], "--tightq")) TIGHTQ = 1;
    else if (!strcmp(argv[a], "--klist")) { char *p = strtok(strdup(argv[++a]), ","); while (p) { KMASK |= 1ULL << atoi(p); p = strtok(NULL, ","); } }
    else if (!strcmp(argv[a], "--tighto")) { TO_A = atoi(argv[++a]); TO_B = atoi(argv[++a]); }
    else if (!strcmp(argv[a], "--rooti")) { int i; ll x, y; if (sscanf(argv[++a], "%d=%lld:%lld", &i, &x, &y) != 3) return 1; rl[i] = x; rh[i] = y; }
    else if (!strcmp(argv[a], "--rrooti")) { int i; ll x, y; if (sscanf(argv[++a], "%d=%lld:%lld", &i, &x, &y) != 3) return 1; root_RL[i] = x; root_RU[i] = y < 0 ? INF : y; }
    else if (!strcmp(argv[a], "--slowfix")) SLOWFIX = 1;
    else if (!strcmp(argv[a], "--nocasc")) CASC = 0;
    else if (!strcmp(argv[a], "--core")) core = 1;
    else if (!strcmp(argv[a], "--slab")) { if (sscanf(argv[++a], "%lld:%lld", &slabLo, &slabHi) != 2) { fprintf(stderr, "--slab LO:HI\n"); return 1; } }
    else if (!strcmp(argv[a], "--kl")) { PL = 1; int a1, a2, a3; if (sscanf(argv[++a], "%d,%d,%d", &a1, &a2, &a3) != 3 || a1 < 0 || a1 > 3 || a2 < 0 || a2 > 3 || a3 < 0 || a3 > 3) { fprintf(stderr, "--kl k1,k2,k3 in 0..3\n"); return 1; } KLv[1] = a1; KLv[2] = a2; KLv[3] = a3; }
    else if (!strcmp(argv[a], "--seed")) rs = strtoull(argv[++a], NULL, 10);
    else if (!strcmp(argv[a], "--root")) {
      char *p = strtok(strdup(argv[++a]), ",");
      while (p) { int i; char b1[64], b2[64]; if (sscanf(p, "%d=%63[^:]:%63s", &i, b1, b2) == 3) { int z; rl[i] = parse_units(b1, &z); rh[i] = parse_units(b2, &z); } p = strtok(NULL, ","); }
    } else if (!strcmp(argv[a], "--rroot")) {   // ratio root: i=lo:hi (i=3..n)
      char *p = strtok(strdup(argv[++a]), ",");
      while (p) { int i; char b1[64], b2[64]; if (sscanf(p, "%d=%63[^:]:%63s", &i, b1, b2) == 3) { int z; root_RL[i] = parse_units(b1, &z); root_RU[i] = parse_units(b2, &z); } p = strtok(NULL, ","); }
    } else if (!strcmp(argv[a], "--cells")) { cells = 1; for (int q = 1; q <= 4; q++) cn[q] = atoi(argv[++a]); cseed = atoll(argv[++a]); cper = atoll(argv[++a]); }
  }
  Lnum = (1LL << E) + MUN; LnumSlow = Lnum; ld = (double)Lnum / S;
  if (evalpt) { double om[MAXN], X[MAXN]; om[0] = 1; X[0] = 0; for (int i = 1; i < n; i++) om[i] = atof(argv[evalstart + i - 1]); for (int i = 1; i < n; i++) X[i] = atof(argv[evalstart + n - 1 + i - 1]); fprintf(stderr, "EVALPT F=%.9f (dense scan %.9f) level=%.9f margin=%.9f\n", Fpt(om, X), Fscan(om, X), ld, Fpt(om, X) - ld); return 0; }
  if (UNSOUND == 2) LnumSlow = Lnum - (ll)(0.02 * S);
  if (core) { if (n != 5) { fprintf(stderr, "--core needs n=5\n"); return 1; } set_core_root(rl, rh); if (slabLo >= 0) { if (slabLo < rl[2] || slabHi > rh[2] || slabLo >= slabHi) { fprintf(stderr, "bad slab (root omega_2 range is [%lld,%lld])\n", rl[2], rh[2]); return 1; } rl[2] = slabLo; rh[2] = slabHi; fprintf(stderr, "SLAB omega_2 in [%lld,%lld]/S\n", slabLo, slabHi); } }
  if (LEGACY) { for (int i = 3; i <= n; i++) if (root_RL[i] != S || root_RU[i] != INF) { fprintf(stderr, "legacy mode has no ratio roots\n"); return 1; } CASC = 0; }
  for (int i = 2; i <= n; i++) { root_wl[i] = rl[i]; root_wh[i] = rh[i]; }
  if (WX < 0) WX = (NJ + 1) / 2.0;
  if (WO < 0) WO = (K + 1) / 2.0 + 0.25;
  { double mj = 0; for (int a = 0; a < NJ; a++) mj += JJ[a]; mj /= NJ; if (WX == (NJ + 1) / 2.0) WX = mj; }
  if (outname && strcmp(outname, "-")) out = fopen(outname, "wb"); else if (outname) out = stdout;
  if (out) setvbuf(out, NULL, _IOFBF, 1 << 20);
  t_start = clock();
  fprintf(stderr, "gen_core n=%d K=%d J=", n, K); for (int a = 0; a < NJ; a++) fprintf(stderr, "%d%s", JJ[a], a + 1 < NJ ? "," : ""); fprintf(stderr, " E=%d S=%lld MUN=%lld (mu=%.9f) level=%.9f maxdepth=%d unsound=%d WX=%.3f WO=%.3f legacy=%d casc=%d vsl=%.2f\n", E, S, MUN, (double)MUN / S, ld, MAXDEPTH, UNSOUND, WX, WO, LEGACY, CASC, VSL2);
  if (probe_n > 0) {
    double s1 = 0, s2 = 0, mx = 0; ll resn = 0, pos = 0; int dmax = 0;
    for (ll p = 0; p < probe_n; p++) {
      ll wl[MAXN + 1], wh[MAXN + 1], Xl[MAXN + 1], Xh[MAXN + 1]; load_root(wl, wh, Xl, Xh);
      int rf, dd; double x = probe_once(wl, wh, Xl, Xh, &rf, &dd);
      if (rf) resn++; if (x > 0) pos++; if (dd > dmax) dmax = dd;
      s1 += x; s2 += x * x; if (x > mx) mx = x;
    }
    double mean = s1 / probe_n, sd = sqrt((s2 / probe_n - mean * mean) * probe_n / (probe_n > 1 ? probe_n - 1 : 1));
    fprintf(stderr, "PROBE n=%d K=%d level=1/7+%lld/%lld probes=%lld: est_leaves=%.4e  se=%.3e  (rel se %.3f)  max_single=%.3e  leaf_terminals=%lld  residue_terminals=%lld  maxdepth=%d\n", n, K, MUN, S, probe_n, mean, sd / sqrt((double)probe_n), sd / sqrt((double)probe_n) / (mean > 0 ? mean : 1), mx, pos, resn, dmax);
    return 0;
  }
  if (!cells) {
    ll wl[MAXN + 1], wh[MAXN + 1], Xl[MAXN + 1], Xh[MAXN + 1]; load_root(wl, wh, Xl, Xh);
    header(rl, rh);
    solve_root(wl, wh, Xl, Xh);
    double sec = (double)(clock() - t_start) / CLOCKS_PER_SEC;
    print_summary("RESULT", sec);
    fprintf(stderr, "resneg_scanned=%lld resneg_found=%lld\n", resscanned, resnegfound);
    if (samp_per_leaf) fprintf(stderr, "SAMPLED soundness: tests=%lld violations=%lld\n", samp_tests, samp_bad);
    if (out) fclose(out);
    return residues || stop_all ? 2 : 0;
  }
  // ---------------- cell sampling mode (n=5, CORE box): grid cn[1] x cn[2] x cn[3] x cn[4] in (omega_2 linear, ln r_3, ln r_4, ln r_5 equal steps) -------------
  if (n != 5) { fprintf(stderr, "--cells needs n=5\n"); return 1; }
  double o2lo = 1.0, o2hi = (double)rh[2] / S;
  double lnmax[6]; for (int i = 3; i <= 5; i++) lnmax[i] = log((double)root_RU[i] / S);
  ll total = (ll)cn[1] * cn[2] * cn[3] * cn[4];
  // strata: slab of omega_2 lower corner (3) x size class of the cell's lower corner omega_5 (3)
  #define NSTR 9
  ll cnt[NSTR] = {0}; ll *lst[NSTR]; ll fill[NSTR] = {0};
  for (int s = 0; s < NSTR; s++) lst[s] = NULL;
  int *strat = malloc(sizeof(int) * (size_t)total);
  for (ll c = 0; c < total; c++) {
    ll q = c; int i2 = (int)(q % cn[1]); q /= cn[1]; int i3 = (int)(q % cn[2]); q /= cn[2]; int i4 = (int)(q % cn[3]); q /= cn[3]; int i5 = (int)q;
    double a2 = o2lo + (o2hi - o2lo) * i2 / cn[1];
    double c3 = exp(lnmax[3] * i3 / cn[2]), c4 = exp(lnmax[4] * i4 / cn[3]), c5 = exp(lnmax[5] * i5 / cn[4]);
    double o5 = a2 * c3 * c4 * c5;
    int s2 = a2 < 1.2 ? 0 : (a2 < 1.6 ? 1 : 2), s5 = o5 < 4 ? 0 : (o5 < 40 ? 1 : 2);
    strat[c] = s2 * 3 + s5; cnt[strat[c]]++;
  }
  for (int s = 0; s < NSTR; s++) lst[s] = malloc(sizeof(ll) * (size_t)(cnt[s] > 0 ? cnt[s] : 1));
  for (ll c = 0; c < total; c++) lst[strat[c]][fill[strat[c]]++] = c;
  ll coreRU[6]; for (int i = 3; i <= 5; i++) coreRU[i] = root_RU[i];
  double tot_est = 0, tot_var = 0; ll tot_capped = 0, tot_boxes = 0, tot_res = 0, tot_leaves = 0;
  fprintf(stderr, "CELLS grid=%d,%d,%d,%d total=%lld per-stratum cell counts:", cn[1], cn[2], cn[3], cn[4], total); for (int s = 0; s < NSTR; s++) fprintf(stderr, " s%d=%lld", s, cnt[s]); fprintf(stderr, "\n");
  for (int s = 0; s < NSTR; s++) {
    ll N = cnt[s], take = cper < N ? cper : N; if (N == 0) continue;
    for (ll q = 0; q < take; q++) { ll r = q + (ll)(U() * (double)(N - q)); ll t = lst[s][q]; lst[s][q] = lst[s][r]; lst[s][r] = t; }
    double s1 = 0, s2 = 0; ll scapped = 0, sres = 0;
    for (ll q = 0; q < take; q++) {
      ll c = lst[s][q], qq = c; int i2 = (int)(qq % cn[1]); qq /= cn[1]; int i3 = (int)(qq % cn[2]); qq /= cn[2]; int i4 = (int)(qq % cn[3]); qq /= cn[3]; int i5 = (int)qq;
      ll wl[MAXN + 1], wh[MAXN + 1], Xl[MAXN + 1], Xh[MAXN + 1];
      for (int i = 2; i <= 5; i++) { Xl[i] = 0; Xh[i] = S; wl[i] = S; wh[i] = INF; }
      wl[2] = (ll)llround((o2lo + (o2hi - o2lo) * i2 / cn[1]) * (double)S); wh[2] = (i2 == cn[1] - 1) ? rh[2] : (ll)llround((o2lo + (o2hi - o2lo) * (i2 + 1) / cn[1]) * (double)S);
      int ii[6] = {0, 0, 0, i3, i4, i5}, nc[6] = {0, 0, 0, cn[2], cn[3], cn[4]};
      for (int i = 3; i <= 5; i++) {
        RLg[i] = (ll)llround(exp(lnmax[i] * ii[i] / nc[i]) * (double)S); if (RLg[i] < S) RLg[i] = S;
        RUg[i] = (ii[i] == nc[i] - 1) ? coreRU[i] : (ll)llround(exp(lnmax[i] * (ii[i] + 1) / nc[i]) * (double)S);
      }
      { ll crl[MAXN + 1], crh[MAXN + 1]; for (int i = 2; i <= 5; i++) { crl[i] = wl[i]; crh[i] = wh[i]; } for (int i = 3; i <= 5; i++) { root_RL[i] = RLg[i]; root_RU[i] = RUg[i]; crl[i] = S; crh[i] = INF; } header(crl, crh); }
      stop_all = stop_global; box_n0 = nodes; ll cp0 = capped, l0 = leaves, r0 = residues, n0 = nodes; clock_t t0 = clock();
      solve(wl, wh, Xl, Xh, 0, 1.0, 0);
      ll bl = leaves - l0; int cap = capped - cp0 > 0;
      fprintf(stderr, "BOX s=%d cell=%lld nodes=%lld leaves=%lld residues=%lld capped=%d sec=%.2f\n", s, c, nodes - n0, bl, residues - r0, cap, (double)(clock() - t0) / CLOCKS_PER_SEC);
      s1 += (double)bl; s2 += (double)bl * bl; if (cap) scapped++; sres += residues - r0; tot_leaves += bl;
      if (stop_global) break;
    }
    double mean = s1 / take, var = take > 1 ? (s2 / take - mean * mean) * take / (take - 1) : 0; if (var < 0) var = 0;
    double fpc = take < N ? 1.0 - (double)take / N : 0.0;
    double est = (double)N * mean, se = (double)N * sqrt(var / take * fpc);
    fprintf(stderr, "STRATUM s=%d cells=%lld sampled=%lld mean_leaves=%.1f sd=%.1f est_total=%.4e se=%.3e capped_boxes=%lld residues=%lld max_box=?\n", s, N, take, mean, sqrt(var), est, se, scapped, sres);
    tot_est += est; tot_var += se * se; tot_capped += scapped; tot_boxes += take; tot_res += sres;
    if (stop_global) break;
  }
  fprintf(stderr, "CELLTOTAL boxes=%lld est_total_leaves=%.4e se=%.3e capped_boxes=%lld residues=%lld (capped boxes undercount) sec=%.2f\n", tot_boxes, tot_est, sqrt(tot_var), tot_capped, tot_res, (double)(clock() - t_start) / CLOCKS_PER_SEC);
  if (samp_per_leaf) fprintf(stderr, "SAMPLED soundness: tests=%lld violations=%lld\n", samp_tests, samp_bad);
  return 0;
}
