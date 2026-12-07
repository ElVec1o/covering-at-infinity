// gen.c : certificate GENERATOR for Dil_n(J,K,mu) by adaptive box subdivision with box-witness leaves (L2).
// Domain: omega_1=1<=omega_2<=...<=omega_n (box given by --root), X_i in [0,1] (torus), i=2..n.  Level l = 1/7 + mu.
// All box data are integers in units 1/S, S = 7*2^E;  l = Lnum/S with Lnum = 2^E + MUN (so mu = MUN/S).
// Leaf (type L): m (slow runners 2..m, fast F={m+1..n}, f=n-m<=3), j in J, k in 0..K, integers T1<=T2 (tau in units 1/S),
//   integers n_i (i=2..m).  Verified by verify.rs with integer arithmetic only.  Search for witnesses is done in doubles, then
//   the witness is re-checked EXACTLY (same inequalities as the verifier) before it is accepted.
// Tree is written pre-order:  'S' c val  (c=i: omega_i, c=16+i: X_i; left: <=val, right: >=val) | 'L' ... | 'E' (empty chamber) | 'R' residue.
// usage: gen n K Jcsv mu_or_mun E root.. [options]   (see main)
#include <stdio.h>
#include <stdlib.h>
#include <string.h>
#include <math.h>
#include <stdint.h>
#include <time.h>
typedef long long ll; typedef __int128 LL;
#define INF ((ll)0x7fffffffffffffffLL)
#define MAXN 8
static int n, K, E, NJ, JJ[16], Jmask;
static int PL = 0, KLv[16];   // pair-list mode: allowed k for dilation j is exactly KLv[j]  (PL=0: full grid J x {0..K})
#define KOK(j,k) (!PL || (k) == KLv[j])
static ll S, Lnum, MUN;
static double ld;                   // level as double
static int UNSOUND = 0;             // control: 1 = union-bound constant divided by 3, 2 = slow-runner level lowered by 0.02
static ll LnumSlow;                 // level used in slow-runner windows (== Lnum unless UNSOUND==2)
static double GEO = 2.0;            // split ratio for unbounded omega
static double WX = -1, WO = -1, UNB = 0.02, THETA = 0; static int VIAB = 0; static double VSLACK = 1.3;     // score weights (default set in init)
static int MAXDEPTH = 200;
static ll NODECAP = 0;              // 0 = none
static double SECCAP = 0;
static FILE *out = NULL;
static ll nodes, leaves, empties, residues, maxdepth_seen, leafm[MAXN], leafj[16], leafk[16];
static double done_frac;
static int samp_per_leaf = 0; static ll samp_tests, samp_bad;
static int resprint = 0, resprinted = 0, resneg = 0, resnegprinted = 0; static ll resscanned = 0, resnegfound = 0;
static int evalpt = 0, evalstart = 0; static ll probe_n = 0; static int stop_all = 0, stop_global = 0; static ll capped = 0, box_n0 = 0;
static clock_t t_start;
static uint64_t rs = 88172645463325252ULL;
static inline uint64_t rnd64(void) { rs += 0x9E3779B97F4A7C15ULL; uint64_t z = rs; z = (z ^ (z >> 30)) * 0xBF58476D1CE4E5B9ULL; z = (z ^ (z >> 27)) * 0x94D049BB133111EBULL; return z ^ (z >> 31); }
static inline double U(void) { return (rnd64() >> 11) * (1.0 / 9007199254740992.0); }

static void w8(int v) { if (out) fputc(v, out); }
static void w64(ll v) { if (out) fwrite(&v, 8, 1, out); }
static void w32(int v) { if (out) fwrite(&v, 4, 1, out); }

// ---------- independent point evaluator (doubles), used for samples/residue centres ----------
static int cmpd(const void *a, const void *b) { double x = *(const double *)a, y = *(const double *)b; return (x > y) - (x < y); }
typedef struct { double a, b; } Iv;
static int cmpiv(const void *a, const void *b) { double x = ((const Iv *)a)->a, y = ((const Iv *)b)->a; return (x > y) - (x < y); }
static Iv ivbuf[8192];
// exists t in [t0,t1] with ||ph_i + t om_i|| >= l for all i<nn ?   (bad = open arcs)
static int good_exists(int nn, const double *om, const double *ph, double l, double t0, double t1) {
  int cnt = 0;
  for (int i = 0; i < nn; i++) {
    double c0 = floor(ph[i] + t0 * om[i] - l) - 1, c1 = ceil(ph[i] + t1 * om[i] + l) + 1;
    for (double c = c0; c <= c1 && cnt < 8190; c += 1.0) {
      double lo = (c - l - ph[i]) / om[i], hi = (c + l - ph[i]) / om[i];
      if (hi > t0 && lo < t1) { ivbuf[cnt].a = lo; ivbuf[cnt].b = hi; cnt++; }
    }
  }
  qsort(ivbuf, cnt, sizeof(Iv), cmpiv);
  double cur = t0;
  for (int q = 0; q < cnt; q++) {
    if (ivbuf[q].a >= cur) return cur <= t1;
    if (ivbuf[q].b > cur) cur = ivbuf[q].b;
  }
  return cur <= t1;
}
// F(omega,X) = max_{j in J} max_{t in [0,K+1]} min_i ||jX_i + t om_i||   (bisection on the level)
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

static double Fscan(const double *om, const double *X) { // independent dense t-scan, only for residue reports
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
static int tighten(const ll *wl, const ll *wh, ll *tl, ll *th) { // indices 1..n ; index 1 is omega_1 = 1
  tl[1] = S; th[1] = S;
  for (int i = 2; i <= n; i++) tl[i] = wl[i] > tl[i - 1] ? wl[i] : tl[i - 1];
  th[n] = wh[n];
  for (int i = n - 1; i >= 2; i--) th[i] = wh[i] < th[i + 1] ? wh[i] : th[i + 1];
  for (int i = 2; i <= n; i++) if (tl[i] > th[i]) return 0;
  return 1;
}

// ---------- exact leaf check (mirror of verifier inequalities, written independently of the double search) ----------
static int exact_ok(const ll *tl, const ll *th, const ll *Xl, const ll *Xh, int m, int j, int k, ll T1, ll T2, int *nn) {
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
    // value v at tau: j x + (k+tau) om ; scaled by s^2.  need n_i + l <= v_min , v_max <= n_i + 1 - l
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

// ---------- double search for a witness in a box ----------
#define MAXW 128
typedef struct { double a, b; } Win;
static int last_m = -1, last_j = -1, last_k = -1;
static double Lcap_of(const ll *tl, int m) { // necessary upper bound on tau-length of any witness interval
  double c = 1.0 - 2.0 * ld;
  for (int i = 2; i <= m; i++) { double w = (1.0 - 2.0 * ld) / ((double)tl[i] / S); if (w < c) c = w; }
  return c;
}
static double Lreq_of(int f, double Of) { // required tau-length in doubles (<= exact need), f>=1
  double c = 2.0 * f * ld; if (UNSOUND == 1) c /= 3;
  return c / (Of * (1.0 - 2.0 * f * ld));
}
static int try_combo(const ll *tl, const ll *th, const ll *Xl, const ll *Xh, int m, int j, int k, double Lreq, int f, ll *oT1, ll *oT2, int *nn) {
  Win G[MAXW], H[MAXW], Wn[MAXW]; int ng = 1;
  double l = (double)LnumSlow / S;
  G[0].a = ld; G[0].b = 1.0 - ld; if (UNSOUND == 2) { G[0].a = l; G[0].b = 1.0 - l; }
  for (int i = 2; i <= m && ng > 0; i++) {
    if (th[i] == INF) return 0;
    double xlo = (double)Xl[i] / S, xhi = (double)Xh[i] / S, olo = (double)tl[i] / S, ohi = (double)th[i] / S;
    // quick reject: uncertainty of the runner at tau ~ l must fit in the free arc
    if (j * (xhi - xlo) + (k + l) * (ohi - olo) > 1.0 - 2 * l) return 0;
    double vlo = j * xlo + k * olo, vhi = j * xhi + (k + 1) * ohi;
    int n0 = (int)floor(vlo) - 1, n1 = (int)floor(vhi) + 1;
    if (n1 - n0 > MAXW - 2) return 0;
    int nw = 0;
    for (int c = n0; c <= n1; c++) {
      double a = (c + l - j * xlo) / olo - k, b = (c + 1 - l - j * xhi) / ohi - k;
      if (a <= b) { Wn[nw].a = a; Wn[nw].b = b; nw++; }
    }
    // intersect G with Wn (both sorted, disjoint)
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
  // finalize in integers: shrink inward by 2 units
  ll T1 = (ll)ceil(G[bi].a * S) + 2, T2 = (ll)floor(G[bi].b * S) - 2;
  if (f == 0 && T1 > T2) { T1 = T2 = (ll)floor(0.5 * (G[bi].a + G[bi].b) * S); }
  if (T1 < Lnum) T1 = Lnum; if (T2 > S - Lnum) T2 = S - Lnum;
  if (T1 > T2) return 0;
  if (!exact_ok(tl, th, Xl, Xh, m, j, k, T1, T2, nn)) return 0;
  *oT1 = T1; *oT2 = T2; return 1;
}

static int find_leaf(const ll *tl, const ll *th, const ll *Xl, const ll *Xh, int *pm, int *pj, int *pk, ll *T1, ll *T2, int *nn) {
  int i0 = n + 1; for (int i = 2; i <= n; i++) if (th[i] == INF) { i0 = i; break; }
  int mmax = i0 - 1 < n ? i0 - 1 : n;
  int mmin = n - 3 > 1 ? n - 3 : 1;
  // cached combo first
  if (last_m >= mmin && last_m <= mmax) {
    int m = last_m, f = n - m; double Of = f > 0 ? (double)tl[m + 1] / S : 0;
    double Lreq = f > 0 ? Lreq_of(f, Of) : 0;
    if (f == 0 || (1 - 2 * f * ld > 0 && Lcap_of(tl, m) >= Lreq))
      if (try_combo(tl, th, Xl, Xh, m, last_j, last_k, Lreq, f, T1, T2, nn)) { *pm = m; *pj = last_j; *pk = last_k; return 1; }
  }
  for (int m = mmax; m >= mmin; m--) {
    int f = n - m; double Of = f > 0 ? (double)tl[m + 1] / S : 0, Lreq = 0;
    if (f > 0) { if (1 - 2 * f * ld <= 0) continue; Lreq = Lreq_of(f, Of); if (Lcap_of(tl, m) < Lreq) continue; }
    for (int a = 0; a < NJ; a++) for (int k = 0; k <= K; k++) {
      int j = JJ[a]; if (!KOK(j,k)) continue;
      if (try_combo(tl, th, Xl, Xh, m, j, k, Lreq, f, T1, T2, nn)) { *pm = m; *pj = j; *pk = k; last_m = m; last_j = j; last_k = k; return 1; }
    }
  }
  return 0;
}

// ---------- split choice ----------
static int viable_center(const ll *tl, const ll *th, const ll *Xl, const ll *Xh, int m) { // would a leaf with slow set 2..m exist at the CENTRE point of the box (with slack)?
  ll ctl[MAXN + 1], cth[MAXN + 1], cXl[MAXN + 1], cXh[MAXN + 1];
  for (int i = 2; i <= m; i++) { ctl[i] = cth[i] = (tl[i] + th[i]) / 2; cXl[i] = cXh[i] = (Xl[i] + Xh[i]) / 2; }
  int f = n - m; if (f > 0) ctl[m + 1] = tl[m + 1];
  double Lreq = f > 0 ? VSLACK * Lreq_of(f, (double)tl[m + 1] / S) : 0; ll T1, T2; int nn[MAXN + 1];
  for (int a = 0; a < NJ; a++) for (int k = 0; k <= K; k++) if (KOK(JJ[a],k) && try_combo(ctl, cth, cXl, cXh, m, JJ[a], k, Lreq, f, &T1, &T2, nn)) return 1;
  return 0;
}
static void choose_split(const ll *tl, const ll *th, const ll *Xl, const ll *Xh, int *coord, ll *val) {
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
      if (m < n && !viable_center(tl, th, Xl, Xh, m)) continue;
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

// ---------- sampling soundness test of a leaf ----------
static void sample_leaf(const ll *tl, const ll *th, const ll *Xl, const ll *Xh, int m, int j, int k) {
  for (int s = 0; s < samp_per_leaf; s++) {
    double om[MAXN], X[MAXN], ph[MAXN];
    om[0] = 1.0; X[0] = 0.0;
    double prev = 1.0;
    for (int i = 2; i <= n; i++) {
      double lo = (double)tl[i] / S, hi = th[i] == INF ? lo * (1 + 4 * U()) + 20 * U() : (double)th[i] / S;
      if (lo < prev) lo = prev; if (hi < lo) hi = lo;
      double v = lo + (hi - lo) * U(); if (U() < 0.2) v = (U() < 0.5) ? lo : hi;
      om[i - 1] = v; prev = v;
      if (i <= m) { double xl = (double)Xl[i] / S, xh = (double)Xh[i] / S; double x = xl + (xh - xl) * U(); if (U() < 0.2) x = (U() < 0.5) ? xl : xh; X[i - 1] = x; }
      else X[i - 1] = U();
    }
    // runner indices: om[0] is runner 1; runner i has om[i-1]
    for (int i = 0; i < n; i++) { double u = j * X[i]; ph[i] = u - floor(u); }
    // leaf claim: some tau in [0,1] with all >= l for this (j,k): t in [k,k+1]
    int g = good_exists(n, om, ph, ld - 1e-9, (double)k, (double)k + 1.0);
    samp_tests++; if (!g) samp_bad++;
  }
}

// ---------- DFS ----------
static void solve(ll *wl, ll *wh, ll *Xl, ll *Xh, int depth, double vol) {
  if (stop_all) { w8('R'); capped++; return; }
  nodes++;
  if (NODECAP && nodes - box_n0 > NODECAP) { stop_all = 1; w8('R'); capped++; return; }
  if ((nodes & 0xFFFF) == 0 && SECCAP > 0 && (double)(clock() - t_start) / CLOCKS_PER_SEC > SECCAP) { stop_all = stop_global = 1; { ll tl0[MAXN + 1], th0[MAXN + 1]; if (tighten(wl, wh, tl0, th0)) { fprintf(stderr, "STOPBOX depth=%d om:", depth); for (int i = 2; i <= n; i++) fprintf(stderr, " [%.9f,%s%.9f]", (double)tl0[i] / S, th0[i] == INF ? "inf " : "", th0[i] == INF ? 0.0 : (double)th0[i] / S); fprintf(stderr, " X:"); for (int i = 2; i <= n; i++) fprintf(stderr, " [%.9f,%.9f]", (double)Xl[i] / S, (double)Xh[i] / S); fprintf(stderr, "\n"); } } w8('R'); capped++; return; }
  if (depth > maxdepth_seen) maxdepth_seen = depth;
  ll tl[MAXN + 1], th[MAXN + 1];
  if (!tighten(wl, wh, tl, th)) { w8('E'); empties++; done_frac += vol; return; }
  int m, j, k, nn[MAXN + 1]; ll T1, T2;
  if (find_leaf(tl, th, Xl, Xh, &m, &j, &k, &T1, &T2, nn)) {
    w8('L'); w8(m); w8(j); w8(k); w64(T1); w64(T2); for (int i = 2; i <= m; i++) w32(nn[i]);
    leaves++; leafm[m]++; leafj[j]++; leafk[k]++; done_frac += vol;
    if (samp_per_leaf) sample_leaf(tl, th, Xl, Xh, m, j, k);
    return;
  }
  int coord; ll val;
  if (depth >= MAXDEPTH) goto residue;
  choose_split(tl, th, Xl, Xh, &coord, &val);
  if (coord < 0) goto residue;
  w8('S'); w8(coord); w64(val);
  if (coord >= 16) {
    int i = coord - 16; ll old = Xh[i]; Xh[i] = val; solve(wl, wh, Xl, Xh, depth + 1, vol / 2); Xh[i] = old;
    old = Xl[i]; Xl[i] = val; solve(wl, wh, Xl, Xh, depth + 1, vol / 2); Xl[i] = old;
  } else {
    int i = coord; ll old = wh[i]; wh[i] = val; solve(wl, wh, Xl, Xh, depth + 1, vol / 2); wh[i] = old;
    old = wl[i]; wl[i] = val; solve(wl, wh, Xl, Xh, depth + 1, vol / 2); wl[i] = old;
  }
  return;
residue:
  w8('R'); residues++;
  int showres = 0;
  if (resprinted < resprint) { resprinted++; showres = 1; }
  if (!showres && resneg > 0 && resscanned < 30000) {
    double om[MAXN], X[MAXN]; om[0] = 1; X[0] = 0; double prev = 1;
    for (int i = 2; i <= n; i++) { double lo = (double)tl[i] / S, hi = th[i] == INF ? lo * 2 : (double)th[i] / S; double c = 0.5 * (lo + hi); if (c < prev) c = prev; om[i - 1] = c; prev = c; X[i - 1] = 0.5 * ((double)Xl[i] + (double)Xh[i]) / S; }
    resscanned++; if (Fpt(om, X) < ld) { resnegfound++; if (resnegprinted < resneg) { resnegprinted++; showres = 1; } }
  }
  if (showres) {
    double om[MAXN], X[MAXN]; om[0] = 1; X[0] = 0; double prev = 1;
    fprintf(stderr, "RESIDUE depth=%d  omega=(1", depth);
    for (int i = 2; i <= n; i++) {
      double lo = (double)tl[i] / S, hi = th[i] == INF ? lo * 2 : (double)th[i] / S; double c = 0.5 * (lo + hi); if (c < prev) c = prev; om[i - 1] = c; prev = c; fprintf(stderr, ",%.6f[%.6f,%s]", c, lo, th[i] == INF ? "inf" : "");
      if (th[i] != INF) fprintf(stderr, "%.6f", hi);
    }
    fprintf(stderr, ")  X=(0");
    for (int i = 2; i <= n; i++) { double c = 0.5 * ((double)Xl[i] + (double)Xh[i]) / S; X[i - 1] = c; fprintf(stderr, ",%.6f[w=%.2e]", c, (double)(Xh[i] - Xl[i]) / S); }
    double F = Fpt(om, X); double Fs = Fscan(om, X);
    fprintf(stderr, ")  centre F=%.6f (dense scan %.6f) margin_vs_level=%.6f\n", F, Fs, F - ld);
  }
}

// Knuth random-path probe: estimate #leaves = E[2^d], d = number of splits on a uniformly random root-to-terminal path
static double probe_once(ll *wl, ll *wh, ll *Xl, ll *Xh, int *res_flag, int *depth_out) {
  double w = 1.0; int d = 0; *res_flag = 0;
  for (;;) {
    ll tl[MAXN + 1], th[MAXN + 1];
    if (!tighten(wl, wh, tl, th)) { *depth_out = d; return 0.0; }
    int m, j, k, nn[MAXN + 1]; ll T1, T2;
    if (find_leaf(tl, th, Xl, Xh, &m, &j, &k, &T1, &T2, nn)) { *depth_out = d; return w; }
    int coord; ll val;
    if (d >= MAXDEPTH) { *res_flag = 1; *depth_out = d; static int pr = 0; if (pr++ < 4) { fprintf(stderr, "PROBE-RESIDUE depth=%d omega lo/hi:", d); for (int i = 2; i <= n; i++) fprintf(stderr, " [%.6g,%s%.6g]", (double)tl[i] / S, th[i] == INF ? "inf" : "", th[i] == INF ? 0.0 : (double)th[i] / S); fprintf(stderr, "  X widths:"); for (int i = 2; i <= n; i++) fprintf(stderr, " %.3g", (double)(Xh[i] - Xl[i]) / S); fprintf(stderr, "  X centres:"); for (int i = 2; i <= n; i++) fprintf(stderr, " %.4f", 0.5 * (double)(Xh[i] + Xl[i]) / S); fprintf(stderr, "\n"); } return 0.0; }
    choose_split(tl, th, Xl, Xh, &coord, &val);
    if (coord < 0) { *res_flag = 1; *depth_out = d; return 0.0; }
    int right = (int)(rnd64() >> 63);
    if (coord >= 16) { int i = coord - 16; if (right) Xl[i] = val; else Xh[i] = val; }
    else { int i = coord; if (right) wl[i] = val; else wh[i] = val; }
    w *= 2.0; d++;
  }
}

static void header(const ll *rl, const ll *rh) {
  if (!out) return;
  fwrite("RIF1", 1, 4, out); w8(n); w8(E); w8(K); w8(Jmask & 255); w8((Jmask >> 8) & 255); w64(MUN); w8(PL ? (1 | (KLv[1] << 2) | (KLv[2] << 4) | (KLv[3] << 6)) : 0);
  for (int i = 2; i <= n; i++) { w64(rl[i]); w64(rh[i]); }
}

static ll parse_units(const char *s, int *isinf) { // decimal or "inf" -> units of 1/S
  if (!strcmp(s, "inf")) { *isinf = 1; return INF; }
  *isinf = 0; double x = atof(s); return (ll)llround(x * (double)S);
}

int main(int argc, char **argv) {
  if (argc < 6) {
    fprintf(stderr, "usage: gen n K Jcsv mu E [options]\n  options: -o file|-  --mun N (overrides mu) --root i=lo:hi,... --maxdepth D --nodecap N --seccap sec --unsound 1|2 --samp N --res R --geo g --wx a --wo b --sample SEED COUNT SIDE W2 (Q5 sample mode)\n");
    return 1;
  }
  n = atoi(argv[1]); K = atoi(argv[2]);
  { char *p = strtok(strdup(argv[3]), ","); NJ = 0; Jmask = 0; while (p) { JJ[NJ++] = atoi(p); Jmask |= 1 << atoi(p); p = strtok(NULL, ","); } }
  double mu = atof(argv[4]); E = atoi(argv[5]); S = 7LL * (1LL << E);
  MUN = (ll)floor(mu * (double)S);
  ll rl[MAXN + 1], rh[MAXN + 1]; for (int i = 2; i <= n; i++) { rl[i] = S; rh[i] = INF; }
  const char *outname = NULL; int sample = 0; ll smp_seed = 1, smp_cnt = 0; double smp_side = 0, smp_w2 = 12; int smp_mode = 0; double smp_wmax = 12, smp_L3 = 12, smp_H3 = 24, smp_w2lo = 1, smp_rel = 0.02;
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
    else if (!strcmp(argv[a], "--kl")) { PL = 1; int a1, a2, a3; if (sscanf(argv[++a], "%d,%d,%d", &a1, &a2, &a3) != 3 || a1 < 0 || a1 > 3 || a2 < 0 || a2 > 3 || a3 < 0 || a3 > 3) { fprintf(stderr, "--kl k1,k2,k3 in 0..3\n"); return 1; } KLv[1] = a1; KLv[2] = a2; KLv[3] = a3; }
    else if (!strcmp(argv[a], "--seed")) rs = strtoull(argv[++a], NULL, 10);
    else if (!strcmp(argv[a], "--root")) {
      char *p = strtok(strdup(argv[++a]), ",");
      while (p) { int i; char b1[64], b2[64]; if (sscanf(p, "%d=%63[^:]:%63s", &i, b1, b2) == 3) { int z; rl[i] = parse_units(b1, &z); rh[i] = parse_units(b2, &z); } p = strtok(NULL, ","); }
    } else if (!strcmp(argv[a], "--sample2")) { smp_mode = 2; smp_seed = atoll(argv[++a]); smp_cnt = atoll(argv[++a]); smp_side = atof(argv[++a]); smp_w2 = atof(argv[++a]); smp_L3 = atof(argv[++a]); smp_H3 = atof(argv[++a]); }
    else if (!strcmp(argv[a], "--sample3")) { smp_mode = 3; smp_seed = atoll(argv[++a]); smp_cnt = atoll(argv[++a]); smp_w2lo = atof(argv[++a]); smp_w2 = atof(argv[++a]); smp_L3 = atof(argv[++a]); smp_H3 = atof(argv[++a]); smp_rel = atof(argv[++a]); smp_side = 0.25; }
    else if (!strcmp(argv[a], "--sample")) { smp_mode = 1; smp_seed = atoll(argv[++a]); smp_cnt = atoll(argv[++a]); smp_side = atof(argv[++a]); smp_w2 = atof(argv[++a]); smp_wmax = atof(argv[++a]); }
  }
  Lnum = (1LL << E) + MUN; LnumSlow = Lnum; ld = (double)Lnum / S;
  if (evalpt) { double om[MAXN], X[MAXN]; om[0] = 1; X[0] = 0; for (int i = 1; i < n; i++) om[i] = atof(argv[evalstart + i - 1]); for (int i = 1; i < n; i++) X[i] = atof(argv[evalstart + n - 1 + i - 1]); fprintf(stderr, "EVALPT F=%.9f (dense scan %.9f) level=%.9f margin=%.9f\n", Fpt(om, X), Fscan(om, X), ld, Fpt(om, X) - ld); return 0; }
  if (UNSOUND == 2) LnumSlow = Lnum - (ll)(0.02 * S);
  if (WX < 0) WX = (NJ + 1) / 2.0 * (JJ[NJ - 1] > 0 ? 1.0 : 1.0);
  if (WO < 0) WO = (K + 1) / 2.0 + 0.25;
  // for J not starting at 1, use mean of J as weight
  { double mj = 0; for (int a = 0; a < NJ; a++) mj += JJ[a]; mj /= NJ; if (WX == (NJ + 1) / 2.0) WX = mj; }
  if (outname && strcmp(outname, "-")) out = fopen(outname, "wb"); else if (outname) out = stdout;
  if (out) setvbuf(out, NULL, _IOFBF, 1 << 20);
  t_start = clock();
  fprintf(stderr, "gen n=%d K=%d J=", n, K); for (int a = 0; a < NJ; a++) fprintf(stderr, "%d%s", JJ[a], a + 1 < NJ ? "," : ""); fprintf(stderr, " E=%d S=%lld MUN=%lld (mu=%.9f) level=%.9f  maxdepth=%d unsound=%d WX=%.3f WO=%.3f\n", E, S, MUN, (double)MUN / S, ld, MAXDEPTH, UNSOUND, WX, WO);
  if (probe_n > 0) {
    double s1 = 0, s2 = 0, mx = 0; ll resn = 0, pos = 0; int dmax = 0;
    for (ll p = 0; p < probe_n; p++) {
      ll wl[MAXN + 1], wh[MAXN + 1], Xl[MAXN + 1], Xh[MAXN + 1];
      for (int i = 2; i <= n; i++) { wl[i] = rl[i]; wh[i] = rh[i]; Xl[i] = 0; Xh[i] = S; }
      int rf, dd; double x = probe_once(wl, wh, Xl, Xh, &rf, &dd);
      if (rf) resn++; if (x > 0) pos++; if (dd > dmax) dmax = dd;
      s1 += x; s2 += x * x; if (x > mx) mx = x;
    }
    double mean = s1 / probe_n, sd = sqrt((s2 / probe_n - mean * mean) * probe_n / (probe_n > 1 ? probe_n - 1 : 1));
    fprintf(stderr, "PROBE n=%d K=%d level=1/7+%lld/%lld probes=%lld: est_leaves=%.4e  se=%.3e  (rel se %.3f)  max_single=%.3e  leaf_terminals=%lld  residue_terminals=%lld  maxdepth=%d\n", n, K, MUN, S, probe_n, mean, sd / sqrt((double)probe_n), sd / sqrt((double)probe_n) / (mean > 0 ? mean : 1), mx, pos, resn, dmax);
    return 0;
  }
  if (smp_mode == 0) {
    ll wl[MAXN + 1], wh[MAXN + 1], Xl[MAXN + 1], Xh[MAXN + 1];
    for (int i = 2; i <= n; i++) { wl[i] = rl[i]; wh[i] = rh[i]; Xl[i] = 0; Xh[i] = S; }
    header(rl, rh);
    solve(wl, wh, Xl, Xh, 0, 1.0);
    double sec = (double)(clock() - t_start) / CLOCKS_PER_SEC;
    fprintf(stderr, "RESULT n=%d K=%d J=%d.. level=1/7+%lld/%lld  resneg_scanned=%lld resneg_found=%lld nodes=%lld leaves=%lld empties=%lld residues=%lld maxdepth=%lld done_frac=%.10f stopped=%d capped_unvisited=%lld sec=%.2f\n", n, K, JJ[NJ - 1], MUN, S, resscanned, resnegfound, nodes, leaves, empties, residues, maxdepth_seen, done_frac, stop_all, capped, sec);
    fprintf(stderr, "leaf m histogram:"); for (int m = 1; m <= n; m++) fprintf(stderr, " m%d=%lld", m, leafm[m]); fprintf(stderr, "\nleaf j histogram:"); for (int a = 0; a < NJ; a++) fprintf(stderr, " j%d=%lld", JJ[a], leafj[JJ[a]]); fprintf(stderr, "\nleaf k histogram:"); for (int k = 0; k <= K; k++) fprintf(stderr, " k%d=%lld", k, leafk[k]); fprintf(stderr, "\n");
    if (samp_per_leaf) fprintf(stderr, "SAMPLED soundness: tests=%lld violations=%lld\n", samp_tests, samp_bad);
    if (out) fclose(out);
    return residues || stop_all ? 2 : 0;
  } else {
    // Q5 sample mode: random omega boxes (ordered), X full torus.  box i: omega_i in [c_i, c_i+side], c sorted uniform on [1,wmax] with c_2<=W2
    for (ll b = 0; b < smp_cnt; b++) {
      double c[MAXN]; int ok = 0;
      while (!ok) {
        if (smp_mode == 2) { c[2] = 1.0 + (smp_w2 - 1.0) * U(); for (int i = 3; i <= n; i++) c[i] = smp_L3 + (smp_H3 - smp_L3) * U(); }
        else if (smp_mode == 3) { c[2] = smp_w2lo + (smp_w2 - smp_w2lo) * U(); for (int i = 3; i <= n; i++) c[i] = exp(log(smp_L3) + (log(smp_H3) - log(smp_L3)) * U()); }
        else for (int i = 2; i <= n; i++) c[i] = 1.0 + (smp_wmax - 1.0) * U();
        for (int a = 2; a <= n; a++) for (int bb = a + 1; bb <= n; bb++) if (c[bb] < c[a]) { double t = c[a]; c[a] = c[bb]; c[bb] = t; }
        ok = c[2] <= smp_w2;
      }
      ll wl[MAXN + 1], wh[MAXN + 1], Xl[MAXN + 1], Xh[MAXN + 1], bl[MAXN + 1], bh[MAXN + 1];
      double sdv[MAXN + 1], vb = 1, qd = 1;
      for (int i = 2; i <= n; i++) sdv[i] = (smp_mode == 3 && i >= 3) ? smp_rel * c[i] : smp_side;
      if (smp_mode == 3) { qd = 1.0 / (smp_w2 - smp_w2lo); double lr = log(smp_H3 / smp_L3); double f = 1; for (int i = 1; i <= n - 2; i++) f *= i; qd *= f; for (int i = 3; i <= n; i++) qd /= c[i] * lr; }
      for (int i = 2; i <= n; i++) { vb *= sdv[i]; bl[i] = wl[i] = (ll)llround(c[i] * S); bh[i] = wh[i] = (ll)llround((c[i] + sdv[i]) * S); Xl[i] = 0; Xh[i] = S; }
      header(bl, bh);
      stop_all = stop_global; box_n0 = nodes; ll cp0 = capped; ll n0 = nodes, l0 = leaves, e0 = empties, r0 = residues; double d0 = done_frac; clock_t t0 = clock();
      solve(wl, wh, Xl, Xh, 0, 1.0);
      fprintf(stderr, "BOX %lld c=(", b); for (int i = 2; i <= n; i++) fprintf(stderr, "%.4f%s", c[i], i < n ? "," : ""); fprintf(stderr, ") nodes=%lld leaves=%lld empties=%lld residues=%lld capped=%lld done=%.6f sec=%.2f wt=%.6e\n", nodes - n0, leaves - l0, empties - e0, residues - r0, capped - cp0, done_frac - d0, (double)(clock() - t0) / CLOCKS_PER_SEC, smp_mode == 3 ? 1.0 / (qd * vb) : 0.0);
      fflush(stderr);
      if (stop_global) break;
    }
    double sec = (double)(clock() - t_start) / CLOCKS_PER_SEC;
    fprintf(stderr, "TOTAL nodes=%lld leaves=%lld empties=%lld residues=%lld maxdepth=%lld stopped=%d sec=%.2f\n", nodes, leaves, empties, residues, maxdepth_seen, stop_all, sec);
    if (samp_per_leaf) fprintf(stderr, "SAMPLED soundness: tests=%lld violations=%lld\n", samp_tests, samp_bad);
    if (out) fclose(out);
    return residues || stop_all ? 2 : 0;
  }
}
