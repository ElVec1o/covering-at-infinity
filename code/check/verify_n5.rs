// verify_n5.rs = core/verify_sc_h.rs + mandatory --box MODE enforcing header, root box and round list. Made by n5/mkver.py.
// verify_sc_h.rs = verify_sc.rs + rejects an empty stream and unexpected arguments, echoes command line and root box (BLIND_READ_T_v2 N3). Checks untouched.
// verify_sc.rs = verify_core.rs + header flag bit 2 (X0: every phase X_i = 0).  Only change: that flag.
// verify_core.rs : verifier for RIF1 / RIF2 box certificates (derived from shift/verify_pl.rs, which is NOT edited).
// RIF2 adds: ratio constraints RL_i <= omega_i/omega_{i-1} <= RU_i (i=3..n) in the root header, split coordinates 32+i (ratio splits),
// and the cascade leaf 'C'.  All arithmetic is i128; every split value and root bound is range-checked to 2^52.
//
// TIGHTENING SPEC (the single place where box data are turned into bounds; sound = every produced bound is implied by the box):
//   lo[1]=hi[1]=S.  Start lo[i]=wl[i], hi[i]=wh[i] (INF allowed) for i>=2.   rl_i=max(RL_i,S) (i>=3; rl_2=S), ru_i=RU_i (INF allowed).
//   F pass i=2..n:  lo[i]=max(lo[i], min(CAP, floor(lo[i-1]*rl_i/S)));  if ru_i finite and hi[i-1] finite: h=ceil(hi[i-1]*ru_i/S); if h<=CAP and (hi[i]=INF or h<hi[i]) hi[i]=h.
//   B pass i=n..3:  if hi[i] finite: hi[i-1]=min(hi[i-1], ceil(hi[i]*S/rl_i));  if ru_i finite: lo[i-1]=max(lo[i-1], floor(lo[i]*S/ru_i)).
//   empty iff rl_i>ru_i for some i, or lo[i]>hi[i] (hi finite) for some i.  CAP=2^56.
//   ratio lower bound  Q_i = max(rl_i, floor(lo[i]*S/hi[i-1]) if hi[i-1] finite)   (i>=3).
// LEAF RULES.  Window [T1,T2] in units 1/S inside [Lnum, S-Lnum].  Slow runners 2..m (finite hi): integer n_i with
//   S^2 n_i + S*Lns <= j*xl_i*S + (S*k+T1)*lo_i   and   j*xh_i*S + (S*k+T2)*hi_i <= S^2 (n_i+1) - S*Lns.
//   'L' (union bound, f=n-m in 0..3):  f>=1: (T2-T1)(S-2 f Lnum) lo_{m+1} > 2 f Lnum S^2.
//   'C' (cascade, f>=1):  P_n = 2 Lnum;  for i=n-1 down to m+1: side: P_{i+1}*S <= (S-2 Lnum)*Q_{i+1}; P_i = 2 Lnum + ceil(2 P_{i+1} S / Q_{i+1});
//                         then (T2-T1)*lo_{m+1} >= P_{m+1}*S.
use std::io::{Read, BufReader};
use std::fs::File;

const INF: i64 = i64::MAX;
const CAP: i128 = 1i128 << 56;

struct Cert { klist: u64, n: usize, k: i64, jmask: u32, s: i128, lnum: i128, pl: bool, kl: [i64; 4], v2: bool }
struct Stats { nodes: u64, leaves: u64, cascade: u64, empties: u64, residues: u64, maxdepth: u64, leaf_f: [u64; 8], leaf_fc: [u64; 8], leaf_m: [u64; 9] }
struct Bx { wl: [i64; 9], wh: [i64; 9], xl: [i64; 9], xh: [i64; 9], rl: [i64; 9], ru: [i64; 9] }
struct Tight { lo: [i128; 9], hi: [i128; 9], hinf: [bool; 9], q: [i128; 9] }

struct Rd<R: Read> { r: BufReader<R> }
impl<R: Read> Rd<R> {
    fn byte(&mut self) -> Result<Option<u8>, String> {
        let mut b = [0u8; 1];
        match self.r.read(&mut b) { Ok(0) => Ok(None), Ok(_) => Ok(Some(b[0])), Err(e) => Err(format!("io {}", e)) }
    }
    fn need(&mut self) -> Result<u8, String> { self.byte()?.ok_or_else(|| "unexpected EOF".to_string()) }
    fn i64(&mut self) -> Result<i64, String> { let mut b = [0u8; 8]; self.r.read_exact(&mut b).map_err(|e| format!("EOF i64 {}", e))?; Ok(i64::from_le_bytes(b)) }
    fn i32(&mut self) -> Result<i32, String> { let mut b = [0u8; 4]; self.r.read_exact(&mut b).map_err(|e| format!("EOF i32 {}", e))?; Ok(i32::from_le_bytes(b)) }
}

// returns None if the box is provably empty
fn tighten(c: &Cert, b: &Bx) -> Option<Tight> {
    let n = c.n; let s = c.s;
    let mut t = Tight { lo: [0; 9], hi: [0; 9], hinf: [false; 9], q: [0; 9] };
    t.lo[1] = s; t.hi[1] = s;
    for i in 2..=n { t.lo[i] = b.wl[i] as i128; if b.wh[i] == INF { t.hinf[i] = true; } else { t.hi[i] = b.wh[i] as i128; } }
    for i in 2..=n {
        let mut rl = s; let mut ru: i128 = -1;
        if i >= 3 {
            rl = std::cmp::max(b.rl[i] as i128, s);
            if b.ru[i] != INF { ru = b.ru[i] as i128; }
            if ru >= 0 && rl > ru { return None; }
        }
        let mut cnd = t.lo[i - 1] * rl / s; if cnd > CAP { cnd = CAP; }
        if cnd > t.lo[i] { t.lo[i] = cnd; }
        if ru >= 0 && !t.hinf[i - 1] {
            let h = (t.hi[i - 1] * ru + s - 1) / s;
            if h <= CAP && (t.hinf[i] || h < t.hi[i]) { t.hi[i] = h; t.hinf[i] = false; }
        }
    }
    for i in (3..=n).rev() {
        let rl = std::cmp::max(b.rl[i] as i128, s); let ru: i128 = if b.ru[i] == INF { -1 } else { b.ru[i] as i128 };
        if !t.hinf[i] { let h = (t.hi[i] * s + rl - 1) / rl; if t.hinf[i - 1] || h < t.hi[i - 1] { t.hi[i - 1] = h; t.hinf[i - 1] = false; } }
        if ru >= 0 { let cnd = t.lo[i] * s / ru; if cnd > t.lo[i - 1] { t.lo[i - 1] = cnd; } }
    }
    for i in 2..=n { if !t.hinf[i] && t.lo[i] > t.hi[i] { return None; } }
    for i in 3..=n {
        let mut q = std::cmp::max(b.rl[i] as i128, s);
        if !t.hinf[i - 1] { let cnd = t.lo[i] * s / t.hi[i - 1]; if cnd > q { q = cnd; } }
        t.q[i] = q;
    }
    Some(t)
}

fn leaf_check(c: &Cert, b: &Bx, kind: u8, m: usize, j: i64, k: i64, t1: i64, t2: i64, nn: &[i32; 9]) -> Result<(), String> {
    let n = c.n; let s = c.s; let ln = c.lnum;
    let t = tighten(c, b).ok_or_else(|| "leaf in an empty box".to_string())?;
    if m < 1 || m > n { return Err("m out of range".into()); }
    let f = (n - m) as i128;
    if j < 1 || j > 15 || (c.jmask >> j) & 1 == 0 { return Err("dilation not in J".into()); }
    if k < 0 || k > c.k { return Err("k out of range".into()); }
    if k > 63 || (c.klist >> k) & 1 == 0 { return Err("round not in the list of the box".into()); }
    if c.pl && (j > 3 || k != c.kl[j as usize]) { return Err(format!("pair (j={},k={}) not in the declared pair list", j, k)); }
    let (t1, t2) = (t1 as i128, t2 as i128);
    if t1 < ln || t2 > s - ln || t1 > t2 { return Err("tau interval outside [l,1-l] or reversed".into()); }
    match kind {
        b'L' => {
            if f > 3 { return Err("more than 3 fast runners (union leaf)".into()); }
            if f >= 1 {
                let lhs = (t2 - t1) * (s - 2 * f * ln) * t.lo[m + 1];
                let rhs = 2 * f * ln * s * s;
                if !(lhs > rhs) { return Err(format!("union bound fails: {} !> {}", lhs, rhs)); }
            }
        }
        b'C' => {
            if f < 1 { return Err("cascade leaf needs at least one fast runner".into()); }
            if !c.v2 { return Err("cascade leaf in a RIF1 certificate".into()); }
            let mut p: i128 = 2 * ln;
            let mut i = n - 1;
            while i >= m + 1 {
                let q = t.q[i + 1];
                if q < s { return Err("internal: ratio bound below 1".into()); }
                if !(p * s <= (s - 2 * ln) * q) { return Err(format!("cascade side condition fails at runner {} (P={}, Q={})", i + 1, p, q)); }
                p = 2 * ln + (2 * p * s + q - 1) / q;
                i -= 1;
            }
            if !((t2 - t1) * t.lo[m + 1] >= p * s) { return Err(format!("cascade length fails: {} < {}", (t2 - t1) * t.lo[m + 1], p * s)); }
        }
        _ => return Err("bad leaf kind".into()),
    }
    for i in 2..=m {
        if t.hinf[i] { return Err(format!("slow runner {} has unbounded omega", i)); }
        let jj = j as i128; let kk = k as i128; let ni = nn[i] as i128;
        let lower = s * s * ni + s * ln;
        let vmin = jj * (b.xl[i] as i128) * s + (s * kk + t1) * t.lo[i];
        if !(lower <= vmin) { return Err(format!("runner {} lower fails", i)); }
        let vmax = jj * (b.xh[i] as i128) * s + (s * kk + t2) * t.hi[i];
        let upper = s * s * (ni + 1) - s * ln;
        if !(vmax <= upper) { return Err(format!("runner {} upper fails", i)); }
    }
    Ok(())
}

fn node<R: Read>(rd: &mut Rd<R>, c: &Cert, b: &mut Bx, depth: u64, st: &mut Stats) -> Result<(), String> {
    st.nodes += 1; if depth > st.maxdepth { st.maxdepth = depth; }
    let tag = rd.need()?;
    match tag {
        b'S' => {
            let cc = rd.need()? as usize; let v = rd.i64()?;
            if v < 0 || v > (1i64 << 52) { return Err("split value out of safe range".into()); }
            if cc >= 32 {
                let i = cc - 32; if !c.v2 || i < 3 || i > c.n { return Err("bad ratio coordinate".into()); }
                if !(b.rl[i] < v && v < b.ru[i]) { return Err("ratio split outside box".into()); }
                let old = b.ru[i]; b.ru[i] = v; node(rd, c, b, depth + 1, st)?; b.ru[i] = old;
                let old = b.rl[i]; b.rl[i] = v; node(rd, c, b, depth + 1, st)?; b.rl[i] = old;
            } else if cc >= 16 {
                let i = cc - 16; if i < 2 || i > c.n { return Err("bad X coordinate".into()); }
                if !(b.xl[i] < v && v < b.xh[i]) { return Err("X split outside box".into()); }
                let old = b.xh[i]; b.xh[i] = v; node(rd, c, b, depth + 1, st)?; b.xh[i] = old;
                let old = b.xl[i]; b.xl[i] = v; node(rd, c, b, depth + 1, st)?; b.xl[i] = old;
            } else {
                let i = cc; if i < 2 || i > c.n { return Err("bad omega coordinate".into()); }
                if !(b.wl[i] < v && v < b.wh[i]) { return Err("omega split outside box".into()); }
                let old = b.wh[i]; b.wh[i] = v; node(rd, c, b, depth + 1, st)?; b.wh[i] = old;
                let old = b.wl[i]; b.wl[i] = v; node(rd, c, b, depth + 1, st)?; b.wl[i] = old;
            }
            Ok(())
        }
        b'L' | b'C' => {
            let m = rd.need()? as usize; let j = rd.need()? as i64; let k = rd.need()? as i64;
            let t1 = rd.i64()?; let t2 = rd.i64()?;
            let mut nn = [0i32; 9];
            if m < 1 || m > c.n { return Err("leaf m".into()); }
            for i in 2..=m { nn[i] = rd.i32()?; }
            leaf_check(c, b, tag, m, j, k, t1, t2, &nn)?;
            st.leaves += 1; st.leaf_f[c.n - m] += 1; st.leaf_m[m] += 1;
            if tag == b'C' { st.cascade += 1; st.leaf_fc[c.n - m] += 1; }
            Ok(())
        }
        b'E' => { if tighten(c, b).is_some() { return Err("claimed-empty box is not empty".into()); } st.empties += 1; Ok(()) }
        b'R' => { st.residues += 1; Ok(()) }
        _ => Err(format!("bad tag {}", tag)),
    }
}

// statement table: name -> (n, K, round list, omega_2 upper bound num/den, ratio caps (empty = unbounded))
struct Spec { n: usize, k: i64, klist: u64, w2: (i128, i128), caps: Vec<(i128, i128)> }
fn spec(m: &str) -> Option<Spec> {
    let range = |a: u64, b: u64| (a..=b).fold(0u64, |x, r| x | (1u64 << r));
    match m {
        "zf" => Some(Spec { n: 6, k: 1, klist: range(0, 1), w2: (10, 3), caps: vec![(39, 1), (28, 1), (15, 2), (80, 11)] }),
        "omA" => Some(Spec { n: 5, k: 3, klist: range(1, 3), w2: (39, 1), caps: vec![(28, 1), (15, 2), (80, 11)] }),
        "omB" => Some(Spec { n: 5, k: 5, klist: range(1, 2) | (1 << 5), w2: (39, 1), caps: vec![(28, 1), (15, 2), (80, 11)] }),
        "s2" | "s3" | "s4" | "s5" | "s6" => { let a: u64 = m[1..].parse().ok()?; Some(Spec { n: 5, k: (6 * a - 6) as i64, klist: range(a, 6 * a - 6), w2: (12, 5), caps: vec![] }) }
        _ => None,
    }
}
fn main() {
    let args: Vec<String> = std::env::args().collect();
    println!("CMD: {}", args.join(" "));
    if args.len() != 3 || args[1] != "--box" || spec(&args[2]).is_none() { println!("REJECT usage: verify_n5 --box zf|omA|omB|s2..s6   (stream on stdin)"); std::process::exit(3); }
    let boxname = args[2].clone();
    let path = "-".to_string();
    let rdr: Box<dyn Read + Send> = if path == "-" { Box::new(std::io::stdin()) } else { Box::new(File::open(&path).expect("open")) };
    let mut rd = Rd { r: BufReader::with_capacity(1 << 20, rdr) };
    let mut ncert = 0u64;
    let mk = || Stats { nodes: 0, leaves: 0, cascade: 0, empties: 0, residues: 0, maxdepth: 0, leaf_f: [0; 8], leaf_fc: [0; 8], leaf_m: [0; 9] };
    let mut tot = mk();
    let mut incomplete = 0u64;
    let handle = std::thread::Builder::new().stack_size(256 << 20).spawn(move || {
        loop {
            let b0 = match rd.byte() { Ok(Some(b)) => b, Ok(None) => break, Err(e) => { println!("REJECT io {}", e); std::process::exit(3); } };
            let mut magic = [b0, 0, 0, 0];
            for q in 1..4 { magic[q] = rd.need().unwrap_or(0); }
            let v2 = if &magic == b"RIF2" { true } else if &magic == b"RIF1" { false } else { println!("REJECT bad magic"); std::process::exit(3); };
            let n = rd.need().unwrap() as usize; let e = rd.need().unwrap() as u32; let k = rd.need().unwrap() as i64;
            let jm = rd.need().unwrap() as u32 | ((rd.need().unwrap() as u32) << 8);
            let mun = rd.i64().unwrap(); let flags = rd.need().unwrap();
            let pl = flags & 1 == 1; let kl = [0i64, ((flags >> 2) & 3) as i64, ((flags >> 4) & 3) as i64, ((flags >> 6) & 3) as i64];
            let x0 = flags & 2 != 0;
            if pl && jm != 0b1110 { println!("REJECT pair list requires J={{1,2,3}}"); std::process::exit(3); }
            if n < 2 || n > 8 { println!("REJECT n"); std::process::exit(3); }
            if e > 40 { println!("REJECT E"); std::process::exit(3); }
            let s: i128 = 7 * (1i128 << e);
            let lnum: i128 = (1i128 << e) + mun as i128;
            if mun < 0 || (mun as i128) > s / 7 { println!("REJECT mu out of range"); std::process::exit(3); }
            let sp = spec(&boxname).unwrap();
            if !v2 || n != sp.n || k != sp.k || jm != 2 || e != 30 || mun != 0 || flags != 2 { println!("REJECT header differs from box {}", boxname); std::process::exit(3); }
            let c = Cert { klist: sp.klist, n, k, jmask: jm, s, lnum, pl, kl, v2 };
            let mut b = Bx { wl: [0; 9], wh: [0; 9], xl: [0; 9], xh: [0; 9], rl: [0; 9], ru: [INF; 9] };
            for i in 2..=n { b.wl[i] = rd.i64().unwrap(); b.wh[i] = rd.i64().unwrap(); b.xl[i] = 0; b.xh[i] = if x0 { 0 } else { s as i64 };
                if (b.wl[i] as i128) < s { println!("REJECT root omega below 1"); std::process::exit(3); }
                if b.wl[i] > (1i64 << 52) || (b.wh[i] != INF && b.wh[i] > (1i64 << 52)) { println!("REJECT root omega out of safe range"); std::process::exit(3); } }
            for i in 3..=n { b.rl[i] = s as i64; b.ru[i] = INF; }
            if v2 { for i in 3..=n { b.rl[i] = rd.i64().unwrap(); b.ru[i] = rd.i64().unwrap();
                if (b.rl[i] as i128) < s { println!("REJECT root ratio below 1"); std::process::exit(3); }
                if b.rl[i] > (1i64 << 52) || (b.ru[i] != INF && b.ru[i] > (1i64 << 52)) { println!("REJECT root ratio out of safe range"); std::process::exit(3); } } }
            {
                let up = |p: (i128, i128)| (p.0 * s + p.1 - 1) / p.1;
                let bad = |m: &str| { println!("REJECT root box differs from the statement: {}", m); std::process::exit(3); };
                if (b.wl[2] as i128) < s || b.wh[2] == INF || (b.wh[2] as i128) > up(sp.w2) || b.wl[2] >= b.wh[2] { bad("omega_2"); }
                for i in 3..=n {
                    if b.wl[i] as i128 != s || b.wh[i] != INF || b.rl[i] as i128 != s { bad("chamber default"); }
                    if sp.caps.is_empty() { if b.ru[i] != INF { bad("ratio must be unbounded"); } }
                    else if b.ru[i] as i128 != up(sp.caps[i - 3]) { bad("ratio cap"); }
                }
                println!("BOX {} omega_2 {} {}", boxname, b.wl[2], b.wh[2]);
            }
            if ncert < 3 {
                let f = |v: i64| if v == INF { "INF".to_string() } else { v.to_string() };
                let mut line = format!("ROOT cert {} X_i=[0,{}]/S", ncert + 1, b.xh[2]);
                for i in 2..=n { line += &format!(" omega_{}=[{},{}]", i, b.wl[i], f(b.wh[i])); }
                for i in 3..=n { line += &format!(" ratio_{}=[{},{}]", i, b.rl[i], f(b.ru[i])); }
                println!("{}  (units 1/S, S={}; header n={} K={} J=0x{:x} mun={} flags={})", line, s, n, k, jm, mun, flags);
            }
            let mut st = mk();
            match node(&mut rd, &c, &mut b, 0, &mut st) {
                Ok(()) => {}
                Err(msg) => { println!("REJECT cert {} after {} nodes ({} leaves checked): {}", ncert, st.nodes, st.leaves, msg); std::process::exit(1); }
            }
            ncert += 1;
            if st.residues > 0 { incomplete += 1; }
            tot.nodes += st.nodes; tot.leaves += st.leaves; tot.cascade += st.cascade; tot.empties += st.empties; tot.residues += st.residues;
            if st.maxdepth > tot.maxdepth { tot.maxdepth = st.maxdepth; }
            for q in 0..8 { tot.leaf_f[q] += st.leaf_f[q]; tot.leaf_fc[q] += st.leaf_fc[q]; }
            for q in 0..9 { tot.leaf_m[q] += st.leaf_m[q]; }
            if ncert <= 3 || ncert % 100 == 0 { println!("cert {} {} n={} k={} pl={} mu={}/{} root-ok nodes={} leaves={} cascade={} empties={} residues={} maxdepth={}", ncert, if v2 { "RIF2" } else { "RIF1" }, n, k, pl, mun, s, st.nodes, st.leaves, st.cascade, st.empties, st.residues, st.maxdepth); }
        }
        if ncert == 0 { println!("REJECT empty stream: no certificate read"); std::process::exit(3); }
        println!("VERIFIED-STRUCTURE certs={} nodes={} leaves={} (cascade {}) (by #fast f=0..4: {} {} {} {} {}; of which cascade: {} {} {} {} {}) leaf m: {:?} empties={} residues={} maxdepth={}",
            ncert, tot.nodes, tot.leaves, tot.cascade, tot.leaf_f[0], tot.leaf_f[1], tot.leaf_f[2], tot.leaf_f[3], tot.leaf_f[4], tot.leaf_fc[0], tot.leaf_fc[1], tot.leaf_fc[2], tot.leaf_fc[3], tot.leaf_fc[4], &tot.leaf_m[1..7], tot.empties, tot.residues, tot.maxdepth);
        if incomplete > 0 { println!("INCOMPLETE: {} certificates contain residue marks (every non-residue leaf was checked and accepted)", incomplete); std::process::exit(2); }
        println!("ACCEPT: every leaf of every certificate re-checked; trees are complete (no residue)");
    }).unwrap();
    handle.join().unwrap();
}
