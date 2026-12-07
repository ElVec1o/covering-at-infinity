// Exact one-round level F1 = max over lambda in [0,1] of min_k ||lambda v_k||, v = p/100000.
// A maximum of the piecewise linear min is attained where two runners are mirror images, i.e.
// lambda (v_i + v_j) is an integer (i = j allowed). At lambda = a*100000/(p_i+p_j) the position of
// runner k is (a p_k mod m)/m with m = p_i+p_j, so everything is exact integer arithmetic.
// Usage: rustc -O eval_points.rs && ./eval_points
fn gcd(a: i128, b: i128) -> i128 { if b == 0 { a } else { gcd(b, a % b) } }
const D: i128 = 100000;
fn f1(p: &[i128]) -> ((i128, i128), Vec<(i128, i128)>) {
    let mut best = (0i128, 1i128);
    let mut times: Vec<(i128, i128)> = Vec::new();
    for i in 0..p.len() {
        for j in i..p.len() {
            let m = p[i] + p[j];
            for a in 0..=m / D {
                let mut v = m;
                for &pk in p {
                    let r = (a * pk) % m;
                    v = v.min(r.min(m - r));
                }
                let g = gcd(a * D, m);
                let t = (a * D / g, m / g);
                let c = v * best.1 - best.0 * m;
                if c > 0 { let h = gcd(v, m); best = (v / h, m / h); times.clear(); }
                if c >= 0 && !times.contains(&t) { times.push(t); }
            }
        }
    }
    times.sort_by(|x, y| (x.0 * y.1).cmp(&(y.0 * x.1)));
    (best, times)
}
fn main() {
    // first entry is the slowest runner (speed 1); the remaining d entries are the point.
    let pts: &[(usize, &[i128])] = &[
        (4, &[100000, 287309, 642989, 373548, 490089]),
        (5, &[100000, 286790, 386602, 477037, 522685, 649034]),
        (6, &[100000, 642780, 803475, 514224, 369499, 283329, 462079]),
        (7, &[100000, 379604, 476098, 522923, 683317, 840164, 598915, 1297528]),
        (8, &[100000, 379832, 837888, 533708, 448151, 1221920, 698240, 1001947, 314127]),
        (9, &[100000, 947186, 358774, 677798, 804073, 993256, 260825, 1076264, 594633, 424835]),
        (10, &[100000, 1195502, 558370, 1058513, 814278, 1005289, 728598, 776537, 458650, 629449, 870304]),
        (11, &[100000, 948891, 1159900, 697068, 894203, 741727, 546057, 1009204, 846210, 614045, 1302670, 796423]),
    ];
    for &(d, p) in pts {
        assert_eq!(p.len(), d + 1);
        assert!(p.iter().all(|&x| x >= p[0]));
        let ((n, m), times) = f1(p);
        let dd = d as i128;
        let below = n * (dd + 2) < m;
        let cmp = (n * (dd + 3)).cmp(&m);
        println!("d={d} F1={n}/{m} below 1/{}: {below}; vs 1/{}: {:?}", dd + 2, dd + 3, cmp);
        println!("   times: {}", times.iter().map(|t| format!("{}/{}", t.0, t.1)).collect::<Vec<_>>().join(" "));
        assert!(below);
        if d == 11 { assert!(n * 14 < m); }
        if d == 6 || d == 8 {
            assert_eq!((n, m), (1, dd + 3));
            let q = times.iter().fold(1i128, |l, t| l / gcd(l, t.1) * t.1);
            println!("   appended speed: any multiple of {q} gives one-round level < 1/{} for d={}", dd + 3, dd + 1);
        }
    }
}
