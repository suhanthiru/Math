//! Weighted surplus of the largest deficits, using the proof in surplus.md.
//! Run with overflow checks. Without arguments this tests the full region.
//! With --replay it reads one proposed box and its witnesses per pass line.
use std::cmp::{max, min};
type I = i64;
const U: I = 1_000_000;
const R: I = 2500;
const BASE: I = 104000;
const G: I = U - R;
fn up(x: I, y: I) -> I {
    assert!(y > 0);
    -(-x).div_euclid(y)
}
fn mul(x: I, y: I) -> I {
    up(x * y, U)
}
fn lo(x: I, y: I) -> I {
    (x * y).div_euclid(U)
}
fn div(x: I, y: I) -> I {
    up(x * U, y)
}
fn rt(x: I) -> I {
    let t = x.isqrt();
    t + I::from(t * t < x)
}
fn line(y: I, x: I) -> I {
    if y > 0 && y * y >= 2 * U * x {
        y - (y * y - 2 * U * x).isqrt()
    } else {
        U
    }
}
fn ratio_base(b: I, v: I) -> I {
    let y = G - v;
    assert!(y > 0 && y * y >= 2 * U * b);
    div(2 * U, y + (y * y - 2 * b * U).isqrt())
}
fn cap(d: I, a: I) -> I {
    up(d * a + min(R, min(a, d)) * (U - d - a), U)
}
fn normalized(l: I, a: I) -> I {
    if l <= R {
        U - l
    } else {
        a + up(R * (U - a - l), l)
    }
}

#[derive(Clone, Copy, Debug)]
struct Interval {
    l: I,
    h: I,
}
fn piece(v: Interval, i: I, n: I) -> Interval {
    Interval {
        l: v.l + (v.h - v.l) * i / n,
        h: v.l + (v.h - v.l) * (i + 1) / n,
    }
}
#[derive(Clone, Copy, Debug, Default)]
struct Bound {
    x: I,
    v: I,
    m: I,
}

// Type 0 and type 1 occur once. Type 2 contains all remaining indices.
#[derive(Clone, Debug)]
struct Parameters {
    d: [Interval; 3],
    v: [I; 3],
    s: [[I; 3]; 3],
    info: [Bound; 3],
    weight: [I; 3],
}
fn eligible(i: usize, j: usize) -> bool {
    i != j || i == 2
}
fn miss(d: I, b: I, v: I, w: I, g: I) -> I {
    let r = min(R, min(b, d));
    min(
        v,
        min(
            up(r * max(v, w), w) + rt(up(b * d * v, w)),
            rt(up(g * U * v, w)),
        ),
    )
}
// Equations (6) and (7) give one intercept for each trial slope.
// Subdivide the target deficit and the fraction of the cut cap used.
fn outer(par: &Parameters, j: usize, b: I, x: I, n: I) -> Bound {
    let v = par.v[j];
    let rates = [
        10_000, 15_000, 20_000, 26_000, 32_000, 38_000, 45_000, 55_000, 68_000, 85_000,
    ];
    let mut intercept = [0; 10];
    for i in 0..3 {
        if !eligible(i, j) {
            continue;
        }
        let w = par.v[i];
        let mut high = [0; 10];
        let count = if i == 2 {
            n
        } else {
            min(8, 1 + (par.d[i].h - par.d[i].l) / 3000)
        };
        for k in 0..count {
            let Interval { l, h: d } = piece(par.d[i], k, count);
            let c = U - d - min(R, min(d, b));
            let full = cap(d, b);
            let dn = normalized(l, b);
            for r in 0..n {
                let g = up(full * (r + 1), n);
                let m = miss(d, b, v, w, g);
                if m <= rates[0] {
                    continue;
                }
                assert!(m < c);
                let rem = up(full * (n - r), n);
                let a = l - div(g, c);
                let disc = a * a - rem * U;
                let mt = if a > 0 && 16 * disc > R * R {
                    min(x, div(2 * rem, a + disc.isqrt()))
                } else {
                    x
                };
                let cm = c - m;
                let cn = up(m * up(dn * (n - r), n), cm); // intercept / actual d
                let slope = up(4 * U * g + m * (mt - 4 * l), 4 * cm);
                for (z, &nu) in rates.iter().enumerate() {
                    if m <= nu {
                        break;
                    }
                    let mut val = if slope <= nu {
                        up(cn * (m - nu), m - slope)
                    } else if l > 0 {
                        cn + up((slope - nu) * mt, l)
                    } else {
                        up(v * mt * U, 4 * w * nu)
                    };
                    if l > 0 {
                        val = min(val, up((m - nu) * mt, l))
                    }
                    high[z] = max(high[z], val);
                }
            }
        }
        let s = if i == 2 {
            max(0, U - par.d[0].l - par.d[1].l)
        } else {
            par.d[i].h
        };
        for z in 0..rates.len() {
            intercept[z] += mul(s, high[z]);
        }
    }
    let mut ans = Bound {
        x: min(x, line(G - v, b)),
        v,
        m: 0,
    };
    for (z, &nu) in rates.iter().enumerate() {
        let c = intercept[z];
        let lim = min(x, line(G - nu, b + c));
        if lim < ans.x || lim == ans.x && nu * lim + c * U < ans.v * lim + ans.m * U {
            ans = Bound {
                x: lim,
                v: nu,
                m: c,
            }
        }
    }
    ans
}
fn setup(d: [Interval; 3], weight: [I; 3], r: [I; 4], n: I) -> Parameters {
    let mut p = Parameters {
        d,
        v: [0; 3],
        s: [[0; 3]; 3],
        info: [Bound::default(); 3],
        weight,
    };
    for i in 0..3 {
        let v = if i == 0 {
            div(d[i].h, r[0])
        } else {
            mul(d[i].h, r[0])
        };
        p.v[i] = v + R;
    }
    for j in 0..3 {
        let big = if j == 0 { 1 } else { 0 };
        let other = if j == 2 { 1 } else { 2 };
        let u = d[big].h * d[other].h + R * U;
        let s = max(rt(d[other].h * d[2].h + R * U), mul(rt(u), r[j + 1]));
        for i in 0..3 {
            if eligible(i, j) {
                p.s[i][j] = if i == big { up(u, s) } else { s }
            }
        }
    }
    for i in 0..3 {
        for j in 0..3 {
            if !eligible(i, j) {
                continue;
            }
            assert!(p.v[i] > R && d[i].h + d[j].h < U);
            assert!((p.v[i] - R) * (p.v[j] - R) >= d[i].h * d[j].h);
            for k in 0..3 {
                if !eligible(i, k) || !eligible(k, j) {
                    continue;
                }
                assert!(p.s[i][j] * p.s[k][j] >= d[i].h * d[k].h + R * U);
            }
        }
    }
    for j in 0..3 {
        let b = d[j].h;
        let mut x = line(G - p.v[j], b);
        for _ in 0..5 {
            let val = outer(&p, j, b, x, n);
            p.info[j] = val;
            if val.x == x {
                break;
            }
            x = val.x;
        }
    }
    p
}

// Price sent from one source to a fixed target.
#[derive(Clone, Copy, Debug)]
struct Fee {
    cap: I,
    norm: I,
    m: I,
    ratio: I,
    v: I,
    x: I,
    s: I,
    d: Interval,
    gamma: I,
}
#[derive(Clone, Copy, Debug, Default)]
struct Column {
    q: I,
    m: I,
    c: I,
    p: I,
    h: I,
    k: I,
    err: I,
    partner: usize,
}
fn pair_cost(a: I, b: I, v: I) -> I {
    let p = max(a, b);
    let d = (a - b).abs();
    if v <= d {
        p
    } else {
        p + up((v - d) * (v - d), 4 * v)
    }
}
// A bound on (3) and (4) through the supplied cutoff. Prices are
// independent for distinct trigger-mass bins. No minimizer is required.
fn shortfall(f: Fee, xi: I, n: I, steps: usize) -> I {
    let Fee {
        cap: dc,
        norm,
        m,
        v,
        x,
        s,
        d,
        gamma,
        ratio,
    } = f;
    let a = U - d.h;
    if a - 2 * xi >= max(mul(gamma, x + m), s + mul(gamma, x)) {
        return 0;
    }
    let qlo = max(0, a - xi - mul(gamma, x + m));
    let qhi = U - d.l;
    if qlo > qhi || x == 0 {
        return 0;
    }
    let mut best = 0;
    let cut = if m == 0 {
        assert_eq!(dc, 0);
        0
    } else {
        div(dc, m)
    };
    let jump = min(cut, m * U / ratio);
    let mut nums = [0; 36];
    let mut cols = [Column::default(); 36];
    let mut costs = [0; 36];
    for it in 1..=n {
        let l = x * (it - 1) / n;
        let h = x * it / n;
        let d0 = s - d.l + R + v + up(x + h, 2);
        let mut nz = 0;
        // At the short end p <= ratio*q. Beyond cut use p <= m*cut/q.
        // A closed grid under q -> qhi-q gives all clipped polygon vertices.
        let stride = up(max(0, jump - qlo), 5);
        if jump > qlo {
            for r in 1..=5 {
                let t = qlo + (jump - qlo) * r / 5;
                for u in [t, qhi - t] {
                    if qlo <= u && u <= qhi {
                        nums[nz] = u;
                        nz += 1;
                    }
                }
            }
        }
        for t in [qlo, qhi, a - xi, xi, s + xi, d0, cut] {
            for u in [t, qhi - t] {
                if qlo <= u && u <= qhi {
                    nums[nz] = u;
                    nz += 1;
                }
            }
        }
        nums[..nz].sort_unstable();
        let mut len = 0;
        for k in 0..nz {
            let q = nums[k];
            if len == 0 || nums[len - 1] != q {
                nums[len] = q;
                len += 1
            }
        }
        let mut p = len;
        for k in 0..len {
            let q = nums[k];
            while p > 0 && nums[p - 1] + q > qhi {
                p -= 1
            }
            let z = if q < jump {
                mul(ratio, q)
            } else if q <= cut {
                m
            } else {
                up(m * cut, q)
            };
            cols[k] = Column {
                q,
                m: z,
                err: if q <= jump {
                    up(mul(ratio, stride) * stride, 4 * U)
                } else {
                    0
                },
                c: max(0, a - q - xi),
                p: max(0, q - xi),
                h: max(0, q - s - xi),
                k: max(0, q - d0),
                partner: p,
            };
        }
        // For fixed=true use the larger nontrigger mass x-l throughout.
        // Otherwise add the maximum quadratic interpolation remainder.
        let eval = |lam: I, costs: &mut [I; 36], fixed: bool| -> I {
            let mut top = 0;
            for u in [l, h] {
                let y = mul(gamma, u);
                let w = if fixed { x - l } else { x - u };
                let zz = mul(u, y);
                for k in 0..len {
                    let t = cols[k];
                    let c = norm - lo(u, G - t.q - up(u, 4));
                    let mut val = mul(lam, c) - lo(u, t.c);
                    val += if u == 0 && lam == 0 {
                        0
                    } else {
                        mul(U + lam, t.err)
                    } + mul(t.m, max(0, mul(lam, u - t.q) + max(0, y - t.p)));
                    val += mul(w, max(0, y - t.h - lo(lam, t.k)));
                    top = max(top, val);
                    costs[k] = val;
                }
                let mut ptr = 0;
                let mut high = -10 * U;
                for k in (0..len).rev() {
                    while ptr < cols[k].partner {
                        high = max(high, costs[ptr]);
                        ptr += 1
                    }
                    if ptr > 0 {
                        top = max(top, pair_cost(costs[k], high, zz))
                    }
                }
            }
            if fixed {
                top
            } else {
                top + up(mul(gamma, h - l) * (h - l), 4 * U)
            }
        };
        let mut value = eval(0, &mut costs, true);
        if value <= best {
            continue;
        }
        let mut alpha = 0;
        let mut omega = U;
        let mut loc = 0;
        for _ in 0..steps {
            let a = (2 * alpha + omega) / 3;
            let b = (alpha + 2 * omega) / 3;
            let ua = eval(a, &mut costs, false);
            let ub = eval(b, &mut costs, false);
            if ua < value {
                value = ua;
                loc = a
            }
            if ub < value {
                value = ub;
                loc = b
            }
            if value <= best {
                break;
            }
            if ua < ub {
                omega = b
            } else {
                alpha = a
            }
        }
        if value > best {
            value = min(value, eval(loc, &mut costs, true));
            value = min(value, eval(0, &mut costs, false));
            best = max(value, best);
        }
    }
    best
}

#[derive(Clone, Copy, Debug)]
struct Precision {
    out: I,
    uc: I,
    steps: usize,
    dc: I,
    source: I,
    xi: I,
    del: I,
}
fn fees(p: &Parameters, i: usize, d: Interval, j: usize, prec: Precision) -> Vec<(I, Fee)> {
    let iv = p.d[j];
    let mut groups = Vec::new();
    let n = if j == 2 { prec.source } else { 1 };
    let v = p.v[j];
    for r in 0..n {
        let Interval { l, h: b } = piece(iv, r, n);
        if b == 0 {
            continue;
        }
        let cap = cap(d.h, b);
        let m = miss(d.h, b, v, p.v[i], cap);
        let mut x = p.info[j].x;
        let norm;
        if j == 2 {
            let mut beta = ratio_base(b, v);
            if l > 0 {
                beta = min(beta, div(x, l))
            }
            x = mul(beta, b);
            norm = mul(b, normalized(l, d.h));
        } else {
            x = min(x, line(G - v, b));
            norm = cap;
        }
        groups.push((
            b,
            Fee {
                cap,
                norm,
                m,
                v,
                x,
                s: p.s[i][j],
                d,
                gamma: p.weight[j],
                ratio: div(v, p.v[i]),
            },
        ));
    }
    groups
}
fn target(p: &Parameters, i: usize, d: Interval, prec: Precision, diag: bool) -> (I, I, I, I, I) {
    let mut data = Vec::new();
    for j in 0..3 {
        if !eligible(i, j) {
            continue;
        }
        let mult = if j == 2 {
            max(0, U - p.d[0].l - p.d[1].l - if i == 2 { d.l } else { 0 })
        } else {
            0
        };
        data.push((j, mult, fees(p, i, d, j, prec)));
    }
    let mut cost = vec![];
    // Each upper cost at c is paired with the preceding lower cutoff.
    let mut last = -U;

    let mut c = 0;
    while c <= 650000 {
        let mut sum = 0;
        for &(j, mult, ref g) in data.iter() {
            let mut k = 0;
            for &(b, f) in g.iter() {
                let step = if j == 2 && b < 50000 {
                    max(8, prec.uc / 2)
                } else {
                    prec.uc
                };
                let v = shortfall(f, c, step, prec.steps);
                k = max(k, if j == 2 { div(v, b) } else { v });
            }
            sum += if j == 2 { mul(mult, k) } else { k };
        }
        if sum > 0 {
            cost.push((last, sum));
        }
        last = c;
        c += if c < 360000 { prec.xi } else { 2 * prec.xi };
        if sum > 400000 {
            break;
        }
    }
    cost.push((last, 10 * U));
    // The final interval uses f alone. Even after the weight correction
    // the artificial cost 10 is greater than f (g<=2 and z<=1).
    let Bound { x: xcap, v, m } = p.info[i];
    let xcap = min(xcap, line(G - p.v[i], d.h));
    let g = p.weight[i];
    assert!(g >= U && g <= 2 * U);
    let mut worst = (U, 0, 0, 0, 0);
    let mut del = -d.h;
    while del <= xcap - d.l {
        let dhi = min(xcap - d.l, del + prec.del);
        let x = min(xcap, d.h + dhi);
        let miss = up(x * x + 2 * min(p.v[i] * x, v * x + m * U), 2 * U);
        let z = min(del, lo(G, del));
        let f = miss - z;
        if f >= 0 {
            assert!(f < 4 * U);
            let mut best = (-10 * U, 0, 0);
            let mut w = 5000;
            while w <= U {
                let mut score = U;
                let mut det = 0;
                for &(q, k) in cost.iter() {
                    let a = min(k, up(U * k - (g - U) * z, g));
                    if a <= 0 {
                        continue;
                    }
                    let t = q - dhi - R - up(w, 2) - div(min(a, f), w);
                    if t < score {
                        score = t;
                        det = q
                    }
                    if score <= best.0 || a >= f {
                        break;
                    }
                }
                best = max(best, (score, w, det));
                if best.0 >= 8000 && !diag {
                    break;
                }
                w += if w < 200000 { 2500 } else { 5000 };
            }
            worst = min(worst, (best.0, del, f, best.1, best.2));
            if !diag && worst.0 < 0 {
                return worst;
            }
        }
        del += prec.del;
    }
    if diag {
        eprintln!(
            "target {} {:?} result {:?} at bounds {:?}",
            i, d, worst, p.info[i]
        );
    }
    worst
}
fn run_box(p: &Parameters, prec: Precision, diag: bool) -> (I, usize, Interval) {
    let mut low = (U, 0, p.d[0]);
    for i in 0..3 {
        let n = if i == 2 {
            prec.dc
        } else {
            min(4, 1 + (p.d[i].h - p.d[i].l) / 30000)
        };
        for r in (0..n).rev() {
            let iv = piece(p.d[i], r, n);
            let (val, ..) = target(p, i, iv, prec, diag && r + 1 == n);
            if val < low.0 {
                low = (val, i, iv)
            }
            if !diag && val < 0 {
                return low;
            }
        }
    }
    low
}
fn precision(j: I) -> Precision {
    match j {
        0 => Precision {
            out: 24,
            uc: 12,
            steps: 7,
            dc: 1,
            source: 3,
            xi: 10000,
            del: 2000,
        },
        1 => Precision {
            out: 45,
            uc: 20,
            steps: 10,
            dc: 3,
            source: 6,
            xi: 5000,
            del: 1000,
        },
        2 => Precision {
            out: 72,
            uc: 34,
            steps: 12,
            dc: 5,
            source: 9,
            xi: 3000,
            del: 500,
        },
        3 => Precision {
            out: 120,
            uc: 52,
            steps: 14,
            dc: 8,
            source: 12,
            xi: 1800,
            del: 300,
        },
        _ => panic!(),
    }
}

#[derive(Clone, Copy)]
struct Region {
    b: Interval,
    d: Interval,
    t: I,
}
fn limit(b: Interval, d: Interval, e: I) -> Option<Region> {
    let b = Interval {
        l: b.l,
        h: min(b.h, min(e + BASE, e + 2 * BASE - d.l)),
    };
    let d = Interval {
        l: d.l,
        h: min(b.h, min(d.h, e + 2 * BASE - b.l)),
    };
    let t = min(d.h, e + 3 * BASE - b.l - d.l);
    if d.h < d.l || b.h < b.l || t < 0 {
        return None;
    }
    Some(Region { b, d, t })
}
fn check(c: Region, level: I, opt: I) -> (I, usize, I, I, I) {
    let Region { b, d, t } = c;
    let base = if d.h == 0 {
        U
    } else {
        rt(up(b.h * U * U, d.h))
    };
    let mut w = max(U, min(2250000, base + max(0, 4 * (b.h - 248000))));
    let mut g = if b.h <= 205000 { U } else { 1045000 };
    let mut s = w;
    match opt {
        1 => {
            w = max(U, w - 150000);
            s = w;
            g = U;
        }
        2 => {
            w += 100000;
            s = w;
            g = 1085000;
        }
        3 => {
            s = max(U, w - 200000);
            g = 1030000;
        }
        _ => {}
    }
    let p = precision(level);
    let pars = setup(
        [b, d, Interval { l: 0, h: t }],
        [g, U, U],
        [w, U, s, s],
        p.out,
    );
    let f = run_box(&pars, p, false);
    (f.0, f.1, w, g, s)
}
fn verify(b: Interval, d: Interval, e: I, total: &mut [I; 5]) {
    let Some(c) = limit(b, d, e) else { return };
    let Region { b, d, t } = c;
    let span = max(b.h - b.l, d.h - d.l);
    let prec = if span <= 5000 { 1 } else { 0 };
    let more = if span <= 3500 {
        2
    } else if span <= 12000 {
        1
    } else {
        0
    };
    let mut last = (0, 0, 0, 0, 0);
    for (level, opt) in [(prec, 0), (more, 0), (more, 1), (more, 2), (more, 3)] {
        if span > 3500 && opt > 0 {
            break;
        }
        if opt == 0 && level == prec && last.2 != 0 {
            continue;
        }
        last = check(c, level, opt);
        total[0] += 1;
        let (low, _, w, g, s) = last;
        if low >= 0 {
            total[1] += 1;
            total[3] = min(total[3], low);
            total[4] = max(total[4], level);
            println!(
                "pass {} {} {} {} {} {} {} {} {} {}",
                b.l, b.h, d.l, d.h, t, w, g, s, level, low
            );
            return;
        }
    }
    if span <= 2200 {
        total[2] += 1;
        println!(
            "unresolved {} {} {} {} {} {:?}",
            b.l, b.h, d.l, d.h, t, last
        );
        return;
    }
    if b.h - b.l >= d.h - d.l {
        verify(piece(b, 0, 2), d, e, total);
        verify(piece(b, 1, 2), d, e, total);
    } else {
        verify(b, piece(d, 0, 2), e, total);
        verify(b, piece(d, 1, 2), e, total);
    }
}
fn replay() {
    use std::io::BufRead;
    let mut num = 0;
    let mut gap = U;
    for rec in std::io::stdin().lock().lines() {
        let rec = rec.unwrap();
        if rec.is_empty() {
            continue;
        }
        let mut fields = rec.split_whitespace();
        assert_eq!(fields.next(), Some("pass"));
        let v = fields.map(|n| n.parse::<I>().unwrap()).collect::<Vec<_>>();
        let [bl, b, dl, d, t, w, g, s, k, score]: [I; 10] = v.try_into().unwrap();
        assert!(
            0 <= bl && bl <= b && b <= U / 2 && 0 <= dl && dl <= d && d <= b && 0 <= t && t <= d
        );
        assert!(w >= U && s >= U && score >= 0);
        let p = precision(k);
        let pars = setup(
            [
                Interval { l: bl, h: b },
                Interval { l: dl, h: d },
                Interval { l: 0, h: t },
            ],
            [g, U, U],
            [w, U, s, s],
            p.out,
        );
        let (result, ..) = run_box(&pars, p, false);
        assert_eq!(score, result);
        num += 1;
        gap = min(gap, result);
    }
    assert!(num > 0);
    println!(
        "Replayed {} boxes with minimum reported slack {} at R={} / {} and a={}",
        num, gap, R, U, BASE
    );
}
fn main() {
    if std::env::args().nth(1).as_deref() == Some("--replay") {
        return replay();
    }
    let args = std::env::args()
        .skip(1)
        .map(|z| z.parse::<I>().unwrap())
        .collect::<Vec<_>>();
    let [e, l, h]: [I; 3] = if args.is_empty() {
        [230000, 0, 334000]
    } else {
        args.try_into().unwrap()
    };
    let start = std::time::Instant::now();
    let mut totals = [0, 0, 0, U, 0];
    assert!(e > 0 && e < 300000 && h > 0);
    assert!(l <= h && l >= 0 && e <= 260000 && h <= e + BASE);
    let mut a = l;
    loop {
        let b = min(h, a + 30000);
        let dd = min(b, BASE + (e + 1) / 2);
        let mut c = 0;
        while c < dd {
            let f = min(dd, if c == 0 { BASE } else { c + 30000 });
            verify(
                Interval { l: a, h: b },
                Interval { l: c, h: f },
                e,
                &mut totals,
            );
            c = f;
        }
        println!("checked {} {} {:?} {:?}", a, b, totals, start.elapsed());
        if b == h {
            break;
        }
        a = b;
    }
    assert_eq!(totals[2], 0);
    println!(
        "Complete {} through {} with E={} at R={} / {} and a={}. Counts {:?}",
        l, h, e, R, U, BASE, totals
    );
}
