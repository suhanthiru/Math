//! Finite integer verification after the order and deletion tests.
//! See finite-counts.md and run via verify_finite.py.
use std::cell::RefCell;
use std::cmp::{max, min};
use std::collections::HashMap;
use std::io::{self, BufRead};
type I = i32;
const INF: I = 1000000;
fn b(t: I) -> I {
    t * (t - 1) / 2
}
fn tur(n: I, k: I) -> I {
    k * b(n / k) + (n % k) * (n / k)
}
fn up(n: I, d: I) -> I {
    -(-n).div_euclid(d)
}
fn sq(t: I) -> I {
    t.isqrt()
}
#[derive(Clone, Copy, Debug)]
struct Case {
    r: I,
    k: I,
    x: I,
    a: I,
    lim: I,
    q: I,
    g: I,
    w0: I,
}
impl Case {
    fn w(self) -> I {
        self.r - 1
    }
    fn n(self) -> I {
        self.k * self.r + self.x
    }
    fn budget(self) -> I {
        2 * self.lim - self.n() * (self.w() + self.a)
    }
    fn packing(self, lam: I) -> I {
        let Self { r, k, x, mut q, .. } = self;
        if k < 4 {
            return q;
        }
        let n = self.n();
        loop {
            let other = (b(n) - up(n * (self.w() + self.a) + q * lam, 2)).div_euclid(self.w());
            let mut want = up((3 * k - 2) * n - 2 * k * (k - 1) * r - 2 * other, k);
            if x == 0 && other < tur(n, r) + k - 1 {
                want = max(want, r);
            }
            if k >= 6 && x == 0 && other <= tur(n, r) + k {
                want = max(want, r - 1);
            }
            if k >= 6 && x == 1 && other <= tur(n, r) + k - 1 {
                want = max(want, r);
            }
            if want <= q || want * k > n {
                return max(want, q);
            }
            q = want;
        }
    }
}
// Deficits and support excesses are nondecreasing.
fn parts<F: FnMut(&[I])>(n: I, k: I, cap: I, f: &mut F) {
    fn gen<F: FnMut(&[I])>(n: I, k: I, lo: I, cap: I, v: &mut Vec<I>, f: &mut F) {
        if k == 0 {
            if n == 0 {
                f(v)
            }
            return;
        }
        for a in max(lo, n - cap * (k - 1))..=min(cap, n / k) {
            v.push(a);
            gen(n - a, k - 1, a, cap, v, f);
            v.pop();
        }
    }
    gen(n, k, 0, cap, &mut Vec::new(), f);
}
// A list of potential bounds for an assigned triple. Use both orders
// on the two largest remaining deficits. This relaxes the choice of partners.
fn triple(c: Case, d: I, y: I, z: I, limit: I) -> (I, I) {
    let w = c.w();
    let lo = if d == 0 { c.w0 } else { 0 };
    let mut mp = -1;
    let mut ms = -1;
    for p in lo..w - d {
        for t in p..w {
            for u in t..w {
                if 2 * w - d - y - z - p - t - u > c.a + limit {
                    continue;
                }
                let mut ok = false;
                for (h, j) in [(y, z), (z, y)] {
                    if h == 0 && t < c.w0 || j == 0 && u < c.w0 {
                        continue;
                    }
                    let aa = p * t - min(w, p + t) - d * h;
                    let bb = p * u - min(w, p + u) - d * j;
                    let cc = t * u - min(w, t + u) - h * j;
                    if aa * u + bb * t + cc * p > 2 * p * t * u {
                        continue;
                    }
                    if min(aa, min(bb, cc)) <= 0
                        || aa * bb <= p * p * (t * u - cc)
                        || aa * cc <= t * t * (p * u - bb)
                        || bb * cc <= u * u * (p * t - aa)
                    {
                        ok = true;
                        break;
                    }
                }
                if ok {
                    mp = max(mp, p);
                    ms = max(ms, p + t + u);
                }
            }
        }
    }
    (mp, max(0, 2 * w - d - y - z - ms - c.a))
}
#[derive(Clone, Copy, Debug, Default)]
struct Offer {
    c: I,
    h: I,
    z: I,
    pay: I,
    tr: I,
    vis: I,
    p: I,
    fee: I,
    rank: I,
    wt: I,
    pd: I,
    bal: I,
}
// A prefix of assigned points must jointly account for enough missing pairs.
#[derive(Clone, Copy, Debug)]
struct Fees {
    bill: I,
    base: I,
    slopes: [I; 4],
}
impl Fees {
    fn for_v(self, v: I) -> I {
        let mut cost = max(self.bill, self.base - v);
        for j in 0..4 {
            cost = max(cost, up(self.slopes[j] - (j as I + 2) * v, 2));
        }
        cost
    }
}
fn price(c: Case, d: I, p: &[I], m: I, fee: I) -> Option<Fees> {
    let w = c.w();
    let size = w - d;
    let l = max(0, size + c.g - 2 * c.a);
    let mut g = Fees {
        bill: fee,
        base: l - p[d as usize],
        slopes: [0; 4],
    };
    let mut sum = p[..d as usize].iter().sum::<I>();
    for t in d + 1..=p.len() as I {
        let a = t as usize;
        sum += p[a - 1];
        let req = max(c.w0, w * (t - d - 1));
        let pairs = max(0, req - sum);
        let edges = b(t) - pairs;
        if edges < tur(t, c.k) {
            return None;
        }
        let colors = (1 + sq(1 + 8 * edges)) / 2;
        g.bill = max(g.bill, (t - colors) * size - t * c.a + colors * c.x - sum);
        let room = size - c.x;
        if room > 0 {
            let weight = (room + sq(room * room + 8 * room * max(0, size - c.a) * edges)) / 2;
            g.bill = max(g.bill, t * (size - c.a) - sum - weight);
        }
        if pairs > 0 {
            if t <= 1 {
                return None;
            }
            g.bill = max(
                g.bill,
                max(up(l * pairs, t - 1) - sum, l - p[a - 1] - p[a - 2]),
            );
            // Each missing pair charges its two endpoints. No visitor occurs
            // on more than t-1 such pairs in the prefix.
            let mut scores = [0i32; 64];
            for i in 1..a {
                for j in 0..i {
                    scores[max(0, l - p[i] - p[j]) as usize] += 1;
                }
            }
            let mut rem = pairs;
            let mut amount = 0;
            for (s, &v) in scores.iter().enumerate() {
                let z = min(v, rem);
                amount += s as I * z;
                rem -= z;
                if rem == 0 {
                    break;
                }
            }
            g.bill = max(g.bill, up(amount, t - 1));
        }
        let j = min(t - d - 1, 3) as usize;
        // Keep just the first four cover tests (sufficient relaxation).
        if t - d <= 4 {
            g.slopes[j] = max(g.slopes[j], (t - d + 1) * l - 2 * sum);
        }
    }
    if g.bill > m {
        None
    } else {
        Some(g)
    }
}

fn ranked(w: I, d: I, other: &[I], n: I) -> Vec<I> {
    let mut q = vec![1; n as usize];
    for &v in other {
        if v == 0 {
            continue;
        }
        let p = v * d;
        let mut a = 1 + sq(1 + p);
        for j in 1..=n {
            while a >= j && (j - 1) * w > p + 2 * j * a - a * a + b(j) {
                a -= 1;
            }
            if a <= 1 {
                break;
            }
            q.push(a)
        }
    }
    q.sort_unstable_by(|x, y| y.cmp(x));
    q.truncate(n as usize);
    q
}
struct Front {
    c: Case,
    lam: I,
    fuel: I,
    h: I,
    m: I,
    ell: I,
    d: Vec<I>,
    v: Vec<I>,
    f: Vec<I>,
    rows: Vec<Vec<Vec<Offer>>>,
}

// Indexing by oriented private deficits, then by actual group size.
struct Book {
    pairs: HashMap<(I, I), Vec<(I, I)>>,
    thresholds: HashMap<(I, Vec<I>), Vec<I>>,
}
fn single_group(w: I, d: I, v: I) -> Vec<(I, I)> {
    let maxn = (d + v) as usize;
    let mut res = vec![(-INF, -INF); maxn + 1];
    res[0] = (0, 0);
    for g in 0..=w + d * v {
        let top = min(sq(g), min(w - d - 1, w - v - 1));
        let mut cols = vec![];
        for p in 0..=top {
            let q = min(w - v - 1, min(w - p, if p == 0 { w } else { g / p }));
            if q >= p {
                cols.push((w - p - q, p));
            }
        }
        if cols.is_empty() {
            continue;
        }
        let gap = w + d * v - g;
        let least = cols.iter().map(|s| s.0).min().unwrap();
        let mut cur = vec![(0, 0)];
        for t in 1..=maxn {
            let j = t as I;
            let mut m0 = -1;
            for m in 0..=j / 2 {
                let cost = m * (w + v + 1 - 2 * top);
                if cost > gap + m * m || cost + (j - 2 * m) * least > gap + m * (j - m) {
                    continue;
                }
                m0 = m;
            }
            if m0 < 0 {
                break;
            }
            let pairs = m0 * (j - m0);
            let mut dp = vec![-INF; (gap + pairs + 1) as usize];
            for &(u, x) in &cur {
                for &(a, y) in &cols {
                    if u + a > gap + pairs {
                        continue;
                    }
                    let idx = (u + a) as usize;
                    dp[idx] = max(dp[idx], x + y);
                }
            }
            cur.clear();
            let mut r = -INF;
            for (i, &y) in dp.iter().enumerate() {
                if y > r {
                    cur.push((i as I, y));
                    r = y;
                }
            }
            if cur.is_empty() {
                break;
            }
            res[t].0 = max(res[t].0, r);
            res[t].1 = max(res[t].1, r + pairs - b(j));
        }
    }
    res
}
fn combine_groups(book: &mut Book, w: I, d: I, others: &[I], k: I) -> Vec<(I, I)> {
    let mut dp = vec![(-INF, -INF); k as usize + 1];
    dp[0] = (0, 0);
    if d == 0 {
        return dp;
    }
    for &v in others {
        if v == 0 {
            continue;
        }
        let part = book
            .pairs
            .entry((d, v))
            .or_insert_with(|| single_group(w, d, v));
        for j in (1..=k as usize).rev() {
            for a in 1..=min(j, part.len() - 1) {
                dp[j].0 = max(dp[j].0, dp[j - a].0 + part[a].0);
                dp[j].1 = max(dp[j].1, dp[j - a].1 + part[a].1);
            }
        }
    }
    dp
}

fn fractional_cost(t: I, count: I, l: I) -> I {
    if count == 0 {
        return 0;
    }
    // An optimum fractional vertex cover can be chosen half integral.
    for h in 1..=t {
        let full = h / 2;
        if max(b(h), b(t) - b(t - full)) >= count {
            return up(h * l, 2);
        }
    }
    0
}
fn advanced(c: Case, d: I, ps: &[I], mark: I, v: I, max_sum: I) -> I {
    let sz = c.w() - d;
    let r = sz - c.x;
    let l = max(0, sz + c.g - 2 * c.a);
    let t = ps.len() as I;
    let req = max(c.w0, c.w() * (t - d - 1));
    let least = max(if d == 0 { t * c.w0 } else { 0 }, req - b(t) + tur(t, c.k));
    let s = ps.iter().sum::<I>();
    let mv = mark * v;
    if least > max_sum {
        return INF;
    }
    let mut best = INF;
    let mut cap = [0i32; 64];
    for i in 0..t as usize {
        cap[i + 1] = ps[ps.len() - i - 1] + cap[i];
    }
    // For a threshold u, the q largest list sizes can contribute at
    // most cap[q]. All other sizes below u are capped separately.
    let high = ps[ps.len() - 1];
    let mut target = [0i32; 64];
    for u in 1..=high as usize {
        target[u] = ps.iter().map(|&p| min(p, u as I - 1)).sum();
    }
    for m in (least..=max_sum).rev() {
        let count = max(0, req - m);
        let e = b(t) - count;
        let colors = (1 + sq(1 + 8 * e)) / 2;
        let mut bill = max(mv, (t - colors) * sz - t * c.a + colors * c.x - m);
        if count > 0 {
            bill = max(
                bill,
                max(fractional_cost(t, count, l) - m, l - min(m, cap[2])),
            );
        }
        if r > 0 {
            let hi = max(0, sz - c.a - max(0, ps[0] + m - s));
            let total = 2 * hi * e - min(hi, v) * max(0, e - b(t - mark));
            bill = max(
                bill,
                t * (sz - c.a) - m - (r + sq(r * r + 4 * r * total)) / 2,
            );
        }
        let mut cost = max(bill, up((t - d + 1) * (l - v), 2) - m);
        if cost >= best {
            continue;
        }
        for u in 1..=high {
            let base = target[u as usize];
            if m <= base {
                break;
            }
            let mut q = 1;
            while m > base + cap[q as usize] - q * (u - 1) {
                q += 1;
            }
            // q visitors have >=u misses, so their personal excesses
            // together are >=q*(l-v)-cap[q]-q*B/u. Here B counts the
            // private excesses. Add the mark floor off these visitors.
            let owe = q * (l - v) - min(m, cap[q as usize])
                + v * if u == 1 { max(0, mark - q) } else { mark };
            if owe > bill {
                cost = max(cost, bill + up((owe - bill) * min(u, q), q));
            }
            if cost >= best {
                break;
            }
        }
        best = min(best, cost);
    }
    best
}
fn fees(book: &mut Book, c: Case, d: I, ps: &[I], mark: I, v: I, ceiling: I) -> I {
    let mut key = ps.to_vec();
    key.push(mark);
    key.push(ceiling);
    let cache = book
        .thresholds
        .entry((d, key))
        .or_insert_with(|| vec![-1; 64]);
    let idx = v as usize;
    if cache[idx] < 0 {
        cache[idx] = advanced(c, d, ps, mark, v, ceiling);
    }
    cache[idx]
}

type Trips = HashMap<(I, I, I, I), (I, I)>;
fn marked_limit(c: Case, l: I) -> I {
    if c.w0 >= 9 {
        l
    } else if c.w0 >= 8 {
        3 * l / 2
    } else if c.w0 >= 5 {
        b(l) + l * (c.w0 / (c.w0 - 4))
    } else {
        INF
    }
}

// Residual allowance for degree deficiencies in any of the other colors.
// Applicable for complete colorings and k >= 4.
impl Case {
    fn envelope(self) -> I {
        let n = self.n();
        let k = self.k;
        n * (n - 1)
            - self.w() * ((3 * k - 2) * n - (2 * k - 1) * k * self.r)
            - n * (self.w() + self.a)
    }
    fn shift(self) -> I {
        self.k - 1 + self.x - self.a
    }
    fn allowed(self, s: I, v: I) -> I {
        if self.k < 4 {
            return self.budget();
        }
        min(
            self.budget(),
            self.envelope() - self.k * s * max(0, v - self.shift()),
        )
    }
}
impl Case {
    fn slack(self, paid: I) -> I {
        if self.k < 4 || self.x < 0 {
            return INF;
        }
        (self.envelope() - self.w() * self.k * self.x - paid).div_euclid(2) + self.shift()
    }
}
// In a private clique with t assignments, try b distinct private endpoints.
// Every missing pair supplies a lower bound on BOTH excesses separately.
fn twin_bill(c: Case, rent: I, d: I, v: I, t: I, p: I, cap: I, prior: I) -> I {
    let s = c.w() - d;
    let j = c.k - 1 - c.x;
    let base = j * (s - c.a - 1) - rent;
    if t <= d || base <= 0 || j <= 1 {
        return prior;
    }
    let need = max(c.w0, c.w() * (t - d - 1));
    let mut best = INF;
    let mut q = t;
    for x in 0..=min(s - 1, p) {
        let u = min(x, cap);
        if need > b(t) + min(p, t * u) {
            continue;
        }
        while q > 1 && need <= b(q - 1) + min(p, (q - 1) * u) {
            q -= 1;
        }
        let rich = if u > 0 {
            up(x, u)
        } else if x > 0 {
            continue;
        } else {
            0
        };
        if rich > t {
            continue;
        }
        let high = max(0, up(base - j * u, j - 1));
        let mut cost = x * max(0, high - v);
        if cost >= best {
            continue;
        }
        let h = max(0, up(base - j * x, j - 1));
        let mut subtotal = INF;
        for n in max(q, rich)..=t {
            let y = max(h, up(base + j * (t - n - x), j - 1));
            subtotal = min(
                subtotal,
                n * y + rich * max(0, high - y) + x * max(0, max(high, y) - v),
            );
            if subtotal <= prior {
                return prior;
            }
        }
        cost = subtotal;
        best = min(best, cost);
    }
    max(prior, best)
}
fn multi_cap(w: I, d: I, rest: &[I], k: I) -> I {
    let g = w + rest[rest.len() - 1] * max(d, rest[rest.len() - 2]);
    let mut p = min(w - d - 1, sq(b(k) * g));
    if k == 5 {
        p = min(p, sq(5 * g + sq(10 * g * g)));
        if g <= 30 {
            p = min(p, 14);
        }
    }
    p
}
// A necessary linear inequality from simultaneous source matchings.
fn light_total(s: &Front) -> I {
    if s.c.w0 < 8 || s.c.w() < 23 {
        0
    } else if s.c.w0 >= 10 {
        s.ell
    } else {
        2 * s.ell
    }
}
fn source_cost(s: &Front, d: I, count: I, dbl: I, easy: I, miss: &[I], total: I) -> I {
    let c = s.c;
    let w = c.w();
    if count <= d || c.w0 < 8 || w < 23 {
        return 0;
    }
    let lights = light_total(s);
    let need = max(c.w0, w * (count - d - 1));
    let free = min(total, miss[easy as usize..].iter().sum::<I>());
    let required = need - b(count) + tur(count, c.k) - free;
    let loose = free + b(count) - b(dbl);
    let mut basis = easy;
    let mut y = [0; 64];
    for j in 0..easy as usize {
        basis = max(basis, miss[j] + if j < dbl as usize { dbl - 1 } else { 0 });
        y[j] = miss[j];
    }
    y[..easy as usize].sort_unstable_by_key(|x| -*x);
    for v in 0..=easy {
        let mut lack = INF;
        for a in 0..=v {
            let size = count - a;
            let after = if size > d {
                max(c.w0, w * (size - d - 1))
            } else {
                0
            };
            lack = min(
                lack,
                max(after, need - a * basis) - loose - (v - a) * (2 * v + 1),
            );
        }
        if lack > lights {
            continue;
        }
        let mut covered = 0;
        for a in 0..=v as usize {
            let m = y[..a].iter().sum::<I>()
                + y[a..easy as usize]
                    .iter()
                    .map(|&z| min(z, v - a as I))
                    .sum::<I>();
            covered = max(covered, m);
        }
        let l = max(0, max(lack, required - covered));
        if l <= lights {
            return (lights + 1) * v + l;
        }
    }
    0
}
fn dest_credit(s: &Front, d: I, n: I, p: I, slots: I) -> I {
    let c = s.c;
    let w = c.w();
    if c.w0 < 8 || w < 23 || d == 0 {
        return 0;
    }
    let threshold = sq(w + d * d);
    let mut v = 0;
    while v < slots {
        let z = v + 1;
        let m = n + 2 * z;
        let low = max(w * (m - 1 - d), if m > d { c.w0 } else { 0 });
        if z * (w - d + threshold) + p + b(m) - tur(m, c.k) < low {
            break;
        }
        v += 1;
    }
    (light_total(s) + 1) * v
}
fn row(s: &Front, i: usize, trips: &mut Trips, book: &mut Book) -> Vec<Vec<Offer>> {
    let c = s.c;
    let d = s.d[i];
    let w = c.w();
    let l = w - d + c.g - 2 * c.a;
    let mut other = s.d.clone();
    other.remove(i);
    let n = other.len();
    let y = other[n - 2];
    let z = other[n - 1];
    let mut vmax = min(s.lam, min(s.fuel, s.m - 1 - d - c.a));
    if c.k >= 4 {
        vmax = min(
            vmax,
            c.shift() + (c.envelope() - c.budget() + s.fuel - s.lam).div_euclid(c.k * (w - d)),
        );
    }
    if vmax < 0 {
        return vec![];
    }
    let maxc = 1 + d + c.a + vmax;
    let ranks = ranked(w, d, &other, maxc);
    let groups = combine_groups(book, w, d, &other, maxc);
    let mut cap = min(min(w - d - 1, w / 2), 1 + sq(1 + d * z));
    if l - cap > 2 * s.fuel {
        cap = 0;
    }
    let (p3, pr3) = if s.h > 0 {
        *trips
            .entry((d, y, z, min(s.fuel, 2 * w)))
            .or_insert_with(|| triple(c, d, y, z, s.fuel))
    } else {
        (-1, 0)
    };
    let mut limits = vec![cap, p3];
    for j in 4..=c.k {
        let g = w + z * max(d, y);
        let mut a = multi_cap(w, d, &other, j);
        if j == 4 {
            while a > 0 && 100 * g <= 19 * a * a {
                a -= 1;
            }
            if d == 0 && z == 0 && c.w0 >= 10 {
                a = -1;
            }
        }
        if d == 0 && a < c.w0 {
            a = -1;
        }
        if a > 0 && l - a > 2 * s.fuel {
            a = if d == 0 { -1 } else { 0 };
        }
        limits.push(a);
    }
    assert!(maxc < 64 && vmax < 64);
    let bmax = c.budget() - (w - max(d, z)) * s.lam;
    let rent = c.slack(c.budget() - s.fuel + s.lam);
    let mut views = vec![Vec::new(); vmax as usize + 1];
    let max_z = if d == 0 || s.ell == 0 {
        0
    } else if marked_limit(c, s.ell) < c.w0 {
        d
    } else {
        maxc
    };

    for count in 0..=maxc {
        let mut done = false;

        for h in 0..=min(s.h, (c.k - 2) * count) {
            if d == 0 && h < count {
                continue;
            }
            parts(h, count, c.k - 2, &mut |arr| {
                let dbl = arr.iter().take_while(|&&u| u == 0).count() as I;
                if d == 0 && dbl > 0 {
                    return;
                }
                let fee = pr3 * arr.iter().filter(|&&u| u == 1).count() as I;
                if fee > c.budget() {
                    return;
                }
                if arr[dbl as usize..].iter().any(|&u| limits[u as usize] < 0) {
                    return;
                }
                let mz = min(max_z, dbl);
                for mark in 0..=mz {
                    if z == 0 && mark != dbl {
                        continue;
                    }
                    let p = dbl - mark;
                    let mut misses = vec![min(1, cap); mark as usize];
                    for j in 0..p {
                        misses.push(min(cap, ranks[j as usize]));
                    }
                    let light = min(marked_limit(c, s.ell), mark + b(mark));
                    if mark > d && light < max(c.w0, w * (mark - d - 1)) {
                        break;
                    }
                    if dbl > d {
                        let mut amount = light + b(dbl) - b(mark);
                        for j in 0..p {
                            amount += min(cap, ranks[j as usize]);
                        }
                        if amount < max(c.w0, w * (dbl - d - 1)) {
                            continue;
                        }
                    }
                    let (pm, am) = groups[p as usize];
                    if pm < 0 {
                        continue;
                    }
                    if p > d && b(p) + am < max(c.w0, w * (p - d - 1)) {
                        continue;
                    }
                    if dbl > d && light + b(dbl) - b(mark) + am < max(c.w0, w * (dbl - d - 1)) {
                        continue;
                    }
                    let prem = misses[mark as usize..].iter().sum::<I>();
                    let rem = max(0, b(mark) + mark - light - mark * (1 - min(1, cap)));
                    for &u in &arr[dbl as usize..] {
                        misses.push(limits[u as usize]);
                    }
                    if count > d
                        && misses.iter().sum::<I>() + b(count) - rem
                            < max(c.w0, w * (count - d - 1))
                    {
                        continue;
                    }
                    let left = misses[dbl as usize..].iter().sum::<I>();
                    if count > d
                        && light + b(count) - b(mark) + am + left < max(c.w0, w * (count - d - 1))
                    {
                        continue;
                    }
                    let ceiling = misses.iter().sum::<I>() - max(0, prem - pm);
                    let easy = arr.iter().take_while(|&&v| v <= 1).count() as I;
                    let charge = source_cost(s, d, count, dbl, easy, &misses, ceiling);
                    misses.sort_unstable();
                    if let Some(g) = if count > d {
                        price(c, d, &misses, c.budget(), fee)
                    } else {
                        Some(Fees {
                            bill: fee,
                            base: 0,
                            slopes: [0; 4],
                        })
                    } {
                        done = true;
                        for v in max(0, count - 1 - d - c.a)..=vmax {
                            let id = v as usize;
                            let mut cost = g.for_v(v);
                            let maxbill = bmax - (max(d, z) - d) * v;
                            if cost > maxbill {
                                continue;
                            }
                            if count > d {
                                cost = max(cost, fees(book, c, d, &misses, 0, v, ceiling));
                                if count > d + 1 {
                                    let tail = &misses[..d as usize + 1];
                                    cost = max(
                                        cost,
                                        fees(
                                            book,
                                            c,
                                            d,
                                            tail,
                                            0,
                                            v,
                                            min(ceiling, tail.iter().sum()),
                                        ),
                                    );
                                }
                            }
                            if count > d {
                                cost = twin_bill(
                                    c,
                                    rent,
                                    d,
                                    v,
                                    count,
                                    ceiling,
                                    *misses.last().unwrap(),
                                    cost,
                                );
                                for j in d + 1..count {
                                    let q = j as usize;
                                    if q == misses.len() - 1 || misses[q - 1] < misses[q] {
                                        cost = twin_bill(
                                            c,
                                            rent,
                                            d,
                                            v,
                                            j,
                                            min(ceiling, misses[..q].iter().sum()),
                                            misses[q - 1],
                                            cost,
                                        );
                                    }
                                }
                            }
                            if cost > maxbill {
                                continue;
                            }
                            let mut tr = if d == 0 {
                                fee
                            } else {
                                max(cost, mark * v + fee)
                            };
                            if count > d && mark > 0 && v > 0 {
                                tr = max(tr, fees(book, c, d, &misses, mark, v, ceiling));
                            }
                            views[id].push(Offer {
                                c: count - d,
                                h,
                                z: mark,
                                pay: cost,
                                tr,
                                vis: g.bill,
                                p: ceiling,
                                fee,
                                bal: charge
                                    - dest_credit(s, d, count, ceiling, 1 + d + c.a + v - count),
                                wt: INF,
                                pd: INF,
                                rank: if count > d { misses[d as usize] } else { 0 },
                            });
                        }
                    }
                }
            });
        }
        // A smaller arbitrary subset would have been able to reach the
        // preceding size, with no greater total support surplus.
        if !done {
            break;
        }
    }
    for row in &mut views {
        row.sort_unstable_by_key(|u| (u.c, u.h, u.z));
        let mut a = 0;
        for i in 0..row.len() {
            let u = row[i];
            if a > 0 && (row[a - 1].c, row[a - 1].h, row[a - 1].z) == (u.c, u.h, u.z) {
                row[a - 1].bal = min(row[a - 1].bal, u.bal);
                row[a - 1].pay = min(row[a - 1].pay, u.pay);
                row[a - 1].tr = min(row[a - 1].tr, u.tr);
                row[a - 1].vis = min(row[a - 1].vis, u.vis);
                row[a - 1].p = max(row[a - 1].p, u.p);
                row[a - 1].fee = min(row[a - 1].fee, u.fee);
                row[a - 1].rank = max(row[a - 1].rank, u.rank);
            } else {
                row[a] = u;
                a += 1;
            }
        }
        row.truncate(a);
    }
    views
}

const L: usize = 17;
type Cost = [I; L];
fn merge(x: &Cost, y: &Cost, width: usize) -> Cost {
    let mut z = [INF; L];
    for j in 0..=width {
        for a in 0..=j {
            z[j] = min(z[j], x[j - a] + y[a]);
        }
    }
    z
}
struct Prices {
    local: Vec<Vec<Cost>>,
    tail: Vec<Vec<Cost>>,
    threshold: I,
}
impl Prices {
    fn new(s: &Front, theta: I, beta: I, gain: I) -> Self {
        let c = s.c;
        let k = c.k as usize;
        let l = s.lam as usize;
        let need = (c.k + c.x) as usize;
        let mut local = Vec::new();
        for i in 0..k {
            let mut list = Vec::new();
            for (v, row) in s.rows[i].iter().enumerate() {
                let bias = -s.d[i] * v as I
                    + if s.d[i] == 0 {
                        beta * (1 + c.a + v as I)
                    } else {
                        0
                    };
                let mut y = [INF; L];
                for offer in row {
                    let j = min(need, max(offer.c, 0) as usize);
                    y[j] = min(
                        y[j],
                        offer.pay + gain * offer.bal + theta * offer.h - beta * offer.z + bias,
                    );
                }
                for j in (0..need).rev() {
                    y[j] = min(y[j], y[j + 1]);
                }
                list.push(y);
            }
            local.push(list);
        }
        let mut tail = vec![vec![[INF; L]; l + 1]; k + 1];
        tail[k][0][0] = 0;
        for i in (0..k).rev() {
            for a in 0..=l {
                for v in 0..=min(a, local[i].len() - 1) {
                    if tail[i + 1][a - v][0] > INF / 2 {
                        continue;
                    }
                    let y = merge(&local[i][v], &tail[i + 1][a - v], need);
                    for j in 0..=need {
                        tail[i][a][j] = min(tail[i][a][j], y[j]);
                    }
                }
            }
        }
        let threshold = gain * light_total(s) + c.budget() - s.lam * c.w()
            + (theta + if c.w0 >= 6 { 2 * beta } else { 3 * beta }) * s.h;
        Self {
            local,
            tail,
            threshold,
        }
    }
}
#[derive(Default)]
struct Run {
    cnt: [u64; 8],
    stats: [u64; 8],
}
fn prescreen(s: &Front, batch: &mut Run) {
    let c = s.c;
    let k = c.k as usize;
    let mut light = 0;
    let mut all = 0;
    let mut zero = 0;
    let mut low = INF;
    let mut low2 = INF;
    for i in 0..k {
        let v = s.v[i];
        if v < low {
            low2 = low;
            low = v;
        } else {
            low2 = min(low2, v);
        }
        if v == 0 {
            zero += s.f[i];
        }
        if s.d[i] == 0 {
            light += s.f[i];
        } else {
            all += s.f[i];
        }
    }
    if 2 * c.a + low + low2 < c.g || (c.g >= 2 * c.a && zero > s.m) {
        return;
    }
    if s.ell
        <= (if c.w0 >= 10 {
            4
        } else if c.w0 >= 6 {
            3
        } else {
            2
        })
        && all < s.m
    {
        return;
    }
    batch.cnt[3] += 1;
    // Subsets of pivot supports give independent-set obstructions inside
    // proper subsystems. In particular any two pivots host <=d_i+d_j doubles.
    let h = s.h;
    let m = s.m;
    for i in 0..k {
        let mut sum = 0;
        for j in 0..k {
            if i == j {
                continue;
            }
            let common = 2 * c.a + s.v[i] + s.v[j] - c.g;
            if s.f[i] + s.f[j] - m > common {
                return;
            }
            if s.f[i] + s.f[j] - m - h > s.d[i] + s.d[j] {
                return;
            }
            if s.d[i] + s.d[j] > 0 {
                sum += min(s.d[i] + s.d[j], min(common, s.f[j]));
            }
        }
        if s.f[i] > sum + h {
            return;
        }
    }
    if light > 0 {
        let mut slots = 0;
        for i in s.ell as usize..k {
            let mut hi = s.d[i];
            if marked_limit(c, s.ell) >= c.w0 {
                while hi < s.f[i] {
                    let z = hi + 1;
                    if z + b(z) - tur(z, c.k) < max(c.w0, c.w() * (z - s.d[i] - 1)) {
                        break;
                    }
                    hi = z;
                }
            }
            if hi < 2 * s.f[i] - all - h {
                return;
            }
            slots += min(s.f[i], hi);
        }
        if slots < light - if c.w0 >= 6 { 2 * h } else { 3 * h } {
            return;
        }
    }
    batch.cnt[4] += 1;
    if !final_cut(s, batch) {
        return;
    }
    panic!("Unresolved pivot parameters {:?} {:?} {:?}", s.c, s.d, s.v);
}
fn search(
    s: &mut Front,
    ps: &[Prices],
    current: &mut [Vec<Cost>],
    batch: &mut Run,
    i: usize,
    a: usize,
) {
    let k = s.c.k as usize;
    if k == i {
        assert_eq!(a, 0);
        batch.cnt[2] += 1;
        prescreen(s, batch);
        return;
    }
    let need = (s.c.k + s.c.x) as usize;
    let mut j = i + 1;
    while j < k && s.d[j] == s.d[i] {
        j += 1;
    }
    let high = min(a / (j - i), s.rows[i].len() - 1);
    let lower = if i > 0 && s.d[i - 1] == s.d[i] {
        s.v[i - 1] as usize
    } else {
        0
    };
    'branch: for v in max(lower, if i + 1 == k { a } else { 0 })..=high {
        for (t, p) in ps.iter().enumerate() {
            let x = merge(&current[i][t], &p.local[i][v], need);
            let y = &p.tail[i + 1][a - v];
            if !(0..=need).any(|j| x[j] + y[need - j] <= p.threshold) {
                continue 'branch;
            }
            current[i + 1][t] = x;
        }
        s.v[i] = v as I;
        s.f[i] = s.d[i] + 1 + s.c.a + v as I;
        search(s, ps, current, batch, i + 1, a - v);
    }
}
fn handle(
    c: Case,
    d: &[I],
    lam: I,
    h: I,
    m: I,
    fuel: I,
    batch: &mut Run,
    trips: &mut Trips,
    book: &mut Book,
) {
    let k = c.k as usize;
    let ell = d.iter().take_while(|&&u| u == 0).count() as I;
    if d[k - 1] + 1 + c.a > m {
        return;
    }
    if c.x >= 0 && h == 0 {
        let a = d[k - 2] + 1;
        if (a + 1) * (a + sq(c.w() + (a - 1) * (a - 1)) + 2) < c.w() {
            return;
        }
    }
    if c.budget() < (c.w() - d[k - 1]) * lam {
        return;
    }
    batch.cnt[0] += 1;
    let mut s = Front {
        c,
        d: d.to_vec(),
        v: vec![0; k],
        f: vec![0; k],
        lam,
        h,
        m,
        fuel,
        ell,
        rows: vec![],
    };
    for i in 0..k {
        let tbl = if i > 0 && d[i] == d[i - 1] {
            s.rows[i - 1].clone()
        } else {
            row(&s, i, trips, book)
        };
        if tbl.is_empty() {
            return;
        }
        s.rows.push(tbl);
    }
    let mut ps = vec![];
    for &(t, y, z) in &[
        (0, 0, 0),
        (5, 0, 0),
        (13, 0, 0),
        (2, 4, 0),
        (0, 10, 0),
        (9, 3, 0),
        (24, 0, 0),
        (0, 40, 0),
        (0, 0, 100),
        (7, 0, 12),
        (15, 3, 14),
    ] {
        if (ell == 0 && y != 0) || (h == 0 && t > 0) {
            continue;
        }
        if z > 0 && c.w0 < 8 {
            continue;
        }
        let p = Prices::new(&s, t, y, z);
        if p.tail[0][lam as usize][(c.k + c.x) as usize] > p.threshold {
            return;
        }
        ps.push(p);
    }
    batch.cnt[1] += 1;
    let mut current = vec![vec![[INF; L]; ps.len()]; k + 1];
    for a in &mut current[0] {
        a[0] = 0;
    }
    search(&mut s, &ps, &mut current, batch, 0, lam as usize);
}

fn required(c: Case, h: I, z: I) -> I {
    if z <= 0 {
        return 0;
    }
    let w = c.w();
    let r = c.r;
    let n = h * r + z;
    let cap = b(n) - w * tur(n, r);
    let need = tur(n, h) - cap;
    if h == 1 {
        return max(need, w * z);
    }
    let base = max(0, max(need, min(need + n / h - 1, w * z)));
    for a in base..w * z {
        let d = 2 * (cap + a - h * b(r)) - (2 * r - 1) * z;
        let gap = w * z - a;
        if d < 2 * gap {
            continue;
        }

        if r >= 24 && 1000 * d <= 128 * r * r {
            continue;
        }
        let q = r - (d - 2 * gap) / (2 * w);
        if q <= 0 || 100 * d > 33 * q * q {
            return a;
        }
        let q2 = (q * q) as i64;
        let t = d as i64;
        if 420 * t * q2 * q2 + 1650 * t * t * q2 + 11000 * t * t * t >= 8000 * q2 * q2 * gap as i64
        {
            return a;
        }
    }
    max(w * z, base)
}
fn qlist(c: Case, d: I, j: I) -> I {
    max(
        0,
        up(
            max(if j > d { c.w0 } else { 0 }, c.w() * (j - d - 1)) - b(j),
            j,
        ),
    )
}
fn load_cap(c: Case, d: I, f: I, h: I, tag: I) -> I {
    if f <= d {
        return 0;
    }
    let m = if tag == 0 { 0 } else { min(h, f - d) };
    let room = |q| {
        if tag == 2 && d == 0 {
            q - 1 - q / 3
        } else {
            q - 1
        }
    };
    let mut cap = 0;
    for t in 0..=m {
        let part = (1..=t)
            .map(|a| up(10000, room(qlist(c, d, d + a))))
            .sum::<I>();
        cap = max(cap, part);
        for j in 1..=f - d - t {
            for u in qlist(c, d, d + j)..=c.w() - d {
                let mut num = 10000 * j;
                for a in 1..=t {
                    let r = d + j + a;
                    let total = max(c.w0, c.w() * (r - d - 1)) - b(r);
                    let q = max(qlist(c, d, d + a), up(total - (d + j) * u, a));
                    num += min(10000, up(10000 * u, room(q)));
                }
                cap = max(cap, up(num, u));
            }
        }
    }
    cap
}

thread_local! {
 static LOADS:RefCell<HashMap<(I,I,I,I,I,I),I>>=RefCell::new(HashMap::new());
}
fn repair_limits(s: &Front) -> [I; L] {
    let c = s.c;
    let ell = s.ell as usize;
    let mut result = [-1; L];
    if c.w0 < 6 {
        return result;
    }
    let mut base = 0;
    for i in 0..c.k as usize - 1 {
        if s.d[i] > 1 {
            break;
        }
        base += max(0, s.f[i] - s.d[i]) * s.f[i];
        let j = i + 1;
        if j < ell {
            continue;
        }
        let tag = if j == ell {
            1
        } else if j == ell + 1 {
            2
        } else {
            0
        };
        let fee = if j == ell { 2 } else { 1 };
        let bad = if j > 2 || (j > 1 && tag == 0) {
            s.h / fee
        } else {
            0
        };
        let h = c.k - j as I;
        let mut ans = INF;
        let mut block = s.f[..j].to_vec();
        block.sort_unstable();
        let save = block.iter().take(if tag == 0 { 2 } else { 3 }).sum::<I>();
        for loss in (0..=bad).rev() {
            let at = c.x + j as I - loss;
            let gap = required(c, h, at) - base + loss * save;
            if gap <= 0 {
                ans = -1;
                break;
            }
            let mut val = 1;
            LOADS.with(|cell| {
                let mut cache = cell.borrow_mut();
                for z in 0..j {
                    let t = if j == 1 { 0 } else { tag };
                    let key = (c.r, c.w0, s.d[z], s.f[z], s.h - fee * loss, t);
                    val = max(
                        val,
                        *cache
                            .entry(key)
                            .or_insert_with(|| load_cap(c, s.d[z], s.f[z], s.h - fee * loss, t)),
                    );
                }
            });
            if val > 20000 {
                ans = -1;
                break;
            }
            ans = min(ans, (10000 * gap - 1) / val);
        }
        result[j] = ans;
    }
    result
}

// Sufficient contradiction with one exceptional index. No classification
// of the remaining assignment sizes is required outside that index.
fn one_row(s: &Front, t: &[Offer], e: usize) -> bool {
    let c = s.c;
    let k = c.k as usize;
    let w = c.w();
    let d = s.d[e];
    let a = t[e];
    let mut offset = max(a.z, a.c - a.h) - d - 1;
    if offset < 0 || d == 0 {
        return false;
    }
    let mut th = [-1; L];
    let mut cap = [0; L];
    let mut slots = 0;
    let mut rmax = 0;
    let mut stars = 0;
    let mut unresolved = 0;
    for i in 0..k {
        if i == e {
            continue;
        }
        let g = min(
            s.f[i] - t[i].c,
            min(2 * c.a + s.v[i] + s.v[e] - c.g, d + s.d[i]),
        );
        cap[i] = min(
            g,
            if s.d[i] == 0 {
                a.z
            } else {
                a.c - a.z - I::from(a.h > 0)
            },
        );
        if cap[i] == 0 {
            continue;
        }
        let n = t[i].c;
        let u = s.d[i] + 1 - n;
        let mut q = -1;
        if u >= 0 {
            q = (w - 1 - t[i].p - b(n) + tur(n + 2 + 2 * u, c.k)).div_euclid(u + 1) - s.d[i] - 3;
        }
        if q < 0 || (2 * u + 1 >= w && u > 0) {
            let p = min(1 + sq(1 + d * s.d[i]), min(w - d - 1, w - s.d[i] - 1));
            unresolved += cap[i] * p + cap[i] * cap[i] / 4;
        } else if n == 0 && s.d[i] == 0 && q >= 3 && c.w0 >= 5 {
            stars += 1;
            th[i] = 3;
        } else {
            th[i] = q;
            slots += u;
            rmax = max(rmax, 2 * u + 1);
        }
        for j in 0..i {
            if cap[j] == 0 {
                continue;
            }
            if (th[i] + 1) * (th[j] + 1) > w + s.d[i] * s.d[j] {
                continue;
            }
            if s.d[i] == 0 && th[i] >= 3 && th[j] >= 2 {
                continue;
            }
            if s.d[j] == 0 && th[j] >= 3 && th[i] >= 2 {
                continue;
            }
            unresolved += cap[i] * cap[j];
        }
    }
    offset -= slots;
    if offset < 0 {
        return false;
    }
    // All retained light labels are stars. The other, unresolved pairs
    // are included in the possible missing pairs among their leaves.
    for keep in (0..=stars).rev() {
        let rem = offset - (stars - keep);
        if rem < 0 {
            break;
        }
        let mut ok = true;
        for j in 0..=slots {
            let m = rmax * j + unresolved;
            let upper = if keep == 0 {
                m
            } else if c.w0 >= 10 {
                m + keep
            } else if c.w0 >= 8 {
                m + 2 * keep
            } else {
                m + b(keep) + keep * ((c.w0 + m) / (c.w0 - 4))
            };
            if upper >= max(c.w0, w * (rem + j)) {
                ok = false;
                break;
            }
        }
        if ok {
            return true;
        }
    }
    false
}

// For near-full partners, retain the information that a large
// single-label star can only be centered at a double of that type.
fn center_test(s: &Front, t: &[Offer], e: usize) -> bool {
    let c = s.c;
    let k = c.k as usize;
    let ell = s.ell as usize;
    let w = c.w();
    let d = s.d[e];
    let a = t[e];
    let keep = max(0, a.c - a.z - a.h);
    let offset = keep + a.z - d - 1;
    if offset < 0 || d == 0 || w < 23 || c.w0 < 5 || t[..ell].iter().any(|v| v.c > 0) {
        return false;
    }
    let mut th = [-1; L];
    let mut cap = [0; L];
    let mut idx = [L; L];
    let mut off = 0;
    let mut stars = 0;
    for i in 0..k {
        if i == e {
            continue;
        }
        let g = min(
            s.f[i] - t[i].c,
            min(2 * c.a + s.v[i] + s.v[e] - c.g, d + s.d[i]),
        );
        cap[i] = min(g, if i < ell { a.z } else { keep });
        if cap[i] == 0 {
            continue;
        }
        if i < ell {
            stars += 1;
            continue;
        }
        let n = t[i].c;
        let u = s.d[i] + 1 - n;
        if !(0..=1).contains(&u) {
            return false;
        }
        th[i] = (w - 1 - t[i].p - b(n) + tur(n + 2 + 2 * u, c.k)).div_euclid(u + 1) - s.d[i] - 3;
        if th[i] < 1 {
            return false;
        }
        if u == 1 {
            idx[off] = i;
            off += 1;
        }
    }
    if off as I > offset {
        return false;
    }
    for pat in 0..(1usize << off) {
        let mut limits = cap;
        let removed = pat.count_ones() as I;
        if removed > keep {
            continue;
        }
        let size = c.r + offset - removed;
        let mut other = 0;
        let mut lower = max(c.w0, w * (size - c.r));
        for j in 0..off {
            let i = idx[j];
            if pat & (1 << j) != 0 {
                limits[i] -= 1;
                let p = min(1 + sq(1 + d * s.d[i]), min(w - d - 1, w - s.d[i] - 1));
                lower = max(lower, w * (size + 1 - c.r) - size + (w - d - p));
            } else {
                other += max(3, limits[i]);
            }
        }
        let ordinary = keep - removed;
        if limits[ell..k].iter().sum::<I>() < ordinary {
            continue;
        }
        let mut scarce = 0;
        for i in ell..k {
            if limits[i] == 0 {
                continue;
            }
            if th[i] == 1 {
                scarce += limits[i];
            }
            let mut partners = 0;
            for j in ell..i {
                if (th[i] + 1) * (th[j] + 1) <= w + s.d[i] * s.d[j] {
                    partners += limits[j];
                }
            }
            other += (0..=min(limits[i], ordinary))
                .map(|x| x * min(partners, ordinary - x))
                .max()
                .unwrap();
        }
        scarce = min(scarce, ordinary);
        let mut wide = 0;
        if scarce > 0 {
            for &g in &limits[..ell] {
                if g > 0 {
                    wide += max(g, scarce);
                }
            }
        }
        let m = other + wide;
        let extra = if c.w0 >= 10 {
            stars
        } else if c.w0 >= 8 {
            2 * stars
        } else {
            b(stars) + stars * ((c.w0 + m) / (c.w0 - 4))
        };
        if m + extra >= lower {
            return false;
        }
    }
    true
}

// Allow more deletions to increase the matching threshold at a partner.
// Only doubles from that partner group need to be deleted.
fn extra_match(s: &Front, t: &[Offer], e: usize) -> bool {
    let c = s.c;
    let k = c.k as usize;
    let ell = s.ell as usize;
    let w = c.w();
    let d = s.d[e];
    let a = t[e];
    let keep = max(0, a.c - a.z - a.h);
    let offset = keep + a.z - d - 1;
    if a.c <= d || d == 0 || w < 23 || c.w0 < 5 {
        return false;
    }
    let mut th = [-1; L];
    let mut cap = [0; L];
    let mut stars = 0;
    let mut order = Vec::new();
    for i in 0..k {
        if i == e {
            continue;
        }
        let g = min(
            s.f[i] - t[i].c,
            min(2 * c.a + s.v[i] + s.v[e] - c.g, d + s.d[i]),
        );
        cap[i] = min(g, if i < ell { a.z } else { keep });
        if cap[i] == 0 {
            continue;
        }
        if i < ell {
            stars += 1;
            continue;
        }
        order.push(i);
    }
    let mut opts = Vec::new();
    let goal = max(c.w0, w * (a.c - d - 1));
    let mut max_slots = keep;
    while max_slots > offset && goal - b(a.c) + b(a.z + keep - max_slots) <= a.p {
        max_slots -= 1;
    }
    if max_slots < 0 {
        return false;
    }
    let mut room = max_slots;
    for &i in &order {
        let n = t[i].c;
        let v = s.d[i];
        let mut variants = Vec::new();
        let mut prev = 0;
        for u in 0..=min(cap[i], max_slots) {
            let z = u + 1;
            let floor = max(
                w * (n + 2 * z - 1 - v),
                if n + 2 * z > v { c.w0 } else { 0 },
            );
            let full = min(
                t[i].p + b(n + 2 * z) - tur(n + 2 * z, c.k),
                t[i].wt + b(n + 2 * z) - b(n) - tur(2 * z, c.k),
            );
            let q = (floor - 1 - full).div_euclid(z) - (w - v);
            let q = if u == cap[i] { w } else { q };
            if q > prev {
                variants.push((u, q));
                prev = q;
            }
        }
        if variants.is_empty() {
            return false;
        }
        room -= variants[0].0;
        if room < 0 {
            return false;
        }
        opts.push(variants);
    }
    // In any combination with the given slot counts, try all possible
    // numbers of removed centers, counting the remaining unlabeled pairs.
    let mut ind = [0; L];
    loop {
        let mut units = 0;
        let mut max_charge = 0;
        let mut less = 0;
        let mut scarce = 0;
        let mut pmax = 0;
        for (j, &i) in order.iter().enumerate() {
            let (u, q) = opts[j][ind[j]];
            units += u;
            th[i] = q;
            if u > 0 {
                max_charge = max(max_charge, max(2 * u + 1, cap[i]));
                pmax = max(
                    pmax,
                    min(1 + sq(1 + d * s.d[i]), min(w - d - 1, w - s.d[i] - 1)),
                );
            }
            if q < 4 {
                less += cap[i];
            }
            if q < 2 {
                scarce += cap[i];
            }
        }
        if units <= max_slots {
            let mut pass = true;
            for removed in (0..=min(units, keep)).rev() {
                let size = c.r + offset - removed;
                let mut lower = if size >= c.r {
                    max(c.w0, w * (size - c.r))
                } else {
                    0
                };
                // Restore all assignments or just the deleted doubles.
                lower = max(lower, goal - b(a.c) + b(a.z + keep - removed) - a.p);
                if removed > 0 && offset >= 0 {
                    lower = max(
                        lower,
                        max(c.w0, w * offset) - b(a.z + keep) + b(a.z + keep - removed)
                            - removed * pmax,
                    );
                    lower = max(lower, w * (size + 1 - c.r) - size + (w - d - pmax));
                }
                let ordinary = keep - removed;
                let mut other = max_charge * (units - removed);
                for &i in &order {
                    let mut partners = 0;
                    for &j in &order {
                        if j < i && (th[i] + 1) * (th[j] + 1) <= w + s.d[i] * s.d[j] {
                            partners += cap[j];
                        }
                    }
                    if partners > 0 {
                        other += (0..=min(cap[i], ordinary))
                            .map(|x| x * min(partners, ordinary - x))
                            .max()
                            .unwrap();
                    }
                }
                if scarce > 0 && ordinary > 0 {
                    for &g in &cap[..ell] {
                        if g > 0 {
                            other += max(g, min(scarce, ordinary));
                        }
                    }
                }
                let mut extra = if c.w0 >= 10 {
                    stars
                } else if c.w0 >= 8 {
                    2 * stars
                } else {
                    b(stars) + stars * ((c.w0 + other) / (c.w0 - 4))
                };
                if other == 0 && (less == 0 || ordinary == 0) && c.w0 >= 7 && stars <= 4 {
                    extra = min(extra, if stars == 4 { 10 } else { 2 * stars });
                }
                if other + extra >= lower {
                    pass = false;
                    break;
                }
            }
            if pass {
                return true;
            }
        }
        let mut j = 0;
        while j < order.len() && ind[j] + 1 == opts[j].len() {
            ind[j] = 0;
            j += 1;
        }
        if j == order.len() {
            break;
        }
        ind[j] += 1;
    }
    false
}

fn quote(c: Case, d: I, v: I, z: I, u: I, t: I) -> [I; 3] {
    let w = c.w();
    let mut res = [INF; 3];
    for p in 0..w - d {
        let q0 = max(p, if z == 0 { c.w0 } else { 0 });
        // For each pair of miss counts the charge is bounded below
        // both with all private points and after protecting one point.
        if p > 1 && (p - 1) * (p - 1) > 1 + d * z {
            break;
        }
        for q in q0..w - z {
            if p + q > w || (p - 1) * (q - 1) > 1 + d * z || (z == 0 && p > 0 && q > w - c.w0) {
                break;
            }
            let low = max(0, w - d - z - c.a - p - q);
            let gap = max(0, max(v - low, w - z + c.g - 2 * c.a - u - q - low));
            for a in 0..2 {
                let rate = 100 * low + 100 * min(t, max(0, q - a as I)) * gap / t;
                res[a] = min(res[a], rate);
            }
            res[2] = min(res[2], 100 * low);
        }
    }
    res
}
thread_local! {
 static QUOTES:RefCell<HashMap<[I;9],[I;3]>>=RefCell::new(HashMap::new());
}
fn prices(s: &Front, t: &[Offer], budget: I) -> bool {
    let c = s.c;
    let w = c.w();
    let k = c.k as usize;
    let ell = s.ell as usize;
    let mut use1 = [false; L];
    let mut reserve = [0; L];
    let mut result = [0; 4];
    for i in 0..k {
        if t[i].c > s.d[i] {
            use1[i] = true;
            reserve[i] = max(0, w - s.d[i] + c.g - 2 * c.a - s.v[i] - t[i].rank);
        }
    }
    let mut sums = [INF; 4];
    let mut counts = [0; 4];
    for i in 0..k {
        let g = t[i];
        let d = s.d[i];
        let mut own = [100 * g.fee; 4];
        if i >= ell {
            let mut required = 0;
            let mut allowed = 0;
            for part in [0, 1] {
                let need = if part == 0 {
                    g.z
                } else {
                    max(0, g.c - g.z - g.h)
                };
                let mut offers = [[(0, 0); L]; 4];
                let mut q = 0;
                let mut force = 0;
                let mut available = 0;
                for j in 0..k {
                    if (part == 0) != (j < ell) || i == j {
                        continue;
                    }
                    let n = max(0, s.f[i] + s.f[j] - s.m - s.h);
                    let lo = if j < ell {
                        n
                    } else {
                        max(0, n - t[j].c + t[j].z + I::from(t[j].h > 0))
                    };
                    let slots = s.f[j] - t[j].c;
                    let cap = min(slots, min(d + s.d[j], 2 * c.a + s.v[i] + s.v[j] - c.g));
                    if lo > cap {
                        return false;
                    }
                    force += lo;
                    available += cap;
                    if cap == 0 || (lo == 0 && need == 0) {
                        continue;
                    }
                    let key = [w, c.a, c.g, c.w0, d, s.v[i], s.d[j], s.v[j], slots];
                    let bids = QUOTES.with(|map| {
                        *map.borrow_mut()
                            .entry(key)
                            .or_insert_with(|| quote(c, d, s.v[i], s.d[j], s.v[j], slots))
                    });
                    let vals = [
                        bids[0],
                        bids[usize::from(use1[j])],
                        bids[if use1[j] { 2 } else { 0 }],
                        bids[if j < ell { 0 } else { 2 }],
                    ];
                    for a in 0..4 {
                        own[a] += lo * vals[a];
                        offers[a][q] = (vals[a], cap - lo);
                    }
                    q += 1;
                }
                if available < need || (part == 0 && force > need) {
                    return false;
                }
                if part == 1 {
                    required = force;
                    allowed = available;
                }
                for a in 0..4 {
                    let mut left = need - force;
                    if left <= 0 {
                        continue;
                    }
                    offers[a][..q].sort_unstable();
                    for &(val, slots) in &offers[a][..q] {
                        let u = min(slots, left);
                        own[a] += u * val;
                        left -= u;
                        if left == 0 {
                            break;
                        }
                    }
                }
            }
            if required > g.c - g.z - I::from(g.h > 0) || allowed < g.c - g.z - g.h {
                return false;
            }
        }
        own[0] = max(own[0], 100 * g.vis);
        own[1] = max(own[1], 100 * max(g.vis, reserve[i]));
        own[2] = max(own[2], 100 * g.pay);
        own[3] = max(own[3], 100 * if d == 0 { g.vis } else { g.pay });
        for a in 0..4 {
            result[a] += own[a];
            if result[a] > 100 * budget {
                return false;
            }
            sums[a] = min(sums[a], own[a]);
            counts[a] += 1;
        }
    }
    true
}

struct Trace<'a> {
    s: &'a Front,
    lists: Vec<Vec<Offer>>,
    order: Vec<usize>,
    budget: I,
    light: I,
    low: I,
    transfer: bool,
    rep: [I; L],
    suffix: Vec<Vec<[I; 5]>>,
    hist: [u64; 8],
    t: [Offer; L],
}
impl Trace<'_> {
    fn end(&mut self, marks: I) -> bool {
        let s = self.s;
        let c = s.c;
        let k = c.k as usize;
        let ell = s.ell as usize;
        let t = &self.t;
        self.hist[0] += 1;
        let mut usec = 0;
        for i in (0..k).rev() {
            usec += t[i].pay;
            if self.budget - usec <= self.rep[i] {
                return false;
            }
            if i >= ell && marks - t[i].z > s.m - s.f[i] {
                return false;
            }
        }
        let mut lightcount = 0;
        for i in 0..ell {
            lightcount += t[i].c;
        }
        if c.w0 >= 6 && marks < self.light - 2 * s.h + max(0, 2 * lightcount - s.h) {
            return false;
        }
        if c.g >= 2 * c.a {
            let forced = (0..ell).filter(|&i| s.v[i] == 0).map(|i| s.f[i]).sum::<I>();
            let consumed = (ell..k).filter(|&i| s.v[i] == 0 && t[i].h > 0).count() as I;
            if forced > marks + s.h - consumed {
                return false;
            }
        }
        self.hist[1] += 1;
        if !can_distribute(s, t) {
            return false;
        }
        for e in (ell..k).rev() {
            if one_row(s, t, e) {
                return false;
            }
        }
        self.hist[2] += 1;
        for e in (ell..k).rev() {
            if extra_match(s, t, e) {
                return false;
            }
        }
        self.hist[3] += 1;
        let mut updated = self.t;
        if !detailed_groups(s, &mut updated) {
            return false;
        }
        for e in (ell..k).rev() {
            if one_row(s, &updated, e) {
                return false;
            }
        }
        self.hist[4] += 1;
        for e in (ell..k).rev() {
            if extra_match(s, &updated, e) {
                return false;
            }
        }
        self.hist[5] += 1;
        for e in (ell..k).rev() {
            if center_test(s, &updated, e) {
                return false;
            }
        }
        self.hist[6] += 1;
        if !shifted_cover(s, &updated, self.budget)
            || !simultaneous(s, &updated)
            || !prices(s, t, self.budget)
            || !exact_test(s, &updated, self.budget)
        {
            return false;
        }
        self.hist[7] += 1;
        true
    }
    fn visit(&mut self, i: usize, n: I, h: I, z: I, a: I, b: I, allow: I) -> bool {
        let s = self.s;
        if i == self.order.len() {
            return n == 0 && h == 0 && z >= self.low && self.end(z);
        }
        let j = self.order[i];
        let stride = (s.h + 1) as usize;
        for p in 0..self.lists[j].len() {
            let u = self.lists[j][p];
            let f = n - u.c;
            let g = h - u.h;
            let l = z + u.z;
            if f < 0 || g < 0 || l > self.light {
                continue;
            }
            let [minpay, mintr, zlo, zhi, cb] =
                self.suffix[i + 1][f as usize * stride + g as usize];
            let a1 = a - u.pay;
            let b1 = b - u.tr;
            if cb + u.bal > allow
                || a1 < minpay
                || (self.transfer && b1 < mintr)
                || zlo + l > self.light
                || zhi + l < self.low
            {
                continue;
            }
            self.t[j] = u;
            if self.visit(i + 1, f, g, l, a1, b1, allow - u.bal) {
                return true;
            }
        }
        false
    }
}
fn traces(
    s: &Front,
    batch: &mut Run,
    lists: Vec<Vec<Offer>>,
    light: I,
    zmin: I,
    budget: I,
    transfer: bool,
) -> bool {
    let k = s.c.k as usize;
    let mut order = (0..k).collect::<Vec<_>>();
    order.sort_unstable_by_key(|&i| lists[i].len());
    let stride = (s.h + 1) as usize;
    let mut suffix = vec![vec![[INF, INF, INF, -INF, INF]; (s.m + 1) as usize * stride]; k + 1];
    suffix[k][0] = [0; 5];
    for pos in (0..k).rev() {
        let row = &lists[order[pos]];
        for t in row {
            for i in 0..=s.m - t.c {
                for j in 0..=s.h - t.h {
                    let [a, b, l, z, m] = suffix[pos + 1][i as usize * stride + j as usize];
                    if a > budget {
                        continue;
                    }
                    let x = &mut suffix[pos][(i + t.c) as usize * stride + (j + t.h) as usize];
                    x[0] = min(x[0], a + t.pay);
                    x[1] = min(x[1], b + t.tr);
                    x[2] = min(x[2], l + t.z);
                    x[3] = max(x[3], z + t.z);
                    x[4] = min(x[4], m + t.bal);
                }
            }
        }
    }
    let [a, b, l, z, q] = suffix[0][(s.m + 1) as usize * stride - 1];
    if q > light_total(s) || a > budget || (transfer && b > budget) || l > light || z < zmin {
        return false;
    }
    let rep = repair_limits(s);
    if *rep.iter().max().unwrap() >= budget {
        return false;
    }
    let mut tr = Trace {
        s,
        lists,
        order,
        budget,
        low: zmin,
        light,
        transfer,
        rep,
        suffix,
        hist: [0; 8],
        t: [Offer::default(); L],
    };
    let ok = tr.visit(0, s.m, s.h, 0, budget, budget, light_total(s));
    for i in 0..8 {
        batch.stats[i] += tr.hist[i];
    }
    ok
}

thread_local! {
 static MANY:RefCell<HashMap<Vec<I>,Vec<I>>>=RefCell::new(HashMap::new());
}
// Matching polynomial at 5 lists with a common cut bound.
fn quint_order(x: &[I; 5], g: I) -> (I, I) {
    let [a, b, c, d, e] = *x;
    let t = a * b * c + d * (a * b + a * c + b * c);
    let u = a * b * c * d - g * (a * b + a * c + a * d + b * c + b * d + c * d) + 3 * g * g;
    (u, e * u - g * t + 3 * g * g * (a + b + c + d))
}
fn five_cost(c: Case, ds: &[I]) -> Vec<I> {
    let d = ds[0];
    let w = c.w();
    let g = w + ds[4] * max(d, ds[3]);
    let top = multi_cap(w, d, &ds[1..], 5);
    let mut out = vec![INF; top as usize + 1];
    for p in (if d == 0 { c.w0 } else { 0 })..=top {
        let mut x = [p; 5];
        for j in 1..5 {
            if ds[j] == 0 {
                x[j] = max(x[j], c.w0);
            }
        }
        x.sort_unstable();
        let [a, b, z, _, _] = x;
        let (m, n) = quint_order(&x, g);
        if a * b <= g || a * b * z <= g * (a + b + z) || m <= 0 {
            out[p as usize] = 0;
            continue;
        }
        if n > 0 {
            continue;
        }
        // Concentrate increases in the largest entries first.
        'add: for j in (1..5).rev() {
            while x[j] < w - 1 {
                x[j] += 1;
                if quint_order(&x, g).1 > 0 {
                    x[j] -= 1;
                    break 'add;
                }
            }
        }
        out[p as usize] = 100 * max(0, 4 * w - c.a - ds.iter().sum::<I>() - x.iter().sum::<I>());
    }
    while out.last() == Some(&INF) {
        out.pop();
    }
    out
}
fn large_list(c: Case, def: &[I], mult: I) -> Vec<I> {
    if def.len() == 5 {
        return five_cost(c, def);
    }
    let w = c.w();
    let d = def[0];
    let (a, g) = (def[1], def[2]);
    let mut res = vec![INF; (w - d) as usize];
    if d > 0 {
        res[0] = 0;
    }
    let lower = |b: I| if b == 0 { c.w0 } else { 0 };
    let bound = |x: I, y: I, u: I, v: I| max(0, x * y - min(w, x + y) - u * v);
    for p in max(1, lower(d))..w - d {
        for q in max(p, lower(a))..w {
            let pq = bound(p, q, d, a);
            for u in max(p, lower(g))..w {
                let pu = bound(p, u, d, g);
                let qu = bound(q, u, a, g);
                if def.len() == 3 {
                    if pq * pu <= p * p * (q * u - qu)
                        || pq * qu <= q * q * (p * u - pu)
                        || pu * qu <= u * u * (p * q - pq)
                    {
                        res[p as usize] =
                            min(res[p as usize], max(0, 2 * w - c.a - d - a - g - p - q - u));
                    }
                    continue;
                }
                let l = def[3];
                for x in max(p, lower(l))..w {
                    let px = bound(p, x, d, l);
                    let qx = bound(q, x, a, l);
                    let ux = bound(u, x, g, l);
                    if min(min(pq, pu), min(min(px, qu), min(qx, ux))) > 0 {
                        let a = p * q - pq;
                        let b = p * u - pu;
                        let e = p * x - px;
                        let f = q * u - qu;
                        let h = q * x - qx;
                        let j = u * x - ux;
                        let m = min(min(a, b), min(min(e, f), min(h, j)));
                        if p * q * u * x + a * j + b * h + e * f + m * m
                            > a * u * x + b * q * x + e * q * u + f * p * x + h * p * u + j * p * q
                        {
                            continue;
                        }
                    }
                    if pq * ux + pu * qx + qu * px <= 2 * p * q * u * x {
                        res[p as usize] = min(
                            res[p as usize],
                            max(0, 3 * w - c.a - d - a - g - l - p - q - u - x),
                        );
                    }
                }
            }
        }
    }
    for a in &mut res {
        *a = min(INF, (*a) * mult);
    }
    while res.last() == Some(&INF) {
        res.pop();
    }
    res
}
fn group_price(c: Case, d: I, other: &[I], h: I) -> Vec<I> {
    let w = c.w();
    let n = other.len();
    if h > 3 {
        let top = multi_cap(w, d, other, h + 2);
        if top < 0 || (d == 0 && top < c.w0) {
            return vec![];
        }
        let mut out = vec![0; top as usize + 1];
        if d == 0 {
            for p in 0..min(c.w0, top + 1) {
                out[p as usize] = INF;
            }
        }
        return out;
    }
    let mut key = vec![d];
    key.extend_from_slice(&other[n - (h + 1) as usize..]);
    MANY.with(|holder| {
        let mut cache = holder.borrow_mut();
        cache
            .entry(key.clone())
            .or_insert_with(|| large_list(c, &key, 100))
            .clone()
    })
}
fn transfer_quote(s: &Front, j: usize, slot: I, src: usize, p: I, hold: I) -> I {
    let c = s.c;
    let w = c.w();
    let b = s.d[j];
    let d = s.d[src];
    let mut best = INF;
    for q in max(p, if b > 0 { 0 } else { c.w0 })..w - b {
        if p + q > w || (p - 1) * (q - 1) > 1 + d * b || (b == 0 && p > 0 && q > w - c.w0) {
            break;
        }
        let base = max(0, w - d - b - c.a - p - q);
        let extra = max(
            0,
            max(s.v[src] - base, w - b + c.g - 2 * c.a - s.v[j] - q - base),
        );
        best = min(
            best,
            100 * base + 100 * min(slot, max(0, q - hold)) * extra / slot,
        );
    }
    best
}
fn actual_prefix(c: Case, d: I, v: I, keep: I, prices: &[Vec<I>], ceil_sum: I) -> I {
    let t = prices.len() as I;
    let w = c.w();
    let size = w - d;
    let room = size - c.x;
    let l = max(0, size + c.g - 2 * c.a);
    let req = max(c.w0, w * (t - d - 1));
    let mut caps = prices
        .iter()
        .map(|it| it.len() as I - 1)
        .collect::<Vec<_>>();
    caps.sort_unstable();
    let tot = caps.iter().sum::<I>();
    let least = max(if d == 0 { t * c.w0 } else { 0 }, req - b(t) + tur(t, c.k));
    let high = min(ceil_sum, tot);
    if least > high {
        return INF;
    }
    let mut lower = vec![0; high as usize + 1];
    for m in least..=high {
        let count = max(0, req - m);
        let e = b(t) - count;
        let mut bill = 0;
        if count > 0 {
            let peak = caps[t as usize - 1] + caps[t as usize - 2];
            bill = max(fractional_cost(t, count, l) - m, l - min(m, peak));
        }
        let colors = (1 + sq(1 + 8 * e)) / 2;
        bill = max(bill, (t - colors) * size - t * c.a + colors * c.x - m);
        if room > 0 {
            let cap = max(0, size - c.a - max(0, caps[0] + m - tot));
            let weight = (room + sq(room * room + 8 * room * cap * e)) / 2;
            bill = max(bill, t * (size - c.a) - m - weight);
        }
        lower[m as usize] = 100 * bill;
    }
    let mut best = (4 * w + 1) * 100;
    let high = high as usize;
    let mut cur = vec![INF; high + 1];
    let mut next = cur.clone();
    for b in 0..=if keep == 0 { 0 } else { 4 * w } {
        if b * 100 >= best {
            break;
        }
        cur.fill(INF);
        cur[0] = 0;
        let mut seen = 0;
        let mut charged = false;
        for row in prices {
            next.fill(INF);
            for (p, &fee) in row.iter().enumerate().take(high + 1) {
                let owe = if p > 0 && keep > 0 {
                    100 * (l - v - p as I - b / min(p as I, keep))
                } else {
                    0
                };
                let cost = max(fee, owe);
                charged |= owe > fee;
                if cost >= best {
                    continue;
                }
                for m in 0..=min(seen, high - p) {
                    next[m + p] = min(next[m + p], cur[m] + cost);
                }
            }
            std::mem::swap(&mut cur, &mut next);
            seen += row.len() - 1;
        }
        let mut bill = INF;
        for m in least as usize..=high {
            bill = min(bill, max(cur[m], lower[m]));
        }
        best = min(best, 100 * b + bill);
        if !charged {
            break;
        }
    }
    best
}

fn exact_row(s: &Front, t: &[Offer], i: usize, hold: I) -> I {
    let c = s.c;
    let k = c.k as usize;
    let w = c.w();
    let d = s.d[i];
    let u = t[i];
    if u.c == 0 {
        return 0;
    }
    let keep = if u.c > d { hold } else { 0 };
    let mut other = s.d.clone();
    other.remove(i);
    let ranks = ranked(w, d, &other, u.c);
    let mut base = [vec![INF; w as usize], vec![INF; w as usize]];
    for j in 0..k {
        if j == i {
            continue;
        }
        let slot = s.f[j] - t[j].c;
        if slot == 0 || c.g >= 2 * c.a + s.v[i] + s.v[j] {
            continue;
        }
        let held = if t[j].c > s.d[j] { hold } else { 0 };
        let y = usize::from(s.d[j] > 0);
        let maxp = min(1 + sq(1 + d * s.d[j]), min(w - d - 1, w - s.d[j] - 1));
        for p in 0..=if y == 0 { min(1, maxp) } else { maxp } {
            let cost = transfer_quote(s, j, slot, i, p, held);
            base[y][p as usize] = min(base[y][p as usize], cost);
        }
    }
    for row in &mut base {
        while row.last() == Some(&INF) {
            row.pop();
        }
    }
    if u.z > 0 && base[0].is_empty() {
        return INF;
    }
    let mut best = INF;
    parts(u.h, u.c - u.z, c.k - 2, &mut |arr| {
        let mut list = vec![base[0].clone(); u.z as usize];
        let mut paid = 0;
        for (j, &r) in arr.iter().enumerate() {
            if r == 0 {
                if d == 0 || base[1].is_empty() {
                    return;
                }
                list.push(base[1][..min(base[1].len(), ranks[j] as usize + 1)].to_vec());
            } else {
                let p = group_price(c, d, &other, r);
                if p.is_empty() {
                    return;
                }
                list.push(p);
            }
        }
        list.sort_unstable_by_key(|r| r.len());
        let mut amount = list.iter().map(|r| *r.iter().min().unwrap()).sum::<I>();
        for j in (d + 1..=u.c).rev() {
            if amount >= best {
                return;
            }
            let r = exact_prefix(c, d, s.v[i], keep, &list[..j as usize], u.p);
            amount = max(amount, r + paid);
            paid += list[j as usize - 1].iter().min().unwrap();
        }
        best = min(best, amount);
    });
    best
}
// Simultaneous matching numbers in all source rows.
// Label P pairs of doubles and triples and D pairs of doubles.
fn target_th(s: &Front, t: &[Offer], i: usize, u: I) -> I {
    let c = s.c;
    let w = c.w();
    let n = t[i].c;
    let d = s.d[i];
    if u >= s.f[i] - n {
        return w;
    }
    let z = u + 1;
    let low = max(
        w * (n + 2 * z - 1 - d),
        if n + 2 * z > d { c.w0 } else { 0 },
    );
    let high = min(
        t[i].p + b(n + 2 * z) - tur(n + 2 * z, c.k),
        t[i].wt + b(n + 2 * z) - b(n) - tur(2 * z, c.k),
    );
    (low - high - 1).div_euclid(z) - (w - d)
}
// The sum over source rows of the matching numbers of
// nonlight-labeled pairs cannot exceed this value.
fn nonlight(s: &Front, t: &[Offer]) -> I {
    let c = s.c;
    let w = c.w();
    let mut sum = 0;
    for i in s.ell as usize..c.k as usize {
        let goal = sq(w + s.d[i] * s.d[i]);
        let mut j = 0;
        while target_th(s, t, i, j) < goal {
            j += 1;
        }
        sum += j;
    }
    sum
}
fn support_bill(s: &Front, t: &[Offer], i: usize, maxu: usize, fees: &mut [I; 64]) {
    let c = s.c;
    let w = c.w();
    let z = t[i];
    let d = s.d[i];
    if z.c <= d {
        fees.fill(0);
        return;
    }
    let need = max(c.w0, w * (z.c - d - 1));
    let mut others = s.d.clone();
    others.remove(i);
    let cap = ranked(w, d, &others, z.c);
    let mut miss = [0; 64];
    let mut root = [0; 64];
    let mut tall = [0; 64];
    for m in 1..=min(c.k - 2, z.h) {
        tall[m as usize] = limit_support(c, d, &others, m);
    }
    parts(z.h, z.c - z.z, c.k - 2, &mut |arr| {
        let mut free = 0;
        let mut dbl = z.z;
        let mut easy = z.z;
        miss[..z.z as usize].fill(1);
        for (v, &h) in arr.iter().enumerate() {
            let j = (z.z as usize) + v;
            if h == 0 {
                miss[j] = cap[v];
                dbl += 1;
                easy += 1;
            } else if h == 1 {
                miss[j] = tall[1];
                if miss[j] < 0 {
                    return;
                }
                easy += 1;
            } else {
                let x = tall[h as usize];
                if x < 0 {
                    return;
                }
                free += x;
            }
        }
        free = min(z.p, free);
        let need_p = max(0, need - b(z.c) + tur(z.c, c.k) - free);
        let loose = free + b(z.c) - b(dbl);
        let mut basis = 0;
        for q in 0..easy as usize {
            root[q] = miss[q] + if q < dbl as usize { dbl - 1 } else { 0 };
            basis = max(basis, root[q]);
        }
        basis = max(basis, easy);
        miss[..easy as usize].sort_unstable_by_key(|x| -*x);
        for u in 0..=maxu {
            if fees[u] == 0 {
                continue;
            }
            // A bipartite cover of the P pairs.
            let mut covered = 0;
            for a in 0..=min(easy as usize, u) {
                let m = miss[..a].iter().sum::<I>()
                    + miss[a..easy as usize]
                        .iter()
                        .map(|&y| min(y, (u - a) as I))
                        .sum::<I>();
                covered = max(covered, m);
            }
            let mut light = max(0, need_p - covered);
            if light >= fees[u] {
                continue;
            }
            // A general matching for all labeled pairs.
            let v = u as I;
            let mut lack = INF;
            for a in 0..=v {
                let size = z.c - a;
                let after = if size > d {
                    max(c.w0, w * (size - d - 1))
                } else {
                    0
                };
                let cost = max(after, need - a * basis) - loose - (v - a) * (2 * v + 1);
                lack = min(lack, cost);
            }
            light = max(light, lack);
            fees[u] = min(fees[u], light);
        }
    });
}
fn simultaneous(s: &Front, t: &[Offer]) -> bool {
    let c = s.c;
    if c.w0 < 8 || c.w() < 23 {
        return true;
    }
    let lights = if c.w0 >= 10 { s.ell } else { 2 * s.ell };
    let upper = nonlight(s, t) as usize;
    if upper >= 64 {
        return true;
    }
    let mut table = [0; 64];
    for i in (0..c.k as usize).rev() {
        if t[i].c <= s.d[i] {
            continue;
        }
        let mut row = [INF; 64];
        support_bill(s, t, i, upper, &mut row);
        if row[0] == 0 {
            continue;
        }
        let mut now = [INF; 64];
        for u in 0..=upper {
            for n in 0..=u {
                now[u] = min(now[u], row[n] + table[u - n]);
            }
        }
        if now[upper] > lights {
            return false;
        }
        table = now;
    }
    true
}
fn shifted_cover(s: &Front, t: &[Offer], budget: I) -> bool {
    let c = s.c;
    let w = c.w();
    let k = c.k as usize;
    let mut bill = 0;
    for i in 0..k {
        let u = t[i];
        if u.c == 0 {
            continue;
        }
        let d = s.d[i];
        let v = s.v[i];
        let mut base = v;
        let mut mark = v;
        for j in 0..k {
            let cap = s.f[j] - t[j].c;
            if i == j || cap <= 0 || 2 * c.a + s.v[j] + v <= c.g {
                continue;
            }
            if s.d[j] == 0 {
                if cap > c.w0 {
                    mark = min(mark, max(0, w - d - c.a - cap));
                }
                continue;
            }
            base = min(base, max(0, w - d - s.d[j] - c.a - cap + 1));
        }
        let y = u.c;
        let l = max(0, w - d + c.g - 2 * c.a);
        let req = if y > d { max(c.w0, w * (y - d - 1)) } else { 0 };
        let m = u.p;
        let z = max(0, req - m);
        let mut best = u.z * mark;
        for a in 0..=min(l / 2, v) {
            let p = min(a, max(0, m - u.pd));
            // price for marks, other doubles, larger supports, and remaining cover
            best = max(
                best,
                u.z * min(a, mark)
                    + max(0, y - u.z - u.h) * min(a, base)
                    + p
                    + fractional_cost(y, z, l - 2 * a)
                    - m,
            );
        }
        bill += best;
    }
    bill <= budget
}
fn exact_test(s: &Front, t: &[Offer], budget: I) -> bool {
    let k = s.c.k as usize;
    for h in [2, 1, 3, 4] {
        let mut total = 0;
        for i in 0..k {
            total += exact_row(s, t, i, h);
            if total > budget * 100 {
                return false;
            }
        }
    }
    true
}

thread_local! {
 static CACHED_FEES:RefCell<HashMap<Vec<I>,I>>=RefCell::new(HashMap::new());
}
fn exact_prefix(c: Case, d: I, v: I, keep: I, prices: &[Vec<I>], ceil_sum: I) -> I {
    let mut key = vec![d, v, keep, ceil_sum];
    let mut sum = 0;
    for row in prices {
        key.push(row.len() as I);
        key.extend_from_slice(row);
        sum += row.len() as I - 1;
    }
    key[3] = min(ceil_sum, sum);
    CACHED_FEES.with(|cell| {
        let mut tab = cell.borrow_mut();
        if tab.len() > 100000 {
            tab.clear();
        }
        *tab.entry(key)
            .or_insert_with(|| actual_prefix(c, d, v, keep, prices, ceil_sum))
    })
}
thread_local! {
 static BASE_CASES:RefCell<HashMap<(I,I,I),Vec<(I,I)>>>=RefCell::new(HashMap::new());
 static SUBCUTS:RefCell<HashMap<[I;5],I>>=RefCell::new(HashMap::new());
 static ORIENTED:RefCell<HashMap<[I;5],(I,I)>>=RefCell::new(HashMap::new());
}
// Fix a forward group of at most three and at least m in reverse.
fn joined_cost(w: I, d: I, h: I, n: I, m: I) -> I {
    let mut best = -1;
    for g in 0..=w + d * h {
        let cap = min(sq(g), min(w - d - 1, w - h - 1));
        let mut p = vec![0; n as usize];
        loop {
            let q: Vec<I> = p
                .iter()
                .map(|&x| min(w - h - 1, min(w - x, if x > 0 { g / x } else { w })))
                .collect();
            let a = p.iter().sum::<I>();
            let lack = g + n * w - a - q.iter().sum::<I>();
            let mut rev = INF;
            for z in 0..w - d {
                let y = min(z, min(w - h - 1, min(w - z, if z > 0 { g / z } else { w })));
                let cost = w - y - z - p.iter().filter(|&&x| x + z < w - d).count() as I;
                rev = min(rev, cost);
            }
            let matched = max(2 * rev, w + d + 1 - 2 * cap - 2 * n);
            let extra = (0..=m / 2)
                .map(|u| (m - 2 * u) * rev + u * matched - u * (m - u))
                .min()
                .unwrap();
            let mut c = vec![0];
            for i in 0..n as usize {
                for j in 0..i {
                    c.push(max(0, q[i] + q[j] - w + h + 1));
                }
            }
            c.sort_unstable();
            for j in 0..=n * n / 4 {
                if lack + extra + c[j as usize] <= w + d * h + j {
                    best = max(best, a + j);
                }
            }
            let mut at = p.len();
            while at > 0 && p[at - 1] == cap {
                at -= 1;
            }
            if at == 0 {
                break;
            }
            let y = p[at - 1] + 1;
            p[at - 1..].fill(y);
        }
    }
    best
}
fn orient(w: I, d: I, h: I, n: I, m: I) -> (I, I) {
    if n == 0 {
        return (0, 0);
    }
    if n + m > d + h {
        return (-INF, -INF);
    }
    ORIENTED.with(|cell| {
        let mut cache = cell.borrow_mut();
        *cache.entry([w, d, h, n, m]).or_insert_with(|| {
            let (mut p, mut q) = BASE_CASES.with(|tbl| {
                tbl.borrow_mut()
                    .entry((w, d, h))
                    .or_insert_with(|| single_group(w, d, h))[n as usize]
            });
            if p < 0 {
                return (-INF, -INF);
            }
            q += b(n);
            for a in 1..=min(n, 3) {
                let cap = SUBCUTS.with(|tab| {
                    *tab.borrow_mut()
                        .entry([w, d, h, a, m])
                        .or_insert_with(|| joined_cost(w, d, h, a, m))
                });
                if cap < 0 {
                    return (-INF, -INF);
                }
                p = min(p, n * cap / a);
                if n == 1 {
                    q = min(q, cap);
                } else {
                    q = min(
                        q,
                        (n * (n - 1) * cap + a * (n - a) * (n * n / 4)) / (a * (n - 1)),
                    );
                }
            }
            (p, q - b(n))
        })
    })
}

fn limit_support(c: Case, d: I, rest: &[I], h: I) -> I {
    if h >= 1 && h <= 3 {
        return group_price(c, d, rest, h).len() as I - 1;
    }
    multi_cap(c.w(), d, rest, h + 2)
}
// Improve every row using the actual remaining slots of each partner.

fn can_distribute(s: &Front, t: &[Offer]) -> bool {
    let c = s.c;
    let k = c.k as usize;
    let ell = s.ell as usize;
    let mut incoming = [0; L];
    let mut zero_cap = 0;
    let mut zero_need = 0;
    for i in 0..k {
        let u = t[i];
        if s.v[i] == 0 {
            zero_need += s.f[i] - u.c;
        }
        if u.c == 0 {
            continue;
        }
        let mut avail = 0;
        let mut light = 0;
        let mut zero = 0;
        let mut dark = 0;
        let mut high = 0;
        for j in 0..k {
            if i == j {
                continue;
            }
            let common = 2 * c.a + s.v[i] + s.v[j] - c.g;
            let mut cap = min(common, s.f[j] - t[j].c);
            if cap <= 0 {
                continue;
            }
            if j >= ell {
                cap = min(cap, u.c - u.z);
                dark += cap;
            } else {
                let wide = if c.w0 >= 6 && i < ell { u.h - u.c } else { u.h };
                cap = min(cap, min(u.c, u.z + wide));
                light += cap;
            }
            if s.v[j] == 0 {
                zero += cap;
            } else {
                high += cap;
            }
            avail += cap;
            incoming[j] += cap;
        }
        if c.g >= 2 * c.a {
            let z = min(zero, u.c);
            zero_cap += z;
            if high + z < u.c + u.h {
                return false;
            }
        }
        if avail < u.c + u.h || light < u.z || dark < u.c - u.z - u.h {
            return false;
        }
        if c.w0 >= 6 && i < ell && dark < max(0, 2 * u.c - u.h) * 2 {
            return false;
        }
    }
    if c.g >= 2 * c.a && zero_cap < zero_need {
        return false;
    }
    for i in 0..k {
        if incoming[i] < s.f[i] - t[i].c {
            return false;
        }
    }
    true
}
fn detailed_groups(s: &Front, t: &mut [Offer]) -> bool {
    let c = s.c;
    let k = c.k as usize;
    let ell = s.ell as usize;
    let w = c.w();
    let mut spent = 0;
    // If a triple has two light partners, both other missed lists have
    // at least W_* points. Limit its misses with both deficits equal to 0.
    let light_extra = if c.w0 >= 6 {
        2 * s.h + t[..k].iter().map(|u| u.z).sum::<I>()
            - s.f[..ell].iter().sum::<I>()
            - t[..ell].iter().map(|u| max(0, 2 * u.c - u.h)).sum::<I>()
    } else {
        3 * s.h
    };
    if light_extra < 0 {
        return false;
    }

    for i in ell..k {
        let d = s.d[i];
        let u = t[i];
        if u.c == 0 {
            continue;
        }
        let mut rest = s.d.clone();
        rest.remove(i);
        let ng = u.c - u.z;
        let mut results = vec![(-INF, -INF); ng as usize + 1];
        results[0] = (0, 0);
        let mut forced = 0;
        for j in ell..k {
            if j == i {
                continue;
            }
            let total = max(0, s.f[i] + s.f[j] - s.m - s.h);
            let top = min(
                min(s.f[j] - t[j].c, ng - I::from(u.h > 0)),
                min(s.d[j] + d, 2 * c.a + s.v[i] + s.v[j] - c.g),
            );
            let back = min(s.f[i] - u.c, t[j].c - t[j].z - I::from(t[j].h > 0));
            let lo = max(0, total - back);
            if lo > top {
                return false;
            }
            // Other assignments into j that could supply a reverse double.
            let mut rem = 0;
            for p in ell..k {
                if p == j || p == i {
                    continue;
                }
                rem += min(
                    s.f[p] - t[p].c,
                    min(s.d[p] + s.d[j], 2 * c.a + s.v[p] + s.v[j] - c.g),
                );
            }
            let lower = max(0, t[j].c - t[j].h - t[j].z - rem);
            if lower > back {
                return false;
            }
            forced += lower;
            let mut next = vec![(-INF, -INF); ng as usize + 1];
            for n in lo..=top {
                let (a, b) = orient(w, d, s.d[j], n, max(lower, total - n));
                if a < 0 {
                    continue;
                }
                for x in 0..=ng - n {
                    let prev = results[x as usize];
                    if prev.0 < 0 {
                        continue;
                    }
                    let target = &mut next[(x + n) as usize];
                    target.0 = max(target.0, prev.0 + a);
                    target.1 = max(target.1, prev.1 + b);
                }
            }
            results = next;
        }
        if forced > s.f[i] - u.c {
            return false;
        }
        let mut ps = -INF;
        let mut qs = -INF;
        let mut pd = -INF;
        parts(u.h, ng, c.k - 2, &mut |arr| {
            let g = arr.iter().take_while(|&&q| q == 0).count();
            let pair = results[g];
            if pair.0 < 0 {
                return;
            }

            let mut extra = 0;
            let mut singles = 0;
            let mut free = light_extra;
            for &h in &arr[g..] {
                let p = limit_support(c, d, &rest, h);
                if p < 0 {
                    return;
                }
                extra += p;
                if h == 1 {
                    singles += 1;
                } else if c.w0 >= 6 {
                    free -= h - 1;
                }
            }
            if free < 0 {
                return;
            }
            if singles > free {
                if ell < 2 {
                    return;
                }
                let l = group_price(c, d, &[0, 0], 1).len() as I - 1;
                if l < 0 {
                    return;
                }
                extra -= (singles - free) * max(0, limit_support(c, d, &rest, 1) - l);
            }
            let loss = b(u.c) - b(u.z) + pair.1 + extra;
            pd = max(pd, u.z + pair.0);
            ps = max(ps, u.z + extra + pair.0);
            qs = max(qs, loss);
        });
        if ps < 0 {
            return false;
        }
        t[i].p = min(t[i].p, ps);
        t[i].pd = pd;
        t[i].wt = qs + min(marked_limit(c, s.ell), u.z + b(u.z));
        if u.c > d {
            let need = max(c.w0, w * (u.c - d - 1));
            if qs + min(marked_limit(c, s.ell), u.z + b(u.z)) < need {
                return false;
            }
            spent += max(0, need - qs);
            if c.w0 >= 8 && spent > marked_limit(c, s.ell) {
                return false;
            }
        }
    }
    true
}
fn final_cut(s: &Front, batch: &mut Run) -> bool {
    let c = s.c;
    let k = c.k as usize;
    let ell = s.ell as usize;
    let top = (0..k)
        .map(|i| c.allowed(c.w() - s.d[i], s.v[i]))
        .min()
        .unwrap();
    if top < c.budget() - s.fuel + s.lam {
        return false;
    }
    let budget = top - s.lam * c.w() + s.d.iter().zip(s.v.iter()).map(|(d, v)| d * v).sum::<I>();
    let light = s.f[..ell].iter().sum::<I>();
    let zin = light - if c.w0 >= 6 { 2 * s.h } else { 3 * s.h };
    let zmin = max(0, zin);
    let transfer = s.f[..ell].iter().all(|&f| f <= c.w0);
    let mut mx = [0; L];
    let mut cm = [0; L];
    let mut hm = [0; L];
    let mut zm = [0; L];
    let mut tm = [0; L];
    let mut extra = 0;
    let mut cap = [[0; L]; L];
    for i in 0..k {
        let mut maxo = 0;
        let mut mark = 0;
        let mut others = 0;
        let mut must = 0;
        for j in 0..k {
            if j == i {
                continue;
            }
            cap[i][j] = min(
                s.d[i] + s.d[j],
                min(s.f[j], 2 * c.a + s.v[i] + s.v[j] - c.g),
            );
            if j < ell {
                mark += cap[i][j];
                must += max(0, s.f[i] + s.f[j] - s.m - s.h);
            } else {
                maxo = max(maxo, s.f[j]);
                others += cap[i][j];
            }
        }
        let zhi = if i < ell { 0 } else { min(mark, s.m - maxo) };
        let zlo = if i < ell {
            0
        } else {
            max(must, zmin - s.m + s.f[i])
        };
        let mut a = 0;
        let mut z0 = 0;
        let mut g0 = 0;
        let mut h0 = 0;
        for u in &s.rows[i][s.v[i] as usize] {
            let n = s.d[i] + u.c;
            if u.z < zlo || u.z > zhi || n - u.z - u.h > others {
                continue;
            }
            if u.pay > budget || (transfer && u.tr > budget) {
                continue;
            }
            a = max(a, n);
            g0 = max(g0, n - u.h);
            h0 = max(h0, u.h);
            z0 = max(z0, u.z);
        }
        mx[i] = a;
        cm[i] = g0;
        hm[i] = h0;
        zm[i] = z0;
        tm[i] = zhi;
        extra += a;
    }
    let alld = cm.iter().sum::<I>();
    let allh = hm.iter().sum::<I>();
    let allz = zm.iter().sum::<I>();
    if extra < s.m || alld < s.m - s.h || allh < s.h || allz < zmin {
        return false;
    }
    batch.cnt[5] += 1;
    let mut lists: Vec<Vec<Offer>> = Vec::with_capacity(k);
    for i in 0..k {
        let mut row = vec![];
        let mut lower = 0;
        let mut upper = 0;
        let mut must = 0;
        for j in 0..k {
            if i == j {
                continue;
            }
            if j < ell {
                must += max(0, s.f[i] + s.f[j] - s.m - s.h);
                continue;
            }
            let mf = max(0, s.m - extra + mx[j]);
            upper += min(cap[i][j], s.f[j] - mf);
            lower += max(
                0,
                s.f[i] + s.f[j] - s.m - s.h - mx[j] + max(0, zmin - allz + zm[j]),
            );
        }
        let zlo = if i < ell {
            0
        } else {
            max(must, max(zmin - s.m + s.f[i], zmin - allz + zm[i]))
        };
        for u in &s.rows[i][s.v[i] as usize] {
            let n = u.c + s.d[i];
            let mut ex = *u;
            if n < s.m - extra + mx[i]
                || n - u.h < s.m - s.h - alld + cm[i]
                || u.h < s.h - allh + hm[i]
            {
                continue;
            }
            if u.z < zlo || u.z > tm[i] || n - u.z - u.h > upper {
                continue;
            }
            if i >= ell && n - u.z - I::from(u.h > 0) < lower {
                continue;
            }
            if u.pay > budget || (transfer && u.tr > budget) {
                continue;
            }
            ex.c = n;
            row.push(ex);
        }
        if row.is_empty() {
            return false;
        }
        lists.push(row);
    }
    traces(s, batch, lists, light, zmin, budget, transfer)
}

// Input lines are made by verify_finite.py. Each line is one parameter set.
fn main() {
    let mut total = Run::default();
    let mut cases = 0u64;
    for line in io::stdin().lock().lines() {
        let data = line
            .unwrap()
            .split_whitespace()
            .map(|s| s.parse::<I>().unwrap())
            .collect::<Vec<_>>();
        let [id, r, k, n, a, lim, q, g, w0]: [I; 9] = data.try_into().unwrap();
        let c = Case {
            r,
            k,
            x: n - k * r,
            a,
            lim,
            q,
            g,
            w0,
        };
        assert!((3..=15).contains(&k) && w0 >= 3 && (25..=32).contains(&r));
        assert!((-1..=1).contains(&c.x) && q > 0 && a >= 0 && c.budget() >= 0);
        let mut batch = Run::default();
        MANY.with(|tbl| tbl.borrow_mut().clear());
        CACHED_FEES.with(|tbl| tbl.borrow_mut().clear());
        let mut trips = HashMap::new();
        let mut book = Book {
            pairs: HashMap::new(),
            thresholds: HashMap::new(),
        };
        for lam in 0..=c.budget() / q {
            let pq = c.packing(lam);
            if pq * k > n || pq * lam > c.budget() {
                continue;
            }
            let fuel = c.budget() - (pq - 1) * lam;
            let room = k * (a - 1) + lam - 2 * c.x;
            for h in 0..=room {
                let dsum = room - h;
                let m = k + dsum + c.x;
                parts(dsum, k, c.w() - 1, &mut |d| {
                    handle(c, d, lam, h, m, fuel, &mut batch, &mut trips, &mut book)
                });
                if book.thresholds.len() > 180000 {
                    book.thresholds.clear();
                }
            }
        }
        println!(
            "Passed {} {:?} {:?} {:?}",
            id,
            c,
            &batch.cnt[..6],
            &batch.stats[..8]
        );
        for i in 0..8 {
            total.cnt[i] += batch.cnt[i];
            total.stats[i] += batch.stats[i];
        }
        cases += 1;
    }
    println!(
        "Total {} checks, pivot counts {:?}, trace counts {:?}",
        cases,
        &total.cnt[..6],
        &total.stats[..8]
    );
}
