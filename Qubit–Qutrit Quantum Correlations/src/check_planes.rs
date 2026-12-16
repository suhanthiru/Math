//! Check the support-plane inequalities without basis conversion.
//! Units of 2^-47, outward rounding, compile with overflow-checks=yes.
use std::ops::{Add, Mul, Sub};
type Z = i128;
const SCALE: Z = 1 << 47;
#[derive(Clone, Copy, Debug)]
struct Int(Z, Z);
fn rat(x: Z, y: Z) -> Int {
    assert!(y > 0);
    Int((SCALE * x).div_euclid(y), -(-SCALE * x).div_euclid(y))
}
fn z(x: Z) -> Int {
    Int(SCALE * x, SCALE * x)
}
const I: Int = Int(SCALE, SCALE);
const U: Int = Int(0, SCALE);
impl Add for Int {
    type Output = Int;
    fn add(self, b: Int) -> Int {
        Int(self.0 + b.0, self.1 + b.1)
    }
}
impl Sub for Int {
    type Output = Int;
    fn sub(self, b: Int) -> Int {
        Int(self.0 - b.1, self.1 - b.0)
    }
}
impl Mul for Int {
    type Output = Int;
    fn mul(self, b: Int) -> Int {
        let (l, h) = (self.0, self.1);
        let (a, c) = (b.0, b.1);
        let low = (l * a).min(l * c).min(h * a).min(h * c);
        let high = (l * a).max(l * c).max(h * a).max(h * c);
        Int(low.div_euclid(SCALE), -(-high).div_euclid(SCALE))
    }
}
impl Int {
    fn pos(self) -> bool {
        self.0 > 0
    }
    fn sq(self) -> Int {
        let n = self.0.max(-self.1).max(0);
        let m = self.1.abs().max(self.0.abs());
        Int(n * n / SCALE, (m * m + SCALE - 1) / SCALE)
    }
    fn root(self) -> Int {
        assert!(self.1 >= 0);
        Int(
            (SCALE * self.0.max(0)).isqrt(),
            (SCALE * self.1).isqrt() + 1,
        )
    }
    fn split(self) -> [Int; 2] {
        let m = (self.0 + self.1) / 2;
        assert!(m > self.0 && m < self.1);
        [Int(self.0, m), Int(m, self.1)]
    }
}
fn sym(x: Int) -> bool {
    let mut t = z(0);
    for n in (0..=16).rev() {
        t = t * x + rat(1, 2 * n + 1);
    }
    ((z(2) - x) * (t + rat(1, 10)) - z(2)).pos()
}
// Compare the longitudinal and transverse quadratic terms and bound
// the penalized numerator over the whole allowed interval of angles.
fn cell(d: Int, r: Int, mode: i32) -> bool {
    let (u, g) = if mode == 0 {
        (rat(1, 25), rat(27, 125))
    } else {
        (z(0), rat(43, 200))
    };
    let t = I - d;
    let m = I - r;
    let s = I - m * t;
    let mut c = z(0);
    for j in (0..(if mode == 0 { 6 } else { 1 })).rev() {
        c = c * s + rat(1, 2 * j + 3);
    }
    let b = I + m * (u + c * d);
    let h = (I - g) * b + c * r * (I + u * m);
    let w = I + c * s + u;
    let a = h * (w * (b - I) + c + u) - d * w * (b * h - (b - m * c).sq());
    if !a.pos() {
        return false;
    }
    let j = c * r * (I + u * m) - g * b;
    let k = j + c * m;
    let disc = c * r * u - g * (u + c * d);
    if j.pos() && disc.pos() {
        return true;
    }
    // Collect the l^2 term by first minimizing the two components of eta.
    // The following is L re-expanded using the denominator e^2.
    let l = (c * d + u * m.sq()) * (I - g) + u * m * c * r * (m + d * r)
        - g * d * r * (I + m * u + m * c * d)
        + g * c * d * r * (I + m);
    let gain = if mode == 2 {
        rat(1, 8)
    } else {
        rat(1, 32) + t * m * rat(1, 128)
    };
    let a0 = t * (j + z(8) * h * m * gain);
    let p = l - h * m * t * gain;
    let det = m * disc + gain * (z(8) * p - t * j);
    if p.pos() && det.pos() {
        return true;
    }
    let b0 = (t * d * r).root() * k;
    if b0.0 < 0 {
        return false;
    }
    let left = if mode == 1 { rat(7, 24) } else { z(0) };
    let right = z(8).root();
    let flo = a0 + left * (p * left - z(2) * b0);
    let fhi = t * j + z(8) * l - z(2) * right * b0;
    flo.pos()
        && fhi.pos()
        && (p.1 <= 0
            || (p * left - b0).pos()
            || (b0 - p * right).pos()
            || (a0 + left * right * p - (left + right) * b0).pos()
            || det.pos())
}
fn main() {
    let mut seg = vec![U];
    let mut count = 0;
    while let Some(x) = seg.pop() {
        if sym(x) {
            count += 1;
        } else {
            seg.extend(x.split());
        }
    }
    println!("symmetric bound {count} intervals");
    for mode in 0..=2 {
        let q = SCALE * 9 / 64;
        let mut boxes = vec![(if mode == 0 { Int(0, q) } else { Int(q, SCALE) }, U, 0)];
        let mut count = 0;
        let mut depth = 0;
        while let Some((d, r, k)) = boxes.pop() {
            if cell(d, r, mode) {
                count += 1;
                depth = depth.max(k);
                continue;
            }
            assert!(k < 90, "unverified box {d:?} {r:?} mode {mode}");
            if (d.1 - d.0) * 3 > (r.1 - r.0) * 2 {
                for a in d.split() {
                    boxes.push((a, r, k + 1));
                }
            } else {
                for a in r.split() {
                    boxes.push((d, a, k + 1));
                }
            }
        }
        println!("mode {mode}: {count} boxes at depth <= {depth}");
    }
}
