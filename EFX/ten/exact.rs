//! Search-time exact separation of a list of comparisons on a single row.
//! The strict system a.v>0 scales to a.v>=1. Start with identity rows,
//! maximize the sum of dual coefficients with sum(lambda*a) = (1,...,1).
//! A dual ray gives a positive combination of strict gaps summing to zero.
//! The verifier only needs to recheck those combinations.
pub type Vec10 = [i64; 10];
#[derive(Clone, Copy, Debug, PartialEq)]
pub struct Rel {
    pub plus: usize,
    pub minus: usize,
    pub key: i32,
}
impl Rel {
    pub fn unit(k: usize) -> Self {
        Self {
            plus: 1 << k,
            minus: 0,
            key: 0,
        }
    }
    pub fn dot(self, v: &Vec10) -> i64 {
        let mut u = 0;
        let mut p = self.plus;
        while p != 0 {
            u += v[p.trailing_zeros() as usize];
            p &= p - 1
        }
        let mut m = self.minus;
        while m != 0 {
            u -= v[m.trailing_zeros() as usize];
            m &= m - 1
        }
        u
    }
    pub fn flip(self) -> Self {
        Self {
            plus: self.minus,
            minus: self.plus,
            key: -self.key,
        }
    }
    pub fn table(self, v: &[i64; 1024]) -> i64 {
        v[self.plus] - v[self.minus]
    }
}
fn ratio_order(x: i64, y: i64, d: i64, e: i64) -> std::cmp::Ordering {
    (x * e).cmp(&(d * y))
}
#[derive(Clone, Debug)]
pub struct Simplex {
    // inv[j] is column j of the inverse times denominator.
    pub inv: [Vec10; 10],
    pub d: i64,
    pub basis: [Rel; 10],
    pub x: Vec10,
    pub lam: Vec10,
    pub pivots: usize,
}
impl Simplex {
    pub fn new() -> Self {
        Self {
            inv: std::array::from_fn(|j| std::array::from_fn(|k| (j == k) as i64)),
            d: 1,
            basis: std::array::from_fn(Rel::unit),
            x: [1; 10],
            lam: [1; 10],
            pivots: 0,
        }
    }
    pub fn offer(&mut self, a: Rel) -> Option<Vec<(i64, Rel)>> {
        let gap = a.dot(&self.x);
        if gap >= self.d {
            return None;
        }
        let y: Vec10 = std::array::from_fn(|j| a.dot(&self.inv[j]));
        // Lexicographic perturbation of the objective eliminates cycling.
        let mut leave = None;
        for j in 0..10 {
            if y[j] <= 0 {
                continue;
            }
            let Some(k): Option<usize> = leave else {
                leave = Some(j);
                continue;
            };
            let ord = ratio_order(self.lam[j], self.lam[k], y[j], y[k]).then_with(|| {
                for g in 0..10 {
                    let q = ratio_order(self.inv[j][g], self.inv[k][g], y[j], y[k]);
                    if q != std::cmp::Ordering::Equal {
                        return q;
                    }
                }
                std::cmp::Ordering::Equal
            });
            if ord.is_lt() {
                leave = Some(j)
            }
        }
        let Some(k) = leave else {
            let mut cert = vec![(self.d, a)];
            for j in 0..10 {
                if y[j] < 0 {
                    cert.push((-y[j], self.basis[j]));
                }
            }
            return Some(cert);
        };
        self.pivots += 1;
        let d = self.d;
        let n = y[k];
        let col = self.inv[k];
        for g in 0..10 {
            self.x[g] = (self.x[g] * n + (d - gap) * col[g]) / d;
        }
        for j in 0..10 {
            if j == k {
                continue;
            }
            for g in 0..10 {
                let val = self.inv[j][g] * n - col[g] * y[j];
                debug_assert_eq!(val % d, 0);
                self.inv[j][g] = val / d;
            }
            self.lam[j] = (self.lam[j] * n - self.lam[k] * y[j]) / d;
        }
        self.d = n;
        self.basis[k] = a;
        None
    }
    pub fn solve(&mut self, rows: &[Rel]) -> Option<Vec<(i64, Rel)>> {
        let start = self.pivots;
        loop {
            let mut worst = self.d;
            let mut pick = None;
            for &r in rows {
                let v = r.dot(&self.x);
                if v < worst {
                    worst = v;
                    pick = Some(r)
                }
            }
            let Some(p) = pick else { return None };
            if let Some(w) = self.offer(p) {
                return Some(w);
            }
            assert!(self.pivots - start < 50000, "simplex progress");
        }
    }
}
#[cfg(test)]
mod tests {
    use super::*;
    #[test]
    fn systems() {
        let mut seed = 173482u32;
        for trial in 0..5000 {
            let mut seq = Vec::new();
            for i in 0..10 {
                seq.push(Rel::unit(i));
            }
            for _ in 0..(1 + trial % 60) {
                seed ^= seed << 13;
                seed ^= seed >> 17;
                seed ^= seed << 5;
                let a = seed as usize & 1023;
                let b = (seed as usize >> 10) & 1023;
                if a != b {
                    seq.push(Rel {
                        plus: a & !b,
                        minus: b & !a,
                        key: 0,
                    });
                }
            }
            let mut s = Simplex::new();
            if let Some(w) = s.solve(&seq) {
                assert!(!w.is_empty() && w.iter().all(|(c, r)| *c > 0 && seq.contains(r)));
                for j in 0..10 {
                    let mut e = [0; 10];
                    e[j] = 1;
                    assert_eq!(w.iter().map(|(c, r)| c * r.dot(&e)).sum::<i64>(), 0);
                }
            } else {
                assert!(s.d > 0 && seq.iter().all(|r| r.dot(&s.x) >= s.d));
            }
        }
    }
}
