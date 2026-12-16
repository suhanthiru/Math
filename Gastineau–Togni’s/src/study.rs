// Stress test for the optimal-size and degree restrictions. Independent
// from the witnesses in the census and not required for the proof.
mod graph;
use graph::*;
type Used = [u8; MAX];

struct Trial {
    e: Vec<Edge>,
    overlap: Vec<u64>,
    barred: u64,
}

impl Trial {
    fn of(g: &Graph) -> Self {
        let e = g.edges();
        let mut overlap = vec![0; e.len()];
        let mut barred = 0;
        for (i, &(u, v)) in e.iter().enumerate() {
            if g.adj[u].count_ones() < 3 || g.adj[v].count_ones() < 3 {
                barred |= 1 << i
            }
            let near = g.grow(g.grow((1 << u) | (1 << v)));
            for (j, &(x, y)) in e.iter().enumerate() {
                if near & ((1 << x) | (1 << y)) != 0 {
                    overlap[i] |= 1 << j
                }
            }
        }
        Self { e, overlap, barred }
    }
    fn solve(
        &self,
        left: u64,
        inc: &mut Used,
        ban: u64,
        k: usize,
        plain: bool,
        seen: u8,
        special: u64,
    ) -> Option<u64> {
        if left == 0 {
            return Some(special);
        }
        let mut untried = left;
        let mut best = 10;
        let mut i = 0;
        while untried != 0 {
            let j = untried.trailing_zeros() as usize;
            untried &= untried - 1;
            let (u, v) = self.e[j];
            let choices = (!(inc[u] | inc[v]) & 7).count_ones()
                + if k > 0 && ban >> j & 1 == 0 { 1 } else { 0 };
            if choices == 0 {
                return None;
            }
            if choices < best {
                i = j;
                best = choices
            }
        }
        let (u, v) = self.e[i];
        let remaining = left ^ (1 << i);
        let mut available = !(inc[u] | inc[v]) & (seen * 2 + 1) & 7;
        while available != 0 {
            let x = 1 << available.trailing_zeros();
            available ^= x;
            inc[u] |= x;
            inc[v] |= x;
            let r = self.solve(remaining, inc, ban, k, plain, seen | x, special);
            inc[u] ^= x;
            inc[v] ^= x;
            if r.is_some() {
                return r;
            }
        }
        if k > 0 && ban >> i & 1 == 0 {
            // In plain mode deletions are arbitrary, including adjacent.
            return self.solve(
                remaining,
                inc,
                if plain { 0 } else { ban | self.overlap[i] },
                k - 1,
                plain,
                seen,
                special | (1 << i),
            );
        }
        None
    }
    fn check(&self, g: &Graph) -> (usize, Option<u64>) {
        let all = (1 << self.e.len()) - 1;
        for k in 0..=self.e.len() {
            if self.solve(all, &mut [0; MAX], 0, k, true, 0, 0).is_some() {
                if k == 0 {
                    return (0, Some(0));
                }
                let packing = self.solve(all, &mut [0; MAX], self.barred, k, false, 0, 0);
                if packing.is_none() {
                    println!("check n={} r={} {}", g.n, k, g.g6())
                }
                return (k, packing);
            }
        }
        unreachable!()
    }
}
#[derive(Default)]
struct Stats {
    by_r: [usize; MAX],
    failures: usize,
    far_fail: usize,
}
impl Stats {
    fn run(&mut self, g: &Graph, test_far: bool) {
        let trial = Trial::of(g);
        let (k, pack) = trial.check(g);
        self.by_r[k] += 1;
        if pack.is_none() {
            self.failures += 1
        } else if test_far {
            let mut forbid = trial.barred;
            for (i, &(u, v)) in trial.e.iter().enumerate() {
                if g.adj[0] & ((1 << u) | (1 << v)) != 0 {
                    forbid |= 1 << i
                }
            }
            if trial
                .solve(
                    (1 << trial.e.len()) - 1,
                    &mut [0; MAX],
                    forbid,
                    k,
                    false,
                    0,
                    0,
                )
                .is_none()
            {
                self.far_fail += 1;
                if self.far_fail <= 2 {
                    println!("no optimal distance-two buffer at root: {} k={}", g.g6(), k)
                }
            }
        }
    }
    fn report(&self, label: &str, n: usize, expected: usize) {
        println!(
            "{label} n={n} by_r={:?} failures={} far_fail={}",
            &self.by_r[..self.by_r.iter().rposition(|&x| x > 0).unwrap_or(0) + 1],
            self.failures,
            self.far_fail
        );
        assert_eq!(self.failures, expected)
    }
}

fn main() {
    let limit = std::env::args()
        .nth(1)
        .unwrap_or_else(|| "18".into())
        .parse::<usize>()
        .unwrap();
    for n in (4..=limit).step_by(2) {
        let mut full = Stats::default();
        let mut deleted = Stats::default();
        let mut double = Stats::default();
        for g in load(n) {
            full.run(&g, false);
            if n > 16 {
                continue;
            }
            let es = g.edges();
            for (j, &(x, y)) in es.iter().enumerate() {
                let mut h = g;
                h.adj[x] ^= 1 << y;
                h.adj[y] ^= 1 << x;
                if !h.connected() {
                    continue;
                }
                deleted.run(&h, false);
                if n > 14 {
                    continue;
                }
                for &(u, v) in &es[..j] {
                    let mut z = h;
                    z.adj[u] ^= 1 << v;
                    z.adj[v] ^= 1 << u;
                    if z.connected() {
                        double.run(&z, false)
                    }
                }
            }
        }
        full.report("cubic", n, (n == 10 || n == 12) as usize);
        if n <= 16 {
            deleted.report("one-edge-deleted", n, 0)
        }
        if n <= 14 {
            double.report("two-edges-deleted", n, 0)
        }
        let mut sides = Stats::default();
        halves(n + 1, &mut |g| sides.run(g, true));
        sides.report("side", n + 1, 0)
    }
}
