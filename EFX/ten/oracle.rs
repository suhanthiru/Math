// A fast, untrusted ten-good oracle. Certificates must be independently rechecked.
// Order complete allocations by the apparent ease of the comparisons left open
// by weak rank prefixes. Scan in that order, so discovery favors robust menus.
#[cfg(not(engine))]
use std::io::BufRead;
use std::io::{self, Write};
const M: usize = 1024;
type B = [usize; 4];
fn bits(mut s: usize) -> impl Iterator<Item = usize> {
    std::iter::from_fn(move || {
        if s == 0 {
            None
        } else {
            let z = s & s.wrapping_neg();
            s -= z;
            Some(z)
        }
    })
}
fn parts(f: &mut impl FnMut(B), a: &mut B, k: usize, r: usize) {
    if k == 3 {
        a[k] = r;
        f(*a);
        return;
    }
    let p = r & r.wrapping_neg();
    let w = r - p;
    let mut s = w;
    loop {
        let rem = w - s;
        if rem.count_ones() as usize >= 3 - k {
            a[k] = p + s;
            parts(f, a, k + 1, rem);
        }
        if s == 0 {
            break;
        }
        s = (s - 1) & w;
    }
}
fn perms() -> Vec<B> {
    let mut ps = Vec::new();
    for p in 0..256 {
        let x: B = std::array::from_fn(|i| (p >> (2 * i)) & 3);
        if (0..4).all(|i| x.contains(&i)) {
            ps.push(x);
        }
    }
    ps
}
struct Rank {
    // rank key of the worst possible removed good (equal lower ranks unpinned)
    rank: [usize; 10],
    above: [usize; 10],
    prefix: usize,
    weakest: [usize; M],
}
impl Rank {
    fn new(s: &str) -> Self {
        let mut v = Self {
            rank: [10; 10],
            above: [0; 10],
            prefix: 0,
            weakest: [0; M],
        };
        for (i, b) in s.bytes().enumerate() {
            let t = (b - b'0') as usize;
            v.rank[t] = i;
            v.above[t] = v.prefix;
            v.prefix |= 1 << t;
        }
        for g in 0..10 {
            if v.rank[g] == 10 {
                v.above[g] = v.prefix;
            }
        }
        v.setup(0);
        v
    }
    fn setup(&mut self, ordered: usize) {
        let mut prior = self.prefix;
        for bit in bits(ordered) {
            self.above[bit.trailing_zeros() as usize] = prior;
            prior |= bit;
        }
        // The upper sets of singleton goods are nested by inclusion.
        // Match the weakest eligible donor first.
        for s in 1..M {
            self.weakest[s] = bits(s)
                .max_by_key(|x| self.above[x.trailing_zeros() as usize].count_ones())
                .unwrap();
        }
    }
    fn dominates(&self, mut a: usize, b: usize) -> bool {
        let mut m = b;
        while m != 0 {
            let g = m.trailing_zeros() as usize;
            let bs = a & self.above[g];
            if bs == 0 {
                return false;
            }
            a -= self.weakest[bs];
            m &= m - 1;
        }
        true
    }
    fn scores(&self, x: B, policy: usize) -> [u32; 4] {
        let mut terms = [0usize; 10];
        let mut n = 0;
        for b in x {
            if b.is_power_of_two() {
                continue;
            }
            let mut low = b & !self.prefix;
            if low == 0 {
                low = bits(b)
                    .max_by_key(|g| self.rank[g.trailing_zeros() as usize])
                    .unwrap();
            }
            for g in bits(low) {
                terms[n] = b - g;
                n += 1;
            }
        }
        std::array::from_fn(|i| {
            let a = x[i];
            let mut count = 0;
            let mut score = 0;
            for &b in &terms[..n] {
                if a & b != 0 || self.dominates(a, b) {
                    continue;
                }
                if terms[..n]
                    .iter()
                    .any(|&c| c & b == 0 && c & a == 0 && self.dominates(c, b))
                {
                    continue;
                }
                count += 1;
                let l = a.count_ones() as i32 - b.count_ones() as i32;
                let mut strong = 0;
                let mut weak = 0;
                for g in bits(a) {
                    if self.above[g.trailing_zeros() as usize] & b == 0 && g & self.prefix != 0 {
                        strong += 1
                    }
                }
                for g in bits(b) {
                    if self.above[g.trailing_zeros() as usize] & a == 0 && g & self.prefix != 0 {
                        weak += 1
                    }
                }
                let w = match policy {
                    0 => 20,
                    1 => (25 + 10 * weak - 9 * strong - 9 * l).max(2),
                    2 => (12 + 6 * weak - 5 * strong - 4 * l).max(1),
                    _ => (10 + 5 * weak - 3 * strong - 4 * l).max(2),
                };
                score += w;
            }
            if count > 0 {
                score += match policy {
                    0 => 25,
                    1 => 10,
                    2 => 60,
                    _ => 0,
                };
            }
            score as u32
        })
    }
}
#[derive(Clone, Copy)]
struct Alloc {
    score: u32,
    a: [u16; 4],
}
fn prepare(rank: &[Rank; 4], policy: usize) -> Vec<Alloc> {
    let ps = perms();
    let mut list = Vec::with_capacity(818520);
    let mut seed: u32 = 768917;
    parts(
        &mut |x| {
            let sc = rank.each_ref().map(|s| s.scores(x, policy));
            for p in &ps {
                let score = (0..4).map(|i| sc[i][p[i]]).sum::<u32>();
                seed ^= seed << 13;
                seed ^= seed >> 17;
                seed ^= seed << 5;
                list.push(Alloc {
                    score: (score << 16) | (seed & 65535),
                    a: p.map(|k| x[k] as u16),
                });
            }
        },
        &mut [0; 4],
        0,
        1023,
    );
    list.sort_unstable_by_key(|a| a.score);
    assert_eq!(list.len(), 818520);
    list
}
#[cfg(not(engine))]
fn main() {
    let args: Vec<_> = std::env::args().skip(1).collect();
    let rank: [Rank; 4] = std::array::from_fn(|i| Rank::new(&args[i]));
    let list = prepare(&rank, args[4].parse().unwrap());
    let mut out = io::BufWriter::new(io::stdout());
    let mut val = [[0i64; M]; 4];
    let mut trim = val;
    for line in io::stdin().lock().lines() {
        let line = line.unwrap();
        let q: Vec<_> = line
            .split_whitespace()
            .map(|x| x.parse::<i64>().unwrap())
            .collect();
        assert_eq!(q.len(), 41);
        for i in 0..4 {
            for s in 1usize..M {
                let g = s.trailing_zeros() as usize;
                let prev = s & (s - 1);
                val[i][s] = val[i][prev] + q[10 * i + g + 1];
                trim[i][s] = if prev == 0 {
                    0
                } else {
                    val[i][prev].max(trim[i][prev] + q[10 * i + g + 1])
                };
            }
        }
        let mut got = 0;
        for alloc in &list {
            let a = alloc.a.map(|b| b as usize);
            if (0..4).all(|i| (0..4).all(|j| val[i][a[i]] >= trim[i][a[j]])) {
                write!(out, "{} {} {} {} ", a[0], a[1], a[2], a[3]).unwrap();
                got += 1;
                if got == q[0] {
                    break;
                }
            }
        }
        writeln!(out).unwrap();
        out.flush().unwrap();
    }
}
