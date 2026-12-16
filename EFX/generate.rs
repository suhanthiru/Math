//! Cone certificates in Atashbar's format. This program is an untrusted proof searcher.
//! Each column below indexes a partition of the multiset into four unlabeled bundles.
//! Each agent has a bit mask of acceptable roles in the partition. Match the four agents.
use std::{
    collections::HashMap,
    io::{self, Write},
    rc::Rc,
};
type V = [i32; 3];
type X = [V; 4];
const AXES: [V; 3] = [[1, 0, 0], [0, 1, 0], [0, 0, 1]];
fn dot(x: V, y: V) -> i32 {
    x[0] * y[0] + x[1] * y[1] + x[2] * y[2]
}
fn add(x: V, y: V) -> V {
    std::array::from_fn(|i| x[i] + y[i])
}
fn neg(x: V) -> V {
    x.map(|a| -a)
}
fn gcd(a: i32, b: i32) -> i32 {
    if b == 0 {
        a.abs()
    } else {
        gcd(b, a % b)
    }
}
fn norm(x: V) -> V {
    let g = gcd(gcd(x[0], x[1]), x[2]);
    x.map(|u| u / g)
}
fn clip(poly: &[V], d: V) -> Vec<V> {
    let mut out = Vec::new();
    for (&p, &q) in poly.iter().zip(poly.iter().cycle().skip(1)) {
        let (a, b) = (dot(p, d), dot(q, d));
        if a >= 0 {
            out.push(p);
        }
        if (a > 0 && b < 0) || (a < 0 && b > 0) {
            out.push(norm(add(p.map(|v| v * b.abs()), q.map(|v| v * a.abs()))));
        }
    }
    assert!(out.len() >= 3);
    let first = out.iter().enumerate().min_by_key(|(_, r)| *r).unwrap().0;
    out.rotate_left(first);
    out
}
fn partitions(m: V) -> Vec<X> {
    fn rec(x: &mut X, n: usize, m: V, out: &mut Vec<X>) {
        if n == 3 {
            if m >= x[2] {
                x[3] = m;
                out.push(*x);
            }
            return;
        }
        for a in 0..=m[0] {
            for b in 0..=m[1] {
                for c in 0..=m[2] {
                    let p = [a, b, c];
                    if p == [0; 3] || (n > 0 && p < x[n - 1]) {
                        continue;
                    }
                    x[n] = p;
                    rec(x, n + 1, add(m, neg(p)), out);
                }
            }
        }
    }
    let mut out = Vec::new();
    rec(&mut [[0; 3]; 4], 0, m, &mut out);
    out.sort_by_key(|x| {
        x.iter()
            .map(|p| dot(*p, *p) + p.iter().sum::<i32>().pow(2))
            .sum::<i32>()
    });
    out
}
struct Match {
    perm: Vec<[usize; 4]>, // bit k of mask[i][S] means permutation k gives agent i a role from S
    mask: [[u32; 16]; 4],
}
impl Match {
    fn new() -> Self {
        let mut m = Self {
            perm: Vec::new(),
            mask: [[0; 16]; 4],
        };
        for p in 0usize..256 {
            let t: [usize; 4] = std::array::from_fn(|i| (p >> (2 * i)) & 3);
            if t.iter().fold(0, |a, &x| a | (1 << x)) != 15 {
                continue;
            }
            for i in 0..4 {
                for s in 0..16 {
                    if s & (1 << t[i]) != 0 {
                        m.mask[i][s] |= 1 << m.perm.len();
                    }
                }
            }
            m.perm.push(t);
        }
        assert_eq!(m.perm.len(), 24);
        m
    }
}
struct Cone {
    poly: Vec<V>,
    robust: Vec<u8>,
    center: Rc<Vec<u8>>,
}
struct Solver {
    table: Match,
    parts: Vec<X>,
    at: HashMap<V, Rc<Vec<u8>>>,
    cache: HashMap<Vec<V>, Rc<Cone>>,
    out: io::BufWriter<io::Stdout>,
    depth: usize,
    leaves: usize,
    force: [bool; 3],
}
impl Solver {
    fn masks(&mut self, ray: V) -> Rc<Vec<u8>> {
        self.at
            .entry(norm(ray))
            .or_insert_with(|| {
                Rc::new(
                    self.parts
                        .iter()
                        .map(|x| {
                            let v = x.map(|p| dot(p, ray));
                            // Includes the agent's own trimmed bundle, a tautology.
                            let mut th = 0;
                            for i in 0..4 {
                                let mut low = i32::MAX;
                                for t in 0..3 {
                                    if x[i][t] > 0 || self.force[t] {
                                        low = low.min(ray[t]);
                                    }
                                }
                                th = th.max(v[i] - low);
                            }
                            (v[0] >= th) as u8
                                | (((v[1] >= th) as u8) << 1)
                                | (((v[2] >= th) as u8) << 2)
                                | (((v[3] >= th) as u8) << 3)
                        })
                        .collect(),
                )
            })
            .clone()
    }
    fn cone(&mut self, p: Vec<V>) -> Rc<Cone> {
        if let Some(c) = self.cache.get(&p) {
            return c.clone();
        }
        let mut r = vec![15; self.parts.len()];
        for &v in &p {
            let bits = self.masks(v);
            for (a, b) in r.iter_mut().zip(bits.iter()) {
                *a &= *b;
            }
        }
        let center = self.masks(p.iter().copied().fold([0; 3], add));
        let c = Rc::new(Cone {
            poly: p.clone(),
            robust: r,
            center,
        });
        self.cache.insert(p, c.clone());
        c
    }
    // Find a robust assignment, or prefer one robust for as many agents as possible.
    fn choose(&self, cs: &[Rc<Cone>; 4]) -> (X, bool) {
        let mut best = (0, 0, 0);
        let f = &self.table.mask;
        for (k, x) in self.parts.iter().enumerate() {
            let r: [u32; 4] = std::array::from_fn(|i| f[i][cs[i].robust[k] as usize]);
            let a = r[0] & r[1];
            let b = r[2] & r[3];
            if a & b != 0 {
                return (
                    self.table.perm[(a & b).trailing_zeros() as usize].map(|j| x[j]),
                    true,
                );
            }
            let l = r[0] | r[1];
            let h = r[2] | r[3];
            let three = (a & h) | (b & l);
            if best.0 == 4 && three == 0 {
                continue;
            }
            let ok = (0..4).fold(!0, |u, i| u & f[i][cs[i].center[k] as usize]);
            if ok == 0 {
                continue;
            }
            for (score, mask) in [(4, three), (3, a | b | (l & h)), (2, l | h), (1, !0)] {
                if score <= best.0 {
                    break;
                }
                if mask & ok != 0 {
                    best = (score, k, (mask & ok).trailing_zeros() as usize);
                    break;
                }
            }
        }
        assert!(
            best.0 > 0,
            "no center allocation found at {:?}",
            cs.each_ref()
                .map(|c| c.poly.iter().copied().fold([0; 3], add))
        );
        (
            self.table.perm[best.2].map(|j| self.parts[best.1][j]),
            false,
        )
    }
    fn visit(&mut self, cs: &mut [Rc<Cone>; 4], depth: usize) {
        self.depth = self.depth.max(depth);
        let (x, done) = self.choose(cs);
        if done {
            self.leaves += 1;
            write!(self.out, "[\"L\",{:?}]", x).unwrap();
            return;
        }
        let mut cuts = Vec::new();
        for i in 0..4 {
            let p = &cs[i].poly;
            for &b in &x {
                for t in 0..3 {
                    if b[t] == 0 && !self.force[t] {
                        continue;
                    }
                    let d = add(add(x[i], neg(b)), AXES[t]);
                    let bad = p.iter().filter(|&&r| dot(r, d) < 0).count();
                    if bad > 0 {
                        assert!(p.iter().any(|&r| dot(r, d) > 0));
                        let d = norm(d);
                        cuts.push((
                            d.iter().map(|a| a.abs()).sum::<i32>(),
                            p.len().abs_diff(2 * bad),
                            i,
                            d,
                        ));
                    }
                }
            }
        }
        let &(_, _, i, d) = cuts.iter().min().unwrap();
        let save = cs[i].clone();
        write!(self.out, "[\"S\",{},{:?},", i, d).unwrap();
        cs[i] = self.cone(clip(&save.poly, d));
        self.visit(cs, depth + 1);
        write!(self.out, ",").unwrap();
        cs[i] = self.cone(clip(&save.poly, neg(d)));
        self.visit(cs, depth + 1);
        write!(self.out, "]").unwrap();
        cs[i] = save;
    }
}
fn main() {
    let args: Vec<usize> = std::env::args()
        .skip(1)
        .map(|a| a.parse().unwrap())
        .collect();
    let m: V = std::array::from_fn(|i| args[i] as i32);
    let start = std::time::Instant::now();
    // Optional uniform-extension search. For each forced type t require
    // ratio * v[t] >= v[u] for all u. Test its removal even when absent.
    let ratio = args.get(3).copied().unwrap_or(0) as i32;
    let threshold = args.get(4).copied().unwrap_or(100) as i32;
    let force = m.map(|a| a >= threshold);
    let mut root = AXES.to_vec();
    if ratio > 1 {
        for t in 0..3 {
            if force[t] {
                for u in 0..3 {
                    if t != u {
                        root = clip(&root, add(AXES[t].map(|a| ratio * a), neg(AXES[u])));
                    }
                }
            }
        }
    }
    let parts = partitions(m);
    let mut s = Solver {
        table: Match::new(),
        parts,
        at: HashMap::new(),
        cache: HashMap::new(),
        out: io::BufWriter::new(io::stdout()),
        depth: 0,
        leaves: 0,
        force,
    };
    write!(s.out, "{{\"n\":4,\"m\":{:?},\"tree\":", m).unwrap();
    let mut cs = std::array::from_fn(|_| s.cone(root.clone()));
    s.visit(&mut cs, 0);
    write!(s.out, "}}").unwrap();
    s.out.flush().unwrap();
    eprintln!(
        "{m:?} {} partitions {} leaves depth {} rays {} cones {} in {:.3}s",
        s.parts.len(),
        s.leaves,
        s.depth,
        s.at.len(),
        s.cache.len(),
        start.elapsed().as_secs_f64()
    );
}
