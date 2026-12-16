// Tabu search on K43 for the soft clauses forbidding a five-set of either colour.
// Rust, std only. Fixed operation budget and deterministic 64-bit PRNG.
const N: usize = 43;
const E: usize = N * (N - 1) / 2;
const ALL: u64 = (1u64 << N) - 1;
type Graph = [u64; N];
fn idx(i: usize, j: usize) -> usize {
    let a = i.max(j);
    a * (a - 1) / 2 + i.min(j)
}
struct Rng(u64);
impl Rng {
    fn next(&mut self) -> u64 {
        self.0 ^= self.0 << 13;
        self.0 ^= self.0 >> 7;
        self.0 ^= self.0 << 17;
        self.0
    }
    fn pick(&mut self, k: usize) -> usize {
        (self.next() as usize) % k
    }
}
struct Bits(u64);
impl Iterator for Bits {
    type Item = usize;
    fn next(&mut self) -> Option<Self::Item> {
        if self.0 == 0 {
            return None;
        }
        let i = self.0.trailing_zeros() as usize;
        self.0 &= self.0 - 1;
        Some(i)
    }
}
fn er(x: u64) -> u64 {
    x & (x - 1)
}
fn pairs(w: u64, g: &Graph) -> i32 {
    let mut s = 0;
    for i in Bits(w) {
        s += (w & g[i]).count_ones() as i32;
    }
    s / 2
}
fn triangles(w: u64, g: &Graph) -> i32 {
    let mut s = 0;
    let mut a = w;
    while a > 0 {
        let i = a.trailing_zeros() as usize;
        a = er(a);
        s += pairs(a & g[i], g);
    }
    s
}
fn graph(g: &Graph) -> String {
    let mut out = String::new();
    for i in 0..N {
        for j in 0..N {
            out.push(if g[i] >> j & 1 != 0 { '1' } else { '0' });
        }
        out.push('\n');
    }
    out
}
fn seed(r: &mut Rng) -> Graph {
    let mut g: Graph = [0; N];
    let mut edges = vec![];
    for i in 0..N {
        for j in 0..i {
            if i < 14 {
                g[i] |= 1 << j;
                g[j] |= 1 << i;
            } else if !(j >= 14 && i < 28) {
                edges.push((i, j));
            }
        }
    }
    for t in 0..(385 - 91) {
        let k = r.pick(edges.len() - t);
        edges.swap(t, t + k);
        let (i, j) = edges[t];
        g[i] |= 1 << j;
        g[j] |= 1 << i;
    }
    assert_eq!(g.iter().map(|x| x.count_ones()).sum::<u32>(), 770);
    g
}
// Per edge, compute change in the number of bad fives caused by a flip.
fn scan(gs: &[Graph; 2]) -> ([i32; E], i32) {
    let mut delta = [0; E];
    let mut count = 0;
    for g in gs {
        for i in 0..N {
            for j in 0..i {
                let t = triangles(g[i] & g[j], g);
                if g[i] >> j & 1 != 0 {
                    count += t;
                    delta[idx(i, j)] -= t;
                } else {
                    delta[idx(i, j)] += t;
                }
            }
        }
    }
    assert_eq!(count % 10, 0);
    (delta, count / 10)
}
// For a simultaneous pair of flips (ij,e) the mixed difference uses exactly
// those five-sets containing ij,e whose other eight edges agree in colour.
// Count the cases e=ik, jk via pairs, and e=kl via common neighbours.
fn flip(gs: &mut [Graph; 2], delta: &mut [i32; E], i: usize, j: usize) {
    for g in gs {
        let sign = if g[i] >> j & 1 != 0 { -1 } else { 1 };
        let a = g[i] & !(1 << j);
        let b = g[j] & !(1 << i);
        let c = a & b;
        for k in Bits(a | b) {
            let common = c & g[k];
            let s = pairs(common, g) * sign;
            if b >> k & 1 != 0 {
                delta[idx(i, k)] += if a >> k & 1 != 0 { -s } else { s };
            }
            if a >> k & 1 != 0 {
                delta[idx(j, k)] += if b >> k & 1 != 0 { -s } else { s };
            }
            if c >> k & 1 != 0 {
                for l in Bits(c & ((1 << k) - 1)) {
                    let t = (common & g[l]).count_ones() as i32 * sign;
                    delta[idx(k, l)] += if g[k] >> l & 1 != 0 { -t } else { t };
                }
            }
        }
        g[i] ^= 1 << j;
        g[j] ^= 1 << i;
    }
    delta[idx(i, j)] *= -1;
}
fn main() {
    let mut edges = vec![];
    for i in 0..N {
        for j in 0..i {
            edges.push((i, j));
        }
    }
    let mut global = i32::MAX;
    let mut best_graph = [0; N];
    let mut r = Rng(0x9977421243);
    println!("run initial lowest first_step_of_lowest final");
    for run in 0..8 {
        let g = seed(&mut r);
        let mut graphs = [g, std::array::from_fn(|i| ALL ^ (1 << i) ^ g[i])];
        let (mut delta, initial) = scan(&graphs);
        let mut count = initial;
        let mut low = initial;
        let mut when = 0;
        let mut tabu = [0; E];
        for step in 1..=250_000 {
            if count == 0 {
                break;
            }
            let mut opt = i32::MAX;
            let mut ties = 0;
            let mut choice = 0;
            for e in 0..E {
                let v = delta[e];
                if v > opt || (tabu[e] > step && count + v >= low) {
                    continue;
                }
                if v < opt {
                    opt = v;
                    ties = 1;
                    choice = e;
                } else {
                    ties += 1;
                    if r.pick(ties) == 0 {
                        choice = e;
                    }
                }
            }
            if step % 2111 < 18 && step > 2000 {
                choice = r.pick(E);
            }
            tabu[choice] = step + 5 + r.pick(26);
            let (i, j) = edges[choice];
            count += delta[choice];
            flip(&mut graphs, &mut delta, i, j);
            if count < low {
                low = count;
                when = step;
                if low < global {
                    global = low;
                    best_graph = graphs[0];
                }
            }
            if step % 4096 == 0 {
                assert_eq!((delta, count), scan(&graphs));
            }
        }
        assert_eq!((delta, count), scan(&graphs));
        println!("{run} {initial} {low} {when} {count}");
    }
    println!("best={global}");
    std::fs::write("tabu_best.txt", graph(&best_graph)).unwrap();
}
