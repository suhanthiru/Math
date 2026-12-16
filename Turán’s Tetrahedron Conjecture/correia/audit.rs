// Rebuild Correia's stationarity and Gram terms from decoded integers only.
// Compile with rustc --edition=2021 -O -C overflow-checks=yes audit.rs
use std::collections::BTreeMap;
use std::io::{BufWriter, Write};

type Mask = u64;
const D: i128 = 210 * 120 * 50_000_000i128.pow(2);
const C: i128 = 100_000_000_000;

fn c2(a: usize) -> usize {
    a * a.saturating_sub(1) / 2
}
fn c3(a: usize) -> usize {
    c2(a) * a.saturating_sub(2) / 3
}
fn idx(i: usize, j: usize, k: usize) -> usize {
    let mut t = [i, j, k];
    t.sort_unstable();
    t[0] + c2(t[1]) + c3(t[2])
}
fn coords(p: &[usize]) -> Vec<usize> {
    let mut edges = Vec::new();
    for k in 2..p.len() {
        for j in 1..k {
            for i in 0..j {
                edges.push(idx(p[i], p[j], p[k]));
            }
        }
    }
    edges
}
fn take(h: Mask, positions: &[usize]) -> usize {
    let mut out = 0;
    for (i, &p) in positions.iter().enumerate() {
        out |= ((h >> p) & 1) << i;
    }
    out as usize
}
fn perms(p: &mut [usize], op: &mut impl FnMut(&[usize])) {
    fn go(p: &mut [usize], i: usize, op: &mut impl FnMut(&[usize])) {
        if i == p.len() {
            op(p);
            return;
        }
        for j in i..p.len() {
            p.swap(i, j);
            go(p, i + 1, op);
            p.swap(i, j);
        }
    }
    go(p, 0, op);
}
fn vertices(mask: usize) -> Vec<usize> {
    (0..7).filter(|i| mask >> i & 1 == 1).collect()
}
fn fours(n: usize) -> Vec<Mask> {
    (0usize..1 << n)
        .filter(|m| m.count_ones() == 4)
        .map(|m| coords(&vertices(m)).into_iter().map(|b| 1u64 << b).sum())
        .collect()
}
fn inc_masks(n: usize) -> [Mask; 7] {
    let mut incidence = [0; 7];
    for k in 2..n {
        for j in 1..k {
            for i in 0..j {
                for v in [i, j, k] {
                    incidence[v] |= 1 << idx(i, j, k);
                }
            }
        }
    }
    incidence
}

// Only permute equal-degree groups once vertices are sorted by degree.
// The number of orders yielding the minimum equals the automorphism order.
fn canonical(h: Mask, degrees: &[u32]) -> (Mask, u32) {
    let mut p = [0, 1, 2, 3, 4, 5, 6];
    p[..degrees.len()].sort_unstable_by_key(|&i| degrees[i]);
    fn dfs(h: Mask, d: &[u32], p: &mut [usize], i: usize, partial: Mask, best: &mut (Mask, u32)) {
        if i == p.len() {
            if partial < best.0 {
                *best = (partial, 1)
            } else if partial == best.0 {
                best.1 += 1
            }
            return;
        }
        for j in i..p.len() {
            if d[p[j]] != d[p[i]] {
                break;
            }
            p.swap(i, j);
            let mut new = partial;
            for b in 1..i {
                for a in 0..b {
                    new |= ((h >> idx(p[a], p[b], p[i])) & 1) << (a + c2(b) + c3(i));
                }
            }
            if new <= best.0 {
                dfs(h, d, p, i + 1, new, best);
            }
            p.swap(i, j);
        }
    }
    let mut best = (Mask::MAX, 0);
    dfs(h, degrees, &mut p[..degrees.len()], 0, 0, &mut best);
    best
}
fn census() -> BTreeMap<Mask, u32> {
    let forbidden = fours(6);
    let d6 = inc_masks(6);
    let mut bases = Vec::new();
    let mut labelled6 = 0;
    for h in 0..1 << 20 {
        if forbidden.iter().any(|q| h & q == *q) {
            continue;
        }
        labelled6 += 1;
        let d = d6.map(|bits| (h & bits).count_ones());
        if !d[..6].windows(2).all(|w| w[0] <= w[1]) {
            continue;
        }
        let (key, aut) = canonical(h, &d[..6]);
        if key == h {
            assert_eq!(720 % aut, 0);
            bases.push((h, 720 / aut));
        }
    }
    assert_eq!(bases.iter().map(|x| x.1).sum::<u32>(), labelled6);
    assert_eq!(bases.len(), 964);
    println!(
        "6 vertices: {} classes, {} labelled",
        bases.len(),
        labelled6
    );
    let d7 = inc_masks(7);
    let forbid7: Vec<_> = fours(7).into_iter().filter(|q| q >> 20 != 0).collect();
    let mut hosts = BTreeMap::new();
    let mut labelled7 = 0u64;
    for (base, mult) in bases {
        let triangles: Vec<_> = forbid7
            .iter()
            .filter(|q| base & **q != 0)
            .map(|q| q >> 20)
            .collect();
        for x in 0u64..1 << 15 {
            if triangles.iter().any(|q| x & q == *q) {
                continue;
            }
            labelled7 += mult as u64;
            let h = base | (x << 20);
            let d = d7.map(|bits| (h & bits).count_ones());
            if d.iter().any(|&i| i > d[6]) {
                continue;
            }
            let (key, aut) = canonical(h, &d);
            assert_eq!(5040 % aut, 0);
            if let Some(old) = hosts.insert(key, aut) {
                assert_eq!(old, aut);
            }
        }
    }
    let mass: u64 = hosts.values().map(|&aut| 5040 / aut as u64).sum();
    println!(
        "7 vertices: {} classes, {} labelled, orbit mass {}",
        hosts.len(),
        labelled7,
        mass
    );
    assert_eq!(hosts.len(), 1_295_600);
    assert_eq!(labelled7, 6_328_684_392);
    assert_eq!(mass, labelled7);
    hosts
}

// For each raw flag, list the row for EVERY isomorphism of its labelled
// root to the stored type. Iterate root permutations in the same order
// for all rows, identifying suffix permutations by orbit expansion.
struct Atlas {
    gram: Vec<Vec<i64>>,
    rows: Vec<Vec<usize>>,
    factor: i128,
}
fn read32(src: &mut &[u8]) -> i32 {
    let x = i32::from_le_bytes(src[..4].try_into().unwrap());
    *src = &src[4..];
    x
}
fn read64(src: &mut &[u8]) -> i64 {
    let x = i64::from_le_bytes(src[..8].try_into().unwrap());
    *src = &src[8..];
    x
}
impl Atlas {
    fn build(src: &mut &[u8], k: usize, nblocks: usize, splits: usize) -> Self {
        let m = (7 + k) / 2;
        let mut rows: Vec<Vec<usize>> = vec![Vec::new(); 1 << c3(m)];
        let mut grams = Vec::new();
        let mut root_mult = vec![0; 1 << c3(k)];
        let mut block_of = vec![None; 1 << c3(k)];
        let forbidden = fours(m);
        let mut scalar_count = 0;
        for block in 0..nblocks {
            assert_eq!(read32(src), k as i32);
            let sigma = read32(src) as usize;
            let n = read32(src) as usize;
            let rank = read32(src) as usize;
            scalar_count += n * rank;
            let masks: Vec<_> = (0..n).map(|_| read32(src) as Mask).collect();
            let v: Vec<Vec<_>> = (0..n)
                .map(|_| (0..rank).map(|_| read32(src) as i64).collect())
                .collect();
            let offset = grams.len();
            // Full rows use local column indices encoded by a common block offset below.
            for x in &v {
                let row: Vec<_> = v
                    .iter()
                    .map(|y| x.iter().zip(y).map(|(a, b)| a * b).sum::<i64>())
                    .collect();
                grams.push(row);
            }
            for h in &masks {
                assert_eq!(*h as usize & ((1 << c3(k)) - 1), sigma);
                assert_eq!(*h >> c3(m), 0);
            }
            perms(&mut (0..k).collect::<Vec<_>>(), &mut |root| {
                let r = take(sigma as u64, &coords(root));
                if let Some(i) = block_of[r] {
                    assert_eq!(i, block);
                }
                block_of[r] = Some(block);
                let old = root_mult[r];
                root_mult[r] += 1;
                perms(&mut (k..m).collect::<Vec<_>>(), &mut |tail| {
                    let order = coords(&[root, tail].concat());
                    for (i, h) in masks.iter().enumerate() {
                        let f = take(*h, &order);
                        assert_eq!(f & ((1 << c3(k)) - 1), r);
                        // Encode local and global row indices, allowing
                        // repeated appearances due to tail stabilizers.
                        let id = ((offset + i) << 16) | i;
                        if rows[f].len() == old {
                            rows[f].push(id);
                        } else {
                            assert_eq!(rows[f][old], id);
                        }
                    }
                });
            });
        }
        let mut count = 0;
        for (h, v) in rows.iter().enumerate() {
            let valid = forbidden.iter().all(|q| h as Mask & q != *q);
            assert_eq!(valid, !v.is_empty());
            if valid {
                count += 1;
                assert_eq!(v.len(), root_mult[h & ((1 << c3(k)) - 1)]);
                assert_eq!(120 % v.len(), 0);
            }
        }
        println!(
            "k={}: {} rows, {} entries, {} valid raw flags",
            k,
            grams.len(),
            scalar_count,
            count
        );
        Self {
            gram: grams,
            rows,
            factor: D / (splits as i128 * 50_000_000i128.pow(2)),
        }
    }
    fn score(&self, x: usize, y: usize) -> i128 {
        let a = &self.rows[x];
        let b = &self.rows[y];
        assert_eq!(a.len(), b.len());
        let mut total = 0i128;
        for (&i, &j) in a.iter().zip(b) {
            total += self.gram[i >> 16][j & 65535] as i128;
        }
        total * (self.factor / a.len() as i128)
    }
}

struct Split {
    a: Vec<usize>,
    b: Vec<usize>,
    common: Vec<usize>,
}
fn partitions(k: usize) -> Vec<Split> {
    let mut out = Vec::new();
    for r in 0usize..128 {
        if r.count_ones() as usize != k {
            continue;
        }
        let roots = vertices(r);
        for x in 0usize..128 {
            if x & r != 0 || 2 * x.count_ones() as usize != 7 - k {
                continue;
            }
            let y = 127 ^ x ^ r;
            if x >= y {
                continue;
            }
            let (left, right) = (vertices(x), vertices(y));
            let common = roots.iter().map(|&i| idx(i, left[0], right[0])).collect();
            let a = coords(&[roots.clone(), left].concat());
            let b = coords(&[roots.clone(), right].concat());
            out.push(Split { a, b, common });
        }
    }
    out
}
fn read_weights(src: &mut &[u8]) -> Vec<[i64; 5]> {
    let w: Vec<[i64; 5]> = (0..1024)
        .map(|_| std::array::from_fn(|_| read64(src)))
        .collect();
    perms(&mut [0, 1, 2, 3, 4], &mut |p| {
        let order = coords(p);
        for j in 0..1024 {
            for i in 0..5 {
                assert_eq!(w[take(j as u64, &order)][i], w[j][p[i]]);
            }
        }
    });
    let sums = w.iter().map(|r| r.iter().sum::<i64>());
    assert_eq!(sums.clone().min(), Some(-106628230353));
    assert_eq!(sums.max(), Some(378759837742));
    w
}

fn main() {
    let bytes = std::fs::read("cert.bin").unwrap();
    let mut src = bytes.as_slice();
    let w = read_weights(&mut src);
    let plans = [1, 3, 5].map(partitions);
    assert_eq!(plans.each_ref().map(|x| x.len()), [70, 105, 21]);
    let atlas = [
        Atlas::build(&mut src, 1, 1, 70),
        Atlas::build(&mut src, 3, 2, 105),
        Atlas::build(&mut src, 5, 23, 21),
    ];
    assert!(src.is_empty());
    let mut stream = BufWriter::new(std::fs::File::create("hosts.txt").unwrap());
    let mut best = (i128::MIN, 0);
    let mut ratio = (0i128, 1i128, 0);
    let hosts = census();
    for (h, aut) in hosts {
        let mut prod = [0i128; 3];
        let (mut wb, mut ws) = (0i128, 0i128);
        for t in 0..3 {
            for p in &plans[t] {
                let x = take(h, &p.a);
                let y = take(h, &p.b);
                prod[t] += atlas[t].score(x, y);
                if t == 2 {
                    let j = x & 1023;
                    assert_eq!(j, y & 1023);
                    for (&bit, &u) in p.common.iter().zip(&w[j]) {
                        ws += u as i128;
                        if (h >> bit) & 1 == 1 {
                            wb += u as i128;
                        }
                    }
                }
            }
        }
        let [a, b, c] = prod;
        let raw = (D / 35) * h.count_ones() as i128 + a + b + c;
        let stat = 60 * (100000 * wb - 55731 * ws);
        let value = raw + stat;
        best = best.max((value, h));
        let num = raw + D / (105 * C) * wb;
        let den = 105 * C + ws;
        assert!(den > 0);
        if num * ratio.1 > ratio.0 * den {
            ratio = (num, den, h);
        }
        writeln!(stream, "{h} {a} {b} {c} {wb} {ws} {aut}").unwrap();
        if value == 35109959657848966980 {
            println!("phi equality H={h}, terms [{a},{b},{c},{stat}], wb={wb}, ws={ws}");
        }
    }
    stream.flush().unwrap();
    println!("max D Phi={} at {}", best.0, best.1);
    assert_eq!(best.0, 35109959657848966980);
    println!(
        "max anchored ratio {}/{} at {}",
        ratio.0,
        ratio.1 * (D / (105 * C)),
        ratio.2
    );
}
