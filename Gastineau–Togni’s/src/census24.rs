//! One representative per unrooted isomorphism class of order 24
//! with a bridge. Each row points to two independently certified sides.
//! Compare the separate labeled bridge-moment recurrence in verify24.py.
mod graph;
use graph::*;
use std::{
    collections::HashSet,
    fs::File,
    io::{BufWriter, Write},
};

const N: usize = 24;

fn joined(left: Graph, right: &Graph) -> Graph {
    let mut z = left;
    z.n += right.n;
    assert_eq!(z.n, N);
    for j in 0..right.n {
        z.adj[left.n + j] = right.adj[j] << left.n;
    }
    z.add((0, left.n));
    z
}

// Exact 276-bit upper triangle of the canonical form. Hash collisions
// do not identify distinct keys.
fn key(g: &Graph) -> [u32; 9] {
    let mut k = [0u32; 9];
    for j in 1..N {
        for i in Members(g.adj[j] & ((1 << j) - 1)) {
            let pos = j * (j - 1) / 2 + i;
            k[pos / 32] |= 1 << (pos % 32)
        }
    }
    k
}

fn bridges(g: &Graph) -> usize {
    fn visit(
        g: &Graph, u: usize, parent: usize, count: &mut usize,
        order: &mut [usize; N], time: &mut usize,
    ) -> usize {
        *time += 1;
        order[u] = *time;
        let mut low = order[u];
        for v in Members(g.adj[u]) {
            if v == parent {continue;}
            if order[v] != 0 {
                low = low.min(order[v]);
            } else {
                let back = visit(g, v, u, count, order, time);
                low = low.min(back);
                if back > order[u] { *count += 1; }
            }
        }
        low
    }
    let mut count = 0;
    let mut order = [0; N];
    let mut time = 0;
    visit(g, 0, N, &mut count, &mut order, &mut time);
    assert_eq!(time, N);
    assert!(count > 0);
    count
}

fn main() {
    let mut out = BufWriter::new(File::create("results/bridges24.tsv").unwrap());
    writeln!(out, "s\tleft\tright\tbridges\taut").unwrap();
    let mut seen = HashSet::new();
    let mut counts = [0usize; N];
    let mut mass = [0u128; N];
    let fact: u128 = (1..=N as u128).product();
    for s in [5, 7, 9, 11] {
        // Duplicates on the small side are unnecessary. Its root
        // is uniquely characterized by degree, so canon preserves it.
        let mut small = Vec::new();
        let mut first = HashSet::new();
        let mut i = 0;
        halves(s, &mut |g| {
            if first.insert(g.canon().0) {
                small.push((i, *g))
            }
            i += 1;
        });
        let mut j = 0;
        let start = seen.len();
        halves(N-s, &mut |h| {
            for &(id, g) in &small {
                let z = joined(g, h);
                assert!(z.cubic());
                let (can, aut) = z.canon();
                if seen.insert(key(&can)) {
                    let b = bridges(&z);
                    counts[b] += 1;
                    assert_eq!(fact % aut as u128, 0);
                    mass[b] += fact / aut as u128;
                    writeln!(out, "{s}\t{id}\t{j}\t{b}\t{aut}").unwrap();
                }
            }
            j += 1;
        });
        println!("split {}+{} left={} right={} new={}", s,N-s,small.len(),j,seen.len()-start);
    }
    out.flush().unwrap();
    for i in 1..N {
        if counts[i] > 0 {
            println!("bridges={i} classes={} labeled={}",counts[i],mass[i]);
        }
    }
    println!("classes={} labeled={}", seen.len(), mass.iter().sum::<u128>());
}
