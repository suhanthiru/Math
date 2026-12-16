//! Enumerate the connected simple graphs with all degrees two or three.
//! Tables are scratch space. Independent checks in verify_rank.py.
mod graph;
mod packing;
use graph::*;
use packing::*;
use std::collections::HashMap;
use std::io::{BufWriter, Write};

type Layer = HashMap<Graph, u64>;

fn insert(h: Graph, next: &mut Layer) {
    if h.connected() {
        let (canon, a) = h.canon();
        if let Some(old) = next.insert(canon, a) {
            assert_eq!(old, a);
        }
    }
}

// If the deficient vertices are a clique, there are at most three.
// The three-vertex case is C3. In the two-vertex case either suppress
// a deficient vertex or remove a triangle separated by a bridge.
fn seeds(n: usize, k: usize, next: &mut Layer) {
    match k {
        0 => {
            for g in load(n) {
                insert(g, next);
            }
        }
        1 => halves(n, &mut |h| insert(*h, next)),
        2 => {
            halves(n - 1, &mut |h| {
                for j in Members(h.adj[0]) {
                    let mut g = *h;
                    g.n += 1;
                    g.adj[0] ^= 1 << j;
                    g.adj[j] ^= 1;
                    g.add((j, n - 1));
                    g.add((0, n - 1));
                    insert(g, next);
                }
            });
            halves(n - 3, &mut |h| {
                let mut g = *h;
                g.n += 3;
                g.add((0, n - 3));
                g.add((n - 3, n - 2));
                g.add((n - 2, n - 1));
                g.add((n - 1, n - 3));
                insert(g, next);
            });
        }
        3 if n == 3 => insert(Graph::of(3, &[(0, 1), (1, 2), (2, 0)]), next),
        _ => (),
    }
}

fn layer(n: usize, k: usize, prev: &Layer) -> Layer {
    let mut next = Layer::new();
    seeds(n, k, &mut next);
    // Otherwise add an edge between two nonadjacent deficient
    // vertices. Reverse this by deleting a 3--3 edge.
    for h in prev.keys() {
        for (u, v) in h.edges() {
            if h.adj[u].count_ones() == 3 && h.adj[v].count_ones() == 3 {
                let mut g = *h;
                g.adj[u] ^= 1 << v;
                g.adj[v] ^= 1 << u;
                insert(g, &mut next);
            }
        }
    }
    next
}

fn main() {
    let limit = std::env::args().nth(1).unwrap().parse::<usize>().unwrap();
    assert!((3..=18).contains(&limit));
    let mut out = BufWriter::new(std::fs::File::create(format!(".cache/rank{limit}.tsv")).unwrap());
    let mut count = 0usize;
    for n in 3..=limit {
        let mut prev = Layer::new();
        for k in (n % 2..=n).step_by(2) {
            prev = layer(n, k, &prev);
            let mut sorted: Vec<_> = prev.iter().collect();
            sorted.sort_unstable_by_key(|(g, _)| *g);
            let mut stats = [0usize; 6];
            for (g, a) in sorted {
                let mut p = Instance::new(g);
                let twos: Mask = (0..n).filter(|&i| g.adj[i].count_ones() == 2)
                                  .fold(0, |m, i| m | (1 << i));
                assert_eq!(twos.count_ones() as usize,k);
                assert_eq!(p.m * 2, 3 * n - k);
                p.forbid(twos);
                let mut word = "UNSAT".to_owned();
                let mut cost = 5;
                for r in 0..=n/4 {
                    if let Some(sol) = p.at_most(r) {
                        word = p.colors(&sol);
                        cost = r;
                        break;
                    }
                }
                stats[cost] += 1;
                writeln!(out,"{}\t{a}\t{word}",g.g6()).unwrap();
            }
            count += prev.len();
            println!("n={n} twos={k} distinct={} packed_0_to_4_and_exceptions={stats:?}",prev.len());
        }
        out.flush().unwrap();
        println!("through n={n} graphs={count}");
    }
}
