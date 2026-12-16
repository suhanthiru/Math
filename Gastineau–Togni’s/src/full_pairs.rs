// Complete second enumeration. No symmetry beyond one fixed link.
// No local pruning on conflicts: generate every two dense domain sets and
// every permutation. Check the square restriction only at the leaves. Test
// distances by actual closed neighborhoods, not the four-slot formula.
mod graph;
use graph::*;
use std::fs::File;
use std::io::{BufWriter, Write};
fn domains(n: usize) -> Vec<Vec<usize>> {
    (1u32..1 << n)
        .filter(|s| s & 1 != 0 && (0..n).all(|j| s & ((1 << j) | (1 << ((j + 1) % n))) != 0))
        .map(|s| Members(s).collect())
        .collect()
}
fn increase(s: &mut [usize]) -> bool {
    let Some(i) = (1..s.len()).rev().find(|&j| s[j - 1] < s[j]) else {
        return false;
    };
    let k = (i..s.len()).rev().find(|&j| s[i - 1] < s[j]).unwrap();
    s.swap(i - 1, k);
    s[i..].reverse();
    true
}
fn main() {
    let mut file = BufWriter::new(File::create("proofs/words.txt").unwrap());
    for n in (5..=11).step_by(2) {
        for m in (n..=11).step_by(2) {
            let mut base = Graph::empty(n + m);
            for i in 0..n {
                base.add((i, (i + 1) % n))
            }
            for j in 0..m {
                base.add((n + j, n + (j + 1) % m))
            }
            let mut cnt = [0u64; 3];
            let dm = domains(m);
            for a in domains(n) {
                for b in dm.iter().filter(|b| b.len() == a.len()) {
                    let mut ys = b.clone();
                    let consecutive: Vec<_> = (0..a.len())
                        .filter(|&i| a[(i + 1) % a.len()] == (a[i] + 1) % n)
                        .collect();
                    loop {
                        cnt[0] += 1;
                        if consecutive.iter().all(|&i| {
                            let dist = ys[i].abs_diff(ys[(i + 1) % a.len()]);
                            dist != 1 && dist != m - 1
                        }) {
                            cnt[1] += 1;
                            let mut g = base;
                            for (&x, &y) in a.iter().zip(ys.iter()) {
                                g.add((x, n + y))
                            }
                            let closed =
                                |u: usize, v: usize| g.adj[u] | g.adj[v] | (1 << u) | (1 << v);
                            if (0..n).all(|i| {
                                let left = closed(i, (i + 1) % n);
                                (0..m).all(|j| left & closed(n + j, n + (j + 1) % m) != 0)
                            }) {
                                cnt[2] += 1;
                                let mut w = vec![b'-'; n];
                                for (&x, &y) in a.iter().zip(ys.iter()) {
                                    w[x] = b"0123456789a"[y]
                                }
                                writeln!(file, "{n} {m} {}", String::from_utf8(w).unwrap())
                                    .unwrap();
                            }
                        }
                        if !increase(&mut ys[1..]) {
                            break;
                        }
                    }
                }
            }
            println!(
                "n={n} m={m} dense={} square-free-links={} stuck={}",
                cnt[0], cnt[1], cnt[2]
            )
        }
    }
}
