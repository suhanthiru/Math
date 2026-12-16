mod graph;
use graph::*;
use std::{
    collections::HashMap,
    fs::File,
    io::{BufWriter, Write},
};

fn side_list(n: usize) -> Vec<Graph> {
    let mut v = Vec::new();
    halves(n, &mut |g| v.push(*g));
    v
}
fn candidates(n: usize, send: &mut dyn FnMut(Graph)) {
    if n == 4 {
        send(Graph::of(
            4,
            &[(0, 1), (0, 2), (0, 3), (1, 2), (1, 3), (2, 3)],
        ));
        return;
    }
    let (a, b) = (n - 2, n - 1);
    for mut g in load(n - 2) {
        g.n = n;
        let es = g.edges();
        for (i, &(u, v)) in es.iter().enumerate() {
            let mut h = g;
            h.adj[u] ^= 1 << v;
            h.adj[v] ^= 1 << u;
            h.add((u, a));
            h.add((v, a));
            h.add((a, b));
            for &(x, y) in &es[..i] {
                let mut z = h;
                z.adj[x] ^= 1 << y;
                z.adj[y] ^= 1 << x;
                z.add((x, b));
                z.add((y, b));
                send(z)
            }
        }
    }
    if n >= 8 {
        for mut g in load(n - 4) {
            g.n = n;
            let c = n - 4;
            let d = n - 3;
            for (u, v) in g.edges() {
                let mut h = g;
                h.adj[u] ^= 1 << v;
                h.adj[v] ^= 1 << u;
                for e in [(u, a), (v, b), (a, c), (a, d), (b, c), (b, d), (c, d)] {
                    h.add(e)
                }
                send(h)
            }
        }
    }
    for m in (5..=n / 2).step_by(2) {
        let left = side_list(m);
        halves(n - m, &mut |right| {
            for h in &left {
                let mut z = *h;
                z.n = n;
                for i in 0..right.n {
                    z.adj[i + m] = right.adj[i] << m
                }
                z.add((0, m));
                send(z)
            }
        });
    }
}

fn main() {
    let limit = std::env::args()
        .nth(1)
        .unwrap_or_else(|| "18".to_owned())
        .parse::<usize>()
        .unwrap();
    let start = std::env::args()
        .nth(2)
        .unwrap_or_else(|| "4".to_owned())
        .parse::<usize>()
        .unwrap();
    for n in (start..=limit).step_by(2) {
        let t = std::time::Instant::now();
        let mut count = 0;
        let mut reps = HashMap::new();
        candidates(n, &mut |g| {
            assert!(g.connected() && g.cubic());
            count += 1;
            let (c, a) = g.canon();
            if let Some(prev) = reps.insert(c, a) {
                assert_eq!(prev, a)
            }
        });
        let mut data: Vec<_> = reps.into_iter().map(|(g, a)| (g.g6(), a)).collect();
        data.sort_unstable();
        let mut f = BufWriter::new(File::create(format!("results/c{n}.g6")).unwrap());
        let mut fa = BufWriter::new(File::create(format!("results/c{n}.aut")).unwrap());
        for (word, a) in &data {
            writeln!(f, "{}", word).unwrap();
            writeln!(fa, "{}", a).unwrap()
        }
        println!(
            "n={n} generated={count} distinct={} seconds={:.3}",
            data.len(),
            t.elapsed().as_secs_f64()
        );
    }
}
