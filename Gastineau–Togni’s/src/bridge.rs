mod graph;
mod packing;
use graph::*;
use packing::*;
use std::{
    fs::File,
    io::{BufWriter, Write},
};

fn main() {
    let max = std::env::args()
        .nth(1)
        .unwrap_or_else(|| "19".into())
        .parse::<usize>()
        .unwrap();
    let min = std::env::args()
        .nth(2)
        .unwrap_or_else(|| "5".into())
        .parse::<usize>()
        .unwrap();
    for n in (min..=max).step_by(2) {
        let t = std::time::Instant::now();
        let mut file = BufWriter::new(File::create(format!("results/h{n}.col")).unwrap());
        let mut by_size = [0; MAX];
        halves(n, &mut |g| {
            assert!(
                g.connected()
                    && g.adj[0].count_ones() == 2
                    && (1..n).all(|i| g.adj[i].count_ones() == 3)
            );
            let mut q = Instance::new(g);
            q.forbid(g.grow(1));
            // The matching capacity bound already rules out zero.
            for cost in 1..=q.m {
                if let Some(sol) = q.at_most(cost) {
                    assert_eq!(sol[..q.m].iter().filter(|&&c| c == 3).count(), cost);
                    file.write_all(&q.packed(&sol)).unwrap();
                    by_size[cost] += 1;
                    return;
                }
            }
            panic!("no packing with a root buffer {}", g.g6())
        });
        file.flush().unwrap();
        println!(
            "H({n}) occurrences={} root>=2 special[1..6]={:?} seconds={:.3}",
            by_size.iter().sum::<usize>(),
            &by_size[1..=6],
            t.elapsed().as_secs_f64()
        )
    }
}
