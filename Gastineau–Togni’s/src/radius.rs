//! Sharpness exploration. A connected obstruction with a free
//! incidence can be extended to connected cubic graphs of arbitrary size.
mod graph;
mod packing;
use graph::*;
use packing::Instance;

fn fails(g: &Graph, k: usize) -> bool {
    Instance::radius(g, k).solve().is_none()
}

fn main() {
    let k = std::env::args().nth(1).unwrap_or_else(||"4".to_string()).parse().unwrap();
    for n in (4..=18).step_by(2) {
        let mut bad = 0;
        for g in load(n) {
            if !fails(&g,k) {continue;}
            bad += 1;
            for (x,y) in g.edges() {
                let mut h = g;
                h.adj[x] ^= 1 << y;
                h.adj[y] ^= 1 << x;
                if h.connected() && fails(&h,k) {
                    println!("edge-deleted obstruction with k={k} n={n} edge=({x},{y}) {} from {}", h.g6(), g.g6());
                    return;
                }
            }
        }
        println!("k={k} cubic n={n} failed={bad}");
        let mut witness = None;
        halves(n+1,&mut |h| {
            if witness.is_none() && fails(h,k) {
                witness = Some(*h)
            }
        });
        if let Some(h)=witness {
            println!("one-port obstruction with k={k} n={} {}", n+1, h.g6());
            return;
        }
        println!("k={k} side n={} passed",n+1);
    }
}
