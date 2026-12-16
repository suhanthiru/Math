//! Find size-minimal packings of each small cubic input. The lower
//! bounds for ordinary partial colorings are checked by lower.py.
mod graph;
mod packing;
use graph::*;
use packing::*;
use std::{
    fs::File,
    io::{BufWriter, Write},
};

fn main() {
    for n in (4..=18).step_by(2) {
        let mut out = BufWriter::new(File::create(format!("results/c{n}.min")).unwrap());
        let mut counts = [0usize; MAX];
        let mut exceptions = 0;
        for g in load(n) {
            let p = Instance::new(&g);
            let mut answer = None;
            // A special edge uses at least four vertices in its
            // closed endpoint neighborhood, and these are disjoint.
            for k in 0..=n/4 {
                if let Some(sol) = p.at_most(k) {
                    assert_eq!(sol[..p.m].iter().filter(|&&c| c == 3).count(), k);
                    counts[k] += 1;
                    answer = Some(p.colors(&sol));
                    break;
                }
            }
            if let Some(word) = answer {
                writeln!(out, "{word}").unwrap()
            } else {
                writeln!(out, "UNSAT").unwrap();
                exceptions += 1
            }
        }
        assert_eq!(exceptions, usize::from(n == 10 || n == 12));
        out.flush().unwrap();
        println!("n={n} sizes 0..4={:?} exceptions={exceptions}", &counts[..=4])
    }
}
