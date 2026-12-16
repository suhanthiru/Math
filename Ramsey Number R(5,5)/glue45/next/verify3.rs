// Independent checker for the two minimum-degree endpoints with the
// next possible codegree. Input: graph6 census and local refutations only.
use std::collections::{HashMap, HashSet, BTreeMap};
use std::fs;
use std::time::Instant;
include!("../common.rs");
#[path="../boards.rs"] mod boards;
mod cores;
mod records8;
mod match8;

fn main(){
    let clock=Instant::now();
    let args=std::env::args().collect::<Vec<_>>();
    assert!(args.len()==3,"Usage: verify3 ../../upper/r45_24.g6 all.trees");
    let jobs=std::env::var("THREADS").map_or(4,|t|t.parse::<usize>().unwrap());
    assert!(jobs>0);
    let proof=if args[2]=="--counts" {None} else {Some(boards::read(&args[2],&clock))};
    let (col,groups)=records8::census(&args[1],jobs,&clock);
    match8::cover(&groups,&col,proof.as_ref(),jobs,&clock);
    if proof.is_some(){
        println!("VERIFIED with the published census theorem. At order 43 no edge of own-colour codegree one has both endpoint degrees 18 in that colour. {:.2?}",clock.elapsed());
    }else{
        println!("Counts only. No proof of nonexistence checked.");
    }
}
