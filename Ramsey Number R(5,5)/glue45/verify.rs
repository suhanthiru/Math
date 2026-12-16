// Independent verifier of the minimum-codegree exclusion.
// No solver, extra packages, generated C++ code or intermediate CSV files.
use std::collections::{HashMap, HashSet, BTreeMap};
use std::fs;
use std::time::Instant;
mod boards;
mod records;
mod matchings;

include!("common.rs");
fn main(){
    let start=Instant::now();
    let a:Vec<_>=std::env::args().collect();
    if a.len()==3 && a[1]=="--trees"{
        boards::read(&a[2],&start);
        println!("Local trees only. Pair coverage not tested.");return;
    }
    if a.len()==3 && a[1]=="--census"{
        records::read(&a[2],&start);
        println!("Census only. Pair coverage not tested.");return;
    }
    assert!(a.len()==3,"Usage: verify ../upper/r45_24.g6 min.trees");
    let mut cert=boards::read(&a[2],&start);
    let groups=records::read(&a[1],&start);
    matchings::cover(groups,&mut cert,&start);
    println!("VERIFIED with the published census theorem. Own-colour codegree >= n-42 at n >= 43. {:.2?}",start.elapsed());
}
