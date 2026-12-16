// Pilot on opposite-colour root neighbourhoods, threshold 18.
include!("../regular/multiple/graph.rs");
use std::{fs};
fn read(name:&str)->Vec<Graph>{
    fs::read_to_string(name).unwrap().lines().filter(|s|!s.trim().is_empty()).map(|line|{
        let w:Vec<usize>=line.split_whitespace().map(|x|x.parse().unwrap()).collect();
        let n=w[0];let mut g=Graph{n,..Default::default()};
        for i in 0..n{g.row[i]=w[i+1] as u32}g.ok();g
    }).collect()
}

fn main(){
    let replay=read("local18.txt");let supplied=read("discovery18.txt");
    assert_eq!(replay.len(),24);assert_eq!(supplied.len(),24);
    let mut used=0;
    for (i,a) in supplied.iter().enumerate(){
        let b:Vec<_>=replay.iter().enumerate().filter(|(_,h)|same(a,h,0)).collect();
        assert_eq!(b.len(),1);let j=b[0].0;
        println!("{} {}",i,j);
        used|=1u32<<j;
    }
    assert_eq!(used,mask(24));
    println!("VERIFIED all checked and supplied classes match exactly once")
}
