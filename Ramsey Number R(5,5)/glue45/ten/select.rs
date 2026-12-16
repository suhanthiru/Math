#![allow(dead_code)]
include!("parts.rs");
use std::{env,fs,io::Write};
fn unpack(s:&str)->Graph{
    let b=s.as_bytes();assert_eq!(b.len(),36);assert_eq!(b[0],84);
    let mut g=Graph{n:21,..Default::default()};
    for j in 1..21{for i in 0..j{
        let k=j*(j-1)/2+i;
        let v=b[1+k/6]-63;assert!(v<64);
        if v>>(5-k%6)&1!=0{g.row[i]|=1<<j;g.row[j]|=1<<i}
    }}
    g
}
fn main(){
    let dest=env::args().nth(1).unwrap();
    let mut f=fs::File::create(dest).unwrap();let mut all=Classes::new();
    let mut report=BTreeMap::new();
    let mut dump=|g:Graph|{
        g.ok();assert!(!g.clique(mask(21),4)&&!g.complement().clique(mask(21),5));
        assert!((0..21).all(|j|g.row[j].count_ones()>=10));
        if insert(&mut all,g){
            let m=(0..21).map(|i|Bits(g.row[i]).map(|j|(g.row[i]&g.row[j]).count_ones()).sum::<u32>()/2).min().unwrap();
            *report.entry((g.edges(),m)).or_insert(0u32)+=1;
            write!(f,"21").unwrap();for row in &g.row[..21]{write!(f," {}",row).unwrap()}
            writeln!(f).unwrap()
        }
    };
    for e in [106,107]{
        for line in fs::read_to_string(format!("r4521.{}.g6",e)).unwrap().lines(){
            let g=unpack(line);assert_eq!(g.edges(),e);dump(g)
        }
    }
    let mut order=vec![];
    for line in fs::read_to_string("regular21.txt").unwrap().lines(){
        let mut g=Graph{n:21,..Default::default()};
        let mut it=line.split_whitespace().skip(4);
        for i in 0..21{g.row[i]=it.next().unwrap().parse().unwrap()}
        assert_eq!(it.next(),None);assert_eq!(g.edges(),105);
        order.push(g)
    }
    order.sort_by_key(|g|g.row);
    for g in order{dump(g)}
    println!("{} distinct graphs {:?}",size(&all),report)
}
use std::collections::BTreeMap;
