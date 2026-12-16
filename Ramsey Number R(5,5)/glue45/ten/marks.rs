#![allow(dead_code)]
include!("parts.rs");
use std::{env,fs,io::Write};
fn unpack(s:&str)->Graph{
    let b=s.as_bytes();let n=(b[0]-63) as usize;assert_eq!(b.len(),1+(n*(n-1)/2).div_ceil(6));
    let mut g=Graph{n,..Default::default()};
    for j in 1..n{for i in 0..j{
        let k=j*(j-1)/2+i;
        let v=b[1+k/6]-63;assert!(v<64);
        if v>>(5-k%6)&1!=0{g.row[i]|=1<<j;g.row[j]|=1<<i}
    }}
    g
}

fn marked(g:&Graph,i:usize)->Graph{
    let set=g.row[i];let mut h=Graph{n:set.count_ones() as usize,..Default::default()};
    for (a,j) in Bits(set).enumerate(){for (b,k) in Bits(set).enumerate(){
        if g.adj(j,k){h.row[a]|=1<<b}
    }}
    h
}
fn main(){
    let mut all=Classes::new();let mut num=0;
    for file in ["r4521.106.g6","r4521.107.g6"]{
        for s in fs::read_to_string(file).unwrap().lines(){
            let g=unpack(s);g.ok();
            for i in 0..21{
                if g.row[i].count_ones()<=10{continue}
                insert(&mut all,marked(&g,i));num+=1
            }
        }
    }
    println!("{} rare-side heavy marks {} types",num,size(&all));
    for file in ["r4523.122.g6","r4523.121.g6","r4522.114.g6"]{
        for (j,s) in fs::read_to_string(file).unwrap().lines().enumerate(){
            let g=unpack(s);g.ok();
            let mut ok=[0;4];let mut no=[0;4];
            let mut allowed=0u32;
            for i in 0..g.n{
                let a=g.row[i].count_ones() as usize-10;
                if a==0{continue}
                let h=marked(&g,i);
                if all.get(&invariant(&h,0)).is_some_and(|v|has(v,&h)){ok[a]+=1;allowed|=1<<i}else{no[a]+=1}
            }
            println!("{} {} ok {:?} no {:?} mass {} mask {}",file,j,ok,no,ok[1]+2*ok[2],allowed);
        }
    }
}
