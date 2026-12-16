//! Census of allowed masks at the coordinate adjoined to the top row.
#![allow(dead_code)]
mod space;
include!("fiber_core.rs");
use std::io::{BufRead,BufReader};
use std::collections::BTreeMap;
fn bp(t:usize,v:usize)->usize{(t&1)*v|((t>>1)&1)*(v<<3)|((t>>2)&1)*(v<<6)}
fn res(t:usize,b:usize)->usize{b^bp(t,b>>(3*t.trailing_zeros())&7)}
fn main(){
    let mut it=std::env::args().skip(1);
    let inp=it.next().unwrap();let n=it.next().unwrap().parse::<usize>().unwrap();
    let mut hist=BTreeMap::new();let mut hi=BTreeMap::new();
    let mut nlist=0;
    for l in BufReader::new(std::fs::File::open(inp).unwrap()).lines().take(n){
        let u=l.unwrap();let mut p=u.split_whitespace();
        let s:[Term;14]=std::array::from_fn(|_|std::array::from_fn(|_|p.next().unwrap().parse::<usize>().unwrap()));
        assert!(p.next().is_none());
        for t in 1..8{
            let mut mat=[0u128;81];let mut kn=0;
            let mut cnt=0;let mut ord=0;
            for &[a,b,c]in &s{
                let b=res(t,b);
                if b==0{cnt+=1;continue}
                let mut v=atom(b,c);
                while v!=0{
                    let j=v.trailing_zeros()as usize;
                    if mat[j]==0{mat[j]=v;break}
                    v^=mat[j]
                }
                if v==0{kn+=1}
                let i=parity((a>>3)&t)as usize;
                let j=parity((a>>6)&t)as usize;
                ord|=1<<((i&(1^(t&1)))|j<<1);
            }
            let d=match (ord as u32&14).count_ones(){0=>0,1=>1,_=>2};
            assert!(kn>=d);
            *hist.entry((t&1,kn-d,cnt,d)).or_insert(0u64)+=1;
            *hi.entry((t&1,kn-d)).or_insert(0u64)+=1
        }
        nlist+=1
    }
    println!("{} {:?}",nlist,hi);
    println!("{:?}",hist)
}
