//! Enumerate complete sign assignments for the alternating order on an arm.
//! Compile with rustc --edition 2021 -O --cfg arm_mode src/arms.rs
#[allow(dead_code)]
mod paths;
use std::io::{self,BufRead};

fn main(){
    let mut graphs=0;
    let mut pairs=0_u64;
    let mut nodes=0_u64;
    let mut space=0_u128;
    let mut hits=0_u64;
    let force=!std::env::args().any(|s|s=="--no-force");
    for line in io::stdin().lock().lines(){
        let s=line.unwrap();
        let code=s.as_bytes();
        let n=(code[0]-63) as usize;
        assert!(n<=40);
        assert_eq!(code.len(),1+(n*(n-1)/2).div_ceil(6));
        let mut e=Vec::new();
        let mut row=vec![Vec::with_capacity(3);n+1];
        for b in 1..n {for a in 0..b{
            let k=b*(b-1)/2+a;
            if (code[1+k/6]-63)&(32>>(k%6))!=0 {
                e.push((a,b));
                row[a].push(b);
                row[b].push(a);
            }
        }}
        assert!(row[..n].iter().all(|r|r.len()==3));
        graphs+=1;
        for (i,&(a,b)) in e.iter().enumerate(){for j in i+1..e.len(){
            let (c,d)=e[j];
            if a==c||a==d||b==c||b==d{continue}
            let mut neigh=row.clone();
            neigh[n].extend([a,c,b,d]);
            for (u,v) in [(a,b),(b,a),(c,d),(d,c)]{
                let r=&mut neigh[u];
                let idx=r.iter().position(|&x| x==v).unwrap();
                r[idx]=n;
                // Site-first labeling and increasing neighbors in peel.py.
                r.sort_by_key(|&x| if x==n {0} else {x+1});
            }
            pairs+=1;
            let (search,weight,solutions)=paths::arms::enumerate(&neigh,force);
            nodes+=search;
            space+=weight;
            hits+=solutions.len() as u64;
            for k in solutions {
                assert_eq!(k>>n,0);
                println!("{s} {i} {j} {k:x}");
            }
        }}
    }
    eprintln!("{graphs} {pairs} {nodes} {space} {hits}");
}
