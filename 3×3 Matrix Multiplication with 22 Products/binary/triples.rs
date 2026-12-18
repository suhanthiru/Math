//! Ranks of all lifted contractions for quotients with five triple groups.
#![allow(dead_code)]
mod space;
include!("fiber_core.rs");
use std::io::Write;
include!("starbase.rs");
struct Table{
    ops:Vec<[usize;512]>,pr:Vec<usize>,fixed:[M;16],val:[[M;512];5],
    n:u64,vis:u64,stats:[[u64;4];16],f:std::io::BufWriter<std::fs::File>,
}
impl Table{
    fn rec(&mut self,s:&mut [usize;5],m:M,d:usize,grp:&[usize]){
        if d==5{
            let mult=168/(1+grp.len())as u64;
            self.n+=1;self.vis+=mult;
            for i in 1..16{
                let k=small(m^self.fixed[i]);assert!(k!=0);if k==4{continue}
                assert!(k>=2,"rank one {} {:?}",i,s);
                self.stats[i][k-2]+=1;self.stats[i][k]+=mult;
                for z in [i].into_iter().chain(s.iter().copied()){
                    self.f.write_all(&(z as u16).to_le_bytes()).unwrap()
                }
            }
            return
        }
        if grp.is_empty(){
            for j in 0..self.pr.len(){let x=self.pr[j];s[d]=x;self.rec(s,m^self.val[d][x],d+1,&[])}
            return
        }
        let mut h=vec![];
        'x:for j in 0..self.pr.len(){
            let x=self.pr[j];h.clear();
            for &g in grp{
                let y=self.ops[g][x];if y<x{continue 'x}if y==x{h.push(g)}
            }
            s[d]=x;self.rec(s,m^self.val[d][x],d+1,&h)
        }
    }
}
fn main(){
    let g=gl();
    let ops=g.iter().map(|&x|{
        let y=*g.iter().find(|&&z|mul(x,z)==273).unwrap();
        std::array::from_fn(|u|mul(mul(x,u),y))
    }).collect::<Vec<_>>();
    let grp=(0..g.len()).filter(|&i|g[i]!=273).collect::<Vec<_>>();
    let pr=(0..512).filter(|&x|mul(x,x)==x).collect::<Vec<_>>();assert_eq!(pr.len(),58);
    for id in std::env::args().skip(1){
        let id=id.parse().unwrap();let z=geom(id);
        let mut a=Table{ops:ops.clone(),pr:pr.clone(),fixed:z.lt,val:std::array::from_fn(|j|std::array::from_fn(|p|block(z.h[j],p))),n:0,vis:0,stats:[[0;4];16],f:std::io::BufWriter::new(std::fs::File::create(format!("tr{}.sta",id)).unwrap())};
        a.rec(&mut [0;5],0,0,&grp);a.f.flush().unwrap();
        assert_eq!(a.vis,58u64.pow(5));
        println!("{} {} {} {:?} {:?} {:?}",id,a.n,a.vis,z.h,z.u,a.stats)
    }
}
