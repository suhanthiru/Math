//! First centre outside U, transverse term inside U, for five triple groups.
//! Enumerate rank <= 3 contractions up to the common GL_3 on the middle index.
#![allow(dead_code)]
mod space;
include!("fiber_core.rs");
include!("starbase.rs");
use std::io::Write;
type Op=[usize;512];
struct Quad{p:[usize;4],fix:Vec<usize>}
fn quads(ops:&[Op],pr:&[usize],out:&mut Vec<Quad>,p:&mut [usize;4],d:usize,grp:&[usize]){
    if d==4{out.push(Quad{p:*p,fix:grp.to_vec()});return}
    let mut h=vec![];
    'outer:for &x in pr{
        h.clear();
        for &i in grp{
            let y=ops[i][x];if y<x{continue 'outer}if y==x{h.push(i)}
        }
        p[d]=x;quads(ops,pr,out,p,d+1,&h)
    }
}
// Left restriction annihilates the B support of Block(h, -).
fn kill(h:usize)->[M;9]{
    let mut mask=[0;9];let a=(0..3).map(|i|h>>(3*i)&7).find(|&x|x!=0).unwrap();
    let v=(0..3).fold(0,|v,j|v^((a>>j&1)<<(3*j)));
    let k=v.trailing_zeros()as usize;
    for j in 0..9{
        mask[j]=(1u128<<j)^if j>=k&&j<k+3{(v<<(j-k))as M}else{0}
    }
    for j in 0..9{
        assert_eq!(rest(block(h,1<<j),&mask),0);
    }
    mask
}
fn rest(mut z:M,mask:&[M;9])->M{
    let mut m=0;
    while z!=0{
        let i=z.trailing_zeros()as usize;z&=z-1;m^=mask[i%9]<<(9*(i/9))
    }
    m
}
fn main(){
    let g=gl();
    let ops:Vec<Op>=g.iter().map(|&x|{
        let y=*g.iter().find(|&&z|mul(x,z)==273).unwrap();
        std::array::from_fn(|u|mul(mul(x,u),y))
    }).collect();
    let grp=(0..g.len()).filter(|&i|g[i]!=273).collect::<Vec<_>>();
    let pr=(0..512).filter(|&x|mul(x,x)==x).collect::<Vec<_>>();assert_eq!(pr.len(),58);
    let mut qs=vec![];
    quads(&ops,&pr,&mut qs,&mut [0;4],0,&grp);
    assert_eq!(qs.iter().map(|q|168u64/(1+q.fix.len()as u64)).sum::<u64>(),58u64.pow(4));
    let mut all=vec![];
    for b in 0..8{
        let e=(b&1)*273^((b>>1)&1)*256^(b>>2)*2;
        let mut orbit=ops.iter().map(|x|x[e]).collect::<Vec<_>>();orbit.sort();orbit.dedup();
        assert_eq!(orbit.len(),[1,1,28,28,21,21,84,84][b]);
        for x in orbit{assert!(!all.iter().any(|&(_,p)|p==x));all.push((b,x))}
    }
    assert_eq!(all.len(),268);
    for id in std::env::args().skip(1){
        let id=id.parse().unwrap();let z=geom(id);
        let val:[[M;512];5]=std::array::from_fn(|j|std::array::from_fn(|p|block(z.h[j],p)));
        for j in 0..5{
            let mut log=std::io::BufWriter::new(std::fs::File::create(format!("jo{}_{}.bin",id,j)).unwrap());
            let mut stats=[[[0u64;4];8];16];
            let others=(0..5).filter(|&i|i!=j).collect::<Vec<_>>();
            let mask=kill(z.h[j]);let mut count=0;let mut pass=0;
            let fs=z.lt.map(|v|rest(v,&mask));
            let shift:[[M;512];5]=std::array::from_fn(|i|val[i].map(|v|rest(v,&mask)));
            for q in &qs{
                let mut p=[0;5];let mut m=0;let mut t=0;
                for i in 0..4{let k=others[i];p[k]=q.p[i];m^=val[k][p[k]];t^=shift[k][p[k]]}
                for r in 1..16{
                    if small(t^fs[r])>3{continue}
                    pass+=1;
                    for &(b,x)in &all{
                        let k=small(m^z.lt[r]^val[j][x]);if k>3{continue}
                        if q.fix.iter().any(|&i|ops[i][x]<x){continue}
                        let mult=168u64/(1+q.fix.iter().filter(|&&i|ops[i][x]==x).count()as u64);
                        stats[r][b][k]+=mult;count+=1;
                        p[j]=x;
                        for n in [r,b,k].into_iter().chain(p){log.write_all(&(n as u16).to_le_bytes()).unwrap()}
                    }
                }
            }
            log.flush().unwrap();
            let mins=stats.map(|f|f.map(|a|a.iter().position(|&n|n>0).unwrap_or(4)));
            println!("{} {} {} {} {} {:?}",id,j,qs.len(),pass,count,mins)
        }
    }
}
