#![allow(dead_code)]
mod space;
include!("fiber_core.rs");
include!("leafpart.rs");
include!("leafbasis.rs");
fn main(){
    let mut it=std::env::args().skip(1);
    let r=std::fs::read(it.next().unwrap()).unwrap();
    let stride=it.next().unwrap().parse::<usize>().unwrap();
    let mut stats=BTreeMap::new();let mut hist=BTreeMap::new();
    let mut sums=[[0u128;6];2];
    for (i,x) in r.chunks_exact(104).enumerate().step_by(stride){
        let(t,f)=row(x);
        let groups=decompose(&f);
        let mut a=1u128;let mut b=1u128;let mut s=0;
        for g in groups{
            let (l,r)=leaves(&f,&g);
            a*=l as u128;b*=r.len()as u128;
            let n=g.mask.count_ones();
            *stats.entry((n,l,r.len())).or_insert(0u64)+=1;
            let mut p=[0;81];let mut z=0;
            for list in r{for (x,y)in list{
                let mut v=atom(x,y);
                while v!=0{
                    let j=v.trailing_zeros()as usize;
                    if p[j]==0{p[j]=v;z+=1;break}
                    v^=p[j]
                }
            }}
            s+=z;
        }
        *hist.entry((t&1,s)).or_insert(0usize)+=1;
        let y=&mut sums[t&1];
        y[0]+=1;y[1]+=a;y[2]+=b;y[3]=y[3].max(a);y[4]=y[4].max(b);y[5]+=s as u128;
        if i%(1000*stride)==0{println!("{} {:?}",i,sums)}
    }
    println!("totals {:?}",sums);
    println!("dim {:?}",hist);
    println!("components {:?}",stats);
}
