//! Deduplicate 14-term projected spaces and inspect all extra simple sums.
use std::io::{BufRead,BufReader,Write,BufWriter};
use std::collections::{BTreeMap,BTreeSet};
type Record=[u16;42];
type Part=[u16;14];
fn simple(x:u64)->bool{
    if x==0{return false}
    let mut u=x;while u&511==0{u>>=9}
    let v=u&511;u>>=9;
    while u!=0{if u&511!=0&&u&511!=v{return false}u>>=9}
    true
}
fn main(){
    let args=std::env::args().skip(1).collect::<Vec<_>>();
    let go=args[1].parse::<usize>().unwrap();
    let mut stats=BTreeMap::new();let mut groups=BTreeSet::new();let mut profiles=BTreeSet::new();
    let mut n=0;let mut done=0usize;
    let mut out=BufWriter::new(std::fs::File::create(&args[2]).unwrap());
    for l in BufReader::new(std::fs::File::open(&args[0]).unwrap()).lines().take(go){
        let l=l.unwrap();let v:Vec<u16>=l.split_whitespace().map(|x|x.parse().unwrap()).collect();
        let a:Part=std::array::from_fn(|j|v[3*j]);
        assert!(a.windows(2).all(|t|t[0]<=t[1]));
        let mut key=[0u16;28];let mut z=a;let mut d=0;
        for j in 0..14{
            let mut u=v[3*j+1];
            let i=a[j];
            if j==0||a[j-1]!=i{d=j}
            let mut c=[0u16;9];
            for h in d..j{let x=key[2*h+1];c[x.ilog2()as usize]=x}
            for k in (0..9).rev(){if u>>k&1!=0{u^=c[k]}}
            assert!(u!=0);
            for h in d..j{if key[2*h+1]>>u.ilog2()&1!=0{key[2*h+1]^=u}}
            key[j*2]=i;key[j*2+1]=u;
            for k in (d+1..=j).rev(){if key[2*k+1]<key[2*k-1]{key.swap(2*k+1,2*k-1)}}
            z[j]=(j+1-d)as u16
        }
        n+=1;profiles.insert(a);
        if !groups.insert(key){continue}
        for x in &v{out.write_all(&x.to_le_bytes()).unwrap()}
        let q:[u64;14]=std::array::from_fn(|j|{
            let mut v=0;for h in 0..5{if a[j]>>(4+h)&1!=0{v|=(key[j*2+1] as u64)<<(9*h)}}
            v
        });
        let mut x=0;let mut elig=false;
        for i in 1u32..16384{
            x^=q[i.trailing_zeros()as usize];assert!(x!=0);
            if !simple(x){continue}
            let mut m=i^(i>>1);let mut bc=[0u16;9];let mut act=0;let mut k=0u16;let mut prev=0u16;
            let mut j=0;
            while m!=0{
                let r=m.trailing_zeros() as usize;m&=m-1;
                if a[r]!=prev{prev=a[r];act+=1;j=r+1-z[r] as usize}
                let mut t=0;
                while j<14&&a[j]==prev{
                    let mut v=key[2*j+1];
                    while v!=0{
                        let a=v.ilog2()as usize;
                        if bc[a]==0{bc[a]=v;k+=1;break}
                        v^=bc[a];
                    }
                    j+=1;t+=1;
                }
                let _=t;
            }
            if k>=3{
                *stats.entry((act,k)).or_insert(0)+=1;
                elig=true
            }
        }
        done+=elig as usize;
    }
    println!("processed {} profiles {} distinct spaces {} eligible {} hist {:?}",n,profiles.len(),groups.len(),done,stats)
}
