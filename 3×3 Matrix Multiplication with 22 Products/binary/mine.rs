//! Recover positive quotient profiles from a rank-23 catalogue as a
//! source of examples. A profile is re-solved independently from scratch.
mod space;mod line484;mod solve;mod complete;mod general;
use space::*;use general::*;
use std::collections::BTreeMap;
fn main(){
    let a:Vec<_>=std::env::args().skip(1).map(|s|s.parse::<usize>().unwrap()).collect();
    let id=a[0];let q=setup(&annihilator(id),&[]);assert_eq!(q.base.len(),2);
    let g=group();let mut ways=vec![usize::MAX;512*512];
    for (k,h) in g.iter().enumerate(){
        let p=h[q.base[0]]as usize;let v=h[q.base[1]]as usize;
        for x in [p,v,p^v]{for y in [p,v,p^v]{if x!=y{ways[512*x+y]=k}}}
    }
    let mut im=vec![None;g.len()];
    let low=q.low();let src=std::fs::read("schemes.bin").unwrap();
    let mut counts=BTreeMap::new();let mut stats=BTreeMap::new();
    let mut tally=[0usize;4];let mut top=0;
    for (record,data) in src.chunks_exact(138).enumerate(){
        for s in 0..3{
            let mut f=[0usize;23];let mut freq=[0u8;512];
            for (j,t)in data.chunks_exact(6).enumerate(){
                let x=u16::from_le_bytes([t[2*s],t[2*s+1]])as usize;
                f[j]=if s==2{tr(x)}else{x};freq[f[j]]+=1
            }
            let mut found=vec![];
            for i in 0..23{for j in 0..i{
                let (p,v)=(f[i],f[j]);let k=ways[512*p+v];
                if k==usize::MAX||found.contains(&k){continue}
                if (freq[p]+freq[v]+freq[p^v])as usize!=23-q.lb{continue}
                found.push(k);
                let op=im[k].get_or_insert_with(||{let mut r=[0;512];for x in 1..512{r[g[k][x]as usize]=x}r});
                let mut u=vec![];
                for &x in &f{let t=q.index[op[x]];if t!=usize::MAX{u.push(t)}}
                assert_eq!(u.len(),q.lb);
                let n=u.iter().filter(|&&x|low[x]==1).count();
                tally[0]+=1;top=top.max(n);
                if n<a[1]{continue}
                tally[1]+=1;
                let key=q.stab.iter().map(|h|{let mut z=u.iter().map(|&x|h[x]).collect::<Vec<usize>>();z.sort_unstable();z}).min().unwrap();
                if !counts.contains_key(&key){*stats.entry(n).or_insert(0)+=1}
                let slot=counts.entry(key).or_insert((0,n,record,s));slot.0+=1;
            }}
        }
    }
    println!("class {} stab {} matches {} threshold {} retained {} top {} distinct {} by low {:?}",id,q.stab.len(),tally[0],a[1],tally[1],top,counts.len(),stats);
    let mut out=String::new();
    for (f,(w,n,i,h)) in counts{
        println!("hit {} low {} from {} {} {:?}",w,n,i,h,f);
        for v in f{out.push_str(&format!("{} ",v))}
        out.pop();out.push('\n')
    }
    std::fs::write(format!("profs{}.txt",id),out).unwrap();
}
