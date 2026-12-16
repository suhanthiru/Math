//! Can an optimal *projected* list have W after changing bases within
//! groups of equal first factors? For leaf inputs use equal second factors.
#![allow(dead_code)]
mod space;
include!("fiber_core.rs");
include!("leafpart.rs");
include!("leafbasis.rs");
use std::io::{BufRead, BufReader,Write};
#[derive(Default,Debug)]
struct Profile{
    lists:u64,components:u64,bases:u64,multi:u64,cross:u64,count:u64,
}
fn dual(v:&[Term],i:usize,u:usize,w:usize)->Option<bool>{
    let m=v[i][0];
    let mut p=[(0usize,0usize);9];let mut q=p;let mut j=i;
    while j<v.len()&&v[j][0]==m{
        for (col,arr) in [(1,&mut p),(2,&mut q)]{
            let mut x=v[j][col];let mut a=1<<(j-i);
            loop{assert_ne!(x,0);let g=x.trailing_zeros()as usize;
                if arr[g].0==0{arr[g]=(x,a);break}
                x^=arr[g].0;a^=arr[g].1;
            }
        }j+=1;
    }
    let apply=|a:&[(usize,usize);9],mut x:usize|{
        let mut v=0;
        while x!=0{
            let (z,b)=a[x.trailing_zeros()as usize];
            if z==0{return 0}
            x^=z;v^=b;
        }v
    };
    let x=apply(&p,u);let y=apply(&q,w);
    if x==0||y==0{None}else{Some(parity(x&y))}
}
fn test(v:&[Term],c:&mut Profile)->Option<(usize,usize,usize,usize)>{
    c.bases+=1;let mut i=0;
    while i<v.len(){
        let m=v[i][0];let mut j=i+1;
        while j<v.len()&&v[j][0]==m{j+=1}
        if j-i>=2{
            c.multi+=1;
            let xs=ordered(&v[i..j].iter().map(|x|x[1]).collect::<Vec<_>>());
            let ys=ordered(&v[i..j].iter().map(|x|x[2]).collect::<Vec<_>>());
            for a in 1..xs.len(){for b in 1..ys.len(){
                if parity(a&b){continue}
                let (x,y)=(xs[a],ys[b]);assert!(x>0&&y>0);
                c.cross+=1;
                let mut k=0;
                while k<v.len(){
                    let h=v[k][0];let mut end=k+1;
                    while end<v.len()&&v[end][0]==h{end+=1}
                    if k!=i&&(if end==k+1{v[k][1]==x&&v[k][2]==y}else{dual(v,k,x,y)==Some(true)}){
                        c.count+=1;
                        return Some((m,h,x,y))
                    }
                    k=end;
                }
            }}
        }
        i=j
    }
    None
}
fn naive(v:&mut Vec<Term>,st:&mut Profile,pos:usize){
    st.lists+=1;v.sort_unstable();
    if let Some(r)=test(v,st){
        if st.count==1{println!("PROJECTED {} {:?} {:?}",pos,r,v)}
    }
}
fn leaf(f:&Full,st:&mut Profile,pos:usize){
    st.lists+=1;
    for g in decompose(f){
        if g.mask.count_ones()<3||!g.all.iter().any(|c|c.dim()>=2){continue}
        st.components+=1;
        let p=points(&g);let k=g.mask.count_ones()as usize;
        choose(&p,k,[0;18],&mut vec![],&mut|u|{
            let v=paired(f,u);
            let t=v.iter().zip(u).map(|(&(b,c),s)|[b,s.a,c]).collect::<Vec<_>>();
            if let Some(r)=test(&t,st){
                if st.count==1{println!("LEAF {} {:?} {:?} {:?}",pos,r,t,f)}
            }
        })
    }
}
fn main(){
    let mut control=Profile::default();
    assert!(test(&[[1,1,2],[1,2,1],[2,1,1]],&mut control).is_some());
    assert!(test(&[[1,1,3],[1,3,1],[2,1,1]],&mut control).is_some());
    assert!(test(&[[1,1,2],[1,2,1],[2,1,2]],&mut control).is_none());
    assert!(test(&[[1,1,2],[1,2,1],[2,3,1],[2,2,7]],&mut control).is_some());
    let args=std::env::args().skip(1).collect::<Vec<_>>();
    let mut logfile=std::fs::File::create(&args[0]).unwrap();
    for word in &args[1..]{
        let k=word.parse::<usize>().unwrap();
        let mut st=Profile::default();
        if k==411||k==413{
            let raw=std::fs::read("leafall.bin").unwrap();
            for (i,z)in raw.chunks_exact(104).enumerate(){
                let (t,v)=row(z);
                if (t&1==0)==(k==411){leaf(&v,&mut st,i)}
                if i%1024==1023{writeln!(logfile,"{} {} {:?}",k,i,st).unwrap()}
            }
        }else if [414,416,427,428,432].contains(&k){
            let name=if k==428{"min428.bin".to_string()}else{format!("full{}.bin",k)};
            let raw=std::fs::read(&name).unwrap();
            assert_eq!(raw.len()%102,0);
            for (i,r)in raw.chunks_exact(102).enumerate(){
                let mut v=r.chunks_exact(6).map(|g|std::array::from_fn(|l|u16::from_le_bytes([g[2*l],g[2*l+1]])as usize)).collect();
                naive(&mut v,&mut st,i);
            }
        }else{
            let file=std::fs::File::open(format!("projected{}.txt",k)).unwrap();
            for(i,l)in BufReader::new(file).lines().enumerate(){
                let a=l.unwrap().split_whitespace().map(|t|t.parse().unwrap()).collect::<Vec<usize>>();
                let mut v=a.chunks_exact(3).map(|h|[h[0],h[1],h[2]]).collect();
                naive(&mut v,&mut st,i);
            }
        }
        writeln!(logfile,"{} done {:?}",k,st).unwrap();
        println!("{} {:?}",k,st);
    }
}

