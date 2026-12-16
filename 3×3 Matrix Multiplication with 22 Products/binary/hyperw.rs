//! Completely independent 411 and 413 projected collision test.
//! Uses only the 17 basis entries per row. No flags or command options
//! from leaf programs affect the enumeration.
use std::io::Write;
#[derive(Debug,Default)]
struct Hist {spaces:u64,points:u64,qualified:u64,crosses:u64,
    planes:u64,possible:u64,trials:u64,hits:u64,max:usize}
fn insert(p:&mut [usize;17],mut m:usize)->bool{
    while m!=0{let k=m.ilog2()as usize;
        if p[k]==0{p[k]=m;return true}
        m^=p[k]
    }false
}
fn test(r:&[usize;52],v:&mut Hist,idx:usize){
    v.spaces+=1;
    let mut y=[0u64;17];let mut ker=vec![0usize];let mut e=[(0,0);9];
    for j in 0..17{
        let (a,b,c)=(r[3*j+1],r[3*j+2],r[3*j+3]);
        assert!(a>0&&a<64&&b>0&&b<512&&c>0&&c<512);
        for i in 0..9{if b>>i&1!=0{y[j]|=(a as u64)<<(6*i)}}
        let mut m=1usize<<j;let mut t=c;
        loop{
            if t==0{let n=ker.len();for l in 0..n{ker.push(m^ker[l])}break}
            let h=t.ilog2()as usize;
            if e[h].0==0{e[h]=(t,m);break}
            t^=e[h].0;m^=e[h].1
        }
    }
    assert_eq!(ker.len(),256);
    let mut pts=Vec::with_capacity(38);
    let mut x=0u64;
    'sums:for l in 1usize..(1<<17){
        x^=y[l.trailing_zeros()as usize];assert!(x!=0);
        let a=x>>(6*(x.trailing_zeros()/6))&63;
        let mut b=0usize;let mut t=x;
        while t!=0{
            let j=t.trailing_zeros()/6;
            if ((t>>(6*j))&63)!=a{continue 'sums}
            b|=1<<j;t^=a<<(6*j)
        }
        pts.push((a as usize,b,l^(l>>1)));
    }
    assert!(pts.len()>=17);
    v.points+=pts.len()as u64;v.max=v.max.max(pts.len());
    let mut crosses=vec![];
    for &(a,b,q)in &pts{
        for &(c,d,u)in &pts{
            if a!=c||b==d{continue}
            for &(f,g,w)in &pts{
                if b==g&&a!=f{crosses.push((q,u,w))}
            }
        }
    }
    if crosses.is_empty(){return}
    v.qualified+=1;v.crosses+=crosses.len()as u64;
    for &k in &ker[1..]{
        v.planes+=1;
        // At least 15 simple points must stay.
        let mut p=[0;17];let mut d=0;
        for &(_,_,z)in &pts{
            if (k&z).count_ones()&1==0{d+=insert(&mut p,z)as usize}
        }
        assert!(d<16);
        if d!=15{continue}
        v.possible+=1;
        for &(q,u,w)in &crosses{
            if (k&q).count_ones()%2==0&&(k&u).count_ones()%2==1&&(k&w).count_ones()%2==1{
                v.trials+=1;
                let mut h=p;
                if insert(&mut h,u^w){
                    if v.hits==0{println!("PROJECTED {} {} {} {} {} {:?}",idx,k,q,u,w,r)}
                    v.hits+=1
                }
            }
        }
    }
}
fn main(){
    let a=std::env::args().skip(1).collect::<Vec<_>>();
    let bytes=std::fs::read(&a[0]).unwrap();
    assert_eq!(bytes.len(),104017*104);
    let mut file=std::fs::File::create(&a[1]).unwrap();
    let mut stats=[Hist::default(),Hist::default()];
    for (i,r)in bytes.chunks_exact(104).enumerate(){
        let u=std::array::from_fn(|j|u16::from_le_bytes([r[2*j],r[2*j+1]])as usize);
        test(&u,&mut stats[u[0]%2],i);
        if i%1024==1023||i==104016{writeln!(file,"{} {:?}",i+1,stats).unwrap()}
    }
    println!("411 {:?}\n413 {:?}",stats[0],stats[1])
}

