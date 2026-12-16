//! Test a 21-term list modulo a point p. The file holds little-endian
//! arrays of 64 unsigned 16-bit integers (p followed by 21 triples).
mod space;
include!("fiber_core.rs");
fn pack(x:&[u8])->usize{u16::from_le_bytes([x[0],x[1]])as usize}
#[inline(always)]
fn insert(e:&mut [u128;81],mut m:u128)->bool{
    while m!=0{
        let j=m.trailing_zeros() as usize;
        let x=e[j];
        if x==0{e[j]=m;return true}
        m^=x;
    }false
}
fn project(m:M,p:usize,q:usize)->M{
    // Clear the pivot of p in the B argument and q in the C argument.
    let i=p.trailing_zeros();let j=q.trailing_zeros();
    let mut y=m;
    for k in 0..9{
        if (m>>(i+9*k))&1!=0{y^=(p as M)<<(9*k)}
    }
    let x=((y>>(9*j))&511)as usize;
    y^atom(x,q)
}
fn check(a:usize,s:&[Term],i:usize)->bool{
    assert!(a>0&&a<512);
    let f=1<<a.trailing_zeros();let r=residual(s,f);
    let mut base=[0;81];
    for &[x,y,z]in s{
        assert!(x<512&&x!=0&&x!=a&&y>0&&y<512&&z>0&&z<512);
        assert!(insert(&mut base,atom(y,z)));
    }
    for k in 0..9{assert_eq!(residual(s,1<<k),if a&(1<<k)!=0{r}else{0})}
    let mut found=false;
    for (h,&[_,b,c]) in s.iter().enumerate(){
        let mut e=base;
        for k in 0..9{insert(&mut e,atom(b,1<<k));insert(&mut e,atom(1<<k,c));}
        let hit=!insert(&mut e,r);
        if i<200||hit{
            let mut n=[0;81];
            for &[_,u,v]in s{insert(&mut n,project(atom(u,v),b,c));}
            assert_eq!(hit,!insert(&mut n,project(r,b,c)));
        }
        if hit{println!("candidate {} {} point {} {:?}",i,h,a,s);found=true}
    }
    found
}
fn main(){
    let f=std::env::args().nth(1).unwrap();
    let bytes=std::fs::read(f).unwrap();
    assert!(!bytes.is_empty()&&bytes.len()%128==0);
    let mut hist=std::collections::BTreeMap::new();
    let mut hits=0;
    for (i,r) in bytes.chunks_exact(128).enumerate(){
        let a=pack(r);
        let s:[Term;21]=std::array::from_fn(|j|std::array::from_fn(|k|pack(&r[2+j*6+k*2..])));
        *hist.entry(a).or_insert(0usize)+=1;
        hits+=check(a,&s,i) as usize
    }
    println!("points {:?} hits {}",hist,hits);
}
