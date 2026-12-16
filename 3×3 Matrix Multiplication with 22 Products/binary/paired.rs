mod space;
include!("fiber_core.rs");
use std::io::Write;
const ALL:u32=(1<<23)-1;
#[derive(Clone,Copy)]
struct Point{m:u32,b:usize,c:usize}
fn nxt(m:&mut u32)->usize{let i=m.trailing_zeros() as usize;*m&=*m-1;i}
fn odd(x:u32)->bool{x.count_ones()&1!=0}
fn sum(s:&[Term],mut m:u32,h:usize)->usize{
    let mut u=0;
    while m!=0{u^=s[nxt(&mut m)][h]}
    u
}
fn pair_sum(s:&[Term],mut m:u32)->M{
    let mut v=0;
    while m!=0{let [_,b,c]=s[nxt(&mut m)];v^=atom(b,c)}
    v
}
// Nullspace of the 23 original columns after projecting one or both
// factors. Last 23 bits of each pivot store its coordinate certificate.
fn ker(s:&[Term],b:usize,c:usize,ks:&mut Vec<u32>){
    ks.clear();
    let bit=b&b.wrapping_neg();let top=c&c.wrapping_neg();
    let mut piv=[0u128;81];
    for (i,&[_,x,y]) in s.iter().enumerate(){
        let r=x^if x&bit==0{0}else{b};let t=y^if y&top==0{0}else{c};
        let mut v=atom(r,t)|(1u128<<(81+i));
        loop{
            let j=v.trailing_zeros() as usize;
            if j>=81{ks.push((v>>81)as u32);break}
            if piv[j]==0{piv[j]=v;break}
            v^=piv[j]
        }
    }
}
fn points(s:&[Term])->Vec<Point>{
    let mut basis=vec![];let mut out=Vec::with_capacity(36);
    ker(s,0,0,&mut basis);assert!(basis.is_empty());
    for b in 1..512{
        ker(s,b,0,&mut basis);
        if basis.is_empty(){continue}
        assert!(basis.len()<=9);
        let mut m=0;
        for z in 1usize..1<<basis.len(){
            m^=basis[z.trailing_zeros()as usize];
            let x=pair_sum(s,m);
            let mut c=0;
            for i in 0..9{
                if x>>(9*i)&511!=0{c|=1<<i}
            }
            assert!(m!=0&&c!=0&&x==atom(b,c));
            out.push(Point{m,b,c})
        }
    }
    assert_eq!(out.iter().filter(|p|p.m.is_power_of_two()).count(),23);
    out.sort_unstable_by_key(|p|p.m);
    assert!(out.windows(2).all(|x|x[0].m<x[1].m));
    out
}
fn null(s:&[Term])->[u32;14]{
    let mut a=[0u32;9];let mut v=[0;14];let mut k=0;
    for (i,t) in s.iter().enumerate(){
        let mut y=t[0]as u32|(1<<(9+i));assert!(t[0]!=0);
        loop{
            let j=y.trailing_zeros()as usize;
            if j>=9{v[k]=y>>9;k+=1;break}
            if a[j]==0{a[j]=y;break}
            y^=a[j];
        }
    }
    assert_eq!(k,14);assert!(v.iter().all(|&m|sum(s,m,0)==0));v
}
fn entry(buf:&[u8],h:usize)->Vec<Term>{
    let s=buf.chunks_exact(6).map(|v|{
        let mut t:[usize;3]=std::array::from_fn(|k|u16::from_le_bytes([v[2*k],v[2*k+1]])as usize);
        assert!(t.iter().all(|&v|v>0&&v<512));t[2]=tr(t[2]);t.rotate_left(h);t
    }).collect::<Vec<_>>();
    assert_eq!(s.len(),23);
    for j in 0..9{assert_eq!(residual(&s,1<<j),0)}
    s
}

