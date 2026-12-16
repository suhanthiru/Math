//! Hyperplanes in the paired span of a length-23 binary algorithm.
//! Plain exhaustive mode. All 2^14-1 nonzero functionals which annihilate
//! the given tensor are checked, with no symmetry or heuristic filtering.
#![allow(dead_code)]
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
// The surviving basis elements already span outside the support of lam.
// Eliminate the restrictions of all extra even-parity points on it.
#[inline]
fn secondary(lam:u32,extra:&[u32])->u32{
    let d=lam.count_ones();
    if d>extra.len()as u32+2{return 0}
    assert!(d>=2);
    let mut piv=[0u32;23];let mut free=lam;
    for &m in extra{
        let mut z=lam&m;if z==0||odd(z){continue}
        while z!=0{
            let j=z.trailing_zeros()as usize;
            if piv[j]==0{free&=!(1<<j);piv[j]=z;break}
            z^=piv[j]
        }
    }
    // A single free coordinate would give 22 simple products for T.
    assert!(free.count_ones()>=2);
    if free.count_ones()!=2{return 0}
    let mut mu=free&free.wrapping_neg();
    for i in (0..23).rev(){if odd(piv[i]&mu){mu|=1<<i}}
    assert!(mu!=0&&mu!=lam&&extra.iter().all(|&m|odd(m&lam)||!odd(m&mu)));
    mu
}
fn find(s:&[Term],ps:&[Point],lam:u32,mu:u32,table:&mut [Vec<u32>])->Option<(Point,u32)>{
    for (i,&q) in ps.iter().enumerate(){
        if odd(q.m&lam){continue}
        assert!(!odd(q.m&mu));
        let ks=&mut table[i];
        if ks.is_empty(){
            ker(s,q.b,q.c,ks);
            assert!(!ks.is_empty());
        }
        let mut one=[0u32;2];
        for &r in ks.iter(){
            if odd(r&lam){one[odd(r&mu)as usize]=r}
            else if odd(r&mu){return Some((q,r))}
        }
        if one[0]!=0&&one[1]!=0{return Some((q,one[0]^one[1]))}
    }
    None
}
#[derive(Default,Debug)]
struct Stats{
    spans:u64,points:u64,maxp:usize,planes:u64,viable:u64,values:[u64;24],
    tested:u64,mix:u64,digest:u64,
}
fn inspect(s:&[Term],r:&mut Stats,id:usize)->bool{
    let ps=points(s);
    let extra=ps.iter().map(|p|p.m).filter(|x|!x.is_power_of_two()).collect::<Vec<_>>();
    r.spans+=1;r.points+=ps.len()as u64;r.maxp=r.maxp.max(ps.len());
    for p in &ps{r.digest=r.digest.wrapping_mul(0xdba7610e7)^p.m as u64}
    let mut cache=vec![Vec::new();ps.len()];
    let relations=null(s);let mut lam=0;
    for z in 1usize..1<<14{
        lam^=relations[z.trailing_zeros()as usize];r.planes+=1;
        let mu=secondary(lam,&extra);
        if mu==0{continue}
        let a=sum(s,mu,0);assert_ne!(a,0);
        r.viable+=1;r.values[lam.count_ones()as usize]+=1;
        r.tested+=ps.iter().filter(|p|!odd(p.m&lam)).count()as u64;
        r.mix=r.mix.wrapping_mul(127380635)^((lam as u64)<<32)^(mu as u64);
        if let Some((q,d))=find(s,&ps,lam,mu,&mut cache){
            assert!(ranktwo(pair_sum(s,d)));
            println!("HIT {} point {} lambda {} mu {} q {} {} mask {} tangent {}",id,a,lam,mu,q.b,q.c,q.m,d);
            return true
        }
    }
    false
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
fn controls(){
    // A coordinate pair with two different off-axis neighbors.  Add
    // isolated diagonal or off-diagonal pairs without adding (1,1).
    let mut s=vec![[4,1,1],[2,1,2],[2,2,1]];
    for i in 2..9{for j in 2..9{if s.len()<23{s.push([1,1<<i,1<<j])}}}
    let ps=points(&s);let e=ps.iter().filter(|p|!p.m.is_power_of_two()).map(|p|p.m).collect::<Vec<_>>();
    let lam=6;let mu=secondary(lam,&e);assert!(mu!=0);
    let mut q=vec![Vec::new();ps.len()];let (_,v)=find(&s,&ps,lam,mu,&mut q).unwrap();
    assert_eq!(v&6,6);assert!(ranktwo(pair_sum(&s,v)));
    s[2]=[2,2,2];
    let ps=points(&s);let mut q=vec![Vec::new();ps.len()];
    // The central pair (1,1) now has no second transverse direction.
    let k=ps.iter().position(|p|p.m==1).unwrap();
    assert!(find(&s,&ps[k..k+1],lam,mu,&mut q[..1]).is_none());
}
fn main(){
    controls();
    let args=std::env::args().skip(1).collect::<Vec<_>>();
    if args.is_empty(){println!("controls OK");return}
    let bytes=std::fs::read(&args[0]).unwrap();assert_eq!(bytes.len(),64159*138);
    let a=args[1].parse::<usize>().unwrap();let b=args[2].parse::<usize>().unwrap();
    assert!(a<b&&b<=64159);let mut file=std::fs::File::create(&args[3]).unwrap();
    let start=std::time::Instant::now();
    for i in (a..b).step_by(256){
        let last=(i+256).min(b);let mut r=Stats::default();
        for n in i..last{for h in 0..3{
            let s=entry(&bytes[138*n..138*(n+1)],h);
            if inspect(&s,&mut r,3*n+h){return}
        }}
        let z=format!("{} {} {} {} {} {} {} {} {:016x} {:016x} {:?}",i,last,r.spans,r.points,r.maxp,r.planes,r.viable,r.tested,r.digest,r.mix,r.values);
        writeln!(file,"{}",z).unwrap();
        println!("{} {:.3}s",z,start.elapsed().as_secs_f64());
    }
}
