//! Search for a collision with one paired product outside a given S.
//! Pairspan handles the case where all ordinary pairs belong to S.
#![allow(dead_code)]
include!("paired.rs");
#[derive(Clone,Copy)]
struct Form{l:u32,ok:u64}
#[derive(Debug,Clone,Copy)]
struct Flat{a:u32,b:u32,x:u32,y:u32}
#[derive(Default)]
struct Hist{
    n:u64, forms:u64, hyp:u64, raw:u64, sum:u64, active:u64, p2:u64, yielded:u64,
    fibers:u64, tested:u64, flags:[u64;4], hash:u64, two:u64,
}
fn insert(p:&mut [u32;23],mut z:u32)->bool{
    while z!=0{
        let j=z.trailing_zeros()as usize;
        if p[j]==0{p[j]=z;return true}
        z^=p[j]
    }false
}
fn images(s:&[Term],p:&[u32;23],mut free:u32)->Vec<(u32,usize)>{
    let mut r=vec![];
    while free!=0{
        let mut m=1<<nxt(&mut free);
        for i in (0..23).rev(){if odd(p[i]&m){m|=1<<i}}
        r.push((m,sum(s,m,0)))
    }
    r
}
fn planes(s:&[Term],ps:&[Point],h:&mut Hist)->Vec<Flat>{
    let extra=ps.iter().map(|q|q.m).filter(|m|!m.is_power_of_two()).collect::<Vec<_>>();
    assert!(extra.len()<64);
    let nulls=null(s);let mut list=vec![];
    let mut m=0;
    for k in 1usize..1<<14{
        m^=nulls[k.trailing_zeros()as usize];
        let n=m.count_ones()as usize;
        if n>4+extra.len(){continue}
        let mut e=[0;23];let mut d=n;let mut ok=0u64;
        for (j,&a)in extra.iter().enumerate(){
            let r=a&m;
            if !odd(r){ok|=1<<j;if insert(&mut e,r){d-=1}}
        }
        assert!(d>=2);
        if d<=4{list.push(Form{l:m,ok})}
    }
    h.forms+=list.len()as u64;list.sort_unstable_by_key(|f|f.l);
    let mut out=vec![];
    for (j,b)in list.iter().enumerate(){for a in &list[..j]{
        if b.l>=a.l^b.l{continue}
        let m=a.l|b.l;
        let mut ok=a.ok&b.ok;
        if m.count_ones()>4+ok.count_ones(){continue}
        let mut e=[0;23];let mut free=m;
        while ok!=0{
            let i=ok.trailing_zeros()as usize;ok&=ok-1;
            let mut r=extra[i]&m;
            while r!=0{
                let k=r.trailing_zeros()as usize;
                if e[k]==0{free&=!(1<<k);e[k]=r;break}
                r^=e[k]
            }
        }
        if free.count_ones()!=4{continue}
        h.hyp+=1;
        let ms=images(s,&e,free);
        let Some(&(x,v))=ms.iter().find(|t|t.1!=0)else{continue};
        let Some(&(y,w))=ms.iter().find(|t|t.1!=0&&t.1!=v)else{continue};
        assert!(ms.iter().all(|t|[0,v,w,v^w].contains(&t.1)));
        h.flags[[v,w,v^w].iter().filter(|&&n|rank(n)==1).count()]+=1;
        out.push(Flat{a:a.l,b:b.l,x,y});
        h.hash=h.hash.wrapping_mul(0x9f137f965f)^((b.l as u64)<<32)^(a.l as u64)
    }}
    h.sum+=out.len()as u64;
    if !out.is_empty(){h.active+=1}
    out
}
// All three-dimensional subspaces of a fixed five-dimensional probe.
// Basis vectors of the probe have distinct pivots at bits 4,5,6,7,8.
type Probe=Vec<[usize;3]>;
fn probe()->Probe{
    let mut spans=std::collections::BTreeMap::new();
    for i in 1..32{for j in i+1..32{for k in j+1..32{
        if i^j==k{continue}
        let mut a=[i,j,k,i^j,i^k,j^k,i^j^k];a.sort();
        spans.insert(a,[i,j,k]);
    }}}
    assert_eq!(spans.len(),155);
    let basis=[31,43,77,135,270];
    let forms=span(&basis);assert_eq!(forms.len(),32);
    for i in 0..32{for j in 0..32{assert_eq!(forms[i]^forms[j],forms[i^j])}}
    spans.values().map(|r|r.map(|j|forms[j])).collect()
}
fn twos(s:&[Term],probe:&Probe,h:&mut Hist)->Vec<u32>{
    let atoms=s.iter().map(|&[_,b,c]|atom(b,c)).collect::<Vec<_>>();
    let mut out=vec![];
    for r in probe{
        let mut e=[0u64;27];let mut z=[0;23];let mut n=0;
        for (j,&[_,b,c])in s.iter().enumerate(){
            let mut v=1u64<<(27+j);
            for k in 0..3{if parity(b&r[k]){v|=(c as u64)<<(9*k)}}
            loop{
                let i=v.trailing_zeros()as usize;
                if i>=27{z[n]=(v>>27)as u32;n+=1;break}
                if e[i]==0{e[i]=v;break}
                v^=e[i]
            }
        }
        let mut mv=[0u128;23];
        for j in 0..n{let mut m=z[j];while m!=0{mv[j]^=atoms[nxt(&mut m)]}}
        let mut m=0u32;let mut x=0u128;
        h.raw+=(1u64<<n)-1;
        for j in 1usize..1<<n{
            let k=j.trailing_zeros()as usize;
            m^=z[k];x^=mv[k];
            if ranktwo(x){out.push(m)}
        }
    }
    out.sort_unstable();out.dedup();
    h.p2+=out.len() as u64;
    for &m in &out{h.two=h.two.wrapping_mul(52277329)^m as u64}
    out
}
fn tag(f:Flat,m:u32)->usize{
    if odd(m&f.a)||odd(m&f.b){return 0}
    (odd(m&f.x)as usize)+2*(odd(m&f.y)as usize)
}
fn key(b:usize,c:usize)->usize{b|(c<<9)}
fn solve(s:&[Term],idx:usize,h:&mut Hist,probe:&Probe,lookup:&mut [u32],inside:&mut [u32])->bool{
    h.n+=1;
    let ps=points(s);let flats=planes(s,&ps,h);
    if flats.is_empty(){return false}
    for t in &ps{inside[key(t.b,t.c)]=1}
    let ms=twos(s,probe,h);
    let mut cand=vec![];
    let mut log=vec![];
    for f in flats{
        cand.clear();
        for &m in &ms{
            let k=tag(f,m);if k==0{continue}
            h.fibers+=1;
            let mat=pair_sum(s,m);
            let dec=splits(mat);
            let ((a,b),(c,d))=dec[0];let mut used=false;
            for (u,v)in [(a,d),(c,b),(a^c,b^d)]{
                let j=key(u,v);
                if inside[j]!=0{continue}
                used=true;
                // Keep one witness from each class.
                let z=j*4+k;
                if lookup[z]==0{lookup[z]=m;log.push(z)}
            }
            if used{h.yielded+=1}
            cand.push((k,m,dec))
        }
        for &(k,m,ref dec)in &cand{
            for &(x,y)in dec{for (b,c)in [x,y]{
                let z=key(b,c);if inside[z]!=0{continue}
                h.tested+=1;
                for l in [1,2,3]{if k==l{continue}
                    let t=lookup[4*z+l];if t==0{continue}
                    println!("HIT {} F {:?} R {} D {} q {} {}",idx,f,m,t,b,c);
                    return true
                }
            }}
        }
        for i in log.drain(..){lookup[i]=0}
    }
    for t in &ps{inside[key(t.b,t.c)]=0}
    false
}
fn main(){
    let args=std::env::args().skip(1).collect::<Vec<_>>();
    let bytes=std::fs::read(&args[0]).unwrap();assert_eq!(bytes.len(),64159*138);
    let a=args[1].parse::<usize>().unwrap();let b=args[2].parse::<usize>().unwrap();
    assert!(a<b&&b<=64159);let mut file=std::fs::File::create(&args[3]).unwrap();
    let start=std::time::Instant::now();let pro=probe();
    let mut lookup=vec![0u32;1<<20];let mut inside=vec![0u32;1<<18];
    for i in (a..b).step_by(256){
        let last=(i+256).min(b);let mut h=Hist::default();
        for n in i..last{for k in 0..3{
            let s=entry(&bytes[138*n..138*(n+1)],k);
            if solve(&s,3*n+k,&mut h,&pro,&mut lookup,&mut inside){return}
        }}
        let z=format!("{} {} {} {} {} {} {} {} {} {} {} {} {:016x} {:016x} {:?}",i,last,h.n,h.forms,h.hyp,h.sum,h.active,h.raw,h.p2,h.fibers,h.yielded,h.tested,h.hash,h.two,h.flags);
        writeln!(file,"{}",z).unwrap();
        println!("{} {:.3}s",z,start.elapsed().as_secs_f64());
    }
}
