#![allow(dead_code)]
include!("paired.rs");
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

fn key(b:usize,c:usize)->usize{b|(c<<9)}
fn pair(k:usize)->(usize,usize){(k&511,k>>9)}
struct Two{
    m:u32,
    drop:[usize;6],
    cross:[usize;3],
}
fn decode(s:&[Term],m:u32)->Two{
    let mat=pair_sum(s,m);
    let sp=splits(mat);let ((a,b),(c,d))=sp[0];
    let drop=std::array::from_fn(|j|{let (u,v)=if j%2==0{sp[j/2].0}else{sp[j/2].1};key(u,v)});
    let cross=[key(a,d),key(c,b),key(a^c,b^d)];
    Two{m,drop,cross}
}

#[derive(Default,Debug)]
struct Hist{
    raw:u64,p2:u64,two:u64,
    n:u64,forms:u64,planes:u64,size:u64,
    direct:u64,extra:u64,dropped:u64,
    a:[u64;5],counts:[u64;6],masks:u64,passed:u64,
}
#[derive(Debug)]
struct Space {
    // l annihilates H, t gives coordinates on H modulo the simple span.
    l:[u32;3], t:[u32;4], dim:usize, points:u32,
}
fn tags(s:&[Term],ps:&[Point],ok:u32)->(u32,[u32;23]){
    let mut rem=ok;let mut piv=[0;23];let mut free=ALL;
    while rem!=0{
        let mut z=ps[nxt(&mut rem)].m;
        while z!=0{
            let j=z.trailing_zeros()as usize;
            if piv[j]==0{piv[j]=z;free&=!(1<<j);break}
            z^=piv[j];
        }
    }
    (free,piv)
}
fn orth(s:&[Term],piv:&[u32;23],free:u32,ok:u32)->Space{
    let mut top=[0;3];let mut t=[0;4];
    let mut e=[(0usize,0u32);9];let mut dim=0;let mut n=0;
    for (mut u,mut x)in images(s,piv,free){
        while x!=0{
            let j=x.trailing_zeros()as usize;
            if e[j].0==0{e[j]=(x,u);t[dim]=u;dim+=1;break}
            x^=e[j].0;u^=e[j].1
        }
        if x==0{top[n]=u;n+=1}
    }
    assert!(n==2||n==3);
    Space{l:top,t,dim,points:ok}
}
fn subset(s:&[Term],ps:&[Point],h:&mut Hist)->Vec<Space>{
    assert!(ps.len()<=30);
    let mut basis=[0u32;23];
    for (j,p)in ps.iter().enumerate(){
        let mut z=p.m;
        while z!=0{basis[nxt(&mut z)]|=1<<j}
    }
    // Highest bit convention for coordinates irrelevant, use natural masks.
    let ns=null(s);
    let ld=ns.map(|mut m|{
        let mut y=0;
        while m!=0{y^=basis[nxt(&mut m)]}y
    });
    let mut list=vec![];
    let mut ok=(1u32<<ps.len())-1;
    for i in 1usize..1<<14{
        ok^=ld[i.trailing_zeros()as usize];
        if ok.count_ones()<17{continue}
        let (free,_)=tags(s,ps,ok);
        if free.count_ones()<=6{list.push(ok)}
    }
    // Keys are distinct binary vectors on the full list of simple points.
    // Use their bitwise complements to order the three functionals.
    list.sort_unstable();
    h.forms+=list.len()as u64;
    let mut out=vec![];
    let mut cand=std::collections::BTreeSet::new();
    for (j,&a) in list.iter().enumerate(){for &b in &list[..j]{
        let live=a&b;
        if live.count_ones()<17{continue}
        if a>!(a^b)&((1<<ps.len())-1){continue}
        h.planes+=1;
        let (free,e)=tags(s,ps,live);
        if free.count_ones()>6||free.count_ones()<5{continue}
        let flat=orth(s,&e,free,live);
        h.size+=1;
        if free.count_ones()==6{
            if flat.dim==3{cand.insert(live);h.direct+=1}
            else{assert!(flat.dim==4);h.counts[0]+=1;out.push(flat)}
        }else{
            assert!(flat.dim==3);
            // If a point of the simple hull is a coloop modulo the target
            // slices, removing it uncovers a codimension-three candidate.
            let mut base=[0u32;14];let mut mask=[0u32;14];
            let mut rem=live;let mut solo=live;
            while rem!=0{
                let k=nxt(&mut rem);let mut m=1u32<<k;
                let mut x=0;
                for (t,&key)in ld.iter().enumerate(){x|=((key>>k)&1)<<t}
                while x!=0{
                    let j=x.trailing_zeros()as usize;
                    if base[j]==0{base[j]=x;mask[j]=m;break}
                    x^=base[j];m^=mask[j]
                }
                if x==0{solo&=!m}
            }
            while solo!=0{
                let u=live^(1<<nxt(&mut solo));h.dropped+=1;cand.insert(u);
            }
            h.counts[1]+=1;out.push(flat);
        }
    }}
    for ok in cand{
        let(free,e)=tags(s,ps,ok);
        assert_eq!(free.count_ones(),6);
        let v=orth(s,&e,free,ok);
        assert_eq!(v.dim,3);
        let all=ps.iter().enumerate().map(|(i,t)|((!v.l.iter().any(|z|odd(z&t.m)))as u32)<<i).sum::<u32>();
        assert_eq!(all,ok);
        let vals=v.t[..3].iter().map(|&m|sum(s,m,0)).collect::<Vec<_>>();
        let r=span(&vals).iter().filter(|&&p|rank(p)==1).count();
        h.a[r.min(4)]+=1;h.counts[2]+=1;
        out.push(v)
    }
    out
}
fn label(f:&Space,m:u32)->usize{
    if f.l.iter().any(|&a|odd(a&m)){return 0}
    f.t.iter().enumerate().map(|(j,&x)|(odd(m&x)as usize)<<j).sum()
}
fn main(){
    let args=std::env::args().skip(1).collect::<Vec<_>>();
    let raw=std::fs::read("schemes.bin").unwrap();
    let probe=probe();let mut hist=Hist::default();let start=std::time::Instant::now();
    for i in 0..args[0].parse::<usize>().unwrap(){
        let k=i/3;let s=entry(&raw[k*138..(k+1)*138],i%3);let ps=points(&s);hist.n+=1;
        let fs=subset(&s,&ps,&mut hist);
        let ms=twos(&s,&probe,&mut hist);
        for f in &fs{
            if f.l[2]==0{continue}
            let mut kinds=0u8;let mut ranktwos=0;
            for &m in &ms{
                let l=label(f,m);if l!=0{kinds|=1<<l;ranktwos+=1}
            }
            hist.counts[3]+=ranktwos;
            hist.counts[4]+=(kinds.count_ones()>=2)as u64;
            hist.counts[5]+=(kinds!=0)as u64;
        }
        if i==0||i%256==255{println!("{} {:?} {:?}",i,hist,start.elapsed())}
    }
}
