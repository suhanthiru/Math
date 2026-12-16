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
    stars:[u64;8], n:u64,forms:u64,planes:u64,size:u64,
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
fn proj(u:usize,v:usize,b:usize,c:usize)->M{
    let x=if u&(b&b.wrapping_neg())==0{u}else{u^b};
    let y=if v&(c&c.wrapping_neg())==0{v}else{v^c};
    atom(x,y)
}
struct Lifts{
    b:usize,c:usize,ker:Vec<u32>,piv:[u128;81],
}
impl Lifts{
    fn new(s:&[Term],q:Point)->Self{
        let mut piv=[0u128;81];let mut ker=vec![];
        for (i,&[_,u,v]) in s.iter().enumerate(){
            let mut m=proj(u,v,q.b,q.c)|(1u128<<(81+i));
            loop{
                let j=m.trailing_zeros()as usize;
                if j>=81{ker.push((m>>81)as u32);break}
                if piv[j]==0{piv[j]=m;break}
                m^=piv[j]
            }
        }
        Self{b:q.b,c:q.c,piv,ker}
    }
    fn translate(&self,w:usize)->Option<u32>{
        let (u,v)=pair(w);
        let mut m=proj(u,v,self.b,self.c);
        while m!=0{
            let j=m.trailing_zeros()as usize;
            if j>=81{return Some((m>>81)as u32)}
            if self.piv[j]==0{return None}
            m^=self.piv[j]
        }Some(0)
    }
}
// Extended coordinates modulo G. Low three bits describe H/G,
// high three detect membership in H. Use for dim=3 only.
fn value(f:&Space,m:u32)->usize{
    let mut x=0;
    for i in 0..3{
        x|=(odd(f.t[i]&m)as usize)<<i;
        x|=(odd(f.l[i]&m)as usize)<<(i+3)
    }x
}
fn cosets(l:&Lifts,f:&Space,z:u32)->u8{
    let mut y=1u64<<value(f,z);
    for &m in &l.ker{
        let j=value(f,m);if j==0{continue}
        let mut p=y;
        while p!=0{
            let k=p.trailing_zeros()as usize;p&=p-1;
            y|=1u64<<(k^j)
        }
    }y as u8
}
fn independent(i:usize,j:usize,c:u8)->bool{
    i!=0&&j!=0&&i!=j&&(c&!(1|(1<<i)|(1<<j)|(1<<(i^j))))!=0
}
fn rank4(mut mask:u16)->usize{
    let mut k=0;let mut span=1u16;
    while mask!=0{
        let i=mask.trailing_zeros();
        let mut p=span;
        while p!=0{span|=1<<(p.trailing_zeros()^i);p&=p-1}
        k+=1;mask&=!span
    }k
}
#[derive(Default)]
struct Star{r:Vec<u32>,d:Vec<u32>,inside:bool}
fn starsearch(s:&[Term],id:usize,h:&mut Hist,pr:&Probe,buf:&mut [Star])->bool{
    let ps=points(s);h.n+=1;
    let fs=subset(s,&ps,h);
    let ms=twos(s,pr,h);
    let mut seen=vec![];
    for p in &ps{buf[key(p.b,p.c)].inside=true}
    for m in ms{
        let e=decode(s,m);
        for j in e.drop{
            let slot=&mut buf[j];
            if slot.inside{continue}
            if slot.r.is_empty()&&slot.d.is_empty(){seen.push(j)}
            slot.r.push(m)
        }
        for j in e.cross{
            let slot=&mut buf[j];
            if slot.inside{continue}
            if slot.r.is_empty()&&slot.d.is_empty(){seen.push(j)}
            slot.d.push(m)
        }
    }
    let mut pairs=vec![];let mut trips=vec![];
    for &j in &seen{
        let z=&buf[j];if z.r.len()>=2{pairs.push(j)}
        if z.r.len()>=3&&!z.d.is_empty(){trips.push(j)}
    }
    h.stars[0]+=pairs.len()as u64;h.stars[1]+=trips.len()as u64;
    let mut lifts=ps.iter().map(|_|None).collect::<Vec<Option<Lifts>>>();
    for f in fs{
        if f.dim==4{
            for &j in &trips{
                let z=&buf[j];let mut m=0;
                for &x in &z.r{m|=1u16<<label(&f,x)}
                m&=!1;
                if m.count_ones()<3{continue}
                let mut d=0;
                for &x in &z.d{d|=1u16<<label(&f,x)}
                d&=!1;
                if d==0{continue}
                h.stars[2]+=1;
                if rank4(m)>=3&&rank4(m|d)==4{
                    println!("HIT star {} space {:?} q {:?} R {:?} D {:?}",id,f,pair(j),z.r,z.d);
                    return true
                }
            }
        }else if f.l[2]==0{
            for &j in &pairs{
                let z=&buf[j];
                let mut m=0u8;
                for &x in &z.r{m|=1u8<<label(&f,x)}
                m&=!1;
                if m.count_ones()<2{continue}
                h.stars[3]+=1;
                let mut p=f.points;
                while p!=0{
                    let i=nxt(&mut p);
                    let l=lifts[i].get_or_insert_with(||Lifts::new(s,ps[i]));
                    let mut c=cosets(l,&f,0);
                    if let Some(k)=l.translate(j){
                        c|=cosets(l,&f,k);h.stars[5]+=1
                    }
                    c&=!1;h.stars[4]+=1;
                    if c!=0&&rank4((m|c)as u16)==3{
                        println!("HIT inside {} space {:?} w {:?} q {} {} R {:?}",id,f,pair(j),ps[i].b,ps[i].c,z.r);
                        return true
                    }
                }
            }
        }
    }
    for j in seen{buf[j].r.clear();buf[j].d.clear()}
    for p in &ps{buf[key(p.b,p.c)].inside=false}
    false
}

