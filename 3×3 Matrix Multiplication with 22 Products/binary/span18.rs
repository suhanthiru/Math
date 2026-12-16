//! Search for two ordinary pairs outside a given S. Requires the paired-span
//! and one-exterior-pair exclusions, and the five-occurrence exclusion.
#![allow(dead_code)]
include!("paired.rs");
#[derive(Clone,Copy)]
struct Form{l:u32,ok:u64}
#[derive(Debug,Clone,Copy)]
struct Flat{a:u32,b:u32,t:[u32;3],dim:usize}
#[derive(Default)]
struct Hist{
    n:u64,forms:u64,hyp:u64,sum:u64,active:u64,p2:u64,raw:u64,
    tagged:[u64;2],check:[u64;3],hash:u64,two:u64,lookup:u64,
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
        if n>5+extra.len(){continue}
        let mut e=[0;23];let mut d=n;let mut ok=0u64;
        for (j,&a)in extra.iter().enumerate(){
            let r=a&m;
            if !odd(r){ok|=1<<j;if insert(&mut e,r){d-=1}}
        }
        assert!(d>=2);
        if d<=5{list.push(Form{l:m,ok})}
    }
    h.forms+=list.len()as u64;list.sort_unstable_by_key(|f|f.l);
    let mut out=vec![];
    for (j,b)in list.iter().enumerate(){for a in &list[..j]{
        if b.l>=a.l^b.l{continue}
        let m=a.l|b.l;
        let mut ok=a.ok&b.ok;
        if m.count_ones()>5+ok.count_ones(){continue}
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
        if ![4,5].contains(&free.count_ones()){continue}
        h.hyp+=1;
        let ms=images(s,&e,free);
        let dim=ms.len()-2;let mut used=[0usize;9];let mut sz=0;
        let mut t=[0u32;3];
        for &(m,mut v) in &ms{
            while v!=0{
                let j=v.trailing_zeros()as usize;
                if used[j]==0{used[j]=v;t[sz]=m;sz+=1;break}
                v^=used[j]
            }
        }
        if sz!=dim{continue}
        h.tagged[dim-2]+=1;
        out.push(Flat{a:a.l,b:b.l,t,dim});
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
    odd(m&f.t[0])as usize+2*(odd(m&f.t[1])as usize)+4*(odd(m&f.t[2])as usize)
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
fn independent(cols:u8,other:u8)->bool{
    if cols.count_ones()<2||other==0{return false}
    for i in 1..7{
        if cols>>i&1==0{continue}
        for j in i+1..8{if cols>>j&1==0{continue}
            if other&!((1<<i)|(1<<j)|(1<<(i^j)))!=0{return true}
        }
    }false
}
// Projection of the pair space to (B/b) x (C/c) with tracked coordinates.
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
        assert!(!ker.is_empty());Self{b:q.b,c:q.c,piv,ker}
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
    fn possible(&self,f:Flat)->[u32;16]{
        let mut out=[u32::MAX;16];out[0]=0;
        for &m in &self.ker{
            let k=eval(f,m);
            if out[k]!=u32::MAX{continue}
            for i in 0..16{
                if out[i]!=u32::MAX{out[i^k]=m^out[i]}
            }
        }
        out
    }
}
fn eval(f:Flat,m:u32)->usize{
    (odd(m&f.t[0])as usize)+2*(odd(m&f.t[1])as usize)+4*(odd(m&f.a)as usize)+8*(odd(m&f.b)as usize)
}
fn good(pos:&[u32;16],f:Flat,k:usize,z:u32)->Option<u32>{
    let t=eval(f,z);
    for i in 1..4{
        if i!=k&&pos[t^i]!=u32::MAX{return Some(z^pos[t^i])}
    }None
}
fn solve(s:&[Term],idx:usize,h:&mut Hist,probe:&Probe,table:&mut [[u8;2]],inside:&mut [u32])->bool{
    h.n+=1;
    let ps=points(s);let flats=planes(s,&ps,h);
    if flats.is_empty(){return false}
    for t in &ps{inside[key(t.b,t.c)]=1}
    let ms=twos(s,probe,h);
    let mut dec=ms.iter().map(|_|None).collect::<Vec<Option<Two>>>();
    let mut lifts=ps.iter().map(|_|None).collect::<Vec<Option<Lifts>>>();
    let mut log=vec![];
    for f in flats{
        let mut cand=vec![];
        for (i,&m) in ms.iter().enumerate(){
            let k=tag(f,m);if k==0{continue}
            let d=dec[i].get_or_insert_with(||decode(s,m));
            cand.push((k,i));
            if f.dim==3{
                for (z,tests)in [d.drop.as_slice(),d.cross.as_slice()].iter().enumerate(){
                    for &j in *tests{
                        if inside[j]!=0{continue}
                        if table[j]==[0,0]{log.push(j)}
                        table[j][z]|=1<<k
                    }
                }
            }
        }
        if f.dim==3{
            for j in log.drain(..){
                let [x,y]=table[j];table[j]=[0,0];
                h.check[2]+=1;
                if independent(x,y){
                    let drops=cand.iter().filter(|t|dec[t.1].as_ref().unwrap().drop.contains(&j)).map(|t|(t.0,ms[t.1])).collect::<Vec<_>>();
                    let crosses=cand.iter().filter(|t|dec[t.1].as_ref().unwrap().cross.contains(&j)).map(|t|(t.0,ms[t.1])).collect::<Vec<_>>();
                    println!("HIT outside {} F {:?} q {:?} drops {:?} crosses {:?}",idx,f,pair(j),drops,crosses);
                    return true
                }
            }
            continue
        }
        if cand.is_empty(){continue}
        for (i,&q)in ps.iter().enumerate(){
            if odd(q.m&f.a)||odd(q.m&f.b){continue}
            let lift=lifts[i].get_or_insert_with(||Lifts::new(s,q));
            let pos=lift.possible(f);
            for &(k,j) in &cand{
                let d=dec[j].as_ref().unwrap();
                h.check[0]+=1;
                if let Some(y)=good(&pos,f,k,0){
                    println!("HIT repeated {} F {:?} q {} {} R {} D {}",idx,f,q.b,q.c,d.m,y);
                    return true
                }
                for &z in &d.drop{
                    if inside[z]!=0{continue}
                    h.check[1]+=1;
                    if let Some(v)=lift.translate(z){
                        h.lookup+=1;
                        if let Some(y)=good(&pos,f,k,v){
                            println!("HIT shifted {} F {:?} q {} {} R {} z {:?} D {}",idx,f,q.b,q.c,d.m,pair(z),y);
                            return true
                        }
                    }
                }
            }
        }
    }
    for q in &ps{inside[key(q.b,q.c)]=0}
    false
}
fn main(){
    let args=std::env::args().skip(1).collect::<Vec<_>>();
    let bytes=std::fs::read(&args[0]).unwrap();assert_eq!(bytes.len(),64159*138);
    let a=args[1].parse::<usize>().unwrap();let b=args[2].parse::<usize>().unwrap();
    assert!(a<b&&b<=64159);let mut file=std::fs::File::create(&args[3]).unwrap();
    let start=std::time::Instant::now();let pro=probe();
    let mut lookup=vec![[0u8;2];1<<18];let mut inside=vec![0u32;1<<18];
    for i in (a..b).step_by(256){
        let last=(i+256).min(b);let mut h=Hist::default();
        for n in i..last{for k in 0..3{
            let s=entry(&bytes[138*n..138*(n+1)],k);
            if solve(&s,3*n+k,&mut h,&pro,&mut lookup,&mut inside){return}
        }}
        let z=format!("{} {} {} {} {} {} {} {} {} {} {} {} {} {} {} {:016x} {:016x}",i,last,h.n,h.forms,h.hyp,h.sum,h.active,h.raw,h.p2,h.tagged[0],h.tagged[1],h.check[0],h.check[1],h.check[2],h.lookup,h.hash,h.two);
        writeln!(file,"{}",z).unwrap();
        println!("{} {:.3}s",z,start.elapsed().as_secs_f64());
    }
}
