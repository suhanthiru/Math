//! All lifts at a four-occurrence line. Probe version, with Gray cross-check.
#![allow(dead_code)]
mod space;
include!("fiber_core.rs");
#[inline]
fn contract_c(m:M,mut c:usize)->usize{
    let mut v=0u128;
    while c!=0{v^=m>>(9*c.trailing_zeros());c&=c-1}
    (v&511)as usize
}
fn ev(m:M)->[usize;16]{
    let mut a=[0;16];
    for (i,c)in [345,191,234,19].into_iter().enumerate(){
        let x=contract_c(m,c);
        for j in 0..1<<i{a[j+(1<<i)]=a[j]^x}
    }a
}
struct ProbeRow{a:usize,b:usize,e:[u64;18],k:Vec<(usize,M)>}
struct PlaneProbe{rows:Vec<ProbeRow>}
fn expand(f:&[M;19],mut m:u64)->M{
    let mut q=0;
    while m!=0{q^=f[m.trailing_zeros()as usize];m&=m-1}
    q
}
impl PlaneProbe{
    fn new(f:&[M;19])->Self{
        let v=f.map(ev);let mut rows=Vec::with_capacity(35);
        assert_eq!(span(&[345,191,234,19]).len(),16);
        for a in 1..16{for b in a+1..16{
            if b>=a^b{continue}
            let mut e=[0u64;18];let mut k=vec![];
            for i in 0..19{
                let mut z=(v[i][a]as u64)|((v[i][b]as u64)<<9)|(1<<(18+i));
                loop{
                    let j=z.trailing_zeros()as usize;
                    if j>=18{k.push(((z>>18)as usize,expand(f,z>>18)));break}
                    if e[j]==0{e[j]=z;break}z^=e[j]
                }
            }
            rows.push(ProbeRow{a,b,e,k})
        }}
        assert_eq!(rows.len(),35);PlaneProbe{rows}
    }

    fn find(&self,f:&[M;19],base:M,audit:bool)->Vec<(usize,M)>{
        let v=ev(base);let mut found=vec![];
        'row:for w in &self.rows{
            let mut z=(v[w.a]|(v[w.b]<<9))as u64;
            while z&262143!=0{
                let p=w.e[z.trailing_zeros()as usize];
                if p==0{continue 'row}
                z^=p
            }
            let mut r=base^expand(f,z>>18);let mut mask=(z>>18)as usize;
            for j in 0usize..1<<w.k.len(){
                if j!=0{let (s,p)=w.k[j.trailing_zeros()as usize];mask^=s;r^=p}
                if ranktwo(r){found.push((mask,r))}
            }
        }
        found.sort_unstable();found.dedup();
        if audit{
            let mut refq=gray(f,base);refq.sort_unstable();assert_eq!(found,refq)
        }
        found
    }
}
fn gray(ps:&[M],mut base:M)->Vec<(usize,M)>{
    let mut found=vec![];
    for n in 0..1usize<<ps.len(){
        if n>0{base^=ps[n.trailing_zeros() as usize]}
        if ranktwo(base){found.push((n^(n>>1),base))}
    }
    found
}
#[derive(Default,Debug)]
struct Counts{profiles:usize,first:usize,second_tests:usize,second:usize,lifts:usize,hits:usize}
fn run(line:&[usize],s:&[Term],cnt:&mut Counts){
    assert_eq!(s.len(),19);assert!(s.iter().all(|t|!line.contains(&t[0])));
    for x in 1..512{if line.iter().all(|v|!parity(x&v)){assert_eq!(residual(s,x),0)}}
    let ps:Vec<M>=s.iter().map(|&[_,b,c]|atom(b,c)).collect();
    cnt.profiles+=1;
    let ps:[M;19]=ps.try_into().unwrap();let k=PlaneProbe::new(&ps);let audit=cnt.profiles==1;
    for i in 0..3{
        let a=line[i];let b=line[(i+1)%3];
        let f=bitdual(b,a);let g=bitdual(a,b);
        let mf=residual(s,f);let mg=residual(s,g);
        let mset=k.find(&ps,mf,audit);
        cnt.first+=mset.len();
        // Distinct first-slice splittings can request the same second test.
        let mut saved=std::collections::HashMap::new();
        for (x,m) in mset{
            for ((u,v),(w,z))in splits(m){
                for p in 0..2{for q in 0..2{
                    let want=mg^(p as M*atom(u,v))^(q as M*atom(w,z));
                    let answers=saved.entry(want).or_insert_with(||{
                        cnt.second_tests+=1;
                        k.find(&ps,want,audit)
                    });
                    cnt.second+=answers.len();
                    for &(y,n)in answers.iter(){
                        let mut t:Vec<Term>=s.iter().enumerate().map(|(j,&[r,u,v])|
                            [r^((x>>j&1)*b)^((y>>j&1)*a),u,v]).collect();
                        t.push([b^(p*a),u,v]);t.push([b^(q*a),w,z]);
                        for ((v1,w1),(v2,w2))in splits(n){
                            t.truncate(21);
                            t.push([a,v1,w1]);t.push([a,v2,w2]);
                            validate(&t);
                            cnt.lifts+=1;
                            if has_w(&t){
                                if cnt.hits==0{println!("W candidate {:?}",t)}
                                cnt.hits+=1;
                            }
                        }
                    }
                }}
            }
        }
    }
}
fn main(){
    let args:Vec<String>=std::env::args().skip(1).collect();
    let a:usize=args[0].parse().unwrap();let b:usize=args[1].parse().unwrap();
    assert!(a!=b&&a!=0&&b!=0);
    let mut cnt=Counts::default();
    let now=std::time::Instant::now();
    let input=std::fs::read_to_string(&args[2]).unwrap();
    let lines:Vec<_>=input.trim_start_matches('\u{feff}').lines().collect();
    let max=args.get(3).map(|x|x.parse().unwrap()).unwrap_or(lines.len());
    for l in lines.iter().take(max){
        let v:Vec<usize>=l.split_whitespace().map(|x|x.parse().unwrap()).collect();
        assert_eq!(v.len(),57);
        let s:Vec<Term>=v.chunks_exact(3).map(|x|[x[0],x[1],x[2]]).collect();
        run(&[a,b,a^b],&s,&mut cnt);
        if cnt.profiles%10000==0{println!("progress {:?} {:?}",cnt,now.elapsed())}
    }
    println!("final {:?} {:?}",cnt,now.elapsed())
}
