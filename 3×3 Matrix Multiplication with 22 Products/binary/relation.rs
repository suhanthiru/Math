//! Exhaust a relation on (A mod L) x B or (A mod L) x C among the 20
//! products exterior to a three-occurrence line through a center. The
//! surviving distinguished product need not be on L.
#![allow(dead_code)]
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
fn gray(ps:&[M],mut base:M)->Vec<(usize,M)>{
    let mut found=vec![];
    for n in 0..1usize<<ps.len(){
        if n>0{base^=ps[n.trailing_zeros() as usize]}
        if ranktwo(base){found.push((n^(n>>1),base))}
    }
    found
}

use std::io::Write;
#[derive(Default,Debug)]
struct Stats{
    seeds:usize,rank2:usize,total:[usize;2],extras:[usize;2],
    large:[usize;2],matches:[usize;2],lifts:[usize;2],hits:[usize;2],
}
fn reduceq(mut m:M,e:&[(M,usize);81])->(M,usize){
    let mut c=0;
    while m!=0{
        let j=m.trailing_zeros()as usize;let (x,y)=e[j];
        if x==0{break}
        m^=x;c^=y
    }
    (m,c)
}
fn extras(s:&[Term],mode:usize,l:&[usize])->Vec<(usize,usize,usize)>{
    let mut e=[(0,0);81];
    for (i,t)in s.iter().enumerate(){
        let (v,m)=reduceq(atom(t[0],t[mode]),&e);assert!(v!=0);
        e[v.trailing_zeros()as usize]=(v,m^(1<<i))
    }
    let mut out=vec![];let mut count=0;
    for a in 1..512{
        if l.iter().any(|&p|(a^p)<a){continue}
        count+=1;
        let mut f=e;
        let mut deps=vec![0];
        for k in 0..9{
            let (v,y)=reduceq(atom(a,1<<k),&f);
            let m=y^(1<<(19+k));
            if v==0{
                for j in 0..deps.len(){deps.push(deps[j]^m)}
            }else{f[v.trailing_zeros()as usize]=(v,m)}
        }
        for &w in &deps[1..]{
            let d=w&((1<<19)-1);let b=w>>19;
            assert!(d!=0&&b!=0);
            let mut test=atom(a,b);
            for (j,t)in s.iter().enumerate(){if d>>j&1!=0{test^=atom(t[0],t[mode])}}
            assert_eq!(test,0);
            out.push((a,b,d));
        }
    }
    assert_eq!(count,127);
    assert_eq!(out.iter().filter(|t|t.2.is_power_of_two()).count(),19);
    out
}
fn run(s:&[Term],l:&[usize],z:&mut Stats,fout:&mut impl Write){
    assert_eq!(s.len(),19);
    for x in 1..512{if l.iter().all(|p|!parity(p&x)){assert_eq!(residual(s,x),0)}}
    assert!(s.iter().all(|t|l.iter().all(|&p|(t[0]^p)>t[0])));
    let trys=[extras(s,1,l),extras(s,2,l)];
    for h in 0..2{
        z.total[h]+=trys[h].len();z.extras[h]+=trys[h].len()-19;
        z.large[h]+=trys[h].iter().filter(|t|t.2.count_ones()>=3).count();
    }
    z.seeds+=1;
    let ps=s.iter().map(|t|atom(t[1],t[2])).collect::<Vec<_>>();
    for r in 0..3{
        let a=l[r];let x=l[(r+1)%3];let f=bitdual(x,a);
        let m0=s.iter().enumerate().fold(0,|m,(j,t)|m|((parity(f&t[0])as usize)<<j));
        let ranked=gray(&ps,residual(s,f));z.rank2+=ranked.len();
        for (mask,y)in ranked{
            let terms=splits(y);
            for h in 0..2{
                for &(u,v,delta)in &trys[h]{
                    let mut m=(mask^m0)&delta;
                    let mut d=0;
                    while m!=0{d^=s[m.trailing_zeros()as usize][1+h];m&=m-1}
                    for top in 0..2{
                        let key=d^(v*top);
                        if key==0{continue}
                        for &(first,second)in &terms{
                            for (local,trans)in [(first,second),(second,first)]{
                                let (k,w)=if h==0{local}else{(local.1,local.0)};
                                if key!=k{continue}
                                z.matches[h]+=1;
                                let mut b=[[0;3];21];
                                for i in 0..19{
                                    b[i]=s[i];b[i][0]^=x*(mask>>i&1);
                                    b[i][2-h]^=w*(delta>>i&1)
                                }
                                b[19][0]=u^(x*((parity(u&f)as usize)^top));
                                b[19][1+h]=v;b[19][2-h]=w;
                                b[20]=[x,trans.0,trans.1];
                                assert!(b.iter().all(|t|!t.contains(&0)));
                                if check(a,&b,z.lifts[h]){
                                    z.hits[h]+=1;
                                    for k in std::iter::once(&a).chain(b.iter().flatten()){
                                        fout.write_all(&(*k as u16).to_le_bytes()).unwrap()
                                    }
                                }
                                z.lifts[h]+=1;
                            }
                        }
                    }
                }
            }
        }
    }
}
fn main(){
    let ar=std::env::args().skip(1).collect::<Vec<_>>();
    let mut fout=std::fs::File::create(&ar[0]).unwrap();
    for pair in ar[1..].chunks_exact(2){
        let b=pair[0].parse::<usize>().unwrap();
        let mut t=Stats::default();
        let data=std::fs::read_to_string(&pair[1]).unwrap();
        for l in data.trim_start_matches('\u{feff}').lines(){
            let p=l.split_whitespace().map(|x|x.parse::<usize>().unwrap()).collect::<Vec<_>>();
            assert_eq!(p.len(),57);
            let s=p.chunks_exact(3).map(|v|[v[0],v[1],v[2]]).collect::<Vec<_>>();
            run(&s,&[1,b,b^1],&mut t,&mut fout);
        }
        println!("line 1 {} {:?}",b,t)
    }
}

