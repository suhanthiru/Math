//! Exhaust all lifts with six factors in the specified three-space and
//! two occurrences of a collision center there. See plane_core.rs.
#![allow(dead_code)]
mod space;
include!("fiber_core.rs");
include!("plane_core.rs");
#[derive(Default,Debug)]
struct Outside{lists:u64,balanced:u64,mixed:u64,tests:u64}
fn external(s:&Segment,ts:&[Term],st:&mut Report,ext:&mut Outside)->bool{
    ext.lists+=1;
    let test=|r:usize,t:usize,x:Pair,y:Pair,ext:&mut Outside|->bool{
        let p=(1..8).find(|&i|!parity(r&i)&&!parity(t&i)).unwrap();
        let z=(1..8).find(|&i|parity(p&i)).unwrap();
        let mut f=[0;81];
        for d in s.f{assert!(put(&mut f,d));}
        for d in [s.lt[r],s.lt[t],atom(x.0,x.1),atom(y.0,y.1)]{put(&mut f,d);}
        let goal=reduce_pair(&f,s.lt[z]);
        for &[u,b,c]in ts{
            ext.tests+=1;
            let mut e=f;
            for j in 0..9{put(&mut e,atom(b,1<<j));put(&mut e,atom(1<<j,c));}
            if reduce_pair(&e,goal)==0{
                println!("HIT ext list {} center {} q {} {} {} forms {} {} choices {:?} {:?}",ext.lists,s.point(p),u,b,c,r,t,x,y);
                return true
            }
        }
        false
    };
    let prob=PlaneProbe::new(&s.f);
    let allowed=(1..8).filter(|&i|s.line(i)).collect::<Vec<_>>();
    for &r in &allowed{
        let ls=prob.fiber(s,s.lt[r],st,false);
        if ls.is_empty(){continue}
        for &t in &allowed{
            if t<=r{continue}
            let ds=prob.fiber(s,s.lt[t],st,false);
            for &x in &ls{for &y in &ds{
                ext.balanced+=1;
                for (a,_) in splits(x){for (b,_)in splits(y){
                    if test(r,t,a,b,ext){return true}
                }}
            }}
        }
        for &x in &ls{
            for t in 1..8{
                if t>=t^r{continue}
                for a in cuts(x){
                    let ds=prob.fiber(s,s.lt[t]^atom(a.0,a.1),st,false);
                    for y in ds{
                        ext.mixed+=1;
                        for (b,_)in splits(y){if test(r,t,a,b,ext){return true}}
                    }
                }
            }
        }
    }
    false
}
fn main(){
    let args=std::env::args().skip(1).collect::<Vec<_>>();
    let lim=args[0].parse::<usize>().unwrap();
    let checks=args[1].parse::<usize>().unwrap();
    for id in &args[2..]{
        let i=id.parse::<usize>().unwrap();let (_,lb,b)=table()[i].clone();
        assert_eq!(lb,17);
        let q=reduce(&(1..512).filter(|&x|b.iter().all(|&f|!parity(x&f))).collect::<Vec<_>>());
        assert_eq!(q.len(),3);let v=[q[0],q[1],q[2]];
        let tags=(0..512).map(|f|v.iter().enumerate().map(|(i,&x)|(parity(x&f)as usize)<<i).sum()).collect::<Vec<usize>>();
        let lt=std::array::from_fn(|j|target(tags.iter().position(|&x|x==j).unwrap()));
        let data=std::fs::read(format!("full{}.bin",id)).unwrap();
        assert_eq!(data.len()%102,0);
        let mut ext=Outside::default();let mut st=Report::default();let time=std::time::Instant::now();
        for (n,r)in data.chunks_exact(102).take(lim).enumerate(){
            let terms=r.chunks_exact(6).map(|p|std::array::from_fn(|k|u16::from_le_bytes([p[2*k],p[2*k+1]])as usize)).collect::<Vec<Term>>();
            assert!(terms.iter().all(|t|t.iter().all(|&x|x>0&&x<512)));
            for &x in &b{assert_eq!(residual(&terms,x),0)}
            let f=std::array::from_fn(|j|atom(terms[j][1],terms[j][2]));
            let s=Segment{v,f,lt};
            if n<checks{s.audit()}if external(&s,&terms,&mut st,&mut ext){return}
        }
        assert_eq!(ext.tests,17*(9*ext.balanced+3*ext.mixed));println!("{} {:?} {:?}",i,ext,time.elapsed())
    }
}
