//! Six first factors in a plane missing the center. The transverse factor
//! belongs to that plane. The six are distinct by the through-center bound.
#![allow(dead_code)]
include!("grp_core.rs");
use std::io::Write;
#[derive(Debug,Default)]
struct Counter{lists:usize,groups:usize,first:u64,seconds:u64,third:u64,roots:u64}
fn other(s:&[Term],z:&[M;8],rules:&Rules,stats:&mut Stats,c:&mut Counter)->bool{
    let g=Grouping::initial(s);
    c.lists+=1;
    for (i,k)in g.g.iter().enumerate(){
        if k.len!=2{continue}
        c.groups+=1;
        let g0=Grouping::new(g.g.iter().enumerate().filter(|&(j,_)|j!=i).map(|(_,t)|t.clone()).collect());
        let eng=Engine::new(&g0,rules);
        let d=k.matrix();
        let [(b0,c0),(b1,c1),_]=k.list;
        for q in [atom(b0,c1),atom(b1,c0),atom(b0^b1,c0^c1)]{
            let mut all:[Vec<(u64,M,usize)>;8]=std::array::from_fn(|_|vec![]);
            for r in 1..8{
                for f in 0..=1{
                    let m=z[r]^q^d*(f as M);
                    c.first+=1;
                    for a in eng.scan(m,&g0,rules,stats){
                        all[r].push((a,m^g0.value(a),f));c.roots+=1;
                    }
                }
            }
            for r in 1..8{
                for t in r+1..8{
                    if all[t].is_empty(){continue}
                    for &(a,x,f)in &all[r]{
                        let g1=g0.refine(a);
                        let eng1=Engine::new(&g1,rules);
                        for p in 0..=1{
                            let m=z[t]^q^d*(p as M);
                            for b in eng1.scan(m,&g1,rules,stats){
                                c.seconds+=1;
                                let y=m^g1.value(b);
                                let h=(1..8).find(|&j|j!=r&&j!=t&&j!=r^t).unwrap();
                                let g2=g1.refine(b);let eng2=Engine::new(&g2,rules);
                                for (x0,x1)in splits(x){
                                    for (y0,y1)in splits(y){
                                        for u in [x0,x1]{for v in [y0,y1]{
                                            let tail=z[h]^atom(u.0,u.1)^atom(v.0,v.1);
                                            for w in 0..4{
                                                c.third+=1;
                                                let last=tail^d*((w&1)as M)^q*((w>>1)as M);
                                                for l in eng2.scan_rank(last,&g2,rules,stats,1){
                                                    let extra=last^g2.value(l);
                                                    println!("HIT group={} q={} tags={:?} bits={:?} masks={:?} pair0={:?} u={:?} pair1={:?} v={:?} extra={} s={:?}",i,q,[r,t,h],[f,p,w],[a,b,l],[x0,x1],u,[y0,y1],v,extra,s);
                                                    return true
                                                }
                                            }
                                        }}
                                    }
                                }
                            }
                        }
                    }
                }
            }
        }
    }
    false
}
fn main(){
    let rules=Rules::new();
    for id in std::env::args().skip(1){
        let i=id.parse::<usize>().unwrap();let (_,lb,b)=table()[i].clone();
        assert_eq!(lb,17);
        let v=reduce(&(1..512).filter(|&x|b.iter().all(|&f|!parity(x&f))).collect::<Vec<_>>());
        assert_eq!(v.len(),3);
        let tags=(0..512).map(|f|v.iter().enumerate().map(|(i,&x)|(parity(x&f)as usize)<<i).sum()).collect::<Vec<usize>>();
        let z=std::array::from_fn(|j|target(tags.iter().position(|&x|x==j).unwrap()));
        let a=std::fs::read(format!("miss{}.bin",id)).unwrap();assert_eq!(a.len()%102,0);
        let mut fp=std::fs::File::create(format!("miss{}.work",id)).unwrap();
        let mut c=Counter::default();let mut st=Stats::default();
        for (j,row) in a.chunks_exact(102).enumerate(){
            let s=row.chunks_exact(6).map(|u|std::array::from_fn(|k|u16::from_le_bytes([u[2*k],u[2*k+1]])as usize)).collect::<Vec<Term>>();
            assert!(s.windows(2).all(|x|x[0][0]<=x[1][0]));
            for &x in &b{assert_eq!(residual(&s,x),0)}
            if other(&s,&z,&rules,&mut st,&mut c){println!("{} at {}",id,j);return}
            if (j+1)%128==0||j+1==a.len()/102{
                writeln!(fp,"{} {} {} {} {} {} {} {} {} {}",j+1,c.groups,c.first,c.roots,c.seconds,c.third,st.systems,st.solved,st.tries,st.adm).unwrap();
            }
        }
        println!("{} {:?} {:?}",id,c,st)
    }
}

