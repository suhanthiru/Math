//! Affine fibers of grouped optima. A binary projector is an arbitrary
//! splitting of an optimal rank-m matrix into two groups of total cost m.
//! At the next functional, split each of those groups independently.
#![allow(dead_code)]
include!("grp_core.rs");
fn run(s:&[Term],v:[usize;3],z:[M;8],r:&Rules,st:&mut Stats,pass:usize)->bool{
    st.starts+=1;
    let g=Grouping::initial(s);
    let p=Engine::new(&g,r);
    let masks=p.scan(z[4],&g,r,st);
    st.roots+=masks.len()as u64;if masks.is_empty(){return false}
    st.survive+=1;
    if pass<=1{return false}
    for m in masks{
        let x=z[4]^g.value(m);
        st.digest=st.digest.wrapping_mul(0x8348471d)^m;
        let h=g.refine(m);let q=Engine::new(&h,r);
        for t in 1..4{
            let k=(1..4).find(|&i|!parity(i&t)).unwrap();
            let y=(1..4).find(|&i|parity(i&k)).unwrap();
            let point=(0..3).fold(0,|j,i|j^(v[i]*((k>>i)&1)));
            for (a,b)in splits(x){
                for (i,j)in [(a,b),(b,a)]{
                    let wish=z[t]^atom(i.0,i.1);
                    let ms=q.scan(wish,&h,r,st);
                    st.seconds+=ms.len()as u64;
                    if pass<=2{continue}
                    for n in ms{
                        let w=wish^h.value(n);let u=h.refine(n);
                        for (l,d)in splits(w){
                            let pairs=[i,j,l,d];
                            for &choice in &pairs{
                                if let Some(last)=tangent(&u,r,z[y],choice,&pairs,st){
                                    println!("HIT {} point {} tag {} m {} n {} chosen {:?} pairs {:?} last {}",st.starts,point,t,m,n,choice,pairs,last);
                                    return true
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
    let a=std::env::args().skip(1).collect::<Vec<_>>();
    let id=a[0].parse::<usize>().unwrap();
    assert!([414,416,428].contains(&id));
    let limit=a[2].parse::<usize>().unwrap();
    let pass=a[3].parse::<usize>().unwrap();
    let r=Rules::new();
    let (_,lb,b)=table()[id].clone();assert_eq!(lb,17);
    let w=reduce(&(1..512).filter(|&x|b.iter().all(|&y|!parity(x&y))).collect::<Vec<_>>());
    assert_eq!(w.len(),3);let v=[w[0],w[1],w[2]];
    assert_eq!(v,match id{414=>[1,2,80],416=>[1,2,96],428=>[1,16,96],_=>unreachable!()});
    // The only line in this three-space with at least two rank-one
    // points is spanned by the first two entries.
    for z in 1..8{
        let l=(1..8).filter(|&j|!parity(z&j)&&rank((0..3).fold(0,|x,k|x^(((j>>k)&1)*v[k])))==1).count();
        assert_eq!(z==4,l>=2)
    }
    let funcs=(0..512).map(|f|v.iter().enumerate().map(|(i,&p)|(parity(f&p)as usize)<<i).sum::<usize>()).collect::<Vec<_>>();
    let z=std::array::from_fn(|j|target(funcs.iter().position(|&i|i==j).unwrap()));
    let raw=std::fs::read(&a[1]).unwrap();assert_eq!(raw.len()%102,0);
    let mut st=Stats::default();let time=std::time::Instant::now();
    for row in raw.chunks_exact(102).take(limit){
        let s=row.chunks_exact(6).map(|u|std::array::from_fn(|i|u16::from_le_bytes([u[2*i],u[2*i+1]])as usize)).collect::<Vec<Term>>();
        assert_eq!(s.len(),17);assert!(s.windows(2).all(|x|x[0][0]<=x[1][0]));
        assert!(s.iter().all(|t|t.iter().all(|&x|x>0&&x<512)));
        for &x in &b{assert_eq!(residual(&s,x),0)}
        if run(&s,v,z,&r,&mut st,pass){return}
        if st.starts%4096==0{println!("{} {:?} {:?}",id,st,time.elapsed())}
    }
    println!("{} {:?} {:?}",id,st,time.elapsed());
}
