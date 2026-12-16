//! Exhaust all lifts with six factors in the specified three-space and
//! two occurrences of a collision center there. See plane_core.rs.
#![allow(dead_code)]
mod space;
include!("fiber_core.rs");
include!("plane_core.rs");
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
        let mut st=Report::default();let time=std::time::Instant::now();
        for (n,r)in data.chunks_exact(102).take(lim).enumerate(){
            let terms=r.chunks_exact(6).map(|p|std::array::from_fn(|k|u16::from_le_bytes([p[2*k],p[2*k+1]])as usize)).collect::<Vec<Term>>();
            assert!(terms.iter().all(|t|t.iter().all(|&x|x>0&&x<512)));
            for &x in &b{assert_eq!(residual(&terms,x),0)}
            let f=std::array::from_fn(|j|atom(terms[j][1],terms[j][2]));
            let s=Segment{v,f,lt};
            if lifter(&s,&mut st,n<checks){return}
        }
        println!("{} {:?} {:?}",i,st,time.elapsed())
    }
}
