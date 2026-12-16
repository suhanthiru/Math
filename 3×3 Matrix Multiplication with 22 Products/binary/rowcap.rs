//! Extra capacity in W point quotients, proved via the class-249 row lift.
//! For p=I all seven row directions and all seven column directions apply.
use crate::space::*;
use crate::plan::*;
pub fn row_guard(q:&Quotient,c:&mut Case){
    assert_eq!(q.base,&[273]);
    let mut total=0;
    for i in 1..8{for t in 0..2{
        let mut points=[false;255];
        for k in 1..8{
            let x=(0..3).map(|r|(((i>>r)&1)*k)<<(3*r)).sum::<usize>();
            points[q.index[if t==0{x}else{tr(x)}]]=true;
        }
        assert_eq!(points.iter().filter(|&&b|b).count(),7);
        assert!(c.fixed.iter().all(|&v|!points[v]));
        let mask=c.low.iter().enumerate().fold(0u64,|m,(j,&x)|m|((points[x]as u64)<<j));
        if mask.count_ones()>4{c.guards.push((mask,4))}
        total+=mask.count_ones();
    }}
    assert_eq!(total,2*c.low.len() as u32);
}

