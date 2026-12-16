//! Necessary profile capacities obtained by projecting out a physical row
//! (or column) and restricting the corresponding third (or second) factor.
//! These are conditional capacities, not changes to published tensor ranks.
use crate::space::*;
use std::collections::BTreeMap;
pub fn directions(q:&Quotient)->Vec<Vec<usize>>{
    let mut res=vec![];
    for i in 1..8{for t in 0..2{
        let mut points=vec![];
        for k in 1..8{
            let x=(0..3).map(|r|(((i>>r)&1)*k)<<(3*r)).sum::<usize>();
            let z=q.index[if t==0{x}else{tr(x)}];
            if z!=usize::MAX{points.push(z)}
        }
        points.sort_unstable();points.dedup();
        assert!([0,1,3,7].contains(&points.len()));
        if !points.is_empty(){res.push(points)}
    }}
    res
}
pub fn condition(q:&mut Quotient,cap249:bool)->BTreeMap<(usize,usize,usize),usize>{
    let mut hist=BTreeMap::new();
    let r=q.lb;
    assert!(!cap249||q.base.len()==1&&r==21);
    let dirs=directions(q);
    let left:Vec<_>=dirs.iter().map(|v|{
        let p=q.flats.iter().find(|f|&f.pts==v).unwrap();
        let d=(v.len()+1).ilog2()as usize;
        let c=r-p.lb;
        assert!(c>=3);
        let mut m=c;
        if d>1{m=m.min(d*(c-3)/(d-1))}
        if cap249&&p.id==249{assert_eq!(d,3);m=m.min(4)}
        (v,d,m)
    }).collect();
    let mut incident=vec![vec![];q.points.len()];
    for (j,(v,_,_))in left.iter().enumerate(){incident[v[0]].push(j)}
    for f in &mut q.flats{
        let c=r-f.lb;
        if c>=20||f.pts.is_empty(){continue}
        let mut n=c;
        for &k in &f.pts{
            for &j in &incident[k]{
                let (v,d,m)=left[j];
                if !v[1..].iter().all(|x|f.pts.binary_search(x).is_ok()){continue}
                assert!(c>=3);
                n=n.min(((d+1)*(c-3)+m/d)/d);
                if v.len()==f.pts.len(){n=n.min(m)}
            }
        }
        if n<c{
            *hist.entry((f.id,c,n)).or_default()+=1;
            f.lb=r-n;
            if f.pts.len()==1{q.plb[f.pts[0]]=f.lb}
        }
    }
    hist
}
