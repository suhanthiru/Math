// Enumerate both sets of small graphs without reading any external catalogue.
include!("graph.rs");
use std::collections::HashMap;
type Classes=HashMap<u64,Vec<Graph>>;
fn has(bucket:&[Graph],g:&Graph)->bool{bucket.iter().any(|other|same(g,other,0))}
fn insert(set:&mut Classes,g:Graph)->bool{
    let bucket=set.entry(invariant(&g,0)).or_default();
    if has(bucket,&g){return false}
    bucket.push(g);
    true
}
fn size(set:&Classes)->usize{set.values().map(Vec::len).sum()}
fn extensions(g:&Graph,c:bool,mut process:impl FnMut(Graph)){
    let n=g.n;
    let greater=if c{4}else{8};
    let mut max=greater.min(n as u32);
    for i in 0..n{max=max.min(g.row[i].count_ones()+1)}
    let inv=g.complement();
    for x in 0..=mask(n){
        // The last vertex can always be a vertex of minimum degree.
        let degree=x.count_ones();
        if degree>max{continue}
        if (0..n).any(|i|g.row[i].count_ones()+((x>>i)&1)<degree){continue}
        if g.clique(x,if c{2}else{3})||inv.clique(mask(n)^x,if c{4}else{3}){continue}
        let mut next=*g;next.n+=1;next.row[n]=x;
        for i in Bits(x){next.row[i]|=1<<n}
        process(next);
    }
}
pub struct Cases{
    pub cs:Vec<[u32;10]>,
    pub ds:Vec<[u32;11]>,
}
fn read_row<const N:usize>(s:&str)->[u32;N]{
    let mut it=s.split_whitespace().skip(1);
    let out=std::array::from_fn(|_|it.next().unwrap().parse::<u32>().unwrap());
    assert!(it.next().is_none());out
}
fn graph_from(row:&[u32])->Graph{
    let mut g=Graph{n:row.len(),..Default::default()};
    g.row[..row.len()].copy_from_slice(row);g.ok();g
}
pub fn read_cases(file:&str)->Cases{
    let mut cases=Cases{cs:vec![],ds:vec![]};
    let text=std::fs::read_to_string(file).unwrap();
    let mut it=text.lines();
    assert_eq!(it.next(),Some("3 16"));
    for s in it{
        match s.split_whitespace().next().unwrap(){
            "C"=>cases.cs.push(read_row(s)),
            "D"=>cases.ds.push(read_row(s)),
            _=>panic!("row tag")
        }
    }
    cases
}
fn target(g:&Graph,common:bool)->bool{
    let d:Vec<i64>=g.row[..g.n].iter().map(|r|r.count_ones() as i64).collect();
    let m=d.iter().sum::<i64>()/2;
    if common{
        // Single-extension triangles have already been excluded.
        if d.iter().any(|&n|!(2..=4).contains(&n))||m<15{return false}
        if m==15 && d.iter().any(|&n|n!=3){return false}
        if d.iter().filter(|&&k|k==2).count()<3{return false}
        assert_eq!(m,16);
        assert_eq!(d.iter().filter(|&&k|k==2).count(),3);
        assert_eq!(d.iter().map(|x|x*x).sum::<i64>(),110);
    }else{
        if m!=26{return false}
        let charge=d.iter().map(|&x|(10-x-5)*(10-x-6)).sum::<i64>();
        if charge>2{return false}
    }
    true
}
fn census(cases:&Cases,c:bool){
    let mut supplied=Classes::new();
    let rows:Vec<&[u32]>=if c{
        cases.cs.iter().map(|a|&a[..]).collect()
    }else{
        cases.ds.iter().map(|a|&a[..]).collect()
    };
    for row in rows{
        let g=graph_from(row);
        assert!(!g.clique(mask(g.n),if c{3}else{4}));
        assert!(!g.complement().clique(mask(g.n),if c{5}else{4}));
        assert!(target(&g,c));
        assert!(insert(&mut supplied,g),"duplicate supplied representative");
    }
    let mut cur=Classes::new();insert(&mut cur,Graph::default());
    let end=if c{10}else{11};
    for n in 1..end{
        let mut step=Classes::new();
        for g in cur.values().flatten(){
            extensions(g,c,|h|{insert(&mut step,h);})
        }
        println!("{} {} {}",if c{"C"}else{"D"},n,size(&step));
        cur=step;
    }
    let mut used=Classes::new();
    let mut count=0u64;
    for g in cur.values().flatten(){
        extensions(g,c,|h|{
            if !target(&h,c){return}
            count+=1;
            if !insert(&mut used,h){return}
            let bucket=supplied.get(&invariant(&h,0)).expect("missing terminal graph");
            assert!(has(bucket,&h),"no isomorphism for {:?}",h);
        });
    }
    assert_eq!(size(&used),size(&supplied));
    println!("{} {} {} terminal augmentations {} shapes",if c{"C"}else{"D"},end,count,size(&used));
}
pub fn verify(cases:&Cases){
    census(cases,true);census(cases,false);
}
