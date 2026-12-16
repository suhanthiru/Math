// Enumerate both sets of small graphs without reading any external catalogue.
include!("../regular/multiple/graph.rs");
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

impl Graph{
    fn edges(&self)->i32{
        self.row[..self.n].iter().map(|r|r.count_ones() as i32).sum::<i32>()/2
    }
    fn triangles(&self)->i32{
        let mut t=0;
        for i in 0..self.n{
            for j in Bits(self.row[i]&mask(i)){
                t+=(self.row[i]&self.row[j]&mask(j)).count_ones() as i32
            }
        }
        t
    }
}
// Symmetry. Require the move a->b to preserve every previously indexed
// vertex. Use its inverse if the two rows are compared in reverse order.
fn transporters(g:&Graph)->[u32;13]{
    fn seek(g:&Graph,p:&mut[usize;13],i:usize,j:usize,k:usize,choices:u32)->bool{
        if k==g.n {
            return (0..g.n).all(|a|(0..a).all(|b|g.adj(a,b)==g.adj(p[a],p[b])))
        }
        let options=if k<i{choices&(1<<k)}else if k==i{choices&(1<<j)}else{choices};
        for v in Bits(options){
            if g.row[k].count_ones()!=g.row[v].count_ones(){continue}
            if !(0..k).all(|a|g.adj(k,a)==g.adj(v,p[a])){continue}
            p[k]=v;
            if seek(g,p,i,j,k+1,choices^(1<<v)){return true}
        }
        false
    }
    let mut less=[0;13];
    for b in 0..g.n{
        for a in 0..b{if seek(g,&mut[0;13],a,b,0,mask(g.n)){less[b]|=1<<a}}
    }
    less
}

fn read10(file:&str,is_c:bool)->Vec<Graph>{
    let mut list=vec![];
    let mut known=Classes::new();
    for s in std::fs::read_to_string(file).unwrap().lines(){
        let mut words=s.split_whitespace();
        let n=words.next().unwrap().parse::<usize>().unwrap();
        if n!=10{continue}
        let mut g=Graph{n,..Default::default()};
        for i in 0..n{g.row[i]=words.next().unwrap().parse().unwrap()}
        assert!(words.next().is_none());
        g.ok();
        assert!(insert(&mut known,g),"duplicate part");
        list.push(g)
    }
    let mut all=Classes::new();insert(&mut all,Graph::default());
    for _ in 1..=10{
        let mut out=Classes::new();
        for g in all.values().flatten(){extensions(g,is_c,|h|{insert(&mut out,h);})}
        all=out;
    }
    assert_eq!(size(&all),list.len());
    for g in all.values().flatten(){
        assert!(has(known.get(&invariant(g,0)).expect("missing part"),g));
        if is_c{
            assert!((10..=20).contains(&g.edges()));
            assert!(g.row[..10].iter().all(|r|(1..=4).contains(&r.count_ones())));
        }
    }
    list
}
fn reorder(g:&Graph)->Graph{
    // Any order works. This one is used only to match the labelled certificates.
    let mut todo=1023;
    let mut perm=[0;10];
    for i in 0..10{
        let score=|j:usize|{
            let seen=g.row[j]&!todo;
            40*seen.count_ones() as i32-9*g.row[j].count_ones() as i32+
            50*Bits(seen).filter(|&k|(g.row[k]&todo).count_ones()==1).count() as i32
        };
        let j=Bits(todo).min_by_key(|&x|-score(x)).unwrap();
        perm[i]=j;todo^=1<<j;
    }
    let mut h=Graph{n:10,..Default::default()};
    for i in 0..10{for j in 0..10{
        if g.adj(perm[i],perm[j]){h.row[i]|=1<<j}
    }}
    assert!(same(&h,g,0));h
}
