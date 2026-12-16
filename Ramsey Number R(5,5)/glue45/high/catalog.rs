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
type Catalog=[Vec<Graph>;15];
fn catalogs(file:&str)->(Catalog,Catalog){
    let mut c:Catalog=std::array::from_fn(|_|vec![]);
    let mut d:Catalog=std::array::from_fn(|_|vec![]);
    for s in std::fs::read_to_string(file).unwrap().lines(){
        let mut it=s.split_whitespace();
        let is_c=match it.next().unwrap(){"C"=>true,"D"=>false,_=>panic!("bad part")};
        let n:usize=it.next().unwrap().parse().unwrap();
        assert!(if is_c{(10..=13).contains(&n)}else{(6..=10).contains(&n)});
        let mut g=Graph{n,..Default::default()};
        for i in 0..n{g.row[i]=it.next().unwrap().parse().unwrap()}
        assert!(it.next().is_none());
        g.ok();
        if is_c{c[n].push(g)}else{d[n].push(g)}
    }
    for is_c in [true,false]{
        let mut all=Classes::new();insert(&mut all,Graph::default());
        for n in 1..=if is_c{14}else{10}{
            let mut out=Classes::new();
            for g in all.values().flatten(){extensions(g,is_c,|h|{insert(&mut out,h);})}
            let mut given=Classes::new();
            for &g in if is_c{&c[n]}else{&d[n]}{
                assert!(insert(&mut given,g),"repeated representative");
            }
            let mut required=0;
            for g in out.values().flatten(){
                if is_c{
                    if n==9{
                        assert!(g.edges()<=17);
                        assert!(g.complement().clique(mask(n),4),"a (3,4) graph on 9 vertices");
                    }
                    if g.edges()<LIMIT{continue}
                    assert!(n>=10);
                    for v in 0..n{
                        let p=g.row[v].count_ones() as usize;
                        assert!((2..=4).contains(&p));
                        assert!((5..=8).contains(&(n-p-1)));
                    }
                }else if n<6{continue}
                required+=1;
                let bucket=given.get(&invariant(g,0)).expect("missing part");
                assert!(has(bucket,g),"missing part {:?}",g);
            }
            if n==14{assert_eq!(size(&out),0)}
            assert_eq!(required,size(&given));
            println!("{} {} complete {} retained {}",if is_c{"C"}else{"D"},n,size(&out),required);
            all=out;
        }
    }
    (c,d)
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
fn required(c:&Graph,d:&Graph)->bool{
    let k=c.n as i32;
    let r=d.n as i32;
    // The total number of crossing edges must satisfy both degree intervals.
    let from_c=9*k-2*c.edges()..=k*(k-1)-2*c.edges();
    let from_d=10*r-2*d.edges()..=k*r-2*d.edges();
    if !from_c.into_iter().any(|q|from_d.contains(&q)){return false}
    if k==10{
        let h=k+r+1;
        let s:i32=c.row[..10].iter().map(|v|{
            let p=v.count_ones() as i32;
            p*(3*p+h-30)
        }).sum();
        if 6*d.triangles()<s{return false}
    }
    true
}
