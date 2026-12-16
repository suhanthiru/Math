include!("../multiple/graph.rs");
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

type Weights=[i64;12];
fn pair(i:usize,j:usize)->usize{
    match (i.min(j),i.max(j)){
        (2,2)=>0,(2,3)=>1,(2,4)=>2,(3,3)=>3,(3,4)=>4,(4,4)=>5,
        _=>panic!("degree")
    }
}
fn link(g:&Graph,w:&Weights)->(i64,i64,i64,i64,i64){
    let mut e=0;let mut cost=0;
    for i in 0..10{
        for j in Bits(g.row[i]&mask(i)){
            cost+=w[pair(g.row[i].count_ones() as usize,g.row[j].count_ones() as usize)];
            e+=1;
        }
    }
    let mut twice=0;
    for u in 0..1024u32{
        if u.count_ones()!=4||g.clique(u,2){continue}
        let z=(0..10).filter(|&x|u&g.row[x]==u).count();
        if z<=2{cost-=w[6+z]}
        if z==2{twice+=1}
    }
    let n2=g.row[..10].iter().filter(|x|x.count_ones()==2).count() as i64;
    let n4=g.row[..10].iter().filter(|x|x.count_ones()==4).count() as i64;
    (cost,e,n2,n4,twice)
}
fn links(weights:&[Weights;3]){
    let mut cur=Classes::new();insert(&mut cur,Graph::default());
    for _ in 1..=10{
        let mut step=Classes::new();
        for g in cur.values().flatten(){extensions(g,true,|h|{insert(&mut step,h);})}
        cur=step
    }
    let mut by_size=[0usize;21];
    let mut hit=[0usize;3];
    for g in cur.values().flatten(){
        g.ok();
        if g.row[..10].iter().any(|x|x.count_ones()<2){
            assert!(g.row[..10].iter().map(|x|x.count_ones()).sum::<u32>()<=32);
            continue
        }
        let (x,e,n2,n4,z)=link(g,&weights[0]);
        if e>=18 {
            assert!(x<=0,"threshold failure {:?} {}",g,x);
            if x==0{
                hit[0]+=1;
                assert!(n2==0 && z==2 && n4==6 && e==18);
            }
        }
        if e<15||n2>2||g.row[..10].iter().any(|x|x.count_ones()<2)|| (e==15&&n4>0){continue}
        by_size[e as usize]+=1;
        for j in 1..3{
            let w=&weights[j];
            let total=link(g,w).0+e*w[9]+n4*w[10];
            assert!(total<=w[11],"weight {} exceeds {} on {:?}",j,w[11],g);
            if total==w[11]{hit[j]+=1}
        }
    }
    println!("all common sets {} admissible by edge count {:?} equality cases {:?}",size(&cur),&by_size[15..],hit);
}

fn four_sets(weights:&[Weights;3]){
    let mut seen=0;
    let mut hit=[0u64;3];
    for a in 2usize..=4{for b in a..=4{for c in b..=4{for d in c..=4{
        let t=[a,b,c,d];
        let s=t.iter().sum::<usize>();
        if s<d+8{continue} // number of vertices red only to a vertex with the largest omitted face
        let n=17-s;
        assert!((1..=6).contains(&n));
        for code in 0..1u32<<(n*(n-1)/2){
            let mut g=Graph{n,..Default::default()};
            let mut v=code;
            for i in 0..n{for j in 0..i{
                if v&1!=0{g.row[i]|=1<<j;g.row[j]|=1<<i}
                v>>=1
            }}
            if g.clique(mask(n),4)||g.complement().clique(mask(n),5){continue}
            seen+=1;
            let mut count=[0usize;3];
            for i in 0..n{
                for j in Bits(g.row[i]&mask(i)){
                    let z=(g.row[i]&g.row[j]).count_ones() as usize;
                    if z<3{count[z]+=1}
                }
            }
            for j in 0..3{
                let w=&weights[j];
                let mut x=0i64;
                for i in 0..4{for k in 0..i{x+=w[pair(t[i],t[k])]}}
                for k in 0..3{x-=w[6+k]*count[k] as i64}
                assert!(x>=0,"negative four {:?} {:?} {} {}",t,g,j,x);
                if x==0{
                    hit[j]+=1;
                    if j==0 && a>=3 {assert_eq!(count[2]%4,0)}
                }
            }
        }
    }}}}
    println!("four profiles with labelled opposite graphs {} equality cases {:?}",seen,hit)
}
fn main(){
    let words=std::fs::read_to_string("coefficients.txt").unwrap();
    let mut w=[[0i64;12];3];
    for (i,s) in words.lines().enumerate(){
        let ns:Vec<_>=s.split_whitespace().skip(1).map(|x|x.parse::<i64>().unwrap()).collect();
        w[i].copy_from_slice(&ns);
        assert!(w[i].iter().all(|&x| x>=0 && x<=100000));
    }
    assert_eq!(&w[0][9..],&[0,0,0]);
    assert_eq!(&w[1][9..],&[44,0,810]);
    assert_eq!(&w[2][9..],&[0,180,1245]);
    links(&w);
    four_sets(&w);
    assert_ne!(2*495%4,0);
    assert_eq!((990*810)/(44*6),3037);
    assert_eq!((990*1245)/(180*3),2282);
    println!("VERIFIED min(m) <= 17 and initial upper bounds 3037 and 2282")
}
