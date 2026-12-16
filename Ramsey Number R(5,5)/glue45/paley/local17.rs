// Direct finite verification of the Paley obstruction. No external catalogue.
// All colours are relative to the graph P. Edges in P are BLUE.
include!("../common.rs");
fn paley()->Graph{
    let mut g=Graph{n:17,..Default::default()};
    for i in 0..17{for a in 1..17{g.row[i]|=1<<((i+a*a)%17)}}
    g.ok();assert!(!g.clique(mask(17),4)&&!g.complement().clique(mask(17),4));
    g
}
fn check_cubics(){
    // Every labelled cubic (3,4) graph on 8 points.
    fn walk(g:Graph,i:usize,bucket:&mut Vec<Graph>,num:&mut usize){
        if i==8{
            if g.clique(255,3)||g.complement().clique(255,4){return}
            *num+=1;
            if !bucket.iter().any(|a|same(a,&g,0)){bucket.push(g)}
            return
        }
        for m in 0..1u32<<(7-i){
            let x=m<<(i+1);
            if g.row[i].count_ones()+x.count_ones()!=3{continue}
            if Bits(x).any(|j|g.row[j].count_ones()>=3){continue}
            let mut next=g;next.row[i]|=x;
            for j in Bits(x){next.row[j]|=1<<i}
            walk(next,i+1,bucket,num);
        }
    }
    let mut set=vec![];let mut num=0;
    walk(Graph{n:8,..Default::default()},0,&mut set,&mut num);
    assert_eq!(set.len(),1);
    println!("cubic triangle-free graphs of order eight without an independent four, {} labelled, {} type",num,set.len());
}
fn unique(p:&Graph){
    // Independently identify both sides with the corresponding side of p.
    // The selected root is number zero. Fill the unknown 8 by 8 rectangle.
    let a=p.row[0];let b=mask(17)^a^1;
    assert_eq!((a.count_ones(),b.count_ones()),(8,8));
    let mut g=*p;
    for i in Bits(a){assert_eq!((p.row[i]&a).count_ones(),3);g.row[i]&=!b}
    for j in Bits(b){assert_eq!((p.row[j]&b).count_ones(),4);g.row[j]&=!a}
    let choices:Vec<_>=(0..=b).filter(|&x|x&!b==0&&x.count_ones()==4).collect();
    fn extend(g:Graph,a:u32,b:u32,left:u32,opts:&[u32],p:&Graph,num:&mut u64){
        if left==0{
            g.ok();
            if g.clique(mask(17),4)||g.complement().clique(mask(17),4){return}
            assert!(same(&g,p,1),"second rooted type");
            *num+=1;return
        }
        let i=left.trailing_zeros() as usize;
        for &x in opts{
            let mut next=g;
            next.row[i]|=x;
            for j in Bits(x){next.row[j]|=1<<i}
            if Bits(b).any(|j|next.row[j].count_ones()>8){continue}
            if Bits(a^left).any(|k|{
                (next.row[k]&next.row[i]).count_ones()!=4-u32::from(next.adj(i,k))
            }){continue}
            extend(next,a,b,left^(1<<i),opts,p,num);
        }
    }
    let mut num=0;
    extend(g,a,b,a,&choices,p,&mut num);
    assert!(num>0);
    println!("rooted rectangles after fixing the two labelled sides, {} completions, one type",num);
}
// Exact extension problem in a graph with no blue four or red five.
// The Paley block is blue on square differences. Outside words encode red.
use std::collections::BTreeSet;
use std::time::Instant;

fn small(n:usize,w:u32)->Graph{
    let mut g=Graph{n,..Default::default()};let mut t=w;
    for j in 1..n{for i in 0..j{
        g.row[i]|=(t&1)<<j;g.row[j]|=(t&1)<<i;t>>=1;
    }}
    assert_eq!(t,0);g
}
fn encoded(g:&Graph,order:&[usize])->u32{
    let mut w=0;
    for j in 1..order.len(){for i in 0..j{
        w|=u32::from(g.adj(order[i],order[j]))<<(j*(j-1)/2+i)
    }}
    w
}
struct Table{
    row:Vec<u32>,                // contact masks
    first:Vec<u64>,              // affine orbit representatives
    compatible:[Vec<u64>;2],    // blue or red pair
    triple:[Vec<Vec<u64>>;2],   // indexed by intersection or common misses
    stride:usize,
    mandatory:Vec<bool>,
}
impl Table{
    fn new(p:&Graph)->Table{
        let all=mask(17);let r=p.complement();
        let forbidden=|g:&Graph,k| (0..=all).map(|s|g.clique(s,k)).collect::<Vec<_>>();
        let b3=forbidden(p,3);let b2=forbidden(p,2);
        let r3=forbidden(&r,3);let r2=forbidden(&r,2);
        let row:Vec<_>=(0..=all).filter(|&a|!b3[a as usize]).collect();
        assert_eq!(row.len(),7991);
        let len=row.len().div_ceil(64);
        let mut first=vec![0u64;len];let mut mandatory=vec![];
        // The image of any contact can be replaced by the least integer
        // in its orbit under x -> a^2 x + b on the single Paley block.
        let mut maps=vec![];
        for a in 1..=8usize{for b in 0..17usize{
            let f:[usize;17]=std::array::from_fn(|i|(i*a*a+b)%17);
            for i in 0..17{for j in 0..17{
                assert_eq!(i==j,f[i]==f[j]);assert_eq!(p.adj(i,j),p.adj(f[i],f[j]))
            }}
            maps.push(f);
        }}
        let mut compatible:[Vec<u64>;2]=std::array::from_fn(|_|vec![0;len*row.len()]);
        for (i,&x) in row.iter().enumerate(){
            if maps.iter().all(|f|Bits(x).map(|j|1u32<<f[j]).sum::<u32>()>=x){
                first[i/64]|=1u64<<(i%64);
            }
            let mut common=all;
            for (j,&y) in row.iter().enumerate(){
                let k=i*len+j/64;
                if !b2[(x&y) as usize]{compatible[0][k]|=1u64<<(j%64)}
                if !r3[(all^(x|y)) as usize]{compatible[1][k]|=1u64<<(j%64);common&=y}
            }
            mandatory.push(common!=0)
        }
        let mut triple:[Vec<Vec<u64>>;2]=std::array::from_fn(|_|vec![vec![];1<<17]);
        for t in 0..=all{
            if !b2[t as usize]{
                let mut v=vec![0;len];
                for (j,&y) in row.iter().enumerate(){
                    if t&y==0{v[j/64]|=1u64<<(j%64)}
                }
                triple[0][t as usize]=v;
            }
            if !r3[t as usize]{
                let mut v=vec![0;len];
                for (j,&y) in row.iter().enumerate(){
                    if !r2[(t&!y) as usize]{v[j/64]|=1u64<<(j%64)}
                }
                triple[1][t as usize]=v;
            }
        }
        println!("{} contacts, {} first positions",row.len(),first.iter().map(|x|x.count_ones()).sum::<u32>());
        Table{row,first,compatible,triple,stride:len,mandatory}
    }
    fn domains(&self,g:&Graph,first:bool)->Vec<Vec<u64>>{
        let mut out=vec![vec![0u64;self.stride];g.n];
        for v in 0..g.n{
            let d=g.row[v].count_ones();
            let claw=g.complement().clique(g.row[v],3);
            for (j,&x) in self.row.iter().enumerate(){
                if x.count_ones()<d || claw&&self.mandatory[j]{continue}
                out[v][j/64]|=1u64<<(j%64)
            }
        }
        if first{
            let root=(0..g.n).max_by_key(|&i|g.row[i].count_ones()).unwrap();
            for j in 0..self.stride{out[root][j]&=self.first[j]}
        }
        out
    }
}
fn full(p:&Graph,h:&Graph,rows:&[u32])->Graph{
    let mut g=*p;g.n+=h.n;assert_eq!(rows.len(),h.n);
    for (i,&v) in rows.iter().enumerate(){
        assert!(v<=mask(17));g.row[17+i]=v|(h.complement().row[i]<<17);
        for j in Bits(v){g.row[j]|=1<<(17+i)}
    }
    g.ok();
    assert!(!g.clique(mask(g.n),4),"blue four in witness");
    assert!(!g.complement().clique(mask(g.n),5),"red five in witness");
    g
}
