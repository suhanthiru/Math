// Direct finite verification of the Paley obstruction. No external catalogue.
// All colours are relative to the graph P. Edges in P are BLUE.
include!("../regular/multiple/graph.rs");
use std::collections::BTreeMap;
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
fn no_four(p:&Graph){
    let red=p.complement();let a=mask(17);
    let contact:Vec<_>=(0..=a).filter(|&x|!p.clique(x,3)).collect();
    let m=contact.len();
    let mut after=vec![vec![];m];
    let mut counts=[0u64;5];
    let mut hist=BTreeMap::new();
    // All pairs in increasing contact order, allowing equality.
    // A blue triangle in a contact or a red triangle missed by two
    // positions makes the corresponding choice illegal.
    for (i,&x) in contact.iter().enumerate(){
        for j in i..m{
            if !red.clique(a&!(x|contact[j]),3){after[i].push(j);counts[0]+=1}
        }
    }
    for (i,xi) in after.iter().enumerate(){
        for (pos,&j) in xi.iter().enumerate(){
            let y=contact[i]|contact[j];
            let mut possible=vec![];
            for &k in &xi[pos..]{
                if after[j].binary_search(&k).is_err(){continue}
                counts[1]+=1;
                let t=a&!(y|contact[k]);
                if red.clique(t,2){continue}
                counts[2]+=1;
                *hist.entry(t.count_ones()).or_insert(0u64)+=1;
                possible.push(k)
            }
            for (h,&k) in possible.iter().enumerate(){
                for &l in &possible[h..]{
                    if after[k].binary_search(&l).is_err(){continue}
                    let z=contact[k]|contact[l];
                    if red.clique(a&!(z|contact[i]),2)||red.clique(a&!(z|contact[j]),2){continue}
                    counts[3]+=1;
                    if z|y==a{counts[4]+=1}
                }
            }
        }
    }
    println!("all {} contacts, compatible pairs, raw triangles, compatible triples, compatible fours, covering fours {:?}",m,counts);
    println!("common missing vertices for compatible triples {:?}",hist);
    assert_eq!(m,7991);
    assert_eq!(counts[3],0);
}
fn main(){
    let p=paley();
    check_cubics();
    unique(&p);
    no_four(&p);
    println!("VERIFIED no independent four disjoint from a (4,4,17) subgraph in a (4,5) graph");
}
