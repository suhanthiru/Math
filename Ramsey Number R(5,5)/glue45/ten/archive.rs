// Census inputs from B. McKay's r45extreme archive, cardinalities from
// Angeltveit and McKay, arXiv:2409.15709, section 3 and Table 1.
// Validate all records and their distinctness BEFORE the minimum-degree test.
include!("parts.rs");
use std::fs;

fn decode(s:&str,n:usize)->Graph{
    let b=s.as_bytes();
    let len=n*(n-1)/2;
    assert_eq!(b.len(),1+len.div_ceil(6));
    assert!(b.iter().all(|&v|(63..=126).contains(&v)));
    assert_eq!(b[0] as usize,n+63);
    let mut g=Graph{n,..Default::default()};
    let mut k=0;
    for j in 1..n{for i in 0..j{
        if (b[1+k/6]-63)>>(5-k%6)&1!=0{g.row[i]|=1<<j;g.row[j]|=1<<i}
        k+=1
    }}
    let rem=(6-len%6)%6;
    assert_eq!((b[b.len()-1]-63)&((1<<rem)-1),0);
    g
}
fn check_host(g:&Graph,e:i32){
    g.ok();assert_eq!(g.edges(),e);
    assert!(!g.clique(mask(g.n),4),"K4");
    assert!(!g.complement().clique(mask(g.n),5),"independent five");
}
fn read_raw(n:usize,e:i32,expected:usize,minimum:usize)->Vec<Graph>{
    let mut classes=Classes::new();let mut selected=vec![];
    for line in fs::read_to_string(format!("r45{}.{}.raw",n,e)).unwrap().lines(){
        let g=decode(line,n);
        check_host(&g,e);
        assert!(insert(&mut classes,g),"isomorphic duplicate");
        if g.row[..n].iter().all(|x|x.count_ones()>=10){selected.push(g)}
    }
    assert_eq!(size(&classes),expected,"wrong published census count");
    assert_eq!(selected.len(),minimum);
    println!("Census n={} e={} distinct={} minimum degree ten or more={}",n,e,expected,minimum);
    selected
}
fn link(g:&Graph,x:u32)->Graph{
    let mut out=Graph{n:x.count_ones() as usize,..Default::default()};
    for (i,u) in Bits(x).enumerate(){for (j,v) in Bits(x).enumerate(){
        if g.adj(u,v){out.row[i]|=1<<j}
    }}
    out
}
fn marks(g:&Graph)->Vec<u32>{
    let mut m:Vec<_>=g.row[..g.n].iter().map(|x|x.count_ones()-10).filter(|&x|x>0).collect();
    m.sort();m
}
struct Census{low:Vec<Graph>,high:Vec<Vec<Graph>>}
fn census()->Census{
    assert!(read_raw(20,100,1,0).is_empty());
    let mut low=read_raw(21,106,10188,103);
    low.extend(read_raw(21,107,31,5));
    let mut marked=vec![];
    for g in &low{
        let m=marks(g);
        if m==[2]{
            let center=(0..21).find(|&i|g.row[i].count_ones()==12).unwrap();
            marked.push(link(g,g.row[center]))
        }else{assert!(m==[1,1]||m==[1,1,1,1])}
    }
    assert_eq!(marked.len(),1);
    let mut high=vec![];
    for (e,count,filtered,kmax,dmax,slots) in [(120,7800,1716,20,4,5),(121,119,63,22,4,7),(122,2,2,18,2,12)]{
        let list=read_raw(23,e,count,filtered);
        let mut bounds=(0,0,23);
        for g in &list{
            let m=marks(g);
            assert!(m.iter().all(|&i|i<=3));
            let sq=m.iter().map(|x|x*x).sum::<u32>();
            let compat=g.row[..23].iter().filter(|&&x|x.count_ones()==12&&same(&link(g,x),&marked[0],0)).count();
            assert!(sq<=kmax && compat<=dmax && m.len()>=slots);
            bounds=(bounds.0.max(sq),bounds.1.max(compat),bounds.2.min(m.len()));
            if e==122{assert_eq!(m,[1,1,1,1,1,1,1,1,1,1,2,2])}
            if e>=121{assert!(m.iter().all(|&v|v<=2))}
        }
        println!("High e={} max sum of squares {} max compatible doubles {} min marks {}",e,bounds.0,bounds.1,bounds.2);
        high.push(list);
    }
    Census{low,high}
}
fn append_regular(low:&mut Vec<Graph>){
    // The separate exhaustive search checker binds regular21.txt to its leaves.
    let mut rows=vec![];
    for line in fs::read_to_string("regular21.txt").unwrap().lines(){
        let fields=line.split_whitespace().collect::<Vec<_>>();assert_eq!(fields.len(),25);
        let mut g=Graph{n:21,..Default::default()};
        for i in 0..21{g.row[i]=fields[i+4].parse().unwrap()}
        check_host(&g,105);
        assert!(marks(&g).is_empty());rows.push(g)
    }
    rows.sort_by_key(|g|g.row);
    let mut set=Classes::new();
    for g in rows{if insert(&mut set,g){low.push(g)}}
    println!("Distinct 10-regular inputs {} low-order inputs {}",size(&set),low.len());
}
