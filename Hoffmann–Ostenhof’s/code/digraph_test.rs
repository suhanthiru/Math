//! Exhaustive stress test of the strong-component lemma. No external crates.
//! All labeled loopless simple digraphs with indegrees and outdegrees 1..=2,
//! including opposite pairs of arcs. Report counts after each filter.
const N:usize=8;
type Adj=[u16;N];
fn bits(mut x:u16)->impl Iterator<Item=usize>{
    std::iter::from_fn(move||if x==0{None}else{
        let j=x.trailing_zeros() as usize;x&=x-1;Some(j)
    })
}
fn closure(x:usize,a:&Adj)->u16 {
    let mut u=1u16<<x;
    loop {
        let mut v=u;
        for i in bits(u){v|=a[i];}
        if u==v{return v;}
        u=v;
    }
}
fn cycles(r:usize,u:usize,a:&Adj,seen:u16,all:&mut Vec<u16>)->bool {
    for i in bits(a[u]) {
        if i==r {
            if all.iter().any(|&m|(m&seen).count_ones()==1){return false;}
            all.push(seen);
        } else if i>r && seen>>i&1==0 && !cycles(r,i,a,seen|(1<<i),all) {return false;}
    }
    true
}
fn test(n:usize,arcs:usize,a:&mut Adj,rev:&Adj,c:&mut [u64;5]){
    c[0]+=1;
    if closure(0,a)!=(1<<n)-1||closure(0,rev)!=(1<<n)-1 {return;}
    c[1]+=1;
    for i in 0..n {
        if a[i].count_ones()==1{continue;}
        for j in bits(a[i]) {
            if rev[j].count_ones()==1{continue;}
            a[i]^=1<<j;
            let alt=closure(i,a)>>j&1!=0;
            a[i]^=1<<j;
            if alt{return;}
        }
    }
    c[2]+=1;
    let mut all=vec![];
    for r in 0..n {
        if !cycles(r,r,a,1<<r,&mut all){return;}
    }
    c[3]+=1;
    let bound=2*(2*n-arcs);
    assert!(n+2<=bound,"n={n} r={arcs} adjacency={a:?}");
    if n+2==bound {c[4]+=1;}
}
fn rec(n:usize,i:usize,arcs:usize,a:&mut Adj,rev:&mut Adj,c:&mut [u64;5]){
    let zero=rev[..n].iter().filter(|&&x|x==0).count();
    if zero>2*(n-i){return;}
    if n==i {test(n,arcs,a,rev,c);return;}
    let mut available=0u16;
    for (j,&x) in rev[..n].iter().enumerate(){
        if i!=j&&x.count_ones()<2{available|=1<<j;}
    }
    for j in bits(available){
        a[i]=1<<j;rev[j]|=1<<i;
        rec(n,i+1,arcs+1,a,rev,c);
        for k in bits(available&!((2<<j)-1)){
            a[i]|=1<<k;rev[k]|=1<<i;
            rec(n,i+1,arcs+2,a,rev,c);
            a[i]^=1<<k;rev[k]^=1<<i;
        }
        rev[j]^=1<<i;
    }
    a[i]=0;
}
fn main(){
    let limit:usize=std::env::args().nth(1).unwrap_or("7".into()).parse().unwrap();
    assert!(limit<=N);
    println!("n,degree_condition,strong,no_shortcut,also_no_single_intersection,equality");
    for n in 2..=limit {
        let mut counts=[0;5];
        rec(n,0,0,&mut [0;N],&mut [0;N],&mut counts);
        print!("{n}");for x in counts{print!(",{x}");}println!();
    }
}
