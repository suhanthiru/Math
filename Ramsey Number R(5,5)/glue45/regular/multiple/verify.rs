// rustc --edition=2021 -O -C overflow-checks=yes verify.rs
// Consumes only the proof stream, never a list of cases, computed matrices or tables.
mod census;
use std::{fs,env,time::Instant,sync::{Mutex,atomic::{AtomicUsize,Ordering}},thread};
type Adj = [u32;21];
type C=[u32;10];
type D=[u32;11];
fn first(v:&mut u32)->usize{
    let p=v.trailing_zeros() as usize;
    *v &= *v-1;
    p
}
fn triangle(g:&Adj,mut red:u32)->bool{
    while red!=0{
        let u=first(&mut red);
        let mut t=g[u]&red;
        while t!=0{
            let v=first(&mut t);
            if g[v]&t!=0{return true}
        }
    }
    false
}
fn independent_four(g:&Adj,mut blue:u32) -> bool {
    while blue.count_ones()>=4{
        let i=first(&mut blue);
        let mut t=blue & !g[i];
        while t.count_ones()>=3{
            let j=first(&mut t);
            let mut c=t & !g[j];
            while c!=0 {
                let u=first(&mut c);
                if c & !g[u]!=0 {return true}
            }
        }
    }
    false
}
fn add(g:&mut Adj,i:usize,m:u32){
    assert!(m<1<<i);
    g[i]=m;
    let mut t=m;
    while t!=0{
        g[first(&mut t)]|=1<<i;
    }
}
fn acceptable(g:&Adj,pos:usize,m:u32)->bool{
    !triangle(g,m) && !independent_four(g,(1<<pos)-1-m)
}
fn lower(total:i64,len:i64)->i64{
    if len==0 {assert_eq!(total,0);return 0}
    let b=total.div_euclid(len);
    let h=total.rem_euclid(len);
    (len-h)*b*b+h*(b+1)*(b+1)
}

// Direct check with common-neighbour counts. A row of the partially
// exposed neighbourhood is completed in three blocks of sizes 21-n,11,11.
fn verify_cut(c:&C,g:&Adj,n:usize,w:&[i64]){
    let mut blocks=[0i64;3];
    let mut q=0;
    for i in 0..n {
        if w[i]==0 {continue}
        let degree=g[i].count_ones() as i64;
        let unseen=10-degree-i64::from(i>=11);
        // i < 11 lies in D. Otherwise use the degree in the entire
        // ten-set C, which is fixed even for a partial placement.
        let b=if i<11 {(g[i]&2047).count_ones() as i64}
              else {9-c[i-11].count_ones() as i64};
        assert_eq!(b,(g[i]&2047).count_ones() as i64);
        blocks[0]+=w[i]*unseen;
        blocks[1]+=w[i]*b;
        blocks[2]+=w[i]*(11-b);
        q+=w[i]*w[i]*(22-1-i64::from(i>=11)-degree);
        for j in 0..i {
            let shared=11-i64::from((g[i]>>j)&1);
            let outside=shared-1-i64::from(j>=11)-(g[i]&g[j]).count_ones() as i64;
            q+=2*w[i]*w[j]*outside;
        }
    }
    let floor=lower(blocks[0],21-n as i64)+lower(blocks[1],11)+lower(blocks[2],11);
    assert!(q<floor,"invalid inequality at order {}: {} >= {} for {:?}",n,q,floor,w);
}


// Symmetry only within C. Check each claimed transporter by a bijection search.
fn order_masks(c:&C)->[u32;10]{
    fn move_exists(c:&C,p:&mut [usize;10],i:usize,j:usize,k:usize,free:u32)->bool{
        if k==10 {
            return (0..10).all(|s|(0..s).all(|t|c[s]>>t&1==c[p[s]]>>p[t]&1))
        }
        let mut poss=if k<i {free& (1<<k)} else if k==i {free&(1<<j)}else{free};
        while poss!=0{
            let v=first(&mut poss);
            if c[v].count_ones()!=c[k].count_ones(){continue}
            p[k]=v;
            if (0..k).all(|t|c[k]>>t&1==c[v]>>p[t]&1)
                && move_exists(c,p,i,j,k+1,free^(1<<v)){return true}
        }
        false
    }
    let mut out=[0;10];
    for j in 0..10{
        for i in 0..j {
            if move_exists(c,&mut [0;10],i,j,0,1023){out[j]|=1<<i}
        }
    }
    out
}

// Consider the part of the ten-neighbour set of v already known inside X.
// Every missing neighbour is in C, sees the centre x, has no edge to the
// other C neighbours and has at most three neighbours in the D part.
// Test unfinished links only when a new member has just been exposed.
fn possible(g:&Adj,v:usize)->bool{
    let set=g[v]|(1<<21);
    let left=10-set.count_ones();
    let mut twice_edges=0;
    let mut noncubic=false;
    let mut known=set;
    while known!=0{
        let j=first(&mut known);
        let (seen,min,max)=if j<11{
            let d=(g[j]&set).count_ones();
            (d,d,d+left)
        }else if j<21{
            let d=(g[j]&set).count_ones()+1;
            (d,d,d)
        }else{
            let d=((set>>11)&1023).count_ones();
            (d,d+left,d+left)
        };
        if max<2||min>4{return false}
        noncubic|=max<3||min>3;
        twice_edges+=seen;
    }
    assert_eq!(twice_edges%2,0);
    twice_edges/2+4*left>=15+u32::from(noncubic)
}
fn triangle_tests(g:&Adj,last:usize)->bool{
    let mut t=g[last]&2047;
    while t!=0 {
        let v=first(&mut t);
        let mut neighbors=t&g[v];
        while neighbors!=0{
            let u=first(&mut neighbors);
            if (g[v]&g[u]).count_ones()>4{return false}
        }
    }
    let mut active=(g[last]&!2047)|(1<<last);
    while active!=0{if !possible(g,first(&mut active)){return false}}
    true
}
struct Replay {
    proof:Vec<u8>,p:usize,visits:[u64;11],leaves:[u64;11],
    rows:[Vec<u32>;5]
}
impl Replay{
    fn next(&mut self)->u8{
        let b=self.proof[self.p];self.p+=1;b
    }
    fn visit(&mut self,c:&C,ordering:&[u32;10],g:&Adj,k:usize){
        let n=k+11;
        let mut forced=0;
        let mut forbidden=0;
        for i in 0..n {
            let need=10-i32::from(i>=11)-g[i].count_ones() as i32;
            if need<0 || need>10-k as i32{return}
            if i<11{
                if need==0{forbidden|=1<<i}
                if need==10-k as i32{forced|=1<<i}
            }
        }
        self.visits[k]+=1;
        let width=self.next() as usize;
        if width!=0 {
            assert!((2..=16).contains(&width));
            let mut w=[0i64;21];
            for i in 0..n{
                let mut x=0i64;
                for j in 0..width{
                    let b=i*width+j;
                    let y=(self.proof[self.p+b/8]>>(b%8))&1;
                    x|=i64::from(y)<<j;
                }
                if x & (1<<(width-1))!=0 {x-=1<<width}
                w[i]=x;
            }
            self.p+=(n*width+7)/8;
            if n*width%8!=0{assert_eq!(self.proof[self.p-1]>>(n*width%8),0)}
            verify_cut(c,g,n,&w[..n]);
            self.leaves[k]+=1;
            return
        }
        assert!(k<10,"unrefuted full graph");
        let mut start=0;
        let mut earlier=ordering[k];
        while earlier!=0 {start=start.max(g[first(&mut earlier)+11]&2047)}
        let index=c[k].count_ones() as usize;
        let prev=(c[k]&((1<<k)-1))<<11;
        for q in 0..self.rows[index].len(){
            let x=self.rows[index][q];
            if x<start||(forced&x)!=forced||forbidden&x!=0 {continue}
            if !acceptable(g,n,prev|x){continue}
            let mut expanded=*g;
            add(&mut expanded,n,prev|x);
            if triangle_tests(&expanded,n){
                self.visit(c,ordering,&expanded,k+1)
            }
        }
    }
    fn check_d(&mut self,d:&D,cs:&[C],orders:&[[u32;10]]){
        let mut g=[0;21];
        g[..11].copy_from_slice(d);
        for r in &mut self.rows{r.clear()}
        for w in 0..2048u32 {
            let len=w.count_ones() as usize;
            if (5..=7).contains(&len)&&!triangle(&g,w){
                self.rows[9-len].push(w)
            }
        }
        for (c,o) in cs.iter().zip(orders){
            self.visit(c,o,&g,0)
        }
    }
}
fn main(){
    let now=Instant::now();
    let args:Vec<_>=env::args().collect();
    let sample=args.iter().nth(1).map_or(false,|s|s=="--trial");
    let threads=env::var("THREADS").ok().and_then(|s|s.parse::<usize>().ok()).unwrap_or(4);
    assert!(threads>=1);
    let cases=census::read_cases("triple.rows");
    census::verify(&cases);
    let orders:Vec<_>=cases.cs.iter().map(order_masks).collect();
    let mut sep=vec![0,125,250,375];
    if !sample {sep.extend((1..=10).map(|k|375+1845*k))}
    if sample {assert_eq!(sep.last(),Some(&375))}
    else {assert_eq!(sep.last(),Some(&cases.ds.len()))}
    let work=AtomicUsize::new(0);
    let totals=Mutex::new(([0u64;11],[0u64;11],0usize));
    thread::scope(|scope|{
        for _ in 0..threads {
            scope.spawn(||loop {
                let a=work.fetch_add(1,Ordering::Relaxed);
                if a+1>=sep.len(){return}
                let lo=sep[a];let hi=sep[a+1];
                let proof=fs::read(format!("triple.{}.proof",lo)).unwrap();
                let mut r=Replay{proof,p:0,visits:[0;11],leaves:[0;11],rows:std::array::from_fn(|_|vec![])};
                for d in &cases.ds[lo..hi]{r.check_d(d,&cases.cs,&orders)}
                assert_eq!(r.p,r.proof.len(),"trailing bytes in part starting at {}",lo);
                assert_eq!(r.visits[0] as usize,(hi-lo)*cases.cs.len());
                let mut total=totals.lock().unwrap();
                total.2+=r.p;
                for j in 0..11{
                    total.0[j]+=r.visits[j];
                    total.1[j]+=r.leaves[j]
                }
                println!("piece {} {} {} bytes {} cuts",lo,hi,r.p,r.leaves.iter().sum::<u64>());
            });
        }
    });
    let (checks,cuts,bytes)=totals.into_inner().unwrap();
    println!("visits {:?}\ncuts {:?}",checks,cuts);
    if sample {println!("TRIAL ONLY")}else{
        assert_eq!(checks[0] as usize,cases.cs.len()*cases.ds.len());
        println!("VERIFIED {} roots {} nodes {} cuts {} bytes",checks[0],checks.iter().sum::<u64>(),cuts.iter().sum::<u64>(),bytes)
    }
    println!("elapsed {:.3}",now.elapsed().as_secs_f64());
}
