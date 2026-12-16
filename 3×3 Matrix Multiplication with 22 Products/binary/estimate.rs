//! Pilot estimate only. Never used as an exclusion.
mod space;
use space::*;
fn rand(seed:&mut u64,n:usize)->usize{
    let mut y=*seed;y^=y<<13;y^=y>>7;y^=y<<17;*seed=y;
    ((y as u128*n as u128)>>64)as usize
}
fn choose(n:usize,t:usize)->f64{
    if t>n{return 0.0}
    (1..=t).fold(1.,|s,j|s*(n+1-j) as f64/j as f64)
}
fn run(b:&[usize],h:&[usize],trials:usize){
    let q=quotient(b);
    let r=q.lb;
    let low=q.low();
    let mut pts=vec![];
    let mut start=0;
    for k in 1..=3{
        for (i,&v) in low.iter().enumerate(){if v!=k{continue}for _ in q.plb[i]..r{pts.push(i)}}
        if k==1 {start=pts.len()}
    }
    println!("class {} r{} slots {} + {} group {}",q.id,r,start,pts.len()-start,q.stab.len());
    if pts.len()>128{return}
    let mut chosen=[0u128;128];
    let mut constraints=vec![];
    for (i,&v) in pts.iter().enumerate(){chosen[v]|=1<<i}
    for f in &q.flats{
        let m=f.pts.iter().fold(0u128,|x,&v|x|chosen[v]);let c=r-f.lb;
        if m.count_ones()as usize>c{constraints.push((m,c as u32,f.id))}
    }
    for &k in h{
        if k>r||k>pts.len()-start{continue}
        let x=(1u128<<start)-1;
        constraints.sort_unstable_by_key(|&(v,c,_)|{
            let a=(v&x).count_ones() as usize;let b=(v&!x).count_ones() as usize;
            (1000000*c as usize/(1+100*((r-k)*a)/start+100*k*b/(pts.len()-start).max(1)),c)
        });
        let nmax=choose(start,r-k)*choose(pts.len()-start,k)/q.stab.len() as f64;
        let mut rng=923143423343463u64;let mut total=0;
        for _ in 0..trials{
            let mut y=0u128;
            while (y.count_ones()as usize)<r-k{y|=1u128<<rand(&mut rng,start)}
            while (y.count_ones()as usize)<r{y|=1u128<<(start+rand(&mut rng,pts.len()-start))}
            if constraints.iter().any(|&(v,c,_)|(v&y).count_ones()>c){continue}
            total+=1
        }
        println!("high {} hits {}/{} raw/stab {:.2e}, est {:.2e}",k,total,trials,nmax,nmax*total as f64/trials as f64)
    }
}
fn main(){
    let a:Vec<usize>=std::env::args().skip(1).map(|s|s.parse().unwrap()).collect();
    let h:Vec<_>=(0..=a[1]).collect();run(&a[2..],&h,a[0])
}

