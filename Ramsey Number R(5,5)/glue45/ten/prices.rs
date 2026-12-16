#![allow(dead_code)]
// Integral replay, separate from the eigensolver and LP. Read the actual
// neighbourhood represented by each record and evaluate quadratic forms exactly.
include!("archive.rs");
type Z=i128;
struct Data<'a>{lines:std::str::Lines<'a>,nv:usize,worst:Z}
impl<'a> Data<'a>{
    fn row(&mut self,key:&str,n:usize)->Vec<Z>{
        let mut f=self.lines.next().expect("truncated record").split_whitespace();
        if !key.is_empty(){assert_eq!(f.next(),Some(key))}
        let a=f.map(|v|v.parse::<Z>().unwrap()).collect::<Vec<_>>();
        assert_eq!(a.len(),n);a
    }
    fn price(&mut self,g:&Graph,alpha:Z,beta:Z,penalty:Z,goal:Z){
        let n=g.n;let m=(44-n) as Z;
        assert!(n==21||n==23);
        let rows=self.row("G",n);
        for i in 0..n{assert_eq!(rows[i],g.row[i] as Z,"wrong indexed graph")}
        let number=self.row("W",1)[0];assert!((1..=2048).contains(&number));
        self.nv+=number as usize;
        let mut c=0;
        let mut h=[0;24];
        let mut y=[[0;24];24];
        for _ in 0..number{
            let raw=self.row("",n+2);
            let w=raw[0];let v=&raw[1..=n];let t=raw[n+1];
            assert!((1..=1_000_000_000_000).contains(&w));
            assert!(raw[1..].iter().all(|&x|(-100000..=100000).contains(&x)));
            let sum=v.iter().sum::<Z>();
            let mut z=m*(t*t-(sum+t).rem_euclid(2))-2*sum*sum;
            for i in 0..n{
                let a=v[i];
                let row=sum-a-2*Bits(g.row[i]).map(|j|v[j]).sum::<Z>();
                let offset=22-n as Z+2*(g.row[i].count_ones() as Z-10);
                z+=45*a*a-row*row+2*t*a*offset;
                h[i]+=4*w*a*(t-row);
                for j in 0..i{y[i][j]+=8*w*a*v[j]}
            }
            c+=w*z
        }
        let minq=(*y.iter().flatten().max().unwrap()).max(1);
        // Any positive q bounding all y suffices. Try exact breakpoints of
        // the piecewise-linear objective, then verify the selected inequality.
        let mut qs=vec![(minq,1)];
        let p:Vec<_>=(0..n).map(|i|alpha+beta*(g.row[i].count_ones() as Z-10)).collect();
        for i in 0..n{
            for b in [p[i],p[i]+penalty]{
                if b>0 && -h[i]>minq*b{qs.push((-h[i],b))}
            }
        }
        let mut best=Z::MAX;
        for (q,d) in qs{
            assert!(q>0&&d>0&&q>=minq*d);
            let mut z=c*d;
            for i in 0..n{
                let k=h[i]*d+q*p[i];
                z+=0.max(k).max(-k-q*penalty);
            }
            best=best.min(z.div_euclid(q))
        }
        assert!(best<=goal,"bad Gram inequality price {} {} {} floor {} > {}",alpha,beta,penalty,best,goal);
        self.worst=self.worst.max(best);
    }
}
fn check_high(c:&Census){
    let raw=fs::read_to_string("rate23.cert").unwrap();
    let mut data=Data{lines:raw.lines(),nv:0,worst:Z::MIN};
    let mut count=0;
    for (e,prices) in [(121,vec![(1,0,0,-7),(1,1,0,-4),(2,1,0,-2)]),
                       (122,vec![(1,0,0,-11),(1,1,0,-11),(1,2,0,-11),(2,1,0,-14)])]{
        for (i,g) in c.high[e-120].iter().enumerate(){
            for &(a,b,p,t) in &prices{
                assert_eq!(data.row("P",6),vec![e as Z,i as Z,a,b,p,t]);
                data.price(g,a,b,p,t);count+=1;
            }
        }
    }
    assert!(data.lines.next().is_none());
    println!("VERIFIED {} order-23 prices on 65 graphs, {} integral vectors",count,data.nv)
}
fn main(){
    let mut c=census();
    check_high(&c);
    if std::env::args().nth(1).as_deref()==Some("high"){
        println!("Only the 23-vertex prices were requested.");return
    }
    append_regular(&mut c.low);
    let raw=fs::read_to_string("rate21.cert").unwrap();
    let mut data=Data{lines:raw.lines(),nv:0,worst:Z::MIN};
    for g in &c.low{data.price(g,5,0,1,if marks(g)==[2]{7}else{19})}
    assert!(data.lines.next().is_none());
    println!("VERIFIED {} order-21 prices, {} integral vectors, largest value {}",c.low.len(),data.nv,data.worst);
}
