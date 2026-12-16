//! Six-in-a-three-space case of the paired-span test. Complements star17.rs.
#![allow(dead_code)]
include!("starcore.rs");
include!("plane_core.rs");
fn segment(s:&[Term],ps:&[Point],x:&Space)->Segment{
    assert!(x.dim==3&&x.l[2]!=0);
    let v=std::array::from_fn(|j|sum(s,x.t[j],0));
    let mut t=[0usize;3];
    // Find dual forms. First take three independent columns.
    let mut e=[(0,0usize);3];
    for i in 0..9{
        let mut y:usize=(0..3).map(|j|((v[j]>>i)&1)<<j).sum();
        let mut d=1<<i;
        while y!=0{
            let k=y.trailing_zeros()as usize;
            if e[k].0==0{e[k]=(y,d);break}
            y^=e[k].0;d^=e[k].1
        }
    }
    for i in (0..3).rev(){
        assert_ne!(e[i].0,0);t[i]=e[i].1;
        for j in i+1..3{if e[i].0>>j&1!=0{t[i]^=t[j]}}
        for j in 0..3{assert_eq!(parity(t[i]&v[j]),i==j)}
    }
    let lt=std::array::from_fn(|p|target((0..3).fold(0,|y,i|y^(((p>>i)&1)*t[i]))));
    let mut piv=[0;23];let mut u=x.points;let mut f=[0;17];let mut j=0;
    while u!=0{
        let q=ps[nxt(&mut u)];
        if insert(&mut piv,q.m){f[j]=atom(q.b,q.c);j+=1;}
    }
    assert_eq!(j,17);
    Segment{v,lt,f}
}
fn main(){
    let args=std::env::args().skip(1).collect::<Vec<_>>();
    let bytes=std::fs::read(&args[0]).unwrap();assert_eq!(bytes.len(),64159*138);
    let a=args[1].parse::<usize>().unwrap();let b=args[2].parse::<usize>().unwrap();
    assert!(a<b&&b<=64159);let mut file=std::fs::File::create(&args[3]).unwrap();
    let start=std::time::Instant::now();
    let check=args[4].parse::<u64>().unwrap();
    for i in (a..b).step_by(256){
        let last=(i+256).min(b);let mut h=Hist::default();let mut r=Report::default();
        for n in i..last{for k in 0..3{
            let s=entry(&bytes[138*n..138*(n+1)],k);
            let ps=points(&s);h.n+=1;
            for f in subset(&s,&ps,&mut h){
                if f.l[2]==0{continue}
                let x=segment(&s,&ps,&f);
                let do_check=r.seed<check;
                if lifter(&x,&mut r,do_check){println!("HIT index {} {} {:?}",n,k,f);return}
            }
        }}
        assert_eq!(r.seed,h.counts[2]);
        let z=format!("{} {} {} {} {} {} {} {} {} {} {} {} {} {} {} {} {:016x}",i,last,h.n,h.forms,h.planes,h.counts[0],h.counts[1],r.seed,r.calls,r.tries,r.out,r.nonempty,r.balanced,r.mixed,r.tests,r.checks,r.hash);
        writeln!(file,"{}",z).unwrap();
        println!("{} {:.3}s",z,start.elapsed().as_secs_f64());
    }
}
