#![allow(dead_code)]
include!("starcore.rs");
fn main(){
    let args=std::env::args().skip(1).collect::<Vec<_>>();
    let bytes=std::fs::read(&args[0]).unwrap();assert_eq!(bytes.len(),64159*138);
    let a=args[1].parse::<usize>().unwrap();let b=args[2].parse::<usize>().unwrap();
    assert!(a<b&&b<=64159);let mut file=std::fs::File::create(&args[3]).unwrap();
    let start=std::time::Instant::now();let pro=probe();
    let mut buf=(0..1<<18).map(|_|Star::default()).collect::<Vec<_>>();
    for i in (a..b).step_by(256){
        let last=(i+256).min(b);let mut h=Hist::default();
        for n in i..last{for k in 0..3{
            let s=entry(&bytes[138*n..138*(n+1)],k);
            if starsearch(&s,3*n+k,&mut h,&pro,&mut buf){return}
        }}
        let z=format!("{} {} {} {} {} {} {} {} {} {} {} {} {} {} {} {} {} {:016x}",i,last,h.n,h.forms,h.planes,h.counts[0],h.counts[1],h.counts[2],h.raw,h.p2,h.stars[0],h.stars[1],h.stars[2],h.stars[3],h.stars[4],h.stars[5],h.direct,h.two);
        writeln!(file,"{}",z).unwrap();
        println!("{} {:.3}s",z,start.elapsed().as_secs_f64());
    }
}
