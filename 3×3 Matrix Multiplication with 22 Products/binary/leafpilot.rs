#![allow(dead_code)]
mod space;
include!("fiber_core.rs");
include!("plane_core.rs");
include!("leafpart.rs");
include!("leafbasis.rs");
include!("leafscan.rs");
include!("leaftrial.rs");
fn main(){
    // path, first, stop, stride, max dimension, batch size, d=4 cutoff, crosschecks, depth, max batches
    let mut it=std::env::args().skip(1);
    let r=std::fs::read(it.next().unwrap()).unwrap();
    let a=it.map(|x|x.parse::<usize>().unwrap()).collect::<Vec<_>>();
    let mut z=Batch::new(a[4],a[3]);let plan=Design::new(a[5],a[6],a[7]);
    let mut c=Counts::default();let start=std::time::Instant::now();
    for i in (a[0]..a[1].min(r.len()/104)).step_by(a[2]){
        let (t,f)=row(&r[i*104..(i+1)*104]);
        let v=Input::new(t);
        if run(&f,&v,&mut z,&mut c,&plan,a[8]as u64){println!("stop {} {:?}",i,c);break}
        if c.spaces%100==0{println!("{} {:?} {:.3}",i,c,start.elapsed().as_secs_f64())}
    }
    println!("{:?} {:.3}s",c,start.elapsed().as_secs_f64())
}
