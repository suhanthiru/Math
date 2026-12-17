#![allow(dead_code)]
mod space;
include!("fiber_core.rs");
include!("plane_core.rs");
include!("leafpart.rs");
include!("leafbasis.rs");
include!("leafscan.rs");
include!("leaftrial.rs");
use std::io::Write;
fn main(){
    // input id first stop maximum_dimension width d4_cutoff output
    let args=std::env::args().skip(1).collect::<Vec<_>>();
    assert_eq!(args.len(),8);
    let raw=std::fs::read(&args[0]).unwrap();
    assert_eq!(raw.len(),104*104017);
    let id=args[1].parse::<usize>().unwrap();
    assert!(id==411||id==413);let want=if id==411{0}else{1};
    let source=raw.chunks_exact(104).enumerate().filter(|(_,r)|r[0]as usize&1==want).collect::<Vec<_>>();
    assert_eq!(source.len(),[48761,55256][want]);
    let lo=args[2].parse::<usize>().unwrap();
    let hi=args[3].parse::<usize>().unwrap().min(source.len());
    assert!(lo<hi);
    let dim=args[4].parse::<usize>().unwrap();
    let size=args[5].parse::<usize>().unwrap();
    let cutoff=args[6].parse::<usize>().unwrap();
    let mut z=Batch::new(size,dim);let plan=Design::new(cutoff,0,3);
    let stem=&args[7];
    let mut out=std::fs::File::create(format!("{}.work",stem)).unwrap();
    let mut hit=std::fs::File::create(format!("{}.hit",stem)).unwrap();
    let start=std::time::Instant::now();let mut total=0;
    let mut log=std::fs::File::create(format!("{}.status",stem)).unwrap();
    for left in (lo..hi).step_by(64){
        let right=(left+64).min(hi);
        let mut c=Counts::default();
        let mut digest=0u64;
        for j in left..right{
            let (n,p)=source[j];
            let (t,f)=row(p);
            assert_eq!(t&1,want);
            let v=Input::new(t);
            let start_bases=c.bases;
            if run(&f,&v,&mut z,&mut c,&plan,0){
                writeln!(hit,"{} {} {} {} {}",id,j,n,t,c.bases).unwrap();
                println!("HIT {} {} raw {} t {}",id,j,n,t);
                return
            }
            digest=digest.wrapping_mul(0x61913b1)^(((n as u64)<<32)|(c.bases-start_bases));
        }
        assert_eq!(c.spaces as usize,right-left);
        assert!(c.strict>=c.possible);total+=c.bases;
        writeln!(out,"{} {} {} {} {} {} {} {} {} {} {} {} {} {} {} {} {} {} {} {:016x} {:016x}",id,left,right,c.spaces,c.bases,c.batches,c.dimension,c.calls,c.raw,c.two,c.roots,c.mixed,c.balanced,c.slots,c.tests,c.exterior,c.possible,c.strict,c.maxdim,c.hash,digest).unwrap();
        writeln!(log,"{} {} {} {:.3}",id,right,total,start.elapsed().as_secs_f64()).unwrap()
    }
    println!("{} {} {} {} {:.3}",id,lo,hi,total,start.elapsed().as_secs_f64())
}
