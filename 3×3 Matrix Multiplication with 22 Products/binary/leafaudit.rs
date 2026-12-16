#![allow(dead_code)]
mod space;
include!("fiber_core.rs");
include!("plane_core.rs");
include!("leafpart.rs");
include!("leafbasis.rs");
include!("leafscan.rs");
include!("leaftrial.rs");
// Independent simple enumeration. Brute-force every vector in the 17-space,
// then compare all 17-position masks for each sampled affine fiber.
fn verify_points(f:&Full)->usize{
    let mut truth=std::collections::BTreeSet::new();
    let pairs=f.map(|[a,b,_]|av(a,b));
    let mut x=0;
    for k in 1usize..(1<<17){
        x^=pairs[k.trailing_zeros()as usize];
        assert!(x!=0);
        let b=(x>>(9*(x.trailing_zeros()/9)))&511;
        let mut a=0;let mut ok=true;
        for i in 0..6{let y=x>>(9*i)&511;if y!=0{a|=1<<i;ok&=y==b}}
        if ok{truth.insert((a,b as usize,k^(k>>1)));}
    }
    let mut got=std::collections::BTreeSet::new();
    for g in decompose(f){for p in points(&g){got.insert((p.a,p.b,p.m));}}
    assert_eq!(got,truth);got.len()
}
fn leaf_count(f:&Full)->u64{
    decompose(f).iter().map(|g|family(f,g).len()as u64).product::<u64>()
}
fn main(){
    let path=std::env::args().nth(1).unwrap();
    let r=std::fs::read(path).unwrap();
    let mut hist=[[0u64;6];2];
    for i in (0..r.len()/104).step_by(2777){
        let (t,f)=row(&r[i*104..(i+1)*104]);
        let simple=verify_points(&f);
        let a=leaf_count(&f);
        let q=&mut hist[t&1];q[0]+=1;q[1]+=simple as u64;
        if a>2000||q[2]>=3000{continue}
        let v=Input::new(t);
        let mut z=Batch::new(60,24);let mut c=Counts::default();
        let d=Design::new(20,if q[2]<30{1}else{0},3);
        assert!(!run(&f,&v,&mut z,&mut c,&d,0));
        assert_eq!(a,c.bases);
        let mut u=Batch::new(1,17);let mut b=Counts::default();
        let g=Design::new(18,0,3);
        assert!(!run(&f,&v,&mut u,&mut b,&g,0));
        assert_eq!(a,b.batches);
        assert_eq!(b.slots,c.slots);
        assert_eq!(b.slots,b.mixed+b.balanced);
        q[2]+=a;q[3]+=c.batches;q[4]+=b.roots;q[5]+=b.slots
    }
    println!("samples {:?}",hist);
}
