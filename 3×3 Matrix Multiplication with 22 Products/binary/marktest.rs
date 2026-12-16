mod space;mod line484;mod solve;mod complete;mod general;mod plan;mod mitm;mod marked;
use marked::*;
fn main(){
    let args:Vec<usize>=std::env::args().skip(1).map(|s|s.parse().unwrap()).collect();
    let q=newq(args[0],&[]);
    let v=Mark::new(&q,&args[3..],args[1]);stats(&q,&v,args[2])
}
