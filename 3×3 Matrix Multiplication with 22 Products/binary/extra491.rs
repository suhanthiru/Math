mod space;mod line484;mod solve;mod complete;mod general;mod plan;mod residualcap;
use general::*;
fn main(){
    for label in std::env::args().skip(1){
        let v=label.split(',').map(|x|x.parse::<usize>().unwrap()).collect::<Vec<_>>();
        let mut q=setup(&annihilator(v[0]),&v[1..]);
        let h=residualcap::condition(&mut q,false);
        println!("{} guards {:?}",label,h);
        for (i,c) in plan::cases(&q).iter().enumerate(){
            let (u,t)=c.order();
            let raw=plan::combinations(u.low.len(),u.size)/u.group.len()as f64;
            println!("{} key {} size {} fixed {:?} of {} front {} group {} guards {} raw {:.3e}",i,u.key,u.size,u.fixed,u.low.len(),t,u.group.len(),u.guards.len(),raw);
        }
    }
}
