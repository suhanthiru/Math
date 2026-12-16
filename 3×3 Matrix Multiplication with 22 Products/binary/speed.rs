mod space;
mod line484;
mod solve;
mod complete;
mod general;
mod plan;
mod mitm;
use general::*;
use mitm::*;
use std::time::Instant;
fn main(){
    let a:Vec<String>=std::env::args().skip(1).collect();
    let labels:Vec<usize>=a[0].split(',').map(|x|x.parse().unwrap()).collect();
    let q=setup(&annihilator(labels[0]),&labels[1..]);let seeds=plan::cases(&q);
    let args:Vec<usize>=a[1..].iter().map(|x|x.parse().unwrap()).collect();
    let (seed,tail,filters,count,cut,skip)=(args[0],args[1],args[2],args[3],args[4],args[5]);
    let mut ctx=if cut>0{Some(Saved::new(&q))}else{None};
    let mut dsum=0;
    for i in seed..args.get(6).copied().unwrap_or(seed+1).min(seeds.len()){
        let t=Instant::now();
        let w=Plan::prepare(&seeds[i],tail,filters);
        let f=w.front.len();
        let step=if count!=0 {f.div_ceil(count).max(1)}else{1};
        let bytes=w.lists.iter().map(|z|z.matrix.len()*8).sum::<usize>();
        let mib=bytes as f64/1048576.;
        println!("id {} seed {} ({:x}) front {} {} bits mid {} tail {} masks {:.1}MiB pre {:.2}s",q.id,i,w.case.key,f,w.front_bits,w.mid.len()-1,w.tail_bits,mib,t.elapsed().as_secs_f64());
        let start=Instant::now();
        let mut total=0u64;let mut stopped=0;let mut sat=0;
        let res=w.enumerate(skip,step,usize::MAX,|m|{
            if let Some(d)=ctx.as_mut(){
                let p=w.case.full(m);
                let r=d.solve(&p,cut as u64);
                total+=r.nodes;stopped+=r.stopped as usize;
                if r.sat{if sat==0{println!("model {} {:?}",q.id,d.read(&q,&p,&r))}sat+=1}
            }
            true
        });
        let time=start.elapsed().as_secs_f64();
        println!("{:?} step {} estimate {:.2e} nodes {} open {} sat {} elapsed {:.4}s est {:.0}s",res,step,res.valid as f64*step as f64,total,stopped,sat,time,time*step as f64);
        dsum+=res.valid;
    }
    println!("total {}",dsum)
}
