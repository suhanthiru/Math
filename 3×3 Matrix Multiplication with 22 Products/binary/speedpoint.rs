//! Diagnose and test the marked quotient engine on a known solution,
//! or time controlled samples of specified high seeds.
mod residualcap;mod rowcap;mod space;mod line484;mod solve;mod complete;mod general;mod plan;mod mitm;mod marked;mod contract;#[path="wlin.rs"] mod slow;#[path="fastwide.rs"]mod wide;
use marked::*;use wide::*;use mitm::*;
fn main(){
    let args:Vec<usize>=std::env::args().skip(1).map(|s|s.parse().unwrap()).collect();
    let timer=std::time::Instant::now();let a=args[0];let mut q=newq(a,&[]);residualcap::condition(&mut q,true);
    let mut d=Wide::new(&q);d.mode=11;let mut slow=slow::Wide::new(&q);
    if args.len()==1{
        let controls=std::fs::read_to_string(format!("positive{}.txt",a)).unwrap();
        for t in controls.lines(){
            let f=t.split_whitespace().map(|s|q.index[s.parse::<usize>().unwrap()]).collect::<Vec<_>>();
            let r=d.solve(&q,&f,100000,false);let y=slow.solve(&q,&f,100000,false);assert_eq!(r.found,y.found);
            println!("check {} nodes {} yes {} stop {}",a,r.nodes,r.found.len(),r.stop);
            assert!(!r.found.is_empty());
        }
        println!("{:?} in {:?}",d.hist,timer.elapsed());return
    }
    d.mode=args.get(10).copied().unwrap_or(3)as u32;
    let v=Mark::new(&q,&[488,491],21);
    for i in args[1]..args[2]{
        let mut c=v.get(&q,i).unwrap();let start=std::time::Instant::now();
        let mut w=Plan::prepare(&c,args[3],args[4]);
        w.case.guards.truncate(args[5]);
        let mut hist=[0u64;22];
        for p in &w.front{hist[p.value.count_ones()as usize]+=1}
        println!("index {} hist {:?} start {:?}",i,hist,w.front.iter().take(6).map(|p|p.value.count_ones()).collect::<Vec<_>>());
        let f=w.front.len();let step=f.div_ceil(args[6]).max(1);
        println!("case {} size {} low {} front {} stride {} guards {} time {:.2}",i,c.size,c.low.len(),f,step,w.case.guards.len(),start.elapsed().as_secs_f64());
        for &mode in &[64,3,2,7,3,64]{
        d.mode=mode;d.skipped=0;slow.hist=slow::Expect::default();
        let probe=std::time::Instant::now();let mut tmp=vec![];d.hist=Expect::default();
        let mut n=0usize;d.cuts=0;
        let r=w.enumerate(args.get(9).copied().unwrap_or(0),step,usize::MAX,|m|{
            tmp.clear();tmp.extend_from_slice(&w.case.fixed);
            for k in plan::bits(m){tmp.push(w.case.low[k])}
            if args[7]>0{
                if d.mode==64{
                    slow.solve(&q,&tmp,args[7]as u64,true);
                }else{
                let y=d.solve(&q,&tmp,args[7]as u64,true);
                if d.mode&8!=0{
                    let z=slow.solve(&q,&tmp,args[7]as u64,true);
                    if !y.stop&&!z.stop{assert_eq!(y.found,z.found)}
                }
                if !y.found.is_empty(){println!("sat {} {}",m,y.found.len())}}
            }n+=1;n<args[8]
        });
        println!("skips {} original {:?}",d.skipped,slow.hist);
        let t=probe.elapsed().as_secs_f64();
        println!("bench {} {} {} {} {} {} {} {} {:.3}s",i,d.mode,r.valid,d.hist.nodes,d.skipped,d.cuts,d.hist.stopped,d.hist.yes,t);
        }
    }
}
