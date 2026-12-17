//! Generate canonical length-15 profiles for eight-occurrence four-spaces.
mod space;mod line484;mod solve;mod complete;mod general;mod residualcap;
use general::*;
use std::io::Write;
fn main(){
    let mut it=std::env::args().skip(1);
    let limit=it.next().unwrap().parse::<u64>().unwrap();
    let cutoff=it.next().unwrap().parse::<u64>().unwrap();
    for id in it{
        let i=id.parse::<usize>().unwrap();
        let mut q=setup(&annihilator(i),&[210,240,241,363,400,409]);
        assert!(q.lb==15&&q.base.len()==4);
        let h=residualcap::condition(&mut q,false);
        let mut gen=Small::new(&q);
        let mut data=if cutoff==0{None}else{Some(Saved::new(&q))};
        let mut f=std::fs::File::create(format!("four{}.profiles",i)).unwrap();
        let mut solved=0;let mut left=0;let mut count=0;
        let now=std::time::Instant::now();
        println!("id {} caps {:?} active {} group {} rows {:?}",i,gen.cap,gen.indices.len(),gen.group.len(),h);
        gen.run(|j,v|{
            if let Some(t)=&mut data{
                let r=t.solve(v,cutoff);count+=r.nodes;
                if r.stopped{left+=1}
                if r.sat{solved+=1}
                if r.sat||r.stopped{
                    write!(f,"{} {} {}",j,r.sat as u8,r.nodes).unwrap();
                    for &p in v{write!(f," {}",q.points[p]).unwrap()}writeln!(f).unwrap()
                }
            }
            j<limit
        });
        println!("{} nodes {} raw {} canonical {} digest {:016x} stop {} search {} solved {} left {} {:.2}s",i,gen.nodes,gen.raw,gen.canon,gen.digest,gen.stop,count,solved,left,now.elapsed().as_secs_f64())
    }
}
