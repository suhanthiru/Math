mod space;
mod line484;
mod solve;
mod complete;
mod general;
use general::*;
fn main(){
    let a:Vec<_>=std::env::args().skip(1).collect();
    let cutoff:u64=a[0].parse().unwrap();let limit:u64=a[1].parse().unwrap();
    for item in &a[2..]{
        let req:Vec<usize>=item.split(',').map(|x|x.parse().unwrap()).collect();
        let id=req[0];let st=std::time::Instant::now();
        let q=setup(&annihilator(id),&req[1..]);assert_eq!(id,q.id);
        let mut en=Small::new(&q);
        let mut d=if limit==0{None}else{Some(Saved::new(&q))};
        let mut delegated=0;let mut total=0;let mut un=0;let mut sat=0;let mut digest=0u64;
        println!("{} r{} slots {} alphabet {} guards {} sym {}",item,q.lb,en.tail[0],en.cap.len(),en.slack.len(),q.stab.len());
        en.run(|i,f|{
            if let Some(data)=d.as_mut(){
                if (id==210||id==240)&&f==[0,0,0,1,2,3,4,5,6,7,8,9,10,11,12,13,14]{
                    delegated+=1;println!("delegate {} to triple.rs",i);return true
                }
                let v=data.solve(f,limit);
                total+=v.nodes;
                digest=digest.wrapping_mul(129304092709)^v.seen^v.nodes;
                if v.stopped{un+=1;if un<=2{println!("open {} {:?}",i,f)}}
                if v.sat{
                    sat+=1;println!("model {} {} {:?}",id,i,data.read(&q,f,&v));return false
                }
            }
            i<cutoff
        });
        println!("triple cases {}",delegated);
        println!("result {} {} profiles {} raw {} leaves {:016x} pairnodes {} {:016x} open {} models {} exhaustive {} time {:.3}",
            item,en.nodes,en.raw,en.canon,en.digest,total,digest,un,sat,!en.stop&&un==0,st.elapsed().as_secs_f64());
    }
}
