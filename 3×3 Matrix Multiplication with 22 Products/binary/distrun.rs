//! Search all profiles of specified quotient classes and log replay data.
//! Args: class[,already proved promotions] bucket_begin bucket_end
//! workers tail_size filters fronts_per_block node_limit output_stem
mod distinct;mod residualcap;
mod space;
mod line484;
mod solve;
mod complete;
mod general;
mod plan;
mod mitm;
use general::*;
use mitm::*;
use std::sync::{Mutex,atomic::{AtomicUsize,Ordering}};
use std::time::Instant;
use std::io::{Write,BufWriter};
fn main(){
    let a:Vec<String>=std::env::args().skip(1).collect();
    assert!(a.len()==9||a.len()==11,"class[,promotions] begin end workers tail filters block cutoff stem [first last]");
    let labels:Vec<usize>=a[0].split(',').map(|x|x.parse().unwrap()).collect();
    let mut q=setup(&annihilator(labels[0]),&labels[1..]);
    println!("conditional row bounds {:?}",residualcap::condition(&mut q,false));
    let all=distinct::cases(&q);
    let args:Vec<usize>=a[1..8].iter().map(|x|x.parse().unwrap()).collect();
    let (start,stop,t,j,k,width,limit)=(args[0],args[1].min(all.len()),args[2],args[3],args[4],args[5],args[6] as u64);
    assert!(start<stop&&t>0&&width>0);
    let (first,last)=if a.len()==9{(0,usize::MAX)}else{(a[9].parse().unwrap(),a[10].parse().unwrap())};
    let file=|s:&str|Mutex::new(BufWriter::new(std::fs::File::create(format!("{}.{}",a[8],s)).unwrap()));
    let log=file("work");let op=file("open");let sat=file("sat");let run=file("meta");
    let clk=Instant::now();
    let mut contexts=vec![];
    for _ in 0..t{contexts.push(if limit==0{None}else{Some(Saved::new(&q))})}
    let mut total=0u64;
    for bucket in start..stop{
        let w=Plan::prepare(&all[bucket],j,k);
        let blocks=w.front.len().div_ceil(width);
        let hist=Mutex::new(Stats::default());
        let idx=AtomicUsize::new(first);let end=last.min(blocks);let done=AtomicUsize::new(0);let st=Instant::now();
        println!("class {} bucket {} key {:x} range {}..{} of {} blocks",q.id,bucket,w.case.key,first,end,blocks);
        std::thread::scope(|scope|{
            for cx in &mut contexts{
                let idx=&idx;let w=&w;let q=&q;let hist=&hist;let log=&log;let op=&op;
                let sat=&sat;let done=&done;
                scope.spawn(move||{
                    loop{
                        let b=idx.fetch_add(1,Ordering::Relaxed);if b>=end{break}
                        let mut v=vec![];let mut n=0u64;let mut passed=0;let mut z=0;
                        let mut failed=String::new();let mut success=String::new();
                        let mut digest=0u64;
                        let r=w.enumerate(b*width,1,width,|mask|{
                            if let Some(d)=cx.as_mut(){
                                v.clear();v.extend_from_slice(&w.case.fixed);
                                for i in plan::bits(mask){v.push(w.case.low[i])}
                                assert_eq!(v.len(),q.lb);
                                let s=d.solve(&v,limit);
                                n+=s.nodes;
                                digest=digest.wrapping_mul(0x84baa3cb343198af)^s.nodes^s.seen^mask;
                                if s.stopped{
                                    failed.push_str(&format!("{} {} {} {}\n",bucket,b,mask,s.depth));
                                    z+=1
                                }
                                if s.sat{
                                    passed+=1;
                                    success.push_str(&format!("{} {} {} {:?}\n",bucket,b,mask,d.read(q,&v,&s)));
                                }
                            }
                            true
                        });
                        if z>0{let mut f=op.lock().unwrap();f.write_all(failed.as_bytes()).unwrap();f.flush().unwrap()}
                        if passed>0{let mut f=sat.lock().unwrap();f.write_all(success.as_bytes()).unwrap();f.flush().unwrap()}
                        hist.lock().unwrap().merge(&r);
                        let mut f=log.lock().unwrap();
                        writeln!(f,"{} {} {} {} {} {} {} {:016x} {} {} {} {:016x}",bucket,b,r.prefixes,r.potential,r.active,r.valid,r.orbit,r.digest,n,z,passed,digest).unwrap();
                        f.flush().unwrap();
                        let num=done.fetch_add(1,Ordering::Relaxed)+1;
                        if num%250==0{println!("  done {} of {} at {:.1}s",num,end-first,st.elapsed().as_secs_f64())}
                    }
                });
            }
        });
        assert_eq!(done.load(Ordering::Relaxed),end.saturating_sub(first));
        let stat=hist.lock().unwrap();assert!(!stat.stopped);
        let msg=format!("{} {} {} {} {} {} {} {} {} {} {:016x}",bucket,w.case.key,w.front.len(),blocks,first,end,stat.prefixes,stat.potential,stat.valid,stat.orbit,stat.digest);
        let mut v=run.lock().unwrap();writeln!(v,"{}",msg).unwrap();v.flush().unwrap();
        total+=stat.valid;
        println!("{} elapsed {:.2}s",msg,st.elapsed().as_secs_f64());
    }
    println!("total {} {:.2}s",total,clk.elapsed().as_secs_f64())
}
