//! Deterministic exhaustive verifier (or a capped search reporting all open leaves).
mod space;
mod line484;
mod solve;
mod complete;
use complete::*;
use std::sync::{atomic::{AtomicUsize,Ordering},Mutex};
use std::io::{Write,BufWriter};
use std::time::Instant;
fn main(){
    let a:Vec<String>=std::env::args().skip(1).collect();
    assert!(a.len()==5,"run484 input.bin prefix workers cutoff chunk_size");
    let t:usize=a[2].parse().unwrap();
    let limit:u64=a[3].parse().unwrap();let chunk:usize=a[4].parse().unwrap();
    let mut jobs=vec![];
    solve::each_bin(&a[0],|m|{assert_eq!(m.count_ones(),20);jobs.push(m);true});
    let data=Data::new();let st=Instant::now();
    let index=AtomicUsize::new(0);let total=jobs.len().div_ceil(chunk);
    let done=AtomicUsize::new(0);
    let log=Mutex::new(BufWriter::new(std::fs::File::create(format!("{}.log",a[1])).unwrap()));
    let open=Mutex::new(BufWriter::new(std::fs::File::create(format!("{}.open",a[1])).unwrap()));
    let sat=Mutex::new(BufWriter::new(std::fs::File::create(format!("{}.sat",a[1])).unwrap()));
    println!("profiles {} workers {} limit {} chunk {} total {}",jobs.len(),t,limit,chunk,total);
    std::thread::scope(|s|{
        for _ in 0..t{
            s.spawn(||{
                loop{
                    let j=index.fetch_add(1,Ordering::Relaxed);
                    if j>=total{break}
                    let l=chunk*j;let h=(l+chunk).min(jobs.len());
                    let mut nodes=0u64;let mut depth=0;let mut yes=0;
                    let mut failures=String::new();let mut models=String::new();
                    let mut digest=0u64;let mut count=0;
                    for (k,&m) in jobs[l..h].iter().enumerate(){
                        let r=Search::solve(&data,m,limit);
                        nodes+=r.nodes;depth=depth.max(r.depth);
                        if r.stopped{count+=1;failures.push_str(&format!("{} {} {}\n",k+l,m,r.depth))}
                        if r.sat{
                            yes+=1;models.push_str(&format!("{} {} {:?}\n",k+l,m,r.present(m)));
                            println!("model at {} profile {} {:?}",l+k,m,r.present(m));
                        }
                        digest=digest.wrapping_mul(0x94d049bb133111eb)^(m.wrapping_mul(891)+r.nodes)^r.seen;
                    }
                    if yes!=0{let mut file=sat.lock().unwrap();file.write_all(models.as_bytes()).unwrap();file.flush().unwrap()}
                    if count!=0{let mut file=open.lock().unwrap();file.write_all(failures.as_bytes()).unwrap();file.flush().unwrap()}
                    let mut file=log.lock().unwrap();
                    writeln!(file,"{} {} {} {} {} {} {} {:016x}",j,l,h,nodes,depth,count,yes,digest).unwrap();
                    file.flush().unwrap();
                    let f=done.fetch_add(1,Ordering::Relaxed)+1;
                    if f%25==0||f==total{println!("done {}/{} elapsed {:.2}s",f,total,st.elapsed().as_secs_f64())}
                }
            });
        }
    });
    assert_eq!(done.load(Ordering::Relaxed),total);
}
