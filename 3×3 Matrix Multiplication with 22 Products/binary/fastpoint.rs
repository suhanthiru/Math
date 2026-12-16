//! Full profile and completion coverage for the high seeds over point I.
//! Usage: fastpoint first_seed last_exclusive jobs tail filters block cutoff stem
//! Optional --redo input.open uses a previous unresolved list.
//! --trace-at-most n restricts seed zero to at most n traceless low representatives.
mod residualcap;mod contract;mod space;mod line484;mod solve;mod complete;mod general;mod plan;mod mitm;mod marked;#[path="fastwide.rs"] mod wide;
use marked::*;use wide::*;use mitm::*;
use std::sync::{Mutex,atomic::{AtomicUsize,Ordering}};
use std::time::Instant;
use std::io::{Write,BufWriter};
use std::collections::BTreeMap;
type Out=Mutex<BufWriter<std::fs::File>>;
fn push(out:&Out,s:&str){
    if s.is_empty(){return}
    let mut f=out.lock().unwrap();f.write_all(s.as_bytes()).unwrap();f.flush().unwrap()
}
fn main(){
    let a:Vec<_>=std::env::args().skip(1).collect();
    assert!(a.len()==8||a.len()==10);
    let v:Vec<usize>=a[..7].iter().map(|x|x.parse().unwrap()).collect();
    let (start,stop,t,tail,filters,block,limit)=(v[0],v[1],v[2],v[3],v[4],v[5],v[6]as u64);
    assert!(start<stop&&stop<=97&&t>0&&block>0&&limit>0);
    let mut retry=BTreeMap::<usize,Vec<u64>>::new();
    let partial=a.get(8).map(|s|s=="--trace-at-most").unwrap_or(false);
    if partial{assert_eq!((start,stop),(0,1))}
    let redo=a.len()>8&&!partial;
    if redo{
        assert_eq!(a[8],"--redo");
        let s=std::fs::read_to_string(&a[9]).unwrap();
        for l in s.lines(){
            let v:Vec<_>=l.split_whitespace().map(|x|x.parse::<u64>().unwrap()).collect();
            retry.entry(v[0]as usize).or_default().push(v[2]);
        }
        for masks in retry.values_mut(){masks.sort_unstable();assert!(masks.windows(2).all(|v|v[0]<v[1]))}
    }
    let file=|s:&str|Mutex::new(BufWriter::new(std::fs::File::create(format!("{}.{}",a[7],s)).unwrap()));
    let (log,op,sol,meta)=(file("work"),file("open"),file("sat"),file("meta"));
    let mut q=newq(273,&[]);println!("capacity {:?}",residualcap::condition(&mut q,true));let m=Mark::new(&q,&[488,491],21);
    assert_eq!(m.seeds.len(),97);
    let mut contexts:Vec<_>=(0..t).map(|_|Wide::new(&q)).collect();
    for id in (start..stop).rev(){
        if redo&&!retry.contains_key(&id){continue}
        let st=Instant::now();let c=m.get(&q,id).unwrap();
        let mut w=Plan::prepare(&c,tail,filters);
        // Filtering by fewer necessary conditions is safe. It need not be
        // invariant: a canonical solution obeys every retained condition.
        let extra=w.case.guards.iter().skip(620).filter(|&&(m,c)|c<=5&&m.count_ones()>=7).copied().collect::<Vec<_>>();
        w.case.guards.truncate(620);w.case.guards.extend(extra);
        if id==0{
            // Search the fronts in order of increasing incident count.
            assert_eq!(w.front_bits,21);
            for v in 0..49{
                let a=q.points[w.case.low[v]];
                let x=if space::rank(a)==1{a}else{a^273};
                assert_eq!(space::rank(x),1);assert_eq!(space::parity(x&273),v<28);
            }
            w.front.sort_by_key(|r|(r.value.count_ones(),r.value));
            if partial{
                let k=a[9].parse::<u32>().unwrap();
                w.front.retain(|v|v.value.count_ones()<=k)
            }
        }
        println!("start {} {} {}",id,w.front.len(),w.case.guards.len());
        let masks=retry.get(&id);
        let count=if let Some(x)=masks{x.len()}else{w.front.len()};
        let blocks=count.div_ceil(block);
        let idx=AtomicUsize::new(0);let done=AtomicUsize::new(0);
        let total=Mutex::new([0u64;4]);
        std::thread::scope(|scope|{
            for d in &mut contexts{
                let w=&w;let q=&q;let idx=&idx;let done=&done;let total=&total;let log=&log;let op=&op;let sol=&sol;
                scope.spawn(move||loop{
                    let j=idx.fetch_add(1,Ordering::Relaxed);if j>=blocks{break}
                    d.hist=Expect::default();
                    let mut failed=String::new();let mut sat=String::new();let mut tmp=vec![];
                    let mut num=0u64;let mut hash=0u64;
                    let mut emit=|u:u64|{
                        hash=hash.wrapping_mul(0x4121b169)^u;
                        tmp.clear();tmp.extend_from_slice(&w.case.fixed);for k in plan::bits(u){tmp.push(w.case.low[k])}
                        let run=d.solve(q,&tmp,limit,true);
                        if run.stop{failed.push_str(&format!("{} {} {} {}\n",id,j,u,run.depth))}
                        else{
                            for s in run.found{
                                sat.push_str(&format!("{} {} {}",id,j,u));
                                for (x,y,z) in s{sat.push_str(&format!(" {} {} {}",x,y,z))}
                                sat.push('\n');num+=1
                            }
                        }
                        true
                    };
                    let stats=if let Some(mm)=masks{
                        let mut z=Stats::default();
                        for &u in mm.iter().skip(j*block).take(block){emit(u);z.valid+=1}
                        z
                    }else{w.enumerate(j*block,1,block,&mut emit)};
                    assert!(!stats.stopped);
                    let h=d.hist;
                    push(op,&failed);push(sol,&sat);
                    push(log,&format!("{} {} {} {} {} {} {} {:016x} {} {} {} {} {} {} {} {:016x} {:016x}\n",id,j,stats.prefixes,stats.potential,stats.active,stats.valid,stats.orbit,stats.digest,h.first,h.second,h.other,h.nodes,h.stopped,h.yes,num,hash,h.digest));
                    let mut z=total.lock().unwrap();z[0]+=stats.valid;z[1]+=stats.orbit;z[2]+=h.stopped;z[3]+=num;
                    done.fetch_add(1,Ordering::Relaxed);
                });
            }
        });
        assert_eq!(done.load(Ordering::Relaxed),blocks);
        let z=total.lock().unwrap();
        let msg=format!("{} {:x} {} {} {} {} {} {} {} {}\n",id,m.seeds[id],c.fixed.len(),c.low.len(),count,blocks,z[0],z[1],z[2],z[3]);
        push(&meta,&msg);println!("{} {:.3}s",msg.trim_end(),st.elapsed().as_secs_f64());
    }
}
