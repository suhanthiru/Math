//! At the rank-two center p=17. Split by the high set and double lows.
//! Argument h is the fixed number of high cosets. If strong=1 use the
//! class-479 lift restriction (h<=7), otherwise omit this acceleration.
mod residualcap;mod contract;mod space;mod line484;mod solve;mod complete;mod general;mod plan;mod mitm;mod marked;#[path="wlin.rs"] mod wide;
use wide::*;use mitm::*;use space::*;use plan::*;
use std::collections::{BTreeSet,HashMap};
fn q2()->Quotient{
    let mut q=marked::newq(17,&[]);let cap=residualcap::condition(&mut q,true);
    println!("initial {:?}",cap);
    let mut hist=BTreeMap::new();
    for v in residualcap::directions(&q){
        let f=q.flats.iter_mut().find(|f|f.pts==v).unwrap();
        let m=match f.id{249=>4,248=>5,_=>panic!("unexpected row {}",f.id)};
        f.lb=f.lb.max(21-m);*hist.entry((f.id,21-f.lb)).or_insert(0usize)+=1
    }
    for f in &mut q.flats{
        if f.pts.len()==1{
            let p=f.pts[0];
            f.lb=f.lb.max(if f.id==480{19}else{20});
            q.plb[p]=f.lb
        }
    }
    println!("rows {:?}",hist);
    q
}
fn seeds(q:&Quotient,h:usize,strong:bool)->(Vec<usize>,Vec<(Vec<usize>,u64)>){
    assert!(q.base==[17]&&q.lb==21&&h<=7);
    let mr=q.low();
    let mut low=vec![];let mut high=vec![];let mut doubles=vec![];
    for i in 0..255{
        if q.plb[i]>=21||strong&&q.pid[i]==479{continue}
        if mr[i]==1{low.push(i)}else{high.push(i)}
        if q.plb[i]==19{doubles.push(i);assert_eq!(q.pid[i],480)}
        else{assert_eq!(q.plb[i],20)}
    }
    assert_eq!((low.len(),high.len(),doubles.len()),(if strong{43}else{46},156,3));
    let mut adj=vec![[true;256];256];
    for f in &q.flats{
        if f.lb>=20{
            for &x in &f.pts{for &y in &f.pts{adj[x][y]=false}}
        }
    }
    let mut prev=vec![vec![]];
    // Canonical prefixes: the least image of a sorted set has a
    // canonical initial segment, since sorting after adjoining a point
    // cannot increase any earlier order statistic.
    for _ in 0..h{
        let mut nxt=vec![];
        for s in prev{
            'add:for &j in &high{
                if s.iter().any(|&x|j<=x||!adj[j][x]){continue}
                let mut b=s.clone();b.push(j);
                for g in &q.stab{
                    let mut t=b.iter().map(|&x|g[x]).collect::<Vec<_>>();t.sort_unstable();
                    if t<b{continue 'add}
                }
                nxt.push(b)
            }
        }
        prev=nxt
    }
    let mut all=vec![];
    for (k,b)in prev.into_iter().enumerate(){
        let group=q.stab.iter().filter(|g|b.iter().all(|&x|b.contains(&g[x]))).collect::<Vec<_>>();
        let mut dcount=0;
        for m in 0..8u64{
            let z=bits(m).map(|i|doubles[i]).collect::<Vec<_>>();
            if group.iter().any(|g|{
                let mut t=z.iter().map(|&x|g[x]).collect::<Vec<_>>();t.sort_unstable();
                t<z
            }){continue}
            let mut fixed=b.clone();
            for &i in &z{fixed.push(i);fixed.push(i)}
            let code=(k as u64*8)+m;
            all.push((fixed,code));dcount+=1
        }
        if k<80{
            let masks=b.iter().map(|&i|q.points[i]).collect::<Vec<_>>();
            let labels=b.iter().map(|&i|q.pid[i]).collect::<Vec<_>>();
            println!("orbit {} {:?} {:?} stab {} double orbits {}",k,masks,labels,group.len(),dcount)
        }
    }
    (low,all)
}
fn testcase(q:&Quotient,low:&[usize],seed:&(Vec<usize>,u64))->Option<Case>{
    let (fixed,key)=seed;
    let mut freq=[0u32;256];let mut ind=[0u64;256];
    for &p in fixed{freq[p]+=1}
    let size=21-fixed.len();
    let mut live=0u64;
    for (j,&p) in low.iter().enumerate(){
        if freq[p]==0{ind[p]=1u64<<j;live|=1u64<<j}
    }
    let mut gg=vec![];
    for f in &q.flats{
        let mut wt=0;let mut m=0;
        for &i in &f.pts{wt+=freq[i];m|=ind[i]}
        let c=(21-f.lb)as u32;
        if wt>c{return None}
        if wt==c{live&=!m}
        else if m.count_ones()+wt>c{gg.push((m,c-wt))}
    }
    if (live.count_ones()as usize)<size{return None}
    let mut seen=HashMap::new();
    for (m,c) in gg{
        if c+(live&!m).count_ones()<size as u32{return None}
        let v=m&live;
        if v.count_ones()>c&&c<size as u32{
            let z=seen.entry(v).or_insert(c);*z=c.min(*z);
        }
    }
    let mut guards=vec![];
    for (m,c)in seen{
        let z=bits(live).enumerate().fold(0u64,|x,(i,j)|x|((m>>j&1)<<i));
        guards.push((z,c))
    }
    guards.sort_unstable_by_key(|&(m,c)|(100000*c/m.count_ones(),c,m));
    let low=bits(live).map(|j|low[j]).collect::<Vec<_>>();
    let mut group=BTreeSet::new();
    for g in &q.stab{
        if fixed.iter().all(|&p|freq[p]==freq[g[p]]){
            let perm=low.iter().map(|&p|1u64<<low.iter().position(|&x|x==g[p]).unwrap()).collect();
            group.insert(perm);
        }
    }
    Some(Case{fixed:fixed.clone(),key:*key,low,size,guards,group:group.into_iter().collect()})
}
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
    let mut a:Vec<_>=std::env::args().skip(1).collect();
    let h:usize=a.remove(0).parse().unwrap();
    let strong:usize=a.remove(0).parse().unwrap();assert!(strong<=1);
    let q=q2();let (pool,parts)=seeds(&q,h,strong==1);
    println!("parts {}",parts.len());
    if a.is_empty(){return}
    if a[0]=="show"{
        for (i,seed) in parts.iter().enumerate().take(a[1].parse().unwrap()){
            if let Some(c)=testcase(&q,&pool,seed){
                let plan=Plan::prepare(&c,16,416);println!("front {} blocks {}",plan.front.len(),plan.front.len().div_ceil(32));println!("part {} code {} fixed {:?} size {} n{} stab {} est {:.2e} filters {}",i,c.key,c.fixed,c.size,c.low.len(),c.group.len(),combinations(c.low.len(),c.size)/c.group.len()as f64,c.guards.len());
            }else{println!("part {} impossible",i)}
        }
        return
    }
    assert!(a.len()==8||a.len()==10);
    let v:Vec<usize>=a[..7].iter().map(|x|x.parse().unwrap()).collect();
    let (start,stop,t,tail,filters,block,limit)=(v[0],v[1],v[2],v[3],v[4],v[5],v[6]as u64);
    assert!(start<stop&&stop<=parts.len()&&t>0&&block>0&&limit>0);
    let mut retry=BTreeMap::<usize,Vec<u64>>::new();
    let redo=a.len()>8;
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
    let mut contexts:Vec<_>=(0..t).map(|_|Wide::new(&q)).collect();
    for id in (start..stop).rev(){
        if redo&&!retry.contains_key(&id){continue}
        let st=Instant::now();let Some(c)=testcase(&q,&pool,&parts[id])else{
            push(&meta,&format!("{} {:x} {} 0 0 0 0 0 0 0\n",id,parts[id].1,parts[id].0.len()));continue
        };
        let mut w=Plan::prepare(&c,tail,filters);
        // Filtering by fewer necessary conditions is safe. It need not be
        // invariant: a canonical solution obeys every retained condition.
        let extra=w.case.guards.iter().skip(620).filter(|&&(m,c)|c<=5&&m.count_ones()>=7).copied().collect::<Vec<_>>();
        w.case.guards.truncate(620);w.case.guards.extend(extra);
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
        let msg=format!("{} {:x} {} {} {} {} {} {} {} {}\n",id,c.key,c.fixed.len(),c.low.len(),count,blocks,z[0],z[1],z[2],z[3]);
        push(&meta,&msg);println!("{} {:.3}s",msg.trim_end(),st.elapsed().as_secs_f64());
    }
}
