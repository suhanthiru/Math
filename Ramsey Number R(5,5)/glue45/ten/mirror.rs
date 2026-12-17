// Shards are disjoint ordinal residues in the sorted, regenerated D family.
fn calculate(c:&[Graph],d:&[Graph],rule:Rule,slice:std::ops::Range<usize>,threads:usize)->(u64,u64,usize){
    let roots:Vec<_>=c.iter().enumerate().filter(|(_,g)|rule.target(g)).map(|(label,h)|{
        let graph=reorder(h);let deg=red_degrees(&graph);let less=transporters(&graph);
        Root{graph,deg,less,label}
    }).collect();
    use std::{io::{Write,BufWriter},sync::Mutex};
    let all=(0..d.len()).filter(|&i|rule.feasible(&d[i])).collect::<Vec<_>>();
    let jobs=all.iter().enumerate().filter(|(i,_)|slice.contains(&(i%12))).map(|(_,i)|*i).collect::<Vec<_>>();
    let out=Mutex::new(BufWriter::new(fs::File::create(format!("audit{}_{}_{}.rows",rule.code(),slice.start,slice.end)).unwrap()));
    println!("state {} slots {:?} of 12, {} of {} D graphs, {} C graphs",rule.code(),slice,jobs.len(),all.len(),roots.len());
    let next=std::sync::atomic::AtomicUsize::new(0);
    let done=std::sync::atomic::AtomicUsize::new(0);
    thread::scope(|s|{
        let mut workers=vec![];
        for _ in 0..threads{
            workers.push(s.spawn(||{
                let mut books=Books::new();
                let (mut n,mut calls,mut found)=(0u64,0u64,0usize);
                loop{
                    let j=next.fetch_add(1,std::sync::atomic::Ordering::Relaxed);
                    if j>=jobs.len(){break}
                    let no=&jobs[j];
                    let graph=&d[*no];
                    let Some(t)=Settings::build(graph,rule,&mut books) else{
                        writeln!(out.lock().unwrap(),"D {} -",no).unwrap();continue
                    };
                    if done.fetch_add(1,std::sync::atomic::Ordering::Relaxed)%1000==999{
                        println!("m {} processed nontrivial D {} of {} total",rule.m,done.load(std::sync::atomic::Ordering::Relaxed),jobs.len());
                    }
                    let mut record=format!("D {}",no);let mut leaves=String::new();
                    let mut g=*graph;g.n=21;
                    for root in &roots{
                        let mut run=Search{prefix:eliminate::Prefix::default(),full:0,c:root,d:*no,t:&t,rule,visits:0,solutions:BTreeSet::new()};
                        let first=std::array::from_fn(|k|t.first[root.deg[k]]);
                        run.walk(&g,0,&[0;10],&[0;10],&first,t.capacity,first.map(|x|x.size()));
                        record.push_str(&format!(" {},{},{}",run.visits,run.full,run.solutions.len()));
                        for solution in &run.solutions{
                            leaves.push_str(&format!("\nG 22 10 {} {}",root.label,no));
                            for entry in solution{leaves.push_str(&format!(" {}",entry))}
                        }
                        n+=1;calls+=run.visits;found+=run.solutions.len();
                    }
                    let mut file=out.lock().unwrap();
                    writeln!(file,"{}{}",record,leaves).unwrap();
                    if j%1000==999{file.flush().unwrap()}
                }
                (n,calls,found)
            }))
        }
        let (mut n,mut calls,mut found)=(0,0,0);
        for h in workers{let (x,y,z)=h.join().unwrap();n+=x;calls+=y;found+=z}
        let mut f=out.lock().unwrap();
        writeln!(f,"Z {} {} {} {} {} {} {} {} {}",rule.code(),slice.start,slice.end,all.len(),jobs.len(),roots.len(),n,calls,found).unwrap();
        f.flush().unwrap();
        (n,calls,found)
    })
}
