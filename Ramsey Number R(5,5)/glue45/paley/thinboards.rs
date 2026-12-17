use super::*;
#[derive(Default)]
pub struct Proofs{
    // For each forbidden join, name the ordered-rooted half-graphs.
    groups:HashMap<(usize,u64),Vec<(u32,Graph)>>,
    next:u32,
    incompatible:HashSet<(u32,u32)>,
    pub min_size:usize,
}
impl Proofs{
    pub fn lookup(&self,g:&Graph,m:usize)->Option<u32>{
        let list=self.groups.get(&(m,invariant(g,m)))?;
        list.iter().find(|(_,b)|same(g,b,m)).map(|x|x.0)
    }
    fn add(&mut self,g:Graph,m:usize)->u32{
        if let Some(k)=self.lookup(&g,m){return k;}
        self.next+=1;
        self.groups.entry((m,invariant(&g,m))).or_default().push((self.next,g));self.next
    }
    pub fn forbids(&self,x:u32,y:u32)->bool{
        self.incompatible.contains(&(x.min(y),x.max(y)))
    }
}

fn check_line(line:&str)->(usize,Graph,Graph,usize){
    let mut words=line.split_ascii_whitespace();
    let mut num=||words.next().unwrap().parse::<usize>().unwrap();
    let m=num();let x=num();let y=num();
    assert!(m<=6 && x>0 && x<=17 && y>0 && y<=17 && x+m+y<=24);
    let mut a=Graph{n:m+x,..Default::default()};
    let mut b=Graph{n:m+y,..Default::default()};
    for g in [&mut a,&mut b]{
        for i in 0..g.n{g.row[i]=u32::try_from(num()).unwrap();}
        g.ok();
    }
    let code=words.next().unwrap();assert!(words.next().is_none());
    let data=Rectangle::new(&a,&b,m,true).verify(code);
    (m,a,b,data)
}
pub fn read(path:&str,start:&Instant)->Proofs{
    use std::io::{BufRead,BufReader};
    let mut source=BufReader::new(fs::File::open(path).unwrap()).lines();
    let mut proofs=Proofs{min_size:25,..Default::default()};
    let mut cnt=0;let mut total=0;let mut mx=0;
    let mut stats=BTreeMap::new();
    let mut cache=HashMap::new();
    let threads=std::env::var("THREADS").map_or(4,|t|t.parse::<usize>().unwrap());
    assert!(threads>0);
    let mut nlines=0usize;
    loop{
        let records:Vec<_>=source.by_ref().take(4096).map(Result::unwrap).collect();
        if records.is_empty(){break}
        nlines+=records.len();
        let batch:Vec<_>=records.iter().map(String::as_str).collect();
        let batch=&batch;
        let checked=std::thread::scope(|s|{
            let mut handles=vec![];
            for i in 0..threads.min(batch.len()){
                handles.push(s.spawn(move||batch.iter().skip(i).step_by(threads)
                    .map(|&line|check_line(line)).collect::<Vec<_>>()));
            }
            let mut out=vec![];
            for h in handles{out.extend(h.join().unwrap());}
            out
        });
        assert_eq!(batch.len(),checked.len());
        for (m,a,b,len) in checked{
            let n=a.n+b.n-m;
            cnt+=1;total+=len;mx=mx.max(len);
            *stats.entry((m,n)).or_insert(0usize)+=1;
            proofs.min_size=proofs.min_size.min(n);
            // Store all reorderings of the common vertices, but the same
            // permutation must act in both halves.
            for p in cache.entry(m).or_insert_with(||permutations(m)).iter(){
                let order=|n:usize|p[..m].iter().copied().chain(m..n).collect::<Vec<_>>();
                let i=proofs.add(a.sub(&order(a.n)),m);
                let j=proofs.add(b.sub(&order(b.n)),m);
                proofs.incompatible.insert((i.min(j),i.max(j)));
            }
            }
        if cnt%32768==0{println!("Verified {cnt} local trees, {:.2?}",start.elapsed());}
    }
    assert_eq!(cnt,nlines);
    println!("Checked {cnt} trees, {total} nodes, max {mx}, {} ordered-rooted sides. {:.2?}",proofs.next,start.elapsed());
    println!("(Shared order, total order) => trees: {stats:?}");
    proofs
}
