// Standard library only. Decode the disjoint proof trees in increasing D, C order.
// Never trust a claimed catalogue, split, count or rejection.
const LIMIT:i32=18;
use std::sync::Mutex;
static GRAPHS:Mutex<Vec<Graph>>=Mutex::new(Vec::new());
include!("catalog.rs");
include!("links.rs");
use std::{env,fs,time::Instant,thread,io::{Read,BufReader}};

struct Problem{
    c:Graph,
    less:[u32;13],
}
#[derive(Default,Clone,Copy)]
struct Count{cases:u64,nodes:u64,leaves:u64}
impl Count{
    fn add(&mut self,q:&Count){self.cases+=q.cases;self.nodes+=q.nodes;self.leaves+=q.leaves}
}
struct Checker<'a,'b>{
    proof:&'a [u8],
    stats:Count,
    records:&'b Menu,
    d:usize,
}
impl Checker<'_,'_>{
    fn read(&mut self)->u8{
        let x=self.proof[0];self.proof=&self.proof[1..];
        self.stats.nodes+=1;x
    }
    fn tree(&mut self,job:&Problem,g:&Graph,used:u32,row:&[usize;13],known:&[u32;13]){
        let c=&job.c;
        let k=c.n;
        let l=self.d;
        let active=mask(l)|(used<<l);
        let b=self.read();
        let left=(k-used.count_ones() as usize) as u32;
        let mut must=0;
        let mut avoid=0;
        for j in 0..l{
            let degree=g.row[j].count_ones();
            if degree>k as u32||degree+left<10{
                assert_eq!(b,254,"degree conflict");
                self.stats.leaves+=1;return
            }
            if degree==k as u32{avoid|=1<<j}
            if degree+left==10{must|=1<<j}
        }
        if left==0{
            let bad=(0..l).any(|j|{
                let s=g.row[j];
                Bits(s).map(|i|(g.row[i]&s).count_ones()).sum::<u32>()<36
            });
            if bad{assert_eq!(b,255)}
            else{
                assert_eq!(b,253);
                let mut full=*g;
                full.n+=1;
                full.row[g.n]=mask(k)<<l;
                for i in l..g.n{full.row[i]|=1<<g.n}
                full.ok();
                assert!(!full.clique(mask(full.n),4));
                assert!(!full.complement().clique(mask(full.n),5));
                for j in 0..full.n{
                    let s=full.row[j];
                    assert!(Bits(s).map(|i|(full.row[i]&s).count_ones()).sum::<u32>()>=36);
                }
                GRAPHS.lock().unwrap().push(full);
            }
            self.stats.leaves+=1;return
        }
        let i=(b&15) as usize;
        assert!(i<k && used>>i&1==0 && b<240,"invalid split: {}",b);
        let red=c.row[i]&used;
        let p=c.row[i].count_ones() as usize;
        let mut lo=0;
        let mut hi=mask(l);
        for j in Bits(used){
            let prev=g.row[l+j]&mask(l);
            if job.less[i]>>j&1!=0{lo=lo.max(prev)}
            if job.less[j]>>i&1!=0{hi=hi.min(prev)}
        }
        let mut children=0u32;
        'options:for (r,option) in self.records[p].iter().enumerate(){
            let v=option.row;
            if v<lo||v>hi||v&avoid!=0||must&!v!=0{continue}
            let mut update=*known;
            for j in Bits(red){
                let old=&self.records[c.row[j].count_ones() as usize][row[j]];
                if old.row&v==0{continue 'options}
                update[j]=append_contact(known[j],old.project(v));
                if !old.valid.contains(update[j]){continue 'options}
                update[i]=append_contact(update[i],option.project(old.row));
            }
            if red!=0 && !option.valid.contains(update[i]){continue}
            // Test a new independent five by a clique search among all assigned
            // non-neighbours. No enumeration using precomputed blue tables.
            let contacts=v|(red<<l);
            let rest=active^contacts;
            if rest.count_ones()>=4 && g.complement().clique(rest,4){continue}
            // A D edge cannot have five common neighbours in a K4-free graph
            // with independence number at most four.
            for a in Bits(v){
                for t in Bits(g.row[a]&v&mask(a)){
                    if (g.row[a]&g.row[t]).count_ones()>=4{continue 'options}
                }
            }
            let pos=l+i;
            let mut next=*g;
            next.row[pos]=contacts;
            for j in Bits(contacts){next.row[j]|=1<<pos}
            let mut rows=*row;rows[i]=r;
            children+=1;
            self.tree(job,&next,used|(1<<i),&rows,&update);
        }
        assert_eq!(children.min(14),u32::from(b>>4),"branch count at variable {} depth {}",i,used.count_ones());
        if children==0{self.stats.leaves+=1}
    }
}
// Fetch one complete private-graph record at a time. The mutex covers
// only the sequential read. Each detached proof is checked independently.
struct Stream {
    src:BufReader<fs::File>, next:usize, remaining:u64
}
impl Stream {
    fn load(&mut self,buf:&mut Vec<u8>,end:usize)->Option<usize>{
        if self.next==end{return None}
        let mut head=[0u8;8];self.src.read_exact(&mut head).expect("missing length");
        let n=u64::from_le_bytes(head);
        self.remaining=self.remaining.checked_sub(8).and_then(|v|v.checked_sub(n)).expect("truncated record");
        buf.resize(usize::try_from(n).unwrap(),0);
        self.src.read_exact(buf.as_mut_slice()).expect("missing proof bytes");
        let here=self.next;self.next+=1;Some(here)
    }
}
fn check(c:&[Graph],d:&[Graph],threads:usize,file:&str)->Count{
    let f=fs::File::open(file).unwrap();let bytes=f.metadata().unwrap().len();
    let stream=Mutex::new(Stream{src:BufReader::new(f),next:0,remaining:bytes});
    let jobs:Vec<_>=c.iter().map(|&c|Problem{c,less:transporters(&c)}).collect();
    let k=c[0].n;
    let mut stats=Count::default();
    thread::scope(|s|{
        let mut handles=vec![];
        for _ in 0..threads{
            handles.push(s.spawn(||{
                let mut books=Books::new();let mut mine=Count::default();
                let mut payload=Vec::new();
                loop{
                    let task=stream.lock().unwrap().load(&mut payload,d.len());
                    let Some(id)=task else{break};
                    let v=&d[id];
                    let todo=jobs.iter().filter(|j|required(&j.c,v));
                    let mut opts=None;
                    let mut proof=payload.as_slice();
                    let mut g=*v;
                    g.n=v.n+k;
                    for job in todo{
                        let mut checker=Checker{
                            proof,records:opts.get_or_insert_with(||menu(v,k,&mut books)),
                            d:v.n,stats:Count{cases:1,..Default::default()}
                        };
                        checker.tree(job,&g,0,&[0;13],&[0;13]);
                        proof=checker.proof;
                        mine.add(&checker.stats);
                    }
                    assert!(proof.is_empty(),"extra nodes at D {}",id)
                }
                mine
            }));
        }
        for handle in handles{stats.add(&handle.join().unwrap())}
    });
    let mut done=stream.into_inner().unwrap();
    assert_eq!(done.next,d.len());
    assert_eq!(done.remaining,0,"trailing bytes");
    assert_eq!(done.src.read(&mut [0u8;1]).unwrap(),0,"trailing bytes");
    assert_eq!(stats.nodes+8*d.len() as u64,bytes);
    stats
}
fn main(){
    let start=Instant::now();
    let threads:usize=env::var("THREADS").unwrap_or("4".into()).parse().unwrap();
    assert!((1..=32).contains(&threads));
    let (c,d)=catalogs("parts18.txt");
    println!("Both lists checked from scratch {:?}",start.elapsed());
    let mut all=Count::default();
    for k in 10..=13{for host in [20,21]{
        let s=format!("b18_p{}_{}.proof",host,k);
        let counters=check(&c[k],&d[host-k-1],threads,&s);
        println!("{} cases {} nodes {} leaves {} {:?}",s,counters.cases,counters.nodes,counters.leaves,start.elapsed());
        all.add(&counters);
        println!("cumulative labelled survivors {}",GRAPHS.lock().unwrap().len());
    }}
    compare();
    println!("VERIFIED complete classification at threshold 18, {} initial cases, {} nodes, {} leaves",all.cases,all.nodes,all.leaves)
}
fn compare(){
    let data=GRAPHS.lock().unwrap();
    let mut counted=Classes::new();
    for &g in data.iter(){insert(&mut counted,g);}
    let mut offered=Classes::new();
    let mut counts=[0usize;3];
    for s in fs::read_to_string("discovery18.txt").unwrap().lines(){
        let mut nums=s.split_whitespace().map(|x|x.parse::<u32>().unwrap());
        assert_eq!(nums.next(),Some(21));
        let mut g=Graph{n:21,..Default::default()};
        for i in 0..21{g.row[i]=nums.next().unwrap()}
        assert!(nums.next().is_none());
        g.ok();
        assert!(!g.clique(mask(g.n),4)&&!g.complement().clique(mask(g.n),5));
        for x in 0..21{
            assert!((10..=11).contains(&g.row[x].count_ones()));
            let set=g.row[x];
            assert!(Bits(set).map(|y|(g.row[y]&set).count_ones()).sum::<u32>()>=36);
        }
        counts[g.edges() as usize-105]+=1;
        assert!(has(counted.get(&invariant(&g,0)).expect("extra representative"),&g));
        assert!(insert(&mut offered,g),"duplicate representative");
    }
    assert_eq!(size(&offered),size(&counted),"unlisted graph");
    assert_eq!(counts,[6,15,3]);
    println!("All 58 labelled survivors checked against the 24 graphs, {:?}",counts);
    assert_eq!(data.len(),58);
}
