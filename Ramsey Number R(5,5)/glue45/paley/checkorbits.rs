#![allow(dead_code,unused_imports)]
include!("local17.rs");
include!("domain.rs");
fn shift(v:u32,q:&[usize;17])->u32{Bits(v).map(|j|1u32<<q[j]).sum()}
struct Mix<'a>{
    t:&'a Domain,g:&'a Graph,root:usize,cap:[i32;128],
    values:Assignment,rows:Vec<Assignment>,count:u64,visits:u64,limit:u64,store:bool,
    total:u32,
}
impl<'a> Mix<'a>{
    fn new(t:&'a Domain,g:&'a Graph)->Self{
        Self{t,g,root:(0..7).max_by_key(|&i|g.row[i].count_ones()).unwrap(),cap:[16;128],
        values:[0;7],rows:vec![],count:0,visits:0,limit:0,store:false,total:0}
    }
    fn canonical(&self)->bool{
        let first=self.values[self.root];
        for q in &self.t.group{
            if shift(first,q)!=first{continue}
            for &v in &self.values{
                let w=shift(v,q);
                if w<v{return false}
                if w>v{break}
            }
        }
        true
    }
    fn walk(&mut self,left:u32,d:&[Vec<u64>],used:u32){
        if used>self.total{return}
        if left==0{
            if self.canonical(){self.count+=1;if self.store{self.rows.push(self.values)}}
            return
        }
        self.visits+=1;
        let t=self.t;
        let i=Bits(left).min_by_key(|&j|(d[j].iter().map(|x|x.count_ones()).sum::<u32>(),7-self.g.row[j].count_ones())).unwrap();
        let next=left^(1<<i);let earlier=127^left;
        let mut child:Vec<_>=(0..7).map(|v|if next>>v&1==1{vec![0u64;t.stride]}else{vec![]}).collect();
        let mut checks=vec![];
        for j in Bits(earlier&self.g.row[i]){
            let pair=(1<<i)|(1<<j);
            let m=t.all^self.values[j];
            let c=self.cap[pair];
            if c<8{checks.push((m,c))}
            for k in Bits(earlier&mask(j)&self.g.row[i]&self.g.row[j]){
                let c=self.cap[pair|(1<<k)];
                if c<4{checks.push((m&!self.values[k],c))}
            }
        }
        for (chunk,&v) in d[i].iter().enumerate(){
            let mut options=v;
            'rows:while options!=0{
                let id=64*chunk+options.trailing_zeros() as usize;options&=options-1;
                let x=t.row[id];self.values[i]=x;
                let charge=used+(t.all^x).count_ones();
                if charge+next.count_ones()*(t.all.count_ones()-8)>self.total{continue}
                for &(m,c) in &checks{if (m&!x).count_ones() as i32>c{continue 'rows}}
                for j in Bits(next){
                    let c=self.g.adj(i,j) as usize;
                    let start=id*t.stride;
                    let pair=&t.compatible[c][start..start+t.stride];
                    for k in 0..t.stride{child[j][k]=d[j][k]&pair[k]}
                    for k in Bits(earlier){
                        if self.g.adj(i,k) as usize!=c||self.g.adj(j,k) as usize!=c{continue}
                        let y=self.values[k];
                        let hits=if c==1{t.all^(x|y)}else{x&y};
                        let p=&t.triple[c][hits as usize];assert_eq!(p.len(),t.stride);
                        for k in 0..t.stride{child[j][k]&=p[k]}
                    }
                    if child[j].iter().all(|x|*x==0){continue 'rows}
                }
                self.walk(next,&child,charge);
                if self.limit>0&&self.count>=self.limit{return}
            }
        }
    }
    fn run(&mut self,known:Option<&Assignment>,keep:bool,limit:u64){
        let t=self.t;
        assert_eq!(self.g.n,7);
        assert!(!self.g.clique(127,4)&&!self.g.complement().clique(127,4));
        self.rows.clear();self.count=0;self.visits=0;self.store=keep;self.limit=limit;
        let mut d=t.domains(self.g,true);
        let inner=(0..7).map(|j|self.g.row[j].count_ones()).sum::<u32>();
        self.total=7*24-inner-2;
        if let Some(a)=known{
            assert_eq!(t.all,mask(16));
            self.total-=a.iter().map(|x|17-x.count_ones()).sum::<u32>();
            for h in 1..128u32{
                let k=h.count_ones();
                if k>3||Bits(h).any(|j|(self.g.row[j]&h).count_ones()!=k-1){continue}
                let common=Bits(h).fold(127,|x,j|x&self.g.row[j]).count_ones();
                let miss=Bits(h).fold(mask(17),|x,j|x&!a[j]).count_ones();
                let cap=[0,24,13,4][k as usize]-(common+miss) as i32;
                self.cap[h as usize]=cap;
                if cap<0{return}
            }
        }else{
            assert_eq!(t.all,mask(17));
            self.total-=56;
            for i in 0..7{self.cap[1<<i]=16-self.g.row[i].count_ones() as i32}
        }
        for z in 0..7{
            for (i,&x) in t.row.iter().enumerate(){
                if (t.all^x).count_ones() as i32>self.cap[1<<z]{d[z][i/64]&=!(1u64<<(i%64))}
            }
        }
        self.walk(127,&d,0)
    }
}
include!("block16.rs");
include!("partial.rs");
#[path="localboards.rs"] mod boards;
use std::{collections::{HashMap,HashSet,BTreeMap},fs};
fn completed(p:&Graph,g:&Graph,a:&Assignment)->Graph{
    let n=p.n;let mut q=Graph{n:n+7,..Default::default()};
    for i in 0..n{q.row[i+7]=p.row[i]<<7}
    for j in 0..7{
        assert_eq!(a[j]&!mask(n),0);
        q.row[j]=(a[j]<<7)|(g.complement().row[j]);
        for i in Bits(a[j]){q.row[7+i]|=1<<j}
    }
    q.ok();let r=q.complement();
    assert!(!q.clique(mask(q.n),4)&&!r.clique(mask(r.n),5));
    r
}
fn tag(g:&Graph,d:&Domain,a:Assignment)->Assignment{
    let r=(0..7).max_by_key(|&i|g.row[i].count_ones()).unwrap();
    d.group.iter().map(|q|a.map(|x|shift(x,q))).min_by_key(|u|(u[r],*u)).unwrap()
}
type Residual=(usize,Assignment,Assignment);
fn extra(file:&str,g:&Graph,p:&Graph,b:&Domain,q:&[Graph],ts:&[Domain])->HashSet<Residual>{
    let text=fs::read_to_string(file).unwrap();let mut set=HashSet::new();let mut nodes=0;
    let perms:Vec<_>=permutations(7).into_iter().filter(|h|
        (0..7).all(|i|(0..7).all(|j|g.adj(i,j)==g.adj(h[i],h[j])))).collect();
    for line in text.lines(){
        let mut words=line.split_ascii_whitespace();
        let k=words.next().unwrap().parse::<usize>().unwrap();assert!(k<2);
        let mut read=||std::array::from_fn(|_|words.next().unwrap().parse::<u32>().unwrap());
        let left=read();let right=read();
        let l=completed(&q[k],g,&left);let r=completed(p,g,&right);
        let board=Rectangle::new(&l,&r,7,false);
        nodes+=board.verify(words.next().unwrap());
        assert!(words.next().is_none());
        for h in &perms{
            set.insert((k,tag(g,&ts[k],h.map(|i|left[i])),tag(g,b,h.map(|i|right[i]))));
        }
    }
    println!("Verified {} extra proofs, {} nodes, {} marked assignments",text.lines().count(),nodes,set.len());
    set
}
fn mark(r:&Graph,z:usize,db:&boards::Proofs)->u32{
    let order=Bits(r.row[z]).collect::<Vec<_>>();
    let m=(r.row[z]&127).count_ones() as usize;
    db.lookup(&r.sub(&order),m).unwrap_or(0)
}

// Order-16 side. Intersect the independent clique tests from Domain with
// common-neighbour limits using precomputed bitsets for each cardinality.
const LEN:usize=88;
type Set=[u64;LEN];
struct Counts {
    pair:Vec<Vec<Set>>,
    triple:Vec<Vec<Set>>,
}
impl Counts {
    fn make(d:&Domain)->Self{
        assert_eq!(d.all,65535);
        assert_eq!(d.stride,LEN);
        let mut pair=vec![vec![[0;LEN];d.row.len()];9];
        for (i,&x) in d.row.iter().enumerate(){
            for (j,&y) in d.row.iter().enumerate(){
                if d.compatible[1][i*LEN+j/64]>>(j%64)&1!=0{
                    let k=(d.all&!x&!y).count_ones() as usize;
                    pair[k][i][j/64]|=1u64<<(j%64)
                }
            }
        }
        for c in 1..=8{
            let (v,w)=pair.split_at_mut(c);
            for i in 0..d.row.len(){for j in 0..LEN{w[0][i][j]|=v[c-1][i][j]}}
        }
        let mut triple=vec![vec![];65536];
        for m in 0..=65535u32{
            let base=&d.triple[1][m as usize];
            if base.is_empty(){continue}
            let mut opts=vec![[0;LEN];5];
            for (j,&x) in d.row.iter().enumerate(){
                if base[j/64]>>(j%64)&1!=0{
                    let k=(m&!x).count_ones() as usize;
                    for c in k..=4{opts[c][j/64]|=1u64<<(j%64)}
                }
            }
            triple[m as usize]=opts;
        }
        Self{pair,triple}
    }
}
struct Enumerate<'a> {
    dom:&'a Domain,limits:&'a Counts,g:&'a Graph,a:&'a Graph,kind:usize,
    right:Assignment,v:Assignment,cap:[usize;128],root:usize,
    db:&'a boards::Proofs,rest:&'a HashSet<Residual>,labels:[u32;7],
    count:u64,nodes:u64,direct:u64,
}
impl Enumerate<'_>{
    fn run(&mut self){
        let t=self.dom;let g=self.g;
        let mut rem=166u32;
        for z in 0..7{
            rem-=g.row[z].count_ones()+17-self.right[z].count_ones()
        }
        for set in 1..128u32{
            let k=set.count_ones();
            if k>3||Bits(set).any(|i|(g.row[i]&set).count_ones()!=k-1){continue}
            let limit=[0,24,13,4][k as usize];
            let already=Bits(set).fold(127,|u,j|u&g.row[j]).count_ones()
                +Bits(set).fold(mask(17),|u,j|u&!self.right[j]).count_ones();
            if already>limit{return}
            self.cap[set as usize]=((limit-already) as usize).min([0,16,8,4][k as usize])
        }
        let mut dom=[[0u64;LEN];7];
        let mut weight=[0u32;7];
        for i in 0..7{
            for (j,&x) in t.row.iter().enumerate(){
                if (16-x.count_ones()) as usize>self.cap[1<<i]{continue}
                if i==self.root&&t.first[j/64]>>(j%64)&1==0{continue}
                dom[i][j/64]|=1u64<<(j%64);weight[i]+=1
            }
            if weight[i]==0{return}
        }
        self.dfs(127,&dom,&weight,rem)
    }
    fn leaf(&mut self){
        let a=self.v;
        let x=a[self.root];
        for q in &self.dom.group{
            if shift(x,q)==x && a.map(|y|shift(y,q))<a{return}
        }
        self.count+=1;
        // The seven labelled vertices are first. Only the red neighbourhood
        // at the given label is queried, with that order on the shared part.
        let mut h=Graph{n:23,..Default::default()};
        for i in 0..16{h.row[7+i]=(self.a.row[i]^(65535^(1<<i)))<<7}
        for j in 0..7{
            let miss=65535^a[j];
            h.row[j]=self.g.row[j]|(miss<<7);
            for i in Bits(miss){h.row[i+7]|=1<<j}
        }
        for z in 0..7{
            let b=self.labels[z];
            if b!=0 && self.db.forbids(b,mark(&h,z,self.db)){return}
        }
        assert!(self.rest.contains(&(self.kind,a,self.right)),
            "uncovered alignment {} {:?} {:?}",self.kind,a,self.right);
        self.direct+=1
    }
    fn dfs(&mut self,todo:u32,domains:&[Set;7],weights:&[u32;7],rem:u32){
        self.nodes+=1;
        if todo==0{return self.leaf()}
        let g=self.g;
        let i=Bits(todo).min_by_key(|&j|(weights[j],7-g.row[j].count_ones())).unwrap();
        let next=todo^(1<<i);let earlier=127^todo;
        let mut child=[[0u64;LEN];7];
        let mut sizes=[0u32;7];
        let t=self.dom;
        for (b,&block) in domains[i].iter().enumerate(){
            let mut offered=block;
            'choice:while offered!=0{
                let idx=b*64+offered.trailing_zeros() as usize;offered&=offered-1;
                let x=t.row[idx];self.v[i]=x;
                let miss=16-x.count_ones();
                if rem<miss+8*next.count_ones(){continue}
                for j in Bits(next){
                    let red=g.adj(i,j);let pair=(1<<i)|(1<<j);
                    let prior=&domains[j];let dest=&mut child[j];
                    let ok:&[u64]=if red{
                        &self.limits.pair[self.cap[pair]][idx]
                    }else{&t.compatible[0][idx*LEN..(idx+1)*LEN]};
                    for b in 0..LEN{dest[b]=prior[b]&ok[b]}
                    let third=if red{g.row[i]&g.row[j]}else{!(g.row[i]|g.row[j])};
                    for k in Bits(earlier&third){
                        let y=self.v[k];
                        let ok:&[u64]=if red{
                            &self.limits.triple[(65535&!x&!y) as usize][self.cap[pair|(1<<k)]]
                        }else{&t.triple[0][(x&y) as usize]};
                        for b in 0..LEN{dest[b]&=ok[b]}
                    }
                    sizes[j]=dest.iter().map(|x|x.count_ones()).sum();
                    if sizes[j]==0{continue 'choice}
                }
                self.dfs(next,&child,&sizes,rem-miss)
            }
        }
    }
}
fn orbit_reps(g:&Graph,d:&Domain,rows:&[Assignment])->Vec<Assignment>{
    let perm=symmetry(g);
    let mut keep=BTreeSet::new();
    let all=rows.iter().copied().collect::<HashSet<_>>();
    for &s in rows{
        let v=perm.iter().map(|h|tag(g,d,std::array::from_fn(|i|s[h[i]]))).min().unwrap();
        assert!(all.contains(&v));
        keep.insert(v);
    }
    println!("{} representatives under {} simultaneous maps",keep.len(),perm.len());
    keep.into_iter().collect()
}
fn main(){
    let mut args=std::env::args().skip(1);
    let word:u32=args.next().unwrap().parse().unwrap();
    let file=args.next().unwrap();let rest=args.next().unwrap();
    let start=Instant::now();let graph=small(7,word);
    let p=paley();check_cubics();unique(&p);
    let src=fs::read_to_string("r44_16.g6").unwrap();
    let ps:Vec<_>=src.lines().map(decode16).collect();order16(&ps);
    let b=Domain::new(&p);
    let q:Vec<_>=ps.iter().map(Domain::new).collect();
    let db=boards::read(&file,&start);
    let also=extra(&rest,&graph,&p,&b,&ps,&q);
    let mut source=Mix::new(&b,&graph);source.run(None,true,0);
    println!("word {} complementary 17-side tuples {} {:?}",word,source.count,start.elapsed());
    assert!(source.count>0);
    let reps=orbit_reps(&graph,&b,&source.rows);
    let threads=std::env::var("THREADS").map_or(4,|t|t.parse::<usize>().unwrap());
    assert!(threads>0);
    let mut total=0;let mut direct=0;
    for (k,domain) in q.iter().enumerate(){
        let counts=Counts::make(domain);
        let at=std::sync::atomic::AtomicUsize::new(0);
        let covered=std::thread::scope(|scope|{
            let mut jobs=vec![];
            for _ in 0..threads.min(reps.len()){
                jobs.push(scope.spawn(||{
                    let mut n=0;let mut extra=0;let mut visits=0;
                    loop{
                        let i=at.fetch_add(1,std::sync::atomic::Ordering::Relaxed);
                        if i>=reps.len(){break}
                        let s=reps[i];
                        let r=completed(&p,&graph,&s);
                        let labels=std::array::from_fn(|z|mark(&r,z,&db));
                        let mut checker=Enumerate{
                            dom:domain,limits:&counts,g:&graph,a:&ps[k],kind:k,
                            right:s,v:[0;7],cap:[0;128],
                            root:(0..7).max_by_key(|&i|graph.row[i].count_ones()).unwrap(),
                            db:&db,rest:&also,labels,count:0,nodes:0,direct:0,
                        };
                        checker.run();
                        println!("order-16 block {} tuple {} alignments {} calls {} full {} {:?}",k,i,checker.count,checker.nodes,checker.direct,start.elapsed());
                        n+=checker.count;extra+=checker.direct;visits+=1;
                    }
                    (n,extra,visits)
                }))
            }
            let (mut n,mut ex,mut j)=(0u64,0u64,0usize);
            for h in jobs{let (x,y,z)=h.join().unwrap();n+=x;ex+=y;j+=z}
            assert_eq!(j,reps.len());(n,ex)
        });
        total+=covered.0;direct+=covered.1;
    }
    println!("VERIFIED mixed word {} across {} pairs, {} needed full crossings, {:?}",word,total,direct,start.elapsed());
}
