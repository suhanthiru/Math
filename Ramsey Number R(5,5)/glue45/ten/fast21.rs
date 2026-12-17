// Rebuild the 10-regular search with direct partial-link extensions.
// Each finite root certificate supplies counts and the complete successful leaves.
#![allow(dead_code)]
include!("parts.rs");
include!("proofrows.rs");
use std::{fs,thread,time::Instant,env,collections::{BTreeMap,BTreeSet}};
#[derive(Copy,Clone)]
struct Rule {m:i32}
impl Rule {
    fn minimum(self)->i32{self.m}
    fn accept(self,g:&Graph)->bool{g.edges()>=self.m}
}
fn red_degrees(g:&Graph)->[usize;10]{
    std::array::from_fn(|i|g.row[i].count_ones() as usize)
}
struct Root {
    graph:Graph,deg:[usize;10],less:[u32;13],label:usize
}
#[derive(Clone,Copy,Default)]
struct Pool([u64;4]);
impl Pool {
    fn put(&mut self,j:usize){self.0[j/64]|=1u64<<(j%64)}
    fn size(self)->i32{self.0.iter().map(|a|a.count_ones() as i32).sum()}
    fn meet(&mut self,other:&Self){for j in 0..4{self.0[j]&=other.0[j]}}
}
struct Settings {
    items:Menu,
    first:[Pool;5],
    pair:[Vec<[Pool;5]>;5],hit:Vec<u64>,capacity:[u64;6],blue:Vec<u8>,
}
impl Settings{
    fn build(d:&Graph,rule:Rule,books:&mut Books)->Option<Self>{
        let mut tight=[0u32;11];
        for j in 0..10{
            for k in Bits(d.row[j]){
                let n=(d.row[j]|d.row[k]).count_ones();
                if n<6{return None}
                if n==6{tight[j]|=1<<k}
            }
        }
        let items=menu(d,rule,books,&tight);
        let mut first=[Pool::default();5];
        let mut pair:[Vec<[Pool;5]>;5]=std::array::from_fn(|_|vec![]);
        for p in 1..=4{
            for (i,opt) in items[p].iter().enumerate(){
                first[p].put(i);
                let mut images=[Pool::default();5];
                for q in 1..=4{
                    for (j,next) in items[q].iter().enumerate(){
                        if opt.valid.contains(u32::from(opt.project(next.row)))&&
                           next.valid.contains(u32::from(next.project(opt.row))){
                            images[q].put(j)
                        }
                    }
                }
                pair[p].push(images)
            }
        }
        // For each of the two tests per D edge, slot k means k more
        // rows of the offending kind may be used. The largest union has size 10.
        let mut edges=vec![];let mut capacity=[0u64;6];
        for u in 0..10{for v in Bits(d.row[u]&mask(u)){
            let uv=(1u32<<u)|(1u32<<v);
            for mode in [true,false]{
                let left=if mode{4-(d.row[u]&d.row[v]).count_ones()}
                         else{(d.row[u]|d.row[v]).count_ones()-6};
                capacity[left as usize]|=1u64<<edges.len();
                edges.push((uv,mode));
            }
        }}
        let mut hit=vec![0u64;1024];
        for row in items.iter().flatten(){
            for (j,&(uv,both)) in edges.iter().enumerate(){
                if row.row&uv==if both{uv}else{0}{hit[row.row as usize]|=1u64<<j}
            }
        }
        let mut blues=vec![0u8;1024];
        for s in 1u32..1024{
            let x=s.trailing_zeros() as usize;let r=s&(s-1);
            blues[s as usize]=blues[r as usize].max(1+blues[(r&!d.row[x])as usize])
        }
        assert!(blues[1023]<=3);
        Some(Self{items,first,pair,hit,capacity,blue:blues})
    }
}
// Search for an independent four in the assigned non-neighbours of a new vertex.
#[inline]
fn blue_four(g:&Graph,mut a:u32,alpha:&[u8])->bool{
    let mut fixed=a>>10;a&=1023;
    while fixed!=0{
        let i=fixed.trailing_zeros() as usize+10;fixed&=fixed-1;
        // The case with three D vertices must be checked here.
        let b=a&!g.row[i];if alpha[b as usize]>=3{return true}
        let mut s=fixed&!(g.row[i]>>10);
        while s!=0{
            let j=s.trailing_zeros() as usize+10;s&=s-1;
            let c=b&!g.row[j];if alpha[c as usize]>=2{return true}
            let mut r=s&!(g.row[j]>>10);
            while r!=0{
                let k=r.trailing_zeros() as usize+10;r&=r-1;
                if c&!g.row[k]!=0||r&!(g.row[k]>>10)!=0{return true}
            }
        }
    }
    false
}
type Label=[u32;21];
type Records=BTreeMap<(usize,usize),BTreeSet<Label>>;
struct Search<'a>{
    c:&'a Root,d:usize,t:&'a Settings,rule:Rule,visits:u64,solutions:BTreeSet<Label>,
}
impl Search<'_>{
    fn leaf(&mut self,g:&Graph){
        // Reorder from D,C to x,C,D to match the supplied records.
        let mut h=Graph{n:21,..Default::default()};
        h.row[0]=2046;
        for i in 0..20{
            h.row[if i<10{i+11}else{i-9}]=(g.row[i]&1023)<<11|(g.row[i]>>10)<<1|u32::from(i>=10);
        }
        for j in 11..21{
            let s=h.row[j];
            if Bits(s).map(|k|(h.row[k]&s).count_ones() as i32).sum::<i32>()<2*self.rule.m{return}
        }
        h.ok();
        assert!(!h.clique(mask(21),4)&&!h.complement().clique(mask(21),5));
        for j in 0..21{
            let s=h.row[j];assert_eq!(s.count_ones(),10);
            assert!(Bits(s).map(|k|(h.row[k]&s).count_ones() as i32).sum::<i32>()>=2*self.rule.m);
        }
        assert!(self.solutions.insert(h.row[..21].try_into().unwrap()));
    }
    fn walk(&mut self,g:&Graph,used:u32,choice:&[usize;10],words:&[u32;10],pool:&[Pool;10],budget:[u64;6]){
        self.visits+=1;
        let left=10-used.count_ones();
        let mut pos=0u32;let mut neg=0u32;
        for j in 0..10{
            let d=g.row[j].count_ones();
            if d>10||d+left<10{return}
            if d==10{neg|=1<<j}
            if d+left==10{pos|=1<<j}
        }
        if left==0{return self.leaf(g)}
        let remain=1023^used;
        let c=self.c;
        let t=self.t;
        let i=Bits(remain).min_by_key(|&j|16*pool[j].size()-(c.graph.row[j]&used).count_ones() as i32).unwrap();
        let adj=c.graph.row[i]&used;let p=c.deg[i];
        let mut lo=0;let mut hi=1023;
        for j in Bits(used){
            let prev=g.row[10+j]&1023;
            if c.less[i]>>j&1!=0{lo=lo.max(prev)}
            if c.less[j]>>i&1!=0{hi=hi.min(prev)}
        }
        for (b,&v) in pool[i].0.iter().enumerate(){
            let mut bits=v;
            'option:while bits!=0{
                let r=b*64+bits.trailing_zeros() as usize;bits&=bits-1;
                let o=&t.items[p][r];let w=o.row;
                if w<lo||w>hi||w&neg!=0||pos&!w!=0{continue}
                let hit=t.hit[w as usize];if hit&budget[0]!=0{continue}
                let mut nextwords=*words;
                if adj.count_ones()==1{
                    let j=adj.trailing_zeros() as usize;
                    let prev=&t.items[c.deg[j]][choice[j]];
                    // The single projected letter was tested while building
                    // the binary options table. Longer words still need a lookup.
                    nextwords[i]=u32::from(o.project(prev.row));
                    nextwords[j]=append_contact(words[j],prev.project(w));
                    if words[j]!=0&&!prev.valid.contains(nextwords[j]){continue 'option}
                }else if adj!=0{
                for j in Bits(adj){
                    let prev=&t.items[c.deg[j]][choice[j]];
                    nextwords[j]=append_contact(words[j],prev.project(w));
                    if !prev.valid.contains(nextwords[j]){continue 'option}
                    nextwords[i]=append_contact(nextwords[i],o.project(prev.row));
                }
                if !o.valid.contains(nextwords[i]){continue}
                }
                let row=w|(adj<<10);
                if blue_four(g,(1023|(used<<10))&!row,&t.blue){continue}
                let mut available=budget;
                for k in 0..5{available[k]=(budget[k]&!hit)|(budget[k+1]&hit)}
                available[5]&=!hit;
                let mut child=*g;child.row[10+i]=row;
                for j in Bits(row){child.row[j]|=1<<(10+i)}
                let mut other=*pool;
                for j in Bits(remain&c.graph.row[i]){other[j].meet(&t.pair[p][r][c.deg[j]])}
                let mut sel=*choice;sel[i]=r;
                self.walk(&child,used|(1<<i),&sel,&nextwords,&other,available)
            }
        }
    }
}

fn read_solutions()->Records{
    let mut v=Records::new();
    for line in fs::read_to_string("regular21.txt").unwrap().lines(){
        let mut a=line.split_whitespace().map(|w|w.parse::<u32>().unwrap());
        assert_eq!((a.next(),a.next()),(Some(21),Some(10)));
        let pair=(a.next().unwrap() as usize,a.next().unwrap() as usize);
        let data=std::array::from_fn(|_|a.next().unwrap());
        assert!(a.next().is_none());
        assert!(v.entry(pair).or_default().insert(data),"duplicate labelled graph")
    }
    v
}
struct Entry{no:usize,counters:Vec<(u64,u64)>}
fn stage(c:&[Graph],d:&[Graph],rule:Rule,expected:&Records,threads:usize)->(u64,u64,usize){
    let roots:Vec<_>=c.iter().enumerate().filter(|(_,g)|g.edges()==rule.m).map(|(label,h)|{
        let graph=reorder(h);let deg=red_degrees(&graph);let less=transporters(&graph);
        Root{graph,deg,less,label}
    }).collect();
    let file=format!("regular{}.counts",rule.m);
    let mut offered=BTreeSet::new();let mut jobs=vec![];
    for line in fs::read_to_string(file).unwrap().lines(){
        let mut parts=line.split_whitespace();
        let no=parts.next().unwrap().parse::<usize>().unwrap();
        assert!(offered.insert(no),"duplicate D record");
        let rest:Vec<_>=parts.collect();
        let counters=if rest==["-"]{vec![]}else{
            assert_eq!(rest.len(),roots.len());
            rest.iter().map(|x|{
                let (a,b)=x.split_once(',').unwrap();
                (a.parse::<u64>().unwrap(),b.parse::<u64>().unwrap())
            }).collect()
        };
        jobs.push(Entry{no,counters})
    }
    let want=(0..d.len()).filter(|&i|d[i].edges()==rule.m+5).collect::<BTreeSet<_>>();
    assert!(want==offered,"omitted or extra D record for m={}",rule.m);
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
                    let Entry{no,counters}=&jobs[j];
                    let graph=&d[*no];
                    let Some(t)=Settings::build(graph,rule,&mut books) else{
                        assert!(counters.is_empty(),"wrong rejection of D {}",no);continue
                    };
                    if done.fetch_add(1,std::sync::atomic::Ordering::Relaxed)%1000==999{
                        println!("m {} processed nontrivial D {} of {} total",rule.m,done.load(std::sync::atomic::Ordering::Relaxed),jobs.len());
                    }
                    assert_eq!(counters.len(),roots.len(),"missing C counters at D {}",no);
                    let mut g=*graph;g.n=20;
                    for (i,root) in roots.iter().enumerate(){
                        let mut run=Search{c:root,d:*no,t:&t,rule,visits:0,solutions:BTreeSet::new()};
                        let first=std::array::from_fn(|k|t.first[root.deg[k]]);
                        run.walk(&g,0,&[0;10],&[0;10],&first,t.capacity);
                        assert_eq!(counters[i],(run.visits,run.solutions.len() as u64),"m {} C {} D {}",rule.m,root.label,no);
                        if let Some(rows)=expected.get(&(root.label,*no)){
                            assert_eq!(&run.solutions,rows,"incorrect list at C {} D {}",root.label,no)
                        }else{assert!(run.solutions.is_empty(),"missing successful leaves")}
                        n+=1;calls+=run.visits;found+=run.solutions.len();
                    }
                }
                (n,calls,found)
            }))
        }
        let (mut n,mut calls,mut found)=(0,0,0);
        for h in workers{let (x,y,z)=h.join().unwrap();n+=x;calls+=y;found+=z}
        assert_eq!(found,expected.iter().filter(|((a,_),_)|c[*a].edges()==rule.m).map(|(_,v)|v.len()).sum::<usize>());
        (n,calls,found)
    })
}
fn main(){
    let t=Instant::now();let (c,d)=(read10("../r35.txt",true),read10("../high/privates.txt",false));
    println!("Regenerated {} common parts and {} private parts {:?}",c.len(),d.len(),t.elapsed());
    let threads=env::var("THREADS").map_or(4,|v|v.parse::<usize>().unwrap());
    assert!((1..=32).contains(&threads));
    let mut levels:Vec<i32>=env::args().skip(1).map(|w|w.parse().unwrap()).collect();
    let all=levels.is_empty();
    if all{levels=(10..=20).collect()}
    let solutions=read_solutions();
    let (mut n,mut calls,mut found)=(0,0,0);
    for m in levels{
        assert!((10..=20).contains(&m));
        let (x,y,z)=stage(&c,&d,Rule{m},&solutions,threads);
        n+=x;calls+=y;found+=z;
        println!("VERIFIED m {} nontrivial pairs {} calls {} labelled {} {:?}",m,x,y,z,t.elapsed());
    }
    if !all{println!("Selected thresholds only");return}
    assert_eq!(found,solutions.values().map(|s|s.len()).sum::<usize>());
    let mut unique=Classes::new();
    for a in solutions.values().flatten(){
        let mut h=Graph{n:21,..Default::default()};h.row[..21].copy_from_slice(a);
        insert(&mut unique,h);
    }
    println!("VERIFIED 10-regular order-21 classification, {} pairs {} calls {} labelled {} types {:?}",n,calls,found,size(&unique),t.elapsed());
}
