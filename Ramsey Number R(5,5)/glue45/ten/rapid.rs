// Rebuild the 10-regular search with direct partial-link extensions.
// Each finite root certificate supplies counts and the complete successful leaves.
#![allow(dead_code)]
include!("parts.rs");
include!("proofrows.rs");
include!("fastpivot.rs");
use std::{fs,thread,time::Instant,env,collections::{BTreeMap,BTreeSet}};
#[derive(Copy,Clone)]
struct Rule {m:i32,r:usize,group:usize}
static RANKS:std::sync::OnceLock<Vec<Vec<Graph>>>=std::sync::OnceLock::new();
fn class(g:&Graph)->usize{
    RANKS.get().unwrap().iter().position(|v|has(v,g)).expect("unranked 17-edge graph")
}
impl Rule {
    fn code(self)->String{
        if self.group==4{(self.m+100*self.r as i32).to_string()}
        else{format!("17g{}",self.group)}
    }
    fn minimum(self)->i32{if self.r==0{self.m}else{15}}
    fn target(self,g:&Graph)->bool{
        self.accept(g)&&g.edges()==self.m&&(self.group==4||class(g)==self.group)&&g.row[..10].iter().filter(|x|x.count_ones()==2).count()==self.r
    }
    fn accept(self,g:&Graph)->bool{
        self.loose(g)&&(self.group==4||g.edges()!=17||class(g)>=self.group)
    }
    fn loose(self,g:&Graph)->bool{
        let m=g.edges();let d=&g.row[..10];
        let r=d.iter().filter(|x|x.count_ones()==2).count();
        m>=15&&d.iter().all(|x|(2..=4).contains(&x.count_ones()))&&
        (m!=15||r==0)&&r<=self.r&&(r<self.r||m>=self.m)
    }
    fn feasible(self,g:&Graph)->bool{
        let cost=g.row[..11].iter().map(|x|{let d=x.count_ones() as i32;(5-d)*(4-d)}).sum::<i32>();
        g.edges()==self.m+10 && cost+self.r as i32<=5*(self.m-15)
    }
}
fn red_degrees(g:&Graph)->[usize;10]{
    std::array::from_fn(|i|g.row[i].count_ones() as usize)
}
struct Root {
    graph:Graph,deg:[usize;10],less:[u32;13],label:usize
}
#[derive(Clone,Copy,Default)]
struct Pool([u64;8]);
impl Pool {
    fn put(&mut self,j:usize){self.0[j/64]|=1u64<<(j%64)}
    #[inline(always)] fn size(&self)->i32{self.0.iter().map(|a|a.count_ones() as i32).sum()}
    #[inline(always)] fn meet(&mut self,a:&Self,b:&Self){for j in 0..8{self.0[j]=a.0[j]&b.0[j]}}
}
struct Settings {
    items:Menu,
    first:[Pool;5],
    pair:[Vec<[[Pool;5];2]>;5],
    mat:eliminate::Table, hit:Vec<u64>, capacity:[u64;6], blue:Vec<u8>,
}
impl Settings{
    fn build(d:&Graph,rule:Rule,books:&mut Books)->Option<Self>{
        let mut tight=[0u32;11];
        for j in 0..11{
            for k in Bits(d.row[j]){
                let n=(d.row[j]|d.row[k]).count_ones();
                if n<6{return None}
                if n==6{tight[j]|=1<<k}
            }
        }
        let mut items=menu(d,rule,books,&tight);
        let mat=eliminate::Table::new(d,&mut items)?;let blue=d.complement();
        let mut first=[Pool::default();5];
        let mut pair:[Vec<[[Pool;5];2]>;5]=std::array::from_fn(|_|vec![]);
        for p in 1..=4{
            for (i,opt) in items[p].iter().enumerate(){
                first[p].put(i);
                let mut images=[[Pool::default();5];2];
                for q in 1..=4{
                    for (j,next) in items[q].iter().enumerate(){
                        if !blue.clique(mask(11)&!(opt.row|next.row),3)&&mat.ordered_pair(opt.row,next.row,false){images[0][q].put(j)}
                        if mat.ordered_pair(opt.row,next.row,true)&&opt.valid.contains(u32::from(opt.project(next.row)))&&
                           next.valid.contains(u32::from(next.project(opt.row))){
                            images[1][q].put(j)
                        }
                    }
                }
                pair[p].push(images)
            }
        }
        // For each of the two tests per D edge, slot k means k more
        // rows of the offending kind may be used. The largest union has size 11.
        let mut edges=vec![];let mut capacity=[0u64;6];
        for u in 0..11{for v in Bits(d.row[u]&mask(u)){
            let uv=(1u32<<u)|(1u32<<v);
            for mode in [true,false]{
                let left=if mode{4-(d.row[u]&d.row[v]).count_ones()}
                         else{(d.row[u]|d.row[v]).count_ones()-6};
                capacity[left as usize]|=1u64<<edges.len();
                edges.push((uv,mode));
            }
        }}
        let mut hit=vec![0u64;2048];
        for row in items.iter().flatten(){
            for (j,&(uv,both)) in edges.iter().enumerate(){
                if row.row&uv==if both{uv}else{0}{hit[row.row as usize]|=1u64<<j}
            }
        }
        let mut blues=vec![0u8;2048];
        for s in 1u32..2048{
            let x=s.trailing_zeros() as usize;let r=s&(s-1);
            blues[s as usize]=blues[r as usize].max(1+blues[(r&!d.row[x])as usize])
        }
        assert!(blues[2047]<=3);
        Some(Self{items,first,pair,mat,hit,capacity,blue:blues})
    }
}
// Search for an independent four in the assigned non-neighbours of a new vertex.
#[inline]
fn blue_four(g:&Graph,mut a:u32,alpha:&[u8])->bool{
    let mut fixed=a>>11;a&=2047;
    while fixed!=0{
        let i=fixed.trailing_zeros() as usize+11;fixed&=fixed-1;
        // The case with three D vertices is already excluded in pair generation:
        // the two nonadjacent C vertices cannot miss a blue triple in D.
        let b=a&!g.row[i];
        let mut s=fixed&!(g.row[i]>>11);
        while s!=0{
            let j=s.trailing_zeros() as usize+11;s&=s-1;
            let c=b&!g.row[j];if alpha[c as usize]>=2{return true}
            let mut r=s&!(g.row[j]>>11);
            while r!=0{
                let k=r.trailing_zeros() as usize+11;r&=r-1;
                if c&!g.row[k]!=0||r&!(g.row[k]>>11)!=0{return true}
            }
        }
    }
    false
}
type Label=[u32;22];
type Records=BTreeMap<(usize,usize),BTreeSet<Label>>;
struct Search<'a>{
    prefix:eliminate::Prefix,full:u64,
    c:&'a Root,d:usize,t:&'a Settings,rule:Rule,visits:u64,solutions:BTreeSet<Label>,
}
impl Search<'_>{
    fn leaf(&mut self,g:&Graph){
        self.full+=1;
        let mut h=Graph{n:22,..Default::default()};
        h.row[0]=2046;
        for i in 0..21{
            h.row[if i<11{i+11}else{i-10}]=(g.row[i]&2047)<<11|(g.row[i]>>11)<<1|u32::from(i>=11);
        }
        h.ok();
        assert!(!h.clique(mask(22),4)&&!h.complement().clique(mask(22),5));
        for j in (0..22).rev(){
            let s=h.row[j];assert_eq!(s.count_ones(),10);
            let mut a=Graph{n:10,..Default::default()};
            for (k,x) in Bits(s).enumerate(){
                for (l,y) in Bits(s).enumerate(){if h.adj(x,y){a.row[k]|=1<<l}}
            }
            if j>10{if !self.rule.loose(&a){return}}
            else{assert!(self.rule.accept(&a))}
        }
        assert!(self.solutions.insert(h.row[..22].try_into().unwrap()));
    }
    fn walk(&mut self,g:&Graph,used:u32,choice:&[usize;10],words:&[u32;10],pool:&[Pool;10],budget:[u64;6],sizes:[i32;10]){
        self.visits+=1;
        let left=10-used.count_ones();
        let mut pos=0u32;let mut neg=0u32;
        for j in 0..11{
            let d=g.row[j].count_ones();
            if d>10||d+left<10{return}
            if d==10{neg|=1<<j}
            if d+left==10{pos|=1<<j}
        }
        if left==0{return self.leaf(g)}
        let remain=1023^used;
        let c=self.c;
        let t=self.t;
        let i=Bits(remain).min_by_key(|&j|16*sizes[j]-(c.graph.row[j]&used).count_ones() as i32).unwrap();
        let adj=c.graph.row[i]&used;let p=c.deg[i];
        let mut lo=0;let mut hi=2047;
        for j in Bits(used){
            let prev=g.row[11+j]&2047;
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
                let row=w|(adj<<11);
                if blue_four(g,(2047|(used<<11))&!row,&t.blue){continue}
                let mut available=budget;
                for k in 0..5{available[k]=(budget[k]&!hit)|(budget[k+1]&hit)}
                available[5]&=!hit;
                if self.prefix.step(&t.mat,w,i,adj,used.count_ones() as usize).is_none(){continue}
                let mut child=*g;child.row[11+i]=row;
                for j in Bits(row){child.row[j]|=1<<(11+i)}
                let mut other=[Pool::default();10];let mut weights=[0;10];
                for j in Bits(remain^(1<<i)){
                    other[j].meet(&pool[j],&t.pair[p][r][usize::from(c.graph.adj(i,j))][c.deg[j]]);
                    weights[j]=other[j].size();if weights[j]==0{continue 'option}
                }
                let mut sel=*choice;sel[i]=r;
                self.walk(&child,used|(1<<i),&sel,&nextwords,&other,available,weights)
            }
        }
    }
}

fn read_solutions(code:String)->Records{
    let mut v=Records::new();
    for line in fs::read_to_string(format!("state{}.txt",code)).unwrap().lines(){
        let mut a=line.split_whitespace().map(|w|w.parse::<u32>().unwrap());
        assert_eq!((a.next(),a.next()),(Some(22),Some(10)));
        let pair=(a.next().unwrap() as usize,a.next().unwrap() as usize);
        let data=std::array::from_fn(|_|a.next().unwrap());
        assert!(a.next().is_none());
        assert!(v.entry(pair).or_default().insert(data),"duplicate labelled graph")
    }
    v
}
struct Entry{no:usize,counters:Vec<(u64,u64,u64)>}
fn stage(c:&[Graph],d:&[Graph],rule:Rule,expected:&Records,threads:usize)->(u64,u64,usize){
    let roots:Vec<_>=c.iter().enumerate().filter(|(_,g)|rule.target(g)).map(|(label,h)|{
        let graph=reorder(h);let deg=red_degrees(&graph);let less=transporters(&graph);
        Root{graph,deg,less,label}
    }).collect();
    let file=format!("state{}.counts",rule.code());
    let mut offered=BTreeSet::new();let mut jobs=vec![];
    for line in fs::read_to_string(file).unwrap().lines(){
        let mut parts=line.split_whitespace();
        let no=parts.next().unwrap().parse::<usize>().unwrap();
        assert!(offered.insert(no),"duplicate D record");
        let rest:Vec<_>=parts.collect();
        let counters=if rest==["-"]{vec![]}else{
            assert_eq!(rest.len(),roots.len());
            rest.iter().map(|x|{
                let s=x.split(',').map(|a|a.parse::<u64>().unwrap()).collect::<Vec<_>>();assert_eq!(s.len(),3);
                (s[0],s[1],s[2])
            }).collect()
        };
        jobs.push(Entry{no,counters})
    }
    let want=(0..d.len()).filter(|&i|rule.feasible(&d[i])).collect::<BTreeSet<_>>();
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
                    let mut g=*graph;g.n=21;
                    for (i,root) in roots.iter().enumerate(){
                        let mut run=Search{prefix:eliminate::Prefix::default(),full:0,c:root,d:*no,t:&t,rule,visits:0,solutions:BTreeSet::new()};
                        let first=std::array::from_fn(|k|t.first[root.deg[k]]);
                        run.walk(&g,0,&[0;10],&[0;10],&first,t.capacity,first.map(|x|x.size()));
                        assert_eq!(counters[i],(run.visits,run.full,run.solutions.len() as u64),"m {} C {} D {}",rule.m,root.label,no);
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
        assert_eq!(found,expected.values().map(|v|v.len()).sum::<usize>());
        (n,calls,found)
    })
}
fn read11(rules:&[Rule])->Vec<Graph>{
    let mut rows=vec![];let mut needed=Classes::new();
    let relevant=|g:&Graph|rules.iter().any(|a|a.feasible(g));
    for line in fs::read_to_string("../regular/r44_11.g6").unwrap().lines(){
        let b=line.as_bytes();assert_eq!(b.len(),11);assert_eq!(b[0],74);
        assert!(b.iter().all(|&v|(63..=126).contains(&v)));
        assert_eq!((b[10]-63)&31,0);
        let mut g=Graph{n:11,..Default::default()};
        let mut k=0;
        for v in 1..11{for u in 0..v{
            if (b[1+k/6]-63)>>(5-k%6)&1==1{g.row[u]|=1<<v;g.row[v]|=1<<u}
            k+=1;
        }}
        if relevant(&g){
            g.ok();assert!(!g.clique(mask(11),4)&&!g.complement().clique(mask(11),4));
            assert!(insert(&mut needed,g),"duplicate D");
        }
        rows.push(g)
    }
    let mut cur=Classes::new();insert(&mut cur,Graph::default());
    for _ in 1..=10{
        let mut next=Classes::new();
        for g in cur.values().flatten(){extensions(g,false,|h|{insert(&mut next,h);})}
        cur=next;
    }
    assert_eq!(size(&cur),103706);
    let mut count=0u64;
    for g in cur.values().flatten(){
        extensions(g,false,|h|{
            if !relevant(&h){return}
            count+=1;
            assert!(has(needed.get(&invariant(&h,0)).expect("absent D bucket"),&h),"absent D extension")
        })
    }
    println!("Regenerated {} order-10 D bases, {} terminal D extensions, {} relevant isomorphism types",size(&cur),count,size(&needed));
    rows
}
#[cfg(mirror)]
include!("mirror.rs");
fn main(){
    let t=Instant::now();
    let legal=[15,16,17,116,117,118,216,217,218];
    let codes=env::args().skip(1).map(|v|v.parse::<i32>().unwrap()).collect::<BTreeSet<_>>();
    assert!(!codes.is_empty()&&codes.iter().all(|v|legal.contains(v)||(0..=3).contains(v)));
    let rules=codes.iter().map(|&v|if v<4{Rule{m:17,r:0,group:v as usize}}else{Rule{m:v%100,r:(v/100)as usize,group:4}}).collect::<Vec<_>>();
    let c=read10("../r35.txt",true);
    let rank=[284,289,275,287,298,304,306,311,202,283,286,288,290,297,285,296];
    let a=rank.iter().copied().collect::<BTreeSet<usize>>();
    let b=c.iter().enumerate().filter(|(_,g)|g.edges()==17&&g.row[..10].iter().all(|x|x.count_ones()>=3)).map(|(i,_)|i).collect::<BTreeSet<_>>();
    assert_eq!(a,b);assert_eq!(a.len(),16);
    assert!(RANKS.set(rank.chunks(4).map(|row|row.iter().map(|&i|c[i]).collect()).collect()).is_ok());
    for g in &c{
        let m=g.edges();let r=g.row[..10].iter().filter(|w|w.count_ones()==2).count();
        if g.row[..10].iter().any(|w|w.count_ones()<2)||r>2||m<15||m==15&&r!=0{continue}
        assert!(legal.contains(&(100*r as i32+m))||(r==0&&m>17));
    }
    let d=read11(&rules);
    println!("Rebuilt common and private graph families in {:?}",t.elapsed());
    let threads=env::var("THREADS").map_or(3,|v|v.parse::<usize>().unwrap());
    assert!((1..=32).contains(&threads));
    #[cfg(mirror)] for rule in rules{
        let name=env::var("SHARDS").unwrap();
        let (lo,hi)=name.split_once('-').unwrap();
        let (a,b)=(lo.parse::<usize>().unwrap(),hi.parse::<usize>().unwrap());
        assert!(a<b&&b<=12);
        let (n,calls,found)=calculate(&c,&d,rule,a..b,threads);
        println!("INDEPENDENT ENUMERATION state {} residues {}..{} pairs {} nodes {} labelled {} {:?}",rule.code(),a,b,n,calls,found,t.elapsed())
    }
    #[cfg(not(mirror))] for rule in rules{
        let leaves=read_solutions(rule.code());
        let (n,calls,found)=stage(&c,&d,rule,&leaves,threads);
        println!("VERIFIED state {} pairs {} nodes {} surviving labelled graphs {} {:?}",rule.code(),n,calls,found,t.elapsed())
    }
}
