//! Independent audit of square descendants. No code shared with the first search.
//! The central test is a relaxation: extra marks can pass. All surviving actual
//! children are rebuilt, and their signs checked by retracing partial permutations.
//! Use rustc --edition 2021 -O. Input is a stream of unmodified graph6 parents.
use std::io::{self,BufRead};
const N:usize=42;
const D:usize=128;
const NONE:usize=usize::MAX;

#[derive(Clone,Copy)]
struct Graph {
    n:usize,
    adj:[[usize;4];N], // outgoing darts, paired by xor 1
    first:[usize;D],   // dart -> start vertex
    degree:[usize;N],
    half:usize,
    inc:[u64;N],      // edges incident with each vertex
}
impl Graph {
    fn new(n:usize)->Self {
        Self{n,adj:[[0;4];N],first:[0;D],degree:[0;N],half:0,inc:[0;N]}
    }
    fn insert(&mut self,u:usize,v:usize) {
        assert_ne!(u,v);
        for w in [u,v] {
            let d=self.half;
            self.adj[w][self.degree[w]]=d;
            self.first[d]=w;
            self.degree[w]+=1;
            self.inc[w]|=1<<(d/2);
            self.half+=1;
        }
    }
    fn read(b:&[u8])->Self {
        let n=usize::from(b[0]-63);
        assert!(n<=N-2);
        let mut g=Self::new(n);
        // A bit stream, processed in triangular rows.
        let mut it=b[1..].iter();
        let mut word=0u64; let mut have=0;
        for j in 1..n {
            while have<j {
                word=(word<<6)|u64::from(*it.next().unwrap()-63); have+=6;
            }
            have-=j;
            let mut bits=word>>have;
            word&=(1<<have)-1;
            while bits>0 {
                let k=63-bits.leading_zeros() as usize;
                let i=j-1-k;
                g.insert(i,j);
                bits^=1<<k;
            }
        }
        assert!(it.next().is_none() && word==0);
        assert!(g.degree[..n].iter().all(|&d|d==3));
        g
    }
    fn doubled(&self,p:usize,q:usize)->Self {
        let u=self.first[p]; let v=self.first[q];
        let mut h=Self::new(self.n+2);
        for i in (0..self.half).step_by(2) {
            let f=|j|if j==p {self.n} else if j==q {self.n+1} else {self.first[j]};
            h.insert(f(i),f(i+1));
        }
        h.insert(u,self.n);
        h.insert(v,self.n+1);
        h.insert(self.n,self.n+1);
        h
    }
    fn contract(&self,m:usize)->Self {
        let a=self.first[2*m];let b=self.first[2*m+1];
        let mut h=Self::new(self.n-1);
        let image=|x| if x==a || x==b {0} else {x+1-usize::from(x>a)-usize::from(x>b)};
        // Add spokes first in cyclic order. This also makes 0 the fixed site.
        let mut spokes=[0;4];
        for (i,v) in [a,b].into_iter().enumerate() {
            let mut k=i;
            for &d in &self.adj[v][..3] {
                if d/2!=m {spokes[k]=image(self.first[d^1]);k+=2;}
            }
        }
        for (i,&u) in spokes.iter().enumerate(){
            assert!(!spokes[..i].contains(&u));
            h.insert(0,u);
        }
        for i in (0..self.half).step_by(2) {
            let u=image(self.first[i]); let v=image(self.first[i+1]);
            if u!=0 && v!=0 {h.insert(u,v);}
        }
        assert_eq!(h.half+2,self.half);
        h
    }
    fn cycles(&self,list:&mut Vec<Ring>) {
        // Anchor each 4- or 5-cycle at its *lowest edge*. Pick the next
        // edge at each end, and test for paths of length 1 or 2 in between.
        list.clear();
        for i in (0..self.half).step_by(2) {
            let u=self.first[i];let v=self.first[i+1];
            let mut out=self.inc[u]^self.inc[v];
            let r0=1u64<<(i/2);
            for &p in &self.adj[u][..3] {
                if p<=i+1 {continue}
                let x=self.first[p^1];
                out^=self.inc[x];
                for &q in &self.adj[v][..3] {
                    if q<=i+1 {continue}
                    let y=self.first[q^1]; assert_ne!(x,y);
                    let leave=out^self.inc[y];
                    let path=r0|(1<<(p/2))|(1<<(q/2));
                    let edge=self.inc[x]&self.inc[y];
                    if edge>r0 {
                        list.push(Ring{rim:path|edge,cut:leave});
                    }
                    for &d in &self.adj[x][..3] {
                        if d<=i+1 || d==(p^1) {continue}
                        let a=self.first[d^1];
                        if a==y {continue}
                        let last=self.inc[a]&self.inc[y];
                        if last>r0 {
                            let rim=path|last|(1<<(d/2));
                            assert_eq!(rim.count_ones(),5);
                            list.push(Ring{rim,cut:leave^self.inc[a]});
                        }
                    }
                }
                out^=self.inc[x];
            }
        }
    }
    fn near(&self,k:usize)->u64 {self.inc[self.first[2*k]] | self.inc[self.first[2*k+1]]}
}
#[derive(Clone,Copy)]
struct Ring {rim:u64,cut:u64}
#[derive(Clone,Copy)]
struct Clash {groups:[u64;3],pass:u64}
fn candidates(g:&Graph, rings:&[Ring],clashes:&mut Vec<Clash>)->[u64;64] {
    // m passing every ordinary test is allowed with any disjoint edge e.
    // Otherwise pivot on the FIRST failed test. The two exceptional edges
    // must both leave one of these cycles, or be in their common part.
    let all=(1u64<<(g.half/2))-1;
    clashes.clear();
    for (i,a) in rings.iter().enumerate() {
        for b in &rings[i+1..] {
            let shared=a.rim&b.rim;
            if shared.count_ones()>=2 {
                let pass=a.cut|b.cut|if shared.count_ones()==2 {shared} else {0};
                clashes.push(Clash{groups:[a.cut,b.cut,shared],pass});
            }
        }
    }
    let mut allow=[0;64];let mut pending=all;
    for (j,c) in clashes.iter().enumerate() {
        let marks=pending&!c.pass;
        if marks==0 {continue}
        pending^=marks;
        for group in c.groups {
            let mut s=group;
            while s!=0 {
                let e=s.trailing_zeros() as usize; s&=s-1;
                let mut t=s&!g.near(e);
                while t!=0 {
                    let f=t.trailing_zeros() as usize;t&=t-1;
                    let pair=(1u64<<e)|(1u64<<f);
                    let mut possible=marks & !pair;
                    for q in &clashes[j+1..] {
                        // Relax the overlap case, irrespective of the remaining size.
                        if q.groups.iter().all(|&group|group&pair!=pair) {
                            possible&=q.pass;
                            if possible==0 {break}
                        }
                    }
                    if possible==0 {continue}
                    for a in rings {
                        let x=a.rim&pair;
                        if x!=0 && x!=pair {
                            possible&=a.cut;
                            if possible==0 {break}
                        }
                    }
                    allow[e]|=possible;
                    allow[f]|=possible;
                }
            }
        }
        if pending==0 {break}
    }
    for (e,val) in allow[..g.half/2].iter_mut().enumerate() {
        *val=(*val|pending)&!g.near(e);
    }
    allow
}

// Sufficient test ONLY: find a proper coloring after deleting two vertices.
// Process a greedy ordering, extending colors from preceding neighbors.
// A new component gets an arbitrary starting permutation. Check each witness.
struct Palette {
    order:[usize;N],
    seen:[u8;N], // number of already processed neighbors
    darts:[[usize;3];N],
    colors:[u8;64],
    budget:i32,
    r:usize,
}
impl Palette {
    fn new(g:&Graph,e:usize)->Self {
        let mut z=Self{order:[0;N],seen:[0;N],darts:[[0;3];N],colors:[0;64],budget:360,r:g.n-2};
        let mut rem=(1u64<<g.n)-1;
        rem-=1<<g.first[2*e]; rem-=1<<g.first[2*e+1];
        let mut touched=0; let mut double=0;
        let mut used=0u64;
        for j in 0..z.r {
            let choices=if rem&double!=0 {rem&double} else if rem&touched!=0 {rem&touched} else {rem};
            let v=63-choices.leading_zeros() as usize;
            rem^=1<<v;
            z.order[j]=v;
            let mut l=0;let mut h=3;
            for &p in &g.adj[v][..3] {
                let i=p/2;
                if (used>>i)&1==1 {z.darts[j][l]=i;l+=1;}
                else {h-=1;z.darts[j][h]=i;used|=1<<i;}
                let next=1<<g.first[p^1];
                double|=touched&next;
                touched|=next;
            }
            z.seen[j]=l as u8;
        }
        z
    }
    fn search(&mut self,mut j:usize)->bool {
        while j<self.r {
            let [a,b,c]=self.darts[j];
            match self.seen[j] {
                3=>if self.colors[a]^self.colors[b]!=self.colors[c] {return false},
                2=>{
                    self.colors[c]=self.colors[a]^self.colors[b];
                    if self.colors[c]==0 {return false}
                }
                1=>{
                    self.budget-=1;
                    if self.budget<0 {return false}
                    let t=self.colors[a]%3+1;
                    self.colors[b]=t;self.colors[c]=t^self.colors[a];
                    if self.search(j+1) {return true}
                    if self.budget<0 {return false}
                    self.colors.swap(b,c);
                }
                _=>{self.colors[a]=1;self.colors[b]=2;self.colors[c]=3;}
            }
            j+=1;
        }
        true
    }
    fn found(g:&Graph,e:usize)->bool {
        let mut q=Self::new(g,e);
        if !q.search(0) {return false}
        let mut done=0u64;
        for &v in &q.order[..q.r] {
            let mut set=0u32;
            for &d in &g.adj[v][..3] {set|=1<<q.colors[d/2];}
            assert_eq!(set,14);
            done|=1<<v;
        }
        assert_eq!(done|(1<<g.first[2*e])|(1<<g.first[2*e+1]),(1<<g.n)-1);
        true
    }
}

#[derive(Clone,Copy,Default)]
struct Eqn {
    mask:u64,
    flip:u64,
}
struct Rotation {
    graph:Graph,
    classes:[Eqn;N],
    length:usize,
    successor:[[usize;D];2],
    next:[usize;D],
    target:usize,
}
impl Rotation {
    fn new(g:&Graph,mark:usize,short:&[Ring])->Option<Self> {
        let mut forced=0u128;
        let bit=1u64<<mark;
        for (i,a) in short.iter().enumerate() {
            assert!(i<128);
            if a.cut&bit!=0 {continue}
            for (j,b) in short[..i].iter().enumerate() {
                if forced&(1<<j)!=0 && (a.rim&b.rim&!bit).count_ones()>1 {return None}
            }
            forced|=1<<i;
        }
        let h=g.contract(mark);
        let mut s=Self{graph:h,classes:[Eqn::default();N],length:0,
            successor:[[0;D];2],next:[NONE;D],target:h.half/2-h.n};
        for v in 0..h.n {
            let count=h.degree[v];
            for j in 0..count {
                let d=h.adj[v][j]^1;
                s.successor[0][d]=h.adj[v][(j+1)%count];
                s.successor[1][d]=h.adj[v][(j+count-1)%count];
            }
        }
        let p=g.first[mark*2];let q=g.first[mark*2+1];
        let image=|x|if x==p || x==q {0} else {x+1-usize::from(x>p)-usize::from(x>q)};
        let mut seen=0;
        while forced!=0 {
            let i=forced.trailing_zeros() as usize;forced&=forced-1;
            let mut walk=short[i].rim;
            let mut last=0;
            let mut boundary=[0usize;5];
            let start=g.first[2*walk.trailing_zeros() as usize];
            let mut v=start;
            while walk!=0 {
                let k=(walk&g.inc[v]).trailing_zeros() as usize;
                walk^=1<<k;
                if k!=mark {boundary[last]=image(v);last+=1;}
                v^=g.first[k*2]^g.first[k*2+1];
            }
            assert_eq!(v,start);
            let mut group=Eqn::default();
            for j in 0..last {
                let a=boundary[(j+last-1)%last];
                let b=boundary[j];
                let c=boundary[(j+1)%last];
                let incoming=h.adj[b][..h.degree[b]].iter().find(|&&d|h.first[d^1]==a).unwrap()^1;
                group.mask|=1<<b;
                if h.first[s.successor[0][incoming]^1]!=c {
                    assert_eq!(h.first[s.successor[1][incoming]^1],c);
                    group.flip|=1<<b;
                }
            }
            let mut k=0;
            while k<s.length {
                let mut other=s.classes[k];
                let overlap=other.mask&group.mask;
                if overlap==0 {k+=1;continue}
                let delta=overlap&(group.flip^other.flip);
                if delta==overlap {other.flip^=other.mask;}
                else if delta!=0 {return None}
                group.mask|=other.mask;
                group.flip|=other.flip;
                s.length-=1;
                s.classes[k]=s.classes[s.length];
            }
            seen|=group.mask;
            s.classes[s.length]=group;s.length+=1;
        }
        for v in 0..h.n {
            if (seen>>v)&1==0 {
                s.classes[s.length]=Eqn{mask:1<<v,flip:0};s.length+=1;
            }
        }
        let mut selected=0u64;
        for j in 0..s.length {
            let mut max=0;let mut best=j;
            for i in j..s.length {
                let mut m=s.classes[i].mask;
                let mut score=if m&1!=0 {5000} else {m.count_ones()};
                while m!=0 {
                    let v=m.trailing_zeros() as usize;m&=m-1;
                    for &d in &h.adj[v][..h.degree[v]] {
                        if (selected>>h.first[d^1])&1!=0 {score+=25;}
                    }
                }
                if score>max {max=score;best=i;}
            }
            s.classes.swap(j,best);
            selected|=s.classes[j].mask;
        }
        Some(s)
    }
    // Retrace all paths starting from scratch. A dart whose tail is
    // unassigned has no predecessor. What remains is a disjoint union of cycles.
    fn valid(&self,done:bool)->bool {
        let mut lab=[0u8;D];
        let mut count=0;
        let mut closed=0;
        let size=self.graph.half;
        for cycles in [false,true] {
            for start in 0..size {
                if lab[start]!=0 || (!cycles && self.next[start^1]!=NONE) {continue}
                count+=1;
                if cycles {
                    closed+=1;
                    if closed>self.target {return false}
                }
                let mut vertices=0u64;
                let mut d=start;
                loop {
                    let v=1u64<<self.graph.first[d];
                    if vertices&v!=0 {return false}
                    vertices|=v;
                    lab[d]=count as u8;
                    d=self.next[d];
                    if d==NONE || d==start {break}
                }
                if vertices.count_ones() as usize>=self.target {return false}
            }
        }
        if count<self.target || (done && count!=self.target) {return false}
        let mut seen=[0u128;D];
        for d in (0..size).step_by(2) {
            let a=usize::from(lab[d]);let b=usize::from(lab[d+1]);
            if a==b || (seen[a]>>b)&1!=0 {return false}
            seen[a]|=1<<b;seen[b]|=1<<a;
        }
        true
    }
    fn set(&mut self,i:usize,t:usize){
        let mut group=self.classes[i].mask;
        while group!=0 {
            let v=group.trailing_zeros() as usize;
            group-=1<<v;
            for &a in &self.graph.adj[v][..self.graph.degree[v]] {
                self.next[a^1]=if t==2 {NONE} else {
                    self.successor[t^((self.classes[i].flip>>v)&1) as usize][a^1]
                };
            }
        }
    }
    fn visit(&mut self,j:usize,nodes:&mut u64)->u64 {
        let mut hits=0;
        for polarity in 0..if j==0 {1} else {2} {
            self.set(j,polarity);*nodes+=1;
            if self.valid(j+1==self.length) {
                hits+=if j+1==self.length {1} else {self.visit(j+1,nodes)};
            }
        }
        self.set(j,2);
        hits
    }
}

fn main() {
    let args:Vec<_>=std::env::args().collect();
    let direct=args.iter().any(|a| a=="--direct");
    let test=args.iter().any(|a| a=="--test");
    let mut rows=0u64; let mut edges=0u64;let mut certificates=0u64;
    let mut marks=0u64;let mut nodes=0u64;let mut hits=0;
    let mut rings=Vec::with_capacity(80); let mut clauses=Vec::with_capacity(80);
    let mut child_rings=Vec::with_capacity(80);
    let mut raw=Vec::new();
    let mut input=io::stdin().lock();
    while input.read_until(10,&mut raw).unwrap()>0 {
        while raw.last().is_some_and(u8::is_ascii_whitespace) {raw.pop();}
        let g=Graph::read(&raw);
        g.cycles(&mut rings);
        rows+=1;
        if direct {
            for m in 0..g.half/2 {
                marks+=1;
                if let Some(mut solver)=Rotation::new(&g,m,&rings) {
                    let n=solver.visit(0,&mut nodes);
                    hits+=n;
                    if n!=0 {println!("{} {} {}",rows,m,n);}
                }
            }
        } else {
            let allowed=candidates(&g,&rings,&mut clauses);
            for (e,&eligible) in allowed[..g.half/2].iter().enumerate() {
                if eligible==0 {continue}
                edges+=1;
                if !test && Palette::found(&g,e) {certificates+=1;continue}
                let [a,b]=[g.first[e*2],g.first[e*2+1]];
                // Deliberately choose the *last* free dart at b. Either dart at
                // a is tried. Swapping both choices only relabels the square.
                let q=*g.adj[b][..3].iter().rev().find(|&&d|d/2!=e).unwrap();
                for &p in &g.adj[a][..3] {
                    if p/2==e {continue}
                    let h=g.doubled(p,q);
                    h.cycles(&mut child_rings);
                    let mut ms=eligible;
                    while ms!=0 {
                        let m=ms.trailing_zeros() as usize;ms&=ms-1;
                        marks+=1;
                        if let Some(mut rot)=Rotation::new(&h,m,&child_rings) {
                            let count=rot.visit(0,&mut nodes);
                            if count>0 {
                                hits+=count;
                                println!("{} {} {} {} {} {}",std::str::from_utf8(&raw).unwrap(), e,p/2,q/2,m,count);
                            }
                        }
                    }
                }
            }
        }
        raw.clear();
    }
    eprintln!("{rows} {edges} {certificates} {marks} {nodes} {hits}");
}
