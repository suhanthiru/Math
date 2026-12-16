//! Direct orientable rotation search. Compile with rustc --edition 2021 -O.
//! No packages or foreign code. Vertices and graph6 edge indices start at zero.
use std::io::{self, BufRead};
use std::fmt::Write as _;
use std::collections::BTreeMap;

const N:usize = 42;
const D:usize = N*4;
const NIL:usize = usize::MAX;

#[derive(Clone)]
struct Graph {
    n: usize, m: usize,
    adj: [[usize;4];N],
    deg: [usize;N],
    ed: [(usize,usize);64],
}
impl Graph {
    fn new(n:usize)->Self {
        assert!(n<=N);
        Self{n,m:0,adj:[[NIL;4];N],deg:[0;N],ed:[(NIL,NIL);64]}
    }
    fn link(&mut self,u:usize,v:usize){
        assert!(u!=v && u<self.n && v<self.n && !self.adj[u].contains(&v));
        self.adj[u][self.deg[u]]=v; self.deg[u]+=1;
        self.adj[v][self.deg[v]]=u; self.deg[v]+=1;
        self.ed[self.m]=(u,v); self.m+=1;
    }
    fn graph6(b:&[u8])->Self {
        let n=(b[0]-63) as usize;
        let mut g=Self::new(n);
        assert_eq!(b.len(),1+(n*(n-1)/2).div_ceil(6));
        let mut p=0;
        for y in 0..n {
            for x in 0..y {
                if ((b[1+p/6]-63) & (32>>(p%6)))!=0 { g.link(x,y); }
                p+=1;
            }
        }
        assert!(g.deg[..n].iter().all(|&d| d==3));
        g
    }
    fn independent(&self, i:usize, j:usize) -> bool {
        let (a,b)=self.ed[i]; let (x,y)=self.ed[j];
        x!=a && x!=b && y!=a && y!=b
    }
    // Put all marked sites first. Order 0 is alternating. 1 and 2 are the two adjacent pairings.
    fn modify(&self, marks:&[usize], arm:bool, order:usize)->Option<Graph> {
        let k=if arm {1} else {marks.len()};
        let mut image=[NIL;N];
        if !arm {
            for (i,&m) in marks.iter().enumerate() {
                let (u,v)=self.ed[m]; image[u]=i; image[v]=i;
            }
        }
        let mut n=k;
        for a in &mut image[..self.n] {if *a==NIL { *a=n; n+=1; }}
        let mut h=Graph::new(n);
        for j in 0..self.m {
            let (u,v)=self.ed[j];
            let (x,y)=(image[u],image[v]);
            if arm && marks.contains(&j) {
                h.link(0,x); h.link(0,y);
            } else if x!=y {
                if h.adj[x].contains(&y) {return None}
                h.link(x,y);
            }
        }
        for i in 0..k {
            let mut ends=Vec::new();
            if arm {
                for &m in marks {
                    let (u,v)=self.ed[m]; ends.extend([image[u],image[v]]);
                }
            } else {
                let (x,y)=self.ed[marks[i]];
                for u in [x,y] {
                    for &v in &self.adj[u][..3] {
                        if image[v]!=i {ends.push(image[v]);}
                    }
                }
            }
            let idx=match order {0=>[0,2,1,3],1=>[0,1,2,3],2=>[0,1,3,2],_=>panic!()};
            h.adj[i]=idx.map(|a|ends[a]);
            assert_eq!(h.deg[i],4);
        }
        Some(h)
    }
}

struct Trace<'a> {
    g:&'a Graph,
    rev:[usize;D],  // twin of each dart
    after:[[usize;2];D], // turn at its head, for local signs + and -
    assigned:[usize;N],
    owner:[usize;D],
    target:usize,
    nodes:u64,
    counts:[u64;3], // number of rotations, by number of opposite face contacts at 0
    samples:[Option<String>;3],
}
impl<'a> Trace<'a> {
    fn new(g:&'a Graph,genus:usize)->Self{
        let mut s=Trace{g,rev:[NIL;D],after:[[NIL;2];D],assigned:[NIL;N],owner:[NIL;D],
            target:g.m+2-g.n-2*genus,nodes:0,counts:[0;3],samples:Default::default()};
        for v in 0..g.n {
            for j in 0..g.deg[v] {
                let d=4*v+j;
                let w=g.adj[v][j];
                let m=g.deg[w];
                let i=g.adj[w].iter().position(|&a|a==v).unwrap();
                s.rev[d]=4*w+i;
                s.after[d]=[4*w+(i+1)%m,4*w+(i+m-1)%m];
            }
        }
        s.assigned[0]=0;
        s
    }
    fn complete(&mut self, f:usize, left:usize){
        if f==self.target {
            if left!=0 {return}
            let mut seen=0u64;
            for d in 0..4 {
                for e in 0..4*self.g.n {
                    if self.owner[e]==self.owner[d] && self.owner[self.rev[e]]==self.owner[(d+2)%4] {
                        seen|=1u64<<(d%2);
                    }
                }
            }
            let q=seen.count_ones() as usize;
            self.counts[q]+=1;
            if self.samples[q].is_none(){
                let mut ro=String::new();
                for v in 0..self.g.n {
                    ro.push(if self.assigned[v]==0 {'+'} else {'-'});
                }
                self.samples[q]=Some(ro);
            }
            return
        }
        if left < 3*(self.target-f) {return}
        // Choose a fresh dart with a known tail. Prefer the reverse of a used dart.
        let mut start=NIL;
        'a: for v in 0..self.g.n {
            if self.assigned[v]!=NIL {
                for d in 4*v..4*v+self.g.deg[v] {
                    if self.owner[d]==NIL {
                        start=d;
                        if self.owner[self.rev[d]]!=NIL {break 'a}
                    }
                }
            }
        }
        if start==NIL {return}
        self.follow(start,start, f,left, 0,0);
    }
    // vmask records visited tails, fmask the prior faces bordering this face.
    fn follow(&mut self, first:usize, d:usize, f:usize, left:usize, vmask:u64, fmask:u64) {
        self.nodes+=1;
        if first==d && vmask!=0 {
            if vmask.count_ones()>=3 {self.complete(f+1,left);}
            return
        }
        if self.owner[d]!=NIL || vmask & (1<<(d/4)) !=0 {return}
        // Each edge needs a different opposite face.
        if (vmask.count_ones() as usize)+1>=self.target || left<=3*(self.target-f-1) {return}
        let prev=self.owner[self.rev[d]];
        let mut touched=fmask;
        if prev!=NIL {
            if prev==f || fmask & (1<<prev)!=0 {return}
            touched |= 1<<prev;
        }
        let seen=vmask|(1<<(d/4));
        let w=self.rev[d]/4;
        self.owner[d]=f;
        let a=self.assigned[w];
        if a==NIL {
            for sign in 0..2 {
                self.assigned[w]=sign;
                self.follow(first,self.after[d][sign],f,left-1,seen,touched);
            }
            self.assigned[w]=NIL;
        } else {
            self.follow(first,self.after[d][a],f,left-1,seen,touched);
        }
        self.owner[d]=NIL;
    }
    fn run(&mut self){ self.complete(0,2*self.g.m); }
}

#[derive(Default,Clone,Debug)]
struct Totals { marked:u64, simple:u64, positive:u64, clean:u64, maps:u64, nodes:u64 }
fn check_marks(g:&Graph,marks:&[usize],arm:bool,order:usize,genus:usize,
               sum:&mut Totals, prefix:&str, log:&mut String) {
    sum.marked+=1;
    if let Some(h)=g.modify(marks,arm,order){
        sum.simple+=1;
        let mut s=Trace::new(&h,genus);
        s.run();
        sum.nodes+=s.nodes;
        if s.counts.iter().sum::<u64>()!=0 {
            sum.positive+=1;
            if s.counts[0]>0 {sum.clean+=1;}
            sum.maps+=s.counts.iter().sum::<u64>();
            writeln!(log,"{prefix} {marks:?} order={order} g={genus} contacts={:?} samples={:?}",s.counts,s.samples).unwrap();
        }
    }
}

fn main(){
    let mode=std::env::args().nth(1).expect("arm | centre | planar | full | kept | all");
    let mut aggr:BTreeMap<(usize,usize,usize,usize),Totals>=BTreeMap::new();
    let stdin=io::stdin();
    let mut log=String::new();
    for (line_idx,line) in stdin.lock().lines().enumerate(){
        let line=line.unwrap(); let mut words=line.split_ascii_whitespace();
        let code=words.next().unwrap(); let g=Graph::graph6(code.as_bytes());
        let ident=format!("{} {}",line_idx+1,code);
        let n=if mode=="arm" || mode=="centre" {0} else {g.n};
        let mut test=|marks:&[usize],arm:bool,order:usize,genus:usize|{
            let sum=aggr.entry((n,marks.len(),order,genus)).or_default();
            check_marks(&g,marks,arm,order,genus,sum,&ident,&mut log);
        };
        match mode.as_str(){
            "kept"=>{
                let mask=u64::from_str_radix(words.next().unwrap(),16).unwrap();
                assert!(mask>>g.m==0);
                for i in 0..g.m {if mask & (1<<i)!=0 {test(&[i],false,0,1);}}
            },
            "all" | "full"=>{
                for i in 0..g.m {
                    for o in 0..if mode=="all" {3} else {1} {test(&[i],false,o,1);}
                }
            },
            "arm"=>{
                for i in 0..g.m { for j in i+1..g.m {
                    if g.independent(i,j) {for o in 0..3 {test(&[i,j],true,o,1);}}
                }}
            },
            "centre"|"planar"=>{
                for i in 0..g.m {
                    if mode=="centre" {
                        for genus in 0..2 {test(&[i],false,0,genus);}
                    }
                    for j in i+1..g.m {
                        if !g.independent(i,j) {continue}
                        test(&[i,j],false,0,0);
                        if mode=="planar" {continue}
                        test(&[i,j],false,0,1);
                        if g.n==10 {for l in j+1..g.m {
                            if g.independent(i,l) && g.independent(j,l) {
                                for genus in 0..2 {test(&[i,j,l],false,0,genus);}
                            }
                        }}
                    }
                }
            },
            _=>panic!("unknown mode")
        }
    }
    print!("{}",log);
    for (key,s) in aggr {println!("# {:?} {:?}",key,s);}
}
