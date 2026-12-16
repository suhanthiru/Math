//! Cover girth-four descendants of cubic parents by doubling each edge.
//! Pass raw graph6 parents to stdin. Retained rows record parent, e, p, q,
//! and the surviving edge mask in PARENT graph6 order. Multiplicity intentional.
use std::io::{self,BufRead,Write};
#[allow(dead_code)]
#[path="paths.rs"]
mod paths;
const N:usize=42;
fn low(x:u64)->u64 {x&x.wrapping_neg()}
struct Parent {
    n:usize,m:usize,
    vertices:[u64;N], // adjacent vertices
    incident:[u64;N], // incident edges
    edges:[(usize,usize);64],
}
impl Parent {
    // A success is a concrete coloring of the parent minus two adjacent
    // vertices. Failure, including exhaustion of fuel, proves nothing.
    fn extend(&self, target:u64, mut todo:u64,mut one:u64,mut two:u64,
              mut color:[u8;64],fuel:&mut u32)->bool {
        while todo!=0 {
            let choose=if two&todo!=0 {two&todo} else if one&todo!=0 {one&todo} else {todo};
            let v=choose.trailing_zeros() as usize;
            todo^=1<<v;
            let nb=self.vertices[v]&todo;
            two|=one&nb; one|=nb;
            let mut es=self.incident[v];
            let mut free=0u64;
            let mut available=7u8;
            while es!=0 {
                let id=es.trailing_zeros() as usize;
                es&=es-1;
                let c=color[id];
                if c==0 {free|=1<<id;}
                else if c&available==0 {return false}
                else {available^=c;}
            }
            if free.count_ones()==2 {
                if *fuel==0 {return false}
                *fuel-=1;
                let i=free.trailing_zeros() as usize;
                let j=63-free.leading_zeros() as usize;
                let x=available&available.wrapping_neg();
                color[i]=x; color[j]=available^x;
                if self.extend(target,todo,one,two,color,fuel) {return true}
                if *fuel==0 {return false}
                color[i]=available^x; color[j]=x;
            } else {
                while free!=0 {
                    let i=free.trailing_zeros() as usize;free&=free-1;
                    color[i]=available&available.wrapping_neg();
                    available^=color[i];
                }
            }
        }
        // Independently check the successful edge assignment at EVERY old vertex.
        for v in 0..self.n {
            if target&(1<<v)==0 {continue}
            let mut es=self.incident[v];
            let mut used=0u8;
            while es!=0 {
                let c=color[es.trailing_zeros() as usize];
                assert!(matches!(c,1|2|4) && used&c==0);
                used|=c;
                es&=es-1;
            }
            assert_eq!(used,7);
        }
        true
    }
    fn read(bytes:&[u8])->Self{
        let n=usize::from(bytes[0]-63);
        let mut g=Self{n,m:0,vertices:[0;N],incident:[0;N],edges:[(0,0);64]};
        assert!(n<=40 && bytes.len()==1+(n*(n-1)/2).div_ceil(6));
        let (mut u,mut v)=(0,1);
        for c in &bytes[1..] {
            let mut word=*c-63;
            let mut left=6;
            while word>0 {
                let skip=(word.leading_zeros() as usize)-(8-left);
                u+=skip; left-=skip+1;
                while u>=v {u-=v;v+=1;}
                assert!(v<n);
                let mask=1u64<<g.m;
                g.incident[u]|=mask;g.incident[v]|=mask;
                g.vertices[u]|=1<<v;g.vertices[v]|=1<<u;
                g.edges[g.m]=(u,v);g.m+=1;
                u+=1;
                word&=!(1<<left);
            }
            u+=left;
        }
        assert!(g.incident[..n].iter().all(|a|a.count_ones()==3));
        g
    }
    fn cycles(&self, z:&mut Vec<(u64,u64)>) {
        z.clear();
        for i in 0..self.n {
            let later=(!1u64)<<i;
            let mut first=self.vertices[i]&later;
            while first!=0 {
                let j=first.trailing_zeros() as usize;first&=first-1;
                let mut other=first;
                while other!=0 {
                    let k=other.trailing_zeros() as usize;other&=other-1;
                    assert!(self.vertices[j]&(1<<k)==0);
                    let mut a=self.vertices[j]&later;
                    let b=self.vertices[k]&later;
                    let cut3=self.incident[i]^self.incident[j]^self.incident[k];
                    let all3=self.incident[i]|self.incident[j]|self.incident[k];
                    while a!=0 {
                        let h=a.trailing_zeros() as usize;a&=a-1;
                        let mut options=(self.vertices[h]|(1<<h))&b;
                        while options!=0 {
                            let l=options.trailing_zeros() as usize;
                            options&=options-1;
                            let last=self.incident[h]|self.incident[l];
                            let cut=cut3^(if h==l {self.incident[h]} else {self.incident[h]^self.incident[l]});
                            z.push(((all3|last)&!cut, cut));
                        }
                    }
                }
            }
        }
    }
}

// If the shrunken dual has one duplicate, its two primal edges must be
// the central edge e and some g. Rules still necessary for this case.
fn restrict(cycles:&[(u64,u64)], e:u64, mut marks:u64, domain:u64)->u64 {
    let mut conflict=false;
    // In particular, a forced cycle containing e MUST contain g too.
    // For untouched conflicts an exceptional edge must be a break or lie in the overlap.
    for (i,&(t,c)) in cycles.iter().enumerate(){
        for &(s,d) in &cycles[..i] {
            let ov=t&s;
            let size=ov.count_ones();
            if size<2 {continue}
            conflict=true;
            if e&(c|d|ov)==0 {
                marks&=pass(c,d,ov);
                if marks==0 {return 0}
            }
        }
    }
    if !conflict {return marks}
    let mut keep=0;
    while marks!=0 {
        let m=low(marks); marks^=m;
        let mut choices=domain&!m;
        for (i,&(t,c)) in cycles.iter().enumerate() {
            if m&c!=0 {continue}
            if t&e!=0 {choices&=t;} else {choices&=!t;}
            if choices==0 {break}
            for &(s,d) in &cycles[..i] {
                if m&d!=0 {continue}
                let common=t&s&!m;
                if common.count_ones()<2 {continue}
                let mut allow=0;
                if c&e!=0 {allow|=c;}
                if d&e!=0 {allow|=d;}
                if common&e!=0 && common.count_ones()==2 {allow|=common;}
                choices&=allow;
                if choices==0 {break}
            }
            if choices==0 {break}
        }
        if choices!=0 {keep|=m;}
    }
    keep
}

#[derive(Default)]
struct Stats { graphs:u64, ops:u64, invalid:u64, coarse:u64, retained:u64, marks:u64, written:u64, nodes:u64, eligible:u64 }
struct State {
    cycles:Vec<(u64,u64)>,
    conflicts:Vec<(u64,u64)>,
    after:Vec<(u64,u64)>,
    stats:Stats,
    output_only:bool,
}
fn pass(c:u64, d:u64, shared:u64)->u64 {
    (c|d) | (if shared.count_ones()==2 {shared} else {0})
}
impl State {
    fn run(&mut self,s:&[u8], output:&mut impl Write) {
        let g=Parent::read(s);
        self.stats.graphs+=1;
        self.stats.ops+=2*g.m as u64;
        let all=(1u64<<g.m)-1;
        g.cycles(&mut self.cycles);
        self.conflicts.clear();
        for (i,&(a,c)) in self.cycles.iter().enumerate(){
            for &(b,d) in &self.cycles[..i] {
                let shared=a&b;
                if shared.count_ones()>=2 {
                    self.conflicts.push((a|b,pass(c,d,shared)));
                }
            }
        }
        let a=1<<g.m;let b=a<<1;let r=b<<1;
        for idx in 0..g.m {
            let (u,v)=g.edges[idx];
            let e=1<<idx;
            let p=low(g.incident[u]^e);
            let qs=g.incident[v]^e;
            let possible=all&!(g.incident[u]|g.incident[v]);
            let possible=restrict(&self.cycles,e,possible,possible);
            if possible==0 {continue}
            self.stats.eligible+=1;
            let mask=((1<<g.n)-1)^(1<<u)^(1<<v);
            if g.extend(mask,mask,0,0,[0;64],&mut 500) {
                self.stats.invalid+=1;
                continue
            }
            for q in [low(qs),qs^low(qs)] {
                let mut mask=possible;
                let affected=p|q;
                for &(cycle_edges,allowed) in &self.conflicts {
                    if affected&cycle_edges==0 {mask&=allowed;}
                    if mask==0 {break}
                }
                if mask==0 {continue}
                self.stats.coarse+=1;
                let square=e|a|b|r;
                self.after.clear();
                self.after.push((square,0));
                for &(t,c) in &self.cycles {
                    match t&affected {
                        0 => self.after.push((t,c)),
                        both if both==affected => {
                            assert!(t&e!=0);
                            self.after.push((t^e^r,c));
                        },
                        one if t.count_ones()==4 => {
                            let ext=t | if one==p {a} else {b};
                            self.after.push((ext,c));
                            if t&e!=0 {self.after.push((ext^square,c));}
                        },
                        _=>{}
                    }
                }
                'filter: for (i,&(t,c)) in self.after.iter().enumerate(){
                    for &(s,d) in &self.after[..i] {
                        let overlap=t&s;
                        if overlap.count_ones()>=2 {
                            mask&=pass(c,d,overlap);
                            if mask==0 {break 'filter}
                        }
                    }
                }
                if mask==0 {continue}
                self.stats.retained+=1;
                self.stats.marks+=u64::from(mask.count_ones());
                let mut hits=0;
                if self.output_only {hits=mask;}
                else {
                    let i=p.trailing_zeros() as usize;
                    let j=q.trailing_zeros() as usize;
                    let x=g.n;
                    let y=x+1;
                    let mut child=g.edges;
                    child[i]=(x,child[i].0+child[i].1-u);
                    child[j]=(y,child[j].0+child[j].1-v);
                    child[g.m]=(x,u); child[g.m+1]=(y,v); child[g.m+2]=(x,y);
                    let mut left=mask;
                    while left!=0 {
                        let k=left.trailing_zeros() as usize;
                        left&=left-1;
                        let (a,b)=child[k];
                        let (nodes,c)=paths::contraction(g.n+2,&child[..g.m+3],a,b,true);
                        self.stats.nodes+=nodes;
                        if c!=0 {hits|=1u64<<k;}
                    }
                }
                if hits!=0 {
                    self.stats.written+=1;
                    writeln!(output,"{} {} {} {} {:x}",std::str::from_utf8(s).unwrap(),
                        idx,p.trailing_zeros(),q.trailing_zeros(),hits).unwrap();
                }
            }
        }
    }
}
fn main(){
    let mut worker=State{cycles:Vec::new(),conflicts:Vec::new(),after:Vec::new(),stats:Stats::default(),
        output_only:std::env::args().any(|a|a=="--candidates")};
    let mut out=io::BufWriter::new(io::stdout().lock());
    let mut raw=Vec::new();
    let mut inp=io::stdin().lock();
    loop {
        raw.clear();
        if inp.read_until(10,&mut raw).unwrap()==0 {break}
        while raw.last()==Some(&10)||raw.last()==Some(&13) {raw.pop();}
        worker.run(&raw,&mut out);
    }
    out.flush().unwrap();
    let t=worker.stats;
    eprintln!("{} {} {} {} {} {} {} {} {}",t.graphs,t.ops,t.eligible,t.invalid,t.coarse,t.retained,t.marks,t.nodes,t.written);
}
