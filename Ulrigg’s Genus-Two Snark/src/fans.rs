//! Second sphere generator. Start with both complete stars at the root edge.
//! Fan recursion uses only the total remaining curvature, followed by a
//! backward correction of the degrees for the marked edges.
use std::io::{self, Write};
const EVEN:bool=cfg!(even_cap);
const M:usize=65; // indices 0..63 are the vertices, 64 is a size
type Triangle=[usize;3];
struct Builder {
    adj:[u64;M],
    used:[u8;M],
    faces:Vec<Triangle>,
    disks:Vec<Vec<usize>>,
    max:usize,
    leaves:[u64;M],
    valid:[[u64;2];M],
    calls:u64,
    sink:io::BufWriter<io::Stdout>,
}

#[derive(Clone,Copy)]
struct Budget {positive:i8,negative:i8}

impl Builder {
    fn val(&self,i:usize)->usize{self.adj[i].count_ones() as usize}
    fn add(&mut self,u:usize,v:usize){
        self.adj[u]|=1<<v;self.adj[v]|=1<<u;
    }
    fn triangle(&mut self,a:usize,b:usize,c:usize){
        for v in [a,b,c]{self.used[v]+=1;}
        self.faces.push([a,b,c]);
    }
    fn charge(&self,v:usize,b:&mut Budget)->bool{
        let d=self.val(v);
        if d>7 || EVEN && d>6{return false}
        if self.used[v] as usize==d{
            if d<3{return false}
            let deficit=(if EVEN {match v {0=>3,1=>5,_=>6}}
                         else if v<2 {4} else {6})-d as i8;
            b.positive-=deficit.max(0);b.negative+=deficit.min(0);
        }
        b.positive>=0 && b.negative>=0
    }
    fn roots(&mut self){
        if EVEN {
            for n in 4..=6.min(self.max) {
                self.adj.fill(0);self.used.fill(0);self.faces.clear();self.disks.clear();
                self.triangle(0,1,2);self.triangle(1,0,3);self.triangle(0,2,3);
                let rim:Vec<_>=std::iter::once(3).chain(4..n).chain([2]).collect();
                for w in rim.windows(2){self.triangle(1,w[0],w[1]);}
                if n>4 {self.disks.push(rim.into_iter().rev().collect());}
                for i in 0..self.faces.len(){
                    let [u,v,w]=self.faces[i];
                    self.add(u,v);self.add(v,w);self.add(w,u);
                }
                let mut q=Budget{positive:8,negative:0};
                if (0..n).all(|v|self.charge(v,&mut q)){self.visit(n,q);}
            }
            return
        }
        // a,b are the additional neighbors of the endpoints, if any.
        // Zero is a sentinel. Both stars already include vertices 2,3.
        for (a,b) in [(0,0),(4,0),(0,4),(4,4),(4,5)]{
            self.adj.fill(0);self.used.fill(0);self.faces.clear();self.disks.clear();
            let n=4.max(a+1).max(b+1);
            if n>self.max{continue}
            self.triangle(0,1,2);self.triangle(1,0,3);
            if a==0{self.triangle(0,2,3)}
            else {self.triangle(0,2,a);self.triangle(0,a,3);}
            if b==0{self.triangle(1,3,2)}
            else {self.triangle(1,3,b);self.triangle(1,b,2);}
            for i in 0..self.faces.len(){
                let [u,v,w]=self.faces[i];
                self.add(u,v);self.add(v,w);self.add(w,u);
            }
            if a!=b {
                self.disks.push([2,b,3,a].into_iter().filter(|&v|v!=0).collect());
            }
            let mut q=Budget{positive:9,negative:1};
            if (0..n).all(|v|self.charge(v,&mut q)){self.visit(n,q);}
        }
    }
    fn visit(&mut self,n:usize,b:Budget){
        self.calls+=1;
        let Some(poly)=self.disks.pop() else{
            self.leaves[n]+=1;
            self.decorate(n);
            return
        };
        let len=poly.len();
        let start=(0..len).max_by_key(|&j|{
            let v=poly[j];
            (self.val(v),self.used[v],self.val(poly[(j+1)%len]))
        }).unwrap();
        let mut rim=[0;M];
        rim[..len-start].copy_from_slice(&poly[start..]);
        rim[len-start..len].copy_from_slice(&poly[..start]);
        // The new fan starts along rim[0] -> rim[1] and ends on
        // rim[len-1] -> rim[0]. 'path' records the successive neighbors.
        let mut path=[rim[1];8];
        self.fan(n,b,&rim[..len],1,&mut path,1);
        self.disks.push(poly);
    }
    fn fan(&mut self,n:usize,b:Budget,rim:&[usize],last:usize,path:&mut [usize;8],h:usize){
        let v=rim[0];let u=path[h-1];
        let l=rim.len();
        // Choose the next old boundary vertex, in order, or a new one.
        for j in last+1..=l {
            let fresh=j==l;
            let end=j+1==l;
            if fresh && n==self.max {continue}
            if !end && self.val(v)>=7 {continue}
            let w=if fresh {n} else {rim[j]};
            if !end && self.adj[v]>>w&1!=0 {continue}
            let boundary=!fresh && j==last+1 && u==rim[last];
            if !boundary && self.adj[u]>>w&1!=0 {continue}
            if !boundary && self.val(u)==7 {continue}
            if self.val(w)+usize::from(!end)+usize::from(!boundary)>7 {continue}
            let saved=(self.adj[v],self.adj[u],self.adj[w]);
            if !end {self.add(v,w);}
            if !boundary {self.add(u,w);}
            self.triangle(v,u,w);
            path[h]=w;
            if end{
                let mut rem=b;
                if self.charge(v,&mut rem) && path[..=h].iter().all(|&x|self.charge(x,&mut rem)){
                    let limit=self.disks.len();
                    let (mut old,mut idx)=(1,0);
                    for k in 1..=h {
                        if let Some(gap)=rim[old+1..].iter().position(|&a|a==path[k]){
                            let at=old+1+gap;
                            if at-old+k-idx>2 {
                                let mut piece=rim[old..=at].to_vec();
                                piece.extend(path[idx+1..k].iter().rev().copied());
                                self.disks.push(piece);
                            }
                            old=at;idx=k;
                        }
                    }
                    debug_assert_eq!(old,l-1);
                    self.visit(n,rem);
                    self.disks.truncate(limit);
                }
            }else{
                self.fan(n+fresh as usize,b,rim,if fresh {last} else {j},path,h+1);
            }
            self.faces.pop();
            for x in [v,u,w]{self.used[x]-=1;}
            (self.adj[v],self.adj[u],self.adj[w])=saved;
        }
    }
    fn decorate(&mut self,n:usize){
        debug_assert_eq!(self.faces.len(),2*n-4);
        if EVEN {
            let mut d=[0i8;M];
            for i in 0..n {
                d[i]=match i {0=>3,1=>5,_=>6}-self.used[i] as i8;
            }
            // Subtract the two arrows first, then infer the fixed vertex.
            for a in 1..n {
                if d[a]<2 {continue}
                for b in 1..a {
                    if d[b]<2 {continue}
                    for x in 0..n {
                        if d[x]==0 || (self.adj[a]>>x&1==0 && !(a==x&&a>=2)){continue}
                        for y in 0..n {
                            if d[y]==0 || (self.adj[b]>>y&1==0 && !(b==y&&b>=2)) || (a==y&&b==x){continue}
                            let mut c=d;
                            c[a]-=2;c[b]-=2;c[x]-=1;c[y]-=1;
                            if let Some(q)=(2..n).find(|&i| c[i]==2 && ![a,b,x,y].contains(&i)){
                                c[q]=0;
                                if c[..n].iter().any(|&v|v!=0){continue}
                                self.valid[n][0]+=1;
                                write!(self.sink,"{n} 2 0 {q} {a} {x} {b} {y}").unwrap();
                                for &[i,j,k] in &self.faces {write!(self.sink," {i} {j} {k}").unwrap();}
                                writeln!(self.sink).unwrap();
                            }
                        }
                    }
                }
            }
            return
        }
        let mut q=[0i8;M];
        let mut tails=0;
        let mut negative=false;
        for v in 0..n {
            q[v]=(if v<2{4}else{6})-self.used[v] as i8;
            if q[v]<0 {negative=true}
            if v>=2 && q[v]>=1 {tails|=1u64<<v;}
        }
        self.mark(n,q,negative,tails,0,[(0,0);3]);
    }
    fn mark(&mut self,n:usize,q:[i8;M],negative:bool,mut tails:u64,done:usize,mut arrows:[(usize,usize);3]){
        // Choose tails in *decreasing* order. At completion the residual
        // charges must be one -1, all zeros, and if f=2 one untouched 3.
        if done>=2 && negative {
            let fixed=(2..n).find(|&v|q[v]==3);
            if (done==2)==fixed.is_some(){
                let p=(2..n).find(|&v|q[v]==-1).unwrap();
                debug_assert!((0..n).all(|v|q[v]==0||v==p||Some(v)==fixed));
                self.valid[n][done-2]+=1;
                write!(self.sink,"{} {} {} {}",n,done,p,fixed.unwrap_or(0)).unwrap();
                for &(a,b) in &arrows[..done]{write!(self.sink," {a} {b}").unwrap();}
                for &[a,b,c] in &self.faces {write!(self.sink," {a} {b} {c}").unwrap();}
                writeln!(self.sink).unwrap();
            }
        }
        if done==3{return}
        while tails!=0{
            let x=63-tails.leading_zeros() as usize;
            tails^=1<<x;
            if q[x]<1 || negative && q[x]<2 {continue}
            let minus=negative||q[x]==1;
            let mut near=self.adj[x];
            while near!=0 {
                let y=near.trailing_zeros() as usize;
                near^=1<<y;
                if q[y]<0 || (q[y]==0 && (y<2||minus)) || arrows[..done].contains(&(y,x)){continue}
                let mut r=q;
                r[x]-=2;r[y]-=1;
                arrows[done]=(x,y);
                self.mark(n,r,minus||q[y]==0,tails,done+1,arrows);
            }
        }
    }
}

fn main(){
    let max=std::env::args().nth(1).unwrap().parse::<usize>().unwrap();
    assert!(max<M && max>=4);
    let mut g=Builder{adj:[0;M],used:[0;M],faces:Vec::with_capacity(M*2),disks:Vec::new(),
         max,leaves:[0;M],valid:[[0;2];M],calls:0,sink:io::BufWriter::new(io::stdout())};
    g.roots();
    for n in 4..=max {eprintln!("{n} {} {} {}",g.leaves[n],g.valid[n][0],g.valid[n][1]);}
    eprintln!("calls {}",g.calls);
}
