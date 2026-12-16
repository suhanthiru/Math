// rustc --edition=2021 -O -C overflow-checks=yes verify.rs
// Consumes only the proof stream, never a list of cases, computed matrices or tables.
mod shapes;
use shapes::{W, R};
use std::{env,fs,time::Instant};
type Adj = [u32;21];
const ORDER:[usize;8]=[3,4,1,6,2,5,0,7];

fn first(v:&mut u32)->usize{
    let p=v.trailing_zeros() as usize;
    *v &= *v-1;
    p
}
fn triangle(g:&Adj,mut red:u32)->bool{
    while red!=0{
        let u=first(&mut red);
        let mut t=g[u]&red;
        while t!=0{
            let v=first(&mut t);
            if g[v]&t!=0{return true}
        }
    }
    false
}
fn independent_four(g:&Adj,mut blue:u32) -> bool {
    while blue.count_ones()>=4{
        let i=first(&mut blue);
        let mut t=blue & !g[i];
        while t.count_ones()>=3{
            let j=first(&mut t);
            let mut c=t & !g[j];
            while c!=0 {
                let u=first(&mut c);
                if c & !g[u]!=0 {return true}
            }
        }
    }
    false
}
fn add(g:&mut Adj,i:usize,m:u32){
    assert!(m<1<<i);
    g[i]=m;
    let mut t=m;
    while t!=0{
        g[first(&mut t)]|=1<<i;
    }
}
fn acceptable(g:&Adj,pos:usize,m:u32)->bool{
    !triangle(g,m) && !independent_four(g,(1<<pos)-1-m)
}
fn lower(total:i64,len:i64)->i64{
    if len==0 {assert_eq!(total,0);return 0}
    let b=total.div_euclid(len);
    let h=total.rem_euclid(len);
    (len-h)*b*b+h*(b+1)*(b+1)
}

// Direct check with common-neighbour counts. A row of the partially
// exposed neighbourhood is completed in three blocks of sizes 21-n,11,11.
fn verify_cut(g:&Adj,n:usize,w:&[i64]){
    let mut blocks=[0i64;3];
    let mut q=0;
    for i in 0..n {
        if w[i]==0 {continue}
        let degree=g[i].count_ones() as i64;
        let unseen=10-degree-i64::from(i>=11);
        // i < 11 lies in D. Otherwise use the degree in the entire
        // ten-set C, which is fixed even for a partial placement.
        let b=match i {
            0..=10=>(g[i]&2047).count_ones() as i64,
            11=>8,
            12=>5,
            _ if ORDER[i-13]>=5=>5,
            _=>6
        };
        assert_eq!(b,(g[i]&2047).count_ones() as i64);
        blocks[0]+=w[i]*unseen;
        blocks[1]+=w[i]*b;
        blocks[2]+=w[i]*(11-b);
        q+=w[i]*w[i]*(22-1-i64::from(i>=11)-degree);
        for j in 0..i {
            let shared=11-i64::from((g[i]>>j)&1);
            let outside=shared-1-i64::from(j>=11)-(g[i]&g[j]).count_ones() as i64;
            q+=2*w[i]*w[j]*outside;
        }
    }
    let floor=lower(blocks[0],21-n as i64)+lower(blocks[1],11)+lower(blocks[2],11);
    assert!(q<floor,"invalid inequality at order {}: {} >= {} for {:?}",n,q,floor,w);
}

struct Replay{
    proof:Vec<u8>,p:usize,
    shapes:u64,starts:u64,visits:[u64;9],leaves:[u64;9],
    rows:[Vec<u32>;2]
}
impl Replay {
    fn next(&mut self)->u8 {
        let x=self.proof[self.p];
        self.p+=1;x
    }
    fn visit(&mut self,g:&Adj,k:usize){
        let n=k+13;
        let mut forced=0u32;
        let mut forbidden=0u32;
        for i in 0..n {
            let need=10-i32::from(i>=11)-g[i].count_ones() as i32;
            if need<0 || need>8-k as i32{return}
            if i<11 {
                if need==0 {forbidden|=1<<i}
                if need==8-k as i32{forced|=1<<i}
            }
        }
        self.visits[k]+=1;
        let width=self.next() as usize;
        if width!=0 {
            assert!((2..=16).contains(&width));
            let mut w=[0i64;21];
            for i in 0..n{
                let mut x=0i64;
                for j in 0..width{
                    let b=i*width+j;
                    let y=(self.proof[self.p+b/8]>>(b%8))&1;
                    x|=i64::from(y)<<j;
                }
                if x & (1<<(width-1))!=0 {x-=1<<width}
                w[i]=x;
            }
            self.p+=(n*width+7)/8;
            if n*width%8!=0{assert_eq!(self.proof[self.p-1]>>(n*width%8),0)}
            verify_cut(g,n,&w[..n]);
            self.leaves[k]+=1;
            return
        }
        assert!(k<8,"unrefuted full neighbourhood");
        let vertex=ORDER[k];
        let mut fixed=if vertex>=5{1u32<<12}else{0};
        for j in 0..k {
            if W[vertex]>>ORDER[j]&1!=0 {fixed|=1<<(j+13)}
        }
        // All red neighbours in D must induce a triangle-free graph.
        if k==0 {
            for a in &mut self.rows {a.clear()}
            for m in 0..2048u32{
                if matches!(m.count_ones(),5|6) && !triangle(g,m){
                    self.rows[(6-m.count_ones()) as usize].push(m);
                }
            }
        }
        let ix=usize::from(vertex>=5);
        for j in 0..self.rows[ix].len(){
            let row=self.rows[ix][j];
            if (row&forced)!=forced || row&forbidden!=0 {continue}
            if k==1 && row<(g[13]&2047) {continue}
            let contacts=fixed|row;
            if acceptable(g,n,contacts){
                let mut child=*g;
                add(&mut child,n,contacts);
                self.visit(&child,k+1);
            }
        }
    }

    fn start(&mut self,h:u32,links:[u32;3]){
        let mut g=[0u32;21];
        for j in 0..8 {g[j]=u32::from(W[j])}
        add(&mut g,8,links[0]);
        add(&mut g,9,links[1]|((h&1)<<8));
        add(&mut g,10,links[2]|((h>>1)<<8));
        let mut ex=0;
        for i in 0..11{
            let d=g[i].count_ones();
            if !(3..=6).contains(&d){return}
            if d==3 || d==6 {ex+=1}
        }
        if ex>1 || independent_four(&g,2047){return}
        for i in 0..11{
            if triangle(&g,g[i]){return}
        }
        self.shapes+=1;
        for i in 11..=12 {
            let nb=if i==11{255}else{(1<<11)|(1<<8)|(1<<9)|224};
            if !acceptable(&g,i,nb){return}
            add(&mut g,i,nb);
        }
        self.starts+=1;
        self.visit(&g,0);
    }

    fn run(&mut self){
        let reflect=|m:u32| (0..8).map(|j|((m>>j)&1)<<R[j]).sum::<u32>();
        let mut candidates=vec![];
        for m in 0..256u32{
            // Every independent triple of Q must be hit.
            let mut good=true;
            for i in 0..8{
                for j in 0..i{
                    if (m>>i|m>>j|u32::from(W[i])>>j)&1!=0{continue}
                    for t in 0..j{
                        if ((m|u32::from(W[i]|W[j]))>>t)&1==0 {good=false}
                    }
                }
            }
            if good {candidates.push(m)}
        }
        for h in 0u32..8 {
            let b=(h>>1)&1;let c=h>>2;
            for &i in &candidates {
                for &j in &candidates {
                    if i>j || (i==j && b>c){continue}
                    for &k in &candidates {
                        if i.count_ones()+j.count_ones()+k.count_ones()+h.count_ones()!=14 {continue}
                        let words=[i,j,k,b,c];
                        let [a0,a1,a2]=[i,j,k].map(reflect);
                        if [a0,a1,a2,b,c]<words || [a1,a0,a2,c,b]<words {continue}
                        self.start(h,[i,j,k]);
                    }
                }
            }
        }
    }
}
fn main(){
    let now=Instant::now();
    shapes::verify();
    let proof=fs::read(env::args().nth(1).expect("pass certificate path")).expect("certificate");
    assert_eq!(&proof[..8],b"SINGLES1");
    let mut r=Replay{proof,p:8,shapes:0,starts:0,visits:[0;9],leaves:[0;9],rows:[vec![],vec![]]};
    r.run();
    assert_eq!(r.p,r.proof.len(),"trailing proof data");
    assert!(r.starts>0 && r.visits[0]>0);
    println!("canonical {} starts {} bytes {}",r.shapes,r.starts,r.p);
    println!("entries {:?}\nrefutations {:?}",r.visits,r.leaves);
    println!("VERIFIED visits {} cuts {} time {:.3}s",r.visits.iter().sum::<u64>(),r.leaves.iter().sum::<u64>(),now.elapsed().as_secs_f64());
}
