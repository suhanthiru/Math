//! Search for certificates on rooted decorated triangulations.
//! No unsatisfiability claim. A dash requires a separate coloring.
//! Every returned witness is checked on the *actual* cubic lift in liftcheck.py.
use std::io::{self,BufRead,Write};

const V:usize=64;
const N:usize=2*V;
const NONE:usize=N;
const ROOT:u8=4;
const ODD:u8=1;
const TWIST:u8=2;
struct Model {
    n:usize,
    adj:[[usize;3];N],
    state:[[u8;3];N],
    possible:[u128;N],
    mate:[usize;N],
    fuel:i64,
}
impl Model {
    fn decode(line:&str)->Self {
        let mut data=line.split_ascii_whitespace().map(|x|x.parse::<usize>().unwrap());
        let n=data.next().unwrap();
        let f=data.next().unwrap();
        let p=data.next().unwrap();
        let fv=data.next().unwrap();
        let t=2*n-4;
        let mut s=Self{n:t,adj:[[NONE;3];N],state:[[0;3];N],possible:[0;N],mate:[NONE;N],fuel:0};
        let mut delta=[false;V];
        if f==2 {delta[fv]=true}
        let mut length=[[ODD;V];V];
        length[0][1]=ROOT;length[1][0]=ROOT;
        for _ in 0..f {
            let a=data.next().unwrap();let b=data.next().unwrap();
            delta[a]=true;
            length[a][b]=0;length[b][a]=0;
        }
        let mut pos=[[NONE;V];V];
        let mut tri=[[0;3];N];
        for (i,f) in tri[..t].iter_mut().enumerate(){
            *f=std::array::from_fn(|_|data.next().unwrap());
            for j in 0..3 {pos[f[j]][f[(j+1)%3]]=i;}
        }
        assert!(data.next().is_none());
        // Route all parity requests to vertex zero on a spanning tree.
        // Either root endpoint can absorb any leftover bit.
        let mut q=vec![0,1];
        let mut pr=[V;V];
        pr[0]=0;pr[1]=0;
        for i in 0..n {
            let a=q[i];
            for b in (2..n).rev(){
                if pr[b]==V && pos[a][b]!=NONE {q.push(b);pr[b]=a;}
            }
        }
        for &i in q[2..].iter().rev(){
            if delta[i] {
                let j=pr[i];delta[j]^=true;
                length[i][j]|=TWIST;length[j][i]|=TWIST;
            }
        }
        for (i,f) in tri[..t].iter().enumerate(){
            for j in 0..3 {
                let (a,b)=(f[j],f[(j+1)%3]);
                let k=pos[b][a];
                s.adj[i][j]=k;
                s.state[i][j]=length[a][b];
                if length[a][b]&ODD!=0 {s.possible[i]|=1<<k;}
            }
        }
        assert!(p<n);
        s
    }
    // A closed circuit of the complement with odd expanded length needs
    // to change sheets or include the root. Return immediately on open paths.
    fn permitted(&self,u:usize)->bool{
        let mut v=u;
        let mut prev=NONE;
        let mut flags=0;
        loop {
            let i=(0..3).find(|&j|self.adj[v][j]!=prev && self.adj[v][j]!=self.mate[v]).unwrap();
            flags^=self.state[v][i];
            prev=v;v=self.adj[v][i];
            if self.mate[v]==NONE || flags&ROOT!=0 {return true}
            if v==u {return flags!=ODD}
        }
    }
    fn find(&mut self,rem:u128,seed:usize)->bool {
        if rem==0 {return true}
        self.fuel-=1;
        if self.fuel<0 {return false}
        let shift=if seed==0 {0} else {(seed*5303)%self.n};
        let mut bits=rem.rotate_right(shift as u32);
        let mut best=4;
        let mut choices=0;
        let mut a=NONE;
        while bits!=0 {
            let p=(bits.trailing_zeros() as usize+shift)%128;
            bits&=bits-1;
            let m=rem&self.possible[p];
            let d=m.count_ones();
            if d<best {
                if d==0{return false}
                a=p;best=d;choices=m;
            }
        }
        while choices!=0 {
            let b=if seed==0 {choices.trailing_zeros() as usize} else {
                let q=(seed.wrapping_mul(337)+a*7919+(rem.count_ones() as usize)*233)%self.n;
                let x=choices.rotate_right(q as u32).trailing_zeros() as usize;
                (x+q)%128
            };
            choices^=1<<b;
            self.mate[a]=b;self.mate[b]=a;
            if self.permitted(a) && self.permitted(b) &&
                self.find(rem^((1<<a)|(1<<b)),seed){return true}
            self.mate[a]=NONE;self.mate[b]=NONE;
        }
        false
    }
}
fn main(){
    let mut sink=io::BufWriter::new(io::stdout());
    let mut count=0;
    let mut attempts=0u64;
    let mut miss=0;
    let mut maximum=0;
    for line in io::stdin().lock().lines(){
        let mut s=Model::decode(&line.unwrap());
        let mut found=false;
        let mut total=0;
        for seed in 0..32 {
            s.fuel=4096;
            found=s.find((1u128<<s.n)-1,seed);
            total+=4096-s.fuel;
            if found || s.fuel>=0 {break}
        }
        maximum=maximum.max(total);
        attempts+=total as u64;
        if found {
            // One digit per quotient vertex. Index in the oriented face row.
            for i in 0..s.n {
                let j=s.adj[i].iter().position(|&x| x==s.mate[i]).unwrap();
                sink.write_all(&[b'0'+j as u8]).unwrap();
            }
            sink.write_all(b"\n").unwrap();
        }else{
            writeln!(sink,"-").unwrap();
            miss+=1;
        }
        count+=1;
    }
    eprintln!("{count} {miss} {attempts} {maximum}");
}
