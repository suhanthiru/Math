//! Search for a five-port piece that isolates one pair of equal ports.
//! Input is one short graph6 string per line. Order <= 30; every input
//! should be a simple cubic graph. Port witnesses checked separately.
use std::io::{self,BufRead};

fn bits(mut m:u64)->impl Iterator<Item=usize>{
    std::iter::from_fn(move||if m==0{None}else{
        let i=m.trailing_zeros()as usize;m&=m-1;Some(i)
    })
}
struct Piece{
    inc:[u64;32],ends:Vec<(usize,usize)>,ports:[usize;5],n:usize,
}
impl Piece{
    fn solve(&self,w:[u8;5],hole:usize)->bool{
        let mut a=[0;32];let mut one=0;let mut two=0;
        for i in 0..5{a[self.ports[i]]=w[i];two|=1<<self.ports[i];}
        let mut pending=(1<<self.ends.len())-1;
        if hole<self.ends.len(){
            pending^=1<<hole;
            let (u,v)=self.ends[hole];let mask=(1<<u)|(1<<v);
            one=two&mask;two^=mask;
        }
        self.search(pending,one,two,&mut a)
    }
    fn search(&self,pending:u64,one:u64,two:u64,a:&mut [u8;32])->bool{
        if pending==0{return true}
        let mask=if one>0{one}else{two};
        let e=if mask>0{self.inc[mask.trailing_zeros()as usize]&pending}else{pending};
        let i=e.trailing_zeros()as usize;
        let (u,v)=self.ends[i];let both=(1<<u)|(1<<v);
        let o=(one&!both)|(two&both);
        let t=(two&!both)|(both&!(one|two));
        let lo=if one>0{a[one.trailing_zeros() as usize]}else{1};
        let hi=if one>0{lo}else{3};
        for x in lo..=hi{
            if x==0{continue}
            if one&(1<<u)!=0 && a[u]!=x || one&(1<<v)!=0 && a[v]!=x{continue}
            if two&(1<<u)!=0 && a[u]==x || two&(1<<v)!=0 && a[v]==x{continue}
            a[u]^=x;a[v]^=x;
            if self.search(pending^(1<<i),o,t,a){return true}
            a[u]^=x;a[v]^=x;
        }
        false
    }
    fn robust(&self)->bool{
        let mut adj=[0u64;32];for &(a,b)in &self.ends{adj[a]|=1<<b;adj[b]|=1<<a;}
        let pins:u64=self.ports.iter().map(|&a|1u64<<a).sum();
        for m in 1u64..(1<<self.n)-1{
            let out:u32=bits(m).map(|i|(adj[i]&!m).count_ones()).sum();
            if out<2||m.count_ones()>2&&out+(m&pins).count_ones()<5{return false}
        }
        true
    }
}
fn graph(g:&str,hist:&mut[u64;8])->bool{
    let s=g.as_bytes();let n=(s[0]-63)as usize;
    assert!((8..=30).contains(&n));
    let mut adj=[0u64;32];
    let mut l=0;
    for v in 1..n{for u in 0..v{
        if (s[1+l/6]-63)>>(5-l%6)&1!=0{adj[u]|=1<<v;adj[v]|=1<<u;}
        l+=1;
    }}
    let mut cycles=vec![];
    for u in 0..n{for v in u+1..n{
        let t=adj[u]&adj[v];let pair=(1<<u)|(1<<v);
        if adj[u]>>v&1!=0{
            for w in bits(t){if w>v{cycles.push(pair|(1<<w))}}
        }
        for w in bits(t){for z in bits(t){if w>u&&z>w{cycles.push(pair|(1<<w)|(1<<z))}}}
    }}
    for v in 0..n { for u in bits(adj[v]) { for w in bits(adj[v]^(1<<u)) {
        hist[0]+=1;
        let rm=(1<<u)|(1<<v)|(1<<w);
        if cycles.iter().any(|c|c&rm==0){continue}
        let a=adj[u]&!rm;let b=adj[w]&!rm;let c=adj[v]&!rm;
        if (a|b|c).count_ones()!=5{continue}
        hist[1]+=1;
        let map=|j:usize|j-((rm&((1<<j)-1)).count_ones()as usize);
        let mut pins=[0;5];
        for (k,i)in bits(a).chain(bits(b)).chain(bits(c)).enumerate(){pins[k]=map(i);}
        let mut p=Piece{inc:[0;32],ends:vec![],ports:pins,n:n-3};
        for i in bits(((1<<n)-1)^rm){for j in bits(adj[i]&!rm){
            if j<=i{continue}
            let x=map(i);let y=map(j);let m=1u64<<p.ends.len();
            p.inc[x]|=m;p.inc[y]|=m;p.ends.push((x,y));
        }}
        let mut ok=true;
        for i in 0..2{
            for j in i+1..5{
                let mut s=[1;5];s[i]=2;s[j]=3;
                if p.solve(s,100){ok=false;break}
            }
            if !ok{break}
        }
        if !ok{continue}
        hist[2]+=1;
        let good=[[1,1,1,2,3],[1,1,2,1,3],[1,1,2,3,1]];
        if !good.iter().all(|&z|p.solve(z,100)){continue}
        hist[3]+=1;
        if std::env::args().nth(1).as_deref()==Some("--all-growth"){
            let mut data=p.ports.to_vec();
            for &(a,b) in &p.ends{data.extend([a,b])}
            if grow(&data){
                println!("from graph {} at {:?} with pins {:?} and edges {:?}",g,[u,v,w],pins,p.ends);
                return true
            }
            continue
        }
        let bad:Vec<_>=(0..p.ends.len()).filter(|&i|!good.iter().any(|&z|p.solve(z,i))).collect();
        if bad.len()>2{continue}
        if bad.is_empty(){hist[4]+=1;}
        if !p.robust(){continue}
        hist[5+bad.len()]+=1;
        println!("found {} {:?} {:?} {:?} {:?}",g,[u,v,w],pins,p.ends,bad);
        if bad.is_empty(){return true}
    }}}
    false
}
fn grow(data:&[usize])->bool{
    let (pins,tail)=data.split_at(5);
    let edges:Vec<_>=tail.chunks_exact(2).map(|v|(v[0],v[1])).collect();
    let n=(2*edges.len()+5)/3;
    let m=edges.len();
    for i in 0..m+5{for j in 0..i{
        let mut p=Piece{inc:[0;32],ends:edges.clone(),ports:pins.try_into().unwrap(),n:n+2};
        for (e,v) in [(i,n),(j,n+1)]{
            if e<m{
                let (x,y)=p.ends[e];p.ends[e]=(x,v);p.ends.push((y,v));
            }else{
                p.ends.push((p.ports[e-m],v));p.ports[e-m]=v;
            }
        }
        p.ends.push((n,n+1));
        let mut adj=[0u64;32];
        for (k,&(x,y))in p.ends.iter().enumerate(){
            adj[x]|=1<<y;adj[y]|=1<<x;
            p.inc[x]|=1<<k;p.inc[y]|=1<<k;
        }
        if adj[n]&adj[n+1]!=0|| bits(adj[n]&!(1<<(n+1))).any(|x|adj[x]&adj[n+1]&!(1<<n)!=0){continue}
        let mut ok=true;
        for r in 0..2{for s in r+1..5{
            let mut w=[1;5];w[r]=2;w[s]=3;
            if p.solve(w,99){ok=false;break}
        }if !ok{break}}
        if !ok{continue}
        let good=[[1,1,1,2,3],[1,1,2,1,3],[1,1,2,3,1]];
        if !good.iter().all(|&z|p.solve(z,99)){continue}
        if !(0..p.ends.len()).all(|k|good.iter().any(|&z|p.solve(z,k))){continue}
        if !p.robust(){continue}
        println!("extended at {} {} gives {:?} {:?}",i,j,p.ports,p.ends);
        return true
    }}
    false
}
fn main(){
    if std::env::args().nth(1).as_deref()==Some("--grow"){
        for (i,line)in io::stdin().lock().lines().enumerate(){
            let a:Vec<_>=line.unwrap().split_whitespace().map(|x|x.parse::<usize>().unwrap()).collect();
            if grow(&a){eprintln!("seed index {}",i);return}
        }
        eprintln!("no extension");return
    }
    let mut h=[0;8];
    let mut last=0;
    for (i,g)in io::stdin().lock().lines().enumerate(){
        let g=g.unwrap();
        let n=g.as_bytes()[0]-63;
        if last!=n{
            last=n;eprintln!("starting {} at row {} counts {:?}",n,i,h);
        }
        if graph(&g,&mut h){break}
    }
    eprintln!("counts {:?}",h);
}
