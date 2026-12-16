//! Enumerate a necessary condition for a black circuit using its exterior.
//! One byte per position in an intermediate word. Colors are 1,2,3 (XOR).
//! Only lengths up to 14 are intended for this experiment.
use std::collections::HashSet;
use std::io::{self,Write};
type Word = [usize;14];
const R:usize=14;

fn num(x:&Word,n:usize)->usize{
    x[..n].iter().rev().fold(0,|a,c|3*a+c-1)
}
fn orbit(x:&Word,n:usize,cols:[usize;4],mut f:impl FnMut(usize)){
    for off in 0..n {
        let mut u=0;let mut v=0;
        for j in 0..n {
            u=3*u+cols[x[(off+j)%n]]-1;
            v=3*v+cols[x[(off+n-j)%n]]-1;
        }
        f(u);f(v);
    }
}
fn rank(x:&Word,n:usize,idx:&[i32],color:usize)->i32{
    let mut z=[0;R];
    let alpha=if color==1{2}else{1};
    for j in 0..n { z[j]=if x[j]==color {1} else if x[j]==alpha {2} else {3};}
    idx[num(&z,n)]
}
// Fix one member of a pair while generating each perfect matching.
// The first pair flips are included one at a time only if their whole
// subcube avoids forbidden rows and none of these rows is earlier.
struct Search<'a>{
    idx:&'a [i32],start:i32,base:usize,delta:[i32;R],cube:[i32;64],
    cols:&'a mut HashSet<Vec<u32>>,
}
impl Search<'_>{
    fn rec(&mut self,mask:u32,k:usize){
        if mask.count_ones()<=2 {
            let mut out:Vec<_>=self.cube[..k].iter().map(|&v|self.idx[(self.base as i32+v) as usize] as u32).collect();
            out.sort_unstable();self.cols.insert(out);return;
        }
        let a=mask.trailing_zeros();let r=mask^(1<<a);
        let mut bits=r;
        while bits!=0 {
            let b=bits.trailing_zeros();bits&=bits-1;
            let v=self.delta[a as usize]+self.delta[b as usize];
            let mut ok=true;
            for j in 0..k{
                let w=v+self.cube[j];self.cube[k+j]=w;
                if self.idx[(self.base as i32+w)as usize]<self.start{ok=false;break;}
            }
            if ok {self.rec(r^(1<<b),2*k);}
        }
    }
}

fn main()->io::Result<()>{
    let n:usize=std::env::args().nth(1).unwrap_or("14".into()).parse().unwrap();
    assert!((3..=R).contains(&n));
    let size=3usize.pow(n as u32);
    let mut idx=vec![-1;size];let mut words=vec![];
    // Canonical marked states. The two other colors may be interchanged.
    for b in 0..size{
        if idx[b]!=-1{continue;}
        let mut x=[0;R];let mut v=b;let mut c=[0;4];let mut s=0;
        for y in &mut x[..n]{*y=1+v%3;v/=3;c[s]+=1;s^=*y;}
        if s!=0||c.contains(&1){continue;}
        let i=words.len() as i32;
        words.push((x,c.contains(&0)));
        for cols in [[0,1,2,3],[0,1,3,2]]{
            orbit(&x,n,cols,|h|{assert!(idx[h]==-1||idx[h]==i);idx[h]=i;});
        }
    }
    let file=format!("tmp/ring{n}.txt");
    let mut out=io::BufWriter::new(std::fs::File::create(file)?);
    writeln!(out,"{} {n}",words.len())?;
    let mut used=vec![false;words.len()];let mut count=0;let mut good=0;
    for &(x,ext) in &words {
        let js:Vec<_>=(1..=3).map(|c|rank(&x,n,&idx,c) as usize).collect();
        if used[js[0]]{continue;}
        count+=1;if ext{good+=1;}
        for &i in &js{used[i]=true;}
        let y:String=x[..n].iter().map(|&c|(48+c as u8)as char).collect();
        writeln!(out,"x {} {y} {} {} {}",ext as u8,js[0],js[1],js[2])?;
    }
    eprintln!("{count} unmarked, {} marked, {good} extendible",words.len());
    let mut cols=HashSet::new();
    for (i,&(x,_)) in words.iter().enumerate(){
        let mut m=0;let mut d=[0;R];let mut t=1;
        for j in 0..n{
            if x[j]!=1{m|=1<<j;d[j]=t*(5-2*x[j]as i32);}
            t*=3;
        }
        Search{idx:&idx,start:i as i32,base:num(&x,n),delta:d,cube:[0;64],cols:&mut cols}.rec(m,1);
    }
    let mut all:Vec<_>=cols.into_iter().collect();all.sort_unstable();
    eprintln!("{} flip columns",all.len());
    for row in all {
        write!(out,"c")?;
        for a in row{write!(out," {a}")?;}
        writeln!(out)?;
    }
    out.flush()
}
