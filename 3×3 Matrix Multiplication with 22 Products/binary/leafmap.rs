//! Optimal 17-dimensional paired spaces for the two remaining planes.
//! The input is the entire list of optimal projected triples in class 248.
//! Build the first 14 directions and add a top-row coordinate over F_2.
#![allow(dead_code)]
mod space;
include!("fiber_core.rs");
use std::collections::{HashMap,BTreeMap,HashSet};
use std::io::{BufRead,BufReader,BufWriter,Write};
type Row=[Term;14];
type Full=[Term;17];
fn bp(t:usize,v:usize)->usize{(t&1)*v|((t>>1)&1)*(v<<3)|((t>>2)&1)*(v<<6)}
fn res(t:usize,b:usize)->usize{b^bp(t,b>>(3*t.trailing_zeros())&7)}
fn ab(mut a:usize,b:usize)->u64{
    let mut z=0;
    while a!=0{z|=(b as u64)<<(9*a.trailing_zeros());a&=a-1}z
}
fn canonical<const N:usize>(s:&[Term;N],shr:usize)->[u64;N]{
    let mut p=[0u64;54];let mut z=0u64;
    for &[a,b,_]in s{
        let mut v=ab(a>>shr,b);
        while v!=0{
            let i=v.trailing_zeros()as usize;
            if p[i]==0{p[i]=v;z|=1<<i;break}
            v^=p[i]
        }
    }
    assert_eq!(z.count_ones(),N as u32);
    let mut out=[0;N];
    for j in 0..N{
        let k=z.trailing_zeros()as usize;z&=z-1;
        out[j]=p[k];
        for i in 0..j{if out[i]>>k&1!=0{out[i]^=p[k]}}
    }
    out
}
fn simples(s:&Row)->Vec<(usize,usize)>{
    let mut v=vec![];
    let q=s.map(|[a,b,_]|ab(a>>4,b));
    let mut w=0u64;
    for i in 1usize..16384{
        w^=q[i.trailing_zeros()as usize];
        let mut x=w;let mut a=0;let mut b=0;
        while x!=0{
            let j=x.trailing_zeros()as usize/9;
            let c=(x>>(9*j))&511;
            if b!=0&&b!=c{break}
            b=c;a|=16<<j;x^=c<<(9*j)
        }
        if x==0{v.push((a,b as usize))}
    }
    v
}
struct Outer{a:[usize;512],b:[usize;512],c:[usize;512]}
struct Group{
    acts:Vec<Outer>,right:Vec<[usize;512]>,left:Vec<[usize;512]>,
    min:[usize;512],hit:Vec<Vec<usize>>
}
impl Group{
    fn new()->Self{
        let g=gl();
        let inv=g.iter().map(|&x|*g.iter().find(|&&y|mul(x,y)==273).unwrap()).collect::<Vec<_>>();
        let mut acts=vec![];
        // Lower two rows may use a shear fixing e_1.  The first row of
        // the middle transformation must be (1,0,0).
        for h in [273,273^32]{
            assert_eq!(mul(h,h),273);
            for (j,&q)in g.iter().enumerate(){
                if q&7!=1{continue}
                let a=std::array::from_fn(|x|mul(mul(h,x),inv[j])&496);
                let b=std::array::from_fn(|x|mul(q,x));
                let c=std::array::from_fn(|x|mul(x,h));
                for &x in &[1,2,4,8]{assert_eq!(a[x],0)}
                acts.push(Outer{a,b,c})
            }
        }
        assert_eq!(acts.len(),48);
        let right=g.iter().map(|&x|std::array::from_fn(|y|mul(y,x))).collect::<Vec<[usize;512]>>();
        let left=inv.iter().map(|&x|std::array::from_fn(|y|mul(x,y))).collect::<Vec<_>>();
        let min=std::array::from_fn(|j|right.iter().map(|a|a[j]).min().unwrap());
        let hit=(0..512).map(|j|(0..168).filter(|&k|right[k][j]==min[j]).collect()).collect();
        Self{acts,right,left,min,hit}
    }
    fn norm(&self,v:&[(usize,usize)])->(Vec<u32>,(usize,usize)){
        let mut first=vec![];let mut order=vec![];let mut tmp=vec![0;v.len()];
        for (j,o)in self.acts.iter().enumerate(){
            for (a,&(i,_))in tmp.iter_mut().zip(v){*a=o.a[i]}
            tmp.sort_unstable();
            if first.is_empty()||tmp<first{first.clone_from(&tmp);order.clear()}
            if tmp==first{order.push(j)}
        }
        let mut best=vec![];let mut pair=(0,0);
        let mut q=vec![0;v.len()];
        for i in order{
            let o=&self.acts[i];
            let mut bb=[false;168];let mut smallest=512;
            for &(a,b)in v{
                if o.a[a]!=first[0]{continue}
                let x=o.b[b];let t=self.min[x];
                if t<smallest{bb.fill(false);smallest=t}
                if t==smallest{for &j in &self.hit[x]{bb[j]=true}}
            }
            for j in 0..168{
                if !bb[j]{continue}
                for (x,&(a,b))in q.iter_mut().zip(v){*x=((o.a[a]<<9)|self.right[j][o.b[b]])as u32}
                q.sort_unstable();
                if best.is_empty()||q<best{best.clone_from(&q);pair=(i,j)}
            }
        }
        (best,pair)
    }
    fn transform(&self,s:&Row,(i,j):(usize,usize))->Row{
        let o=&self.acts[i];
        let mut d=s.map(|[a,b,c]|[o.a[a],self.right[j][o.b[b]],self.left[j][o.c[c]]]);
        d.sort_unstable();d
    }
}
fn verify14(s:&Row){
    assert!(s.iter().all(|&[a,b,c]|a>0&&a&15==0&&b>0&&b<512&&c>0&&c<512&&c&73==0));
    for j in 4..9{assert_eq!(residual(s,1<<j),0)}
}
fn verify17(s:&Full,t:usize){
    for j in 1..6{
        let mut x=target(8<<j);
        for &[a,b,c]in s{if a>>j&1!=0{x^=atom(b,c)}}
        assert_eq!(x,0)
    }
    let mut x=target(t);
    for &[a,b,c]in s{if a&1!=0{x^=atom(b,c)}}
    assert_eq!(x,0)
}
fn epsilon(s:&Row,t:usize)->Vec<usize>{
    let mut mat=[0u128;81];let mut ker=vec![];
    let mut regular=0;
    for (i,&[_,b,c])in s.iter().enumerate(){
        let x=res(t,b);
        if x==0{continue}
        regular|=1<<i;
        let mut v=atom(x,c)|(1<<(81+i));
        loop{
            let j=v.trailing_zeros()as usize;
            if j>=81{ker.push((v>>81)as usize);break}
            if mat[j]==0{mat[j]=v;break}
            v^=mat[j]
        }
    }
    let mut sh=vec![0];
    for i in 1..=2{
        if i==1&&t&1!=0{continue}
        let u=s.iter().enumerate().fold(0,|x,(j,&[a,_,_])|x|((parity(t&(a>>(3*i))) as usize)<<j))&regular;
        let n=sh.len();for j in 0..n{sh.push(sh[j]^u)}
    }
    let mut a=vec![];
    let vals=span(&ker);
    assert!(sh.iter().all(|x|vals.contains(x)));
    for x in vals{if !sh.iter().any(|&y|x^y<x){a.push(x)}}
    a
}
fn build(s:&Row,t:usize,m:usize)->Full{
    let mut r=[[0;3];17];
    let mut x=0;
    for (j,&[a,b,c])in s.iter().enumerate(){
        let e=m>>j&1;r[j]=[(a>>3)|e,b,c];
        if e!=0{x^=atom(b,c)}
    }
    let h=3*t.trailing_zeros()as usize;
    for j in 0..3{
        let b=bp(t,1<<j);
        let c=(0..9).fold(0,|v,k|v|((((x>>(9*k+h+j))as usize)&1)<<k));
        assert_eq!(c&73,0);r[14+j]=[1,b,c|(1<<(3*j))]
    }
    verify17(&r,t);r
}
fn shear(s:&Full,t:usize,h:usize)->Full{
    assert!(t&1==0||h&1==0);
    let x=(t<<3)*(h&1) | ((h>>1&1)*(t<<6));
    s.map(|[a,b,c]|[a^(parity((a<<3)&x)as usize),b,c^(if h&1!=0{(c&73)<<1}else{0})^(if h&2!=0{(c&73)<<2}else{0})])
}
fn main(){
    let mut a=std::env::args().skip(1);
    let path=a.next().unwrap();let dest=a.next().unwrap();let max=a.next().unwrap().parse::<usize>().unwrap();
    let mut out=BufWriter::new(std::fs::File::create(format!("{}.bin",dest)).unwrap());
    let mut log=std::fs::File::create(format!("{}.work",dest)).unwrap();
    let grp=Group::new();
    let mut raw=HashMap::new();let mut normalized=HashMap::new();
    let mut ordered=HashSet::new();
    let mut seen=HashSet::new();let mut hist=BTreeMap::new();
    let mut n=0;let mut cnt=[0;2];let mut count=[0;2];
    let mut sha=0u64;
    for l in BufReader::new(std::fs::File::open(path).unwrap()).lines().take(max){
        let u=l.unwrap();let mut p=u.split_whitespace();
        let s:Row=std::array::from_fn(|_|std::array::from_fn(|_|p.next().unwrap().parse::<usize>().unwrap()));
        assert!(p.next().is_none());
        verify14(&s);
        let k=canonical(&s,4);
        let tr=*raw.entry(k).or_insert_with(||{
            let (key,act)=grp.norm(&simples(&s));
            let d=grp.transform(&s,act);verify14(&d);
            let id=normalized.len();
            let (_,old)=normalized.entry(key).or_insert((id,canonical(&d,4)));
            assert_eq!(*old,canonical(&d,4));
            act
        });
        let s=grp.transform(&s,tr);
        if ordered.insert(s.map(|[a,b,_]|((a<<9)|b)as u32)){
            for t in 1..8{
                for m in epsilon(&s,t){
                    count[t&1]+=1;
                    let f=build(&s,t,m);
                    let v=canonical(&f,0);
                    if !seen.insert((t,v)){continue}
                    for h in 1..4{
                        if t&1!=0&&h&1!=0{continue}
                        let d=shear(&f,t,h);verify17(&d,t);
                        seen.insert((t,canonical(&d,0)));
                    }
                    cnt[t&1]+=1;
                    *hist.entry((t,m==0)).or_insert(0usize)+=1;
                    for v in std::iter::once(t).chain(f.iter().flatten().copied()){
                        out.write_all(&(v as u16).to_le_bytes()).unwrap();
                        sha=sha.wrapping_mul(0x80181d)^v as u64;
                    }
                }
            }
        }
        n+=1;
        if n%32768==0{
            writeln!(log,"{} {} {} {} {} {} {} {} {:016x}",n,raw.len(),normalized.len(),ordered.len(),count[0],count[1],cnt[0],cnt[1],sha).unwrap()
        }
    }
    out.flush().unwrap();
    writeln!(log,"{} {} {} {} {} {} {} {} {:016x}",n,raw.len(),normalized.len(),ordered.len(),count[0],count[1],cnt[0],cnt[1],sha).unwrap();
    println!("{} {} {} {} {:?} {:?} {:016x} {:?}",n,raw.len(),normalized.len(),ordered.len(),count,cnt,sha,hist)
}
