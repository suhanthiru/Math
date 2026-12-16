// Exact independent evaluation of the moved Gram factors, no external crates.
// rustc --edition=2021 -C opt-level=3 -C overflow-checks=yes rows.rs
use std::fs::File;
use std::io::{Read,BufReader,BufRead,Write,BufWriter};
use std::collections::HashSet;
type I=i128;
const D:I=63_000_000_000_000_000_000;
const S:I=50_000_000;
fn next(a:&mut &[u8])->i32{
    let b=i32::from_le_bytes(a[..4].try_into().unwrap());*a=&a[4..];b
}
fn adjustment(a:&mut &[u8],width:usize)->I{
    if width==4 {return next(a) as I;}
    assert_eq!(width,8);
    let b=i64::from_le_bytes(a[..8].try_into().unwrap());*a=&a[8..];b as I
}
fn choose(n:usize,k:usize)->usize{
    (1..=k).fold(1,|a,i|a*(n+1).saturating_sub(i)/i)
}
fn words(x:usize)->Vec<usize>{
    (0..7).filter(|&i|x>>i&1==1).collect()
}
fn choices(n:usize,k:usize)->Vec<usize>{
    (0usize..1<<n).filter(|i|i.count_ones()==k as u32).collect()
}
fn perms(s:&[usize])->Vec<Vec<usize>>{
    let mut v=vec![vec![]];
    for (i,&x) in s.iter().enumerate(){
        let mut t=vec![];
        for z in v { for r in 0..=i{let mut p=z.clone();p.insert(r,x);t.push(p);} }
        v=t;
    }
    v
}
#[derive(Default)]
struct Pattern{
    // Output bit i comes from a fixed input bit. Group runs with identical shift.
    shift:Vec<(usize,u64)>
}
impl Pattern {
    fn plan(v:&[usize])->Self{
        let mut s=[0u64;64];
        for (h,t) in choices(v.len(),3).into_iter().enumerate(){
            let mut u=words(t);for j in &mut u{*j=v[*j];}u.sort_unstable();
            let bit=u[0]+choose(u[1],2)+choose(u[2],3);
            s[(bit+64-h)%64]|=1u64<<bit;
        }
        Self{shift:s.into_iter().enumerate().filter(|(_,v)| *v!=0).collect()}
    }
    fn decode(&self,h:u64)->usize{
        let mut r=0;
        for &(s,m) in &self.shift {r|=(h&m).rotate_right(s as u32);}
        r as usize
    }
}
struct Table{
    rows:Vec<usize>, columns:Vec<usize>, entries:Vec<I>,
    plans:Vec<(Pattern,Pattern)>
}
fn plans(k:usize)->Vec<(Pattern,Pattern)>{
    let mut p=vec![];
    for r in choices(7,k){
        for a in choices(7,(7-k)/2){
            if a&r!=0{continue;}
            let b=127^r^a;if a>b{continue;}
            p.push((Pattern::plan(&[words(r),words(a)].concat()),
                    Pattern::plan(&[words(r),words(b)].concat())));
        }
    }
    p
}
impl Table{
    fn build(k:usize,blocks:usize,base:&mut &[u8],delta:&mut &[u8],width:usize)->Self{
        let m=(7+k)/2;
        let p=plans(k);
        let den=p.len() as I*S*S;
        assert_eq!(D%den,0);
        let mask=(1<<choose(k,3))-1;
        let nflags=1<<choose(m,3);
        let mut rows=vec![usize::MAX;nflags];
        let mut columns=vec![usize::MAX;nflags];
        let mut entries=vec![];
        let mut classes=HashSet::new();
        let roots=perms(&(0..k).collect::<Vec<_>>());
        let tails=perms(&(k..m).collect::<Vec<_>>());
        for _ in 0..blocks{
            assert_eq!(next(base),k as i32);
            let sigma=next(base) as usize;
            let n=next(base) as usize;
            let d=next(base) as usize;
            let labels:Vec<_>=(0..n).map(|_|next(base) as u64).collect();
            let v:Vec<_>=(0..n*d).map(|_|next(base) as I*1000+adjustment(delta,width)).collect();
            assert!(labels.iter().all(|&h| (h as usize)<nflags&&h as usize&mask==sigma));
            let start=entries.len();
            let mut aut=vec![];
            let mut touched=HashSet::new();
            // A single chosen labelling for each raw root, always used on both flags.
            for q in &roots{
                let raw=Pattern::plan(q).decode(sigma as u64);
                if raw==sigma{aut.push(q);}
                if !touched.insert(raw){continue;}
                assert!(classes.insert(raw));
                for t in &tails{
                    let plan=Pattern::plan(&[q.clone(),t.clone()].concat());
                    for (i,&h) in labels.iter().enumerate(){
                        let j=plan.decode(h);assert_eq!(j&mask,raw);
                        let a=start+n*i;
                        assert!(rows[j]==usize::MAX || (rows[j],columns[j])==(a,i));
                        rows[j]=a;columns[j]=i;
                    }
                }
            }
            let count=aut.len();
            assert_eq!(count*touched.len(),roots.len());
            assert_eq!(D/den%count as I,0);
            let mul=D/den/count as I;
            let mut raw=vec![0;n*n];
            for i in 0..n{
                for j in 0..=i{
                    let mut g=0;
                    for c in 0..d{g+=v[d*i+c]*v[d*j+c];}
                    raw[n*i+j]=g;raw[n*j+i]=g;
                }
            }
            entries.resize(start+n*n,0);
            for q in aut{
                let plan=Pattern::plan(&[q.clone(),(k..m).collect()].concat());
                // columns uses a fixed labelling on sigma. As q ranges through the
                // automorphism group its composition with that labelling does too.
                let perm:Vec<_>=labels.iter().map(|&h|columns[plan.decode(h)]).collect();
                assert!(perm.iter().all(|&j|j<n));
                assert_eq!(perm.iter().collect::<HashSet<_>>().len(),n);
                for i in 0..n{for j in 0..n{
                    entries[start+n*i+j]+=mul*raw[n*perm[i]+perm[j]];
                }}
            }
        }
        Self{rows,columns,entries,plans:p}
    }
    fn eval(&self,h:u64)->I{
        let mut v=0;
        for (a,b) in &self.plans{
            let i=self.rows[a.decode(h)];let j=self.columns[b.decode(h)];
            v+=self.entries[i+j];
        }
        v
    }
}
fn main(){
    let args:Vec<_>=std::env::args().collect();
    let base=std::fs::read(&args[1]).unwrap();
    let mut changes=Vec::new();
    std::io::stdin().read_to_end(&mut changes).unwrap();
    let mut d=changes.as_slice();let mut b=&base[40960..];
    let w=args.get(4).map(|v|v.parse::<usize>().unwrap()).unwrap_or(4);
    let tables=[Table::build(1,1,&mut b,&mut d,w),
                Table::build(3,2,&mut b,&mut d,w),
                Table::build(5,23,&mut b,&mut d,w)];
    assert!(b.is_empty() && d.is_empty());
    assert_eq!(tables.each_ref().map(|g|g.plans.len()),[70,105,21]);
    let mut out=BufWriter::new(File::create(&args[3]).unwrap());
    let mut count=0;
    for line in BufReader::new(File::open(&args[2]).unwrap()).lines(){
        let text=line.unwrap();
        let h=text.split_whitespace().next().unwrap().parse::<u64>().unwrap();
        out.write_all(&h.to_le_bytes()).unwrap();
        for t in &tables{out.write_all(&t.eval(h).to_le_bytes()).unwrap();}
        count+=1;
    }
    out.flush().unwrap();println!("Gram hosts {count}");
}
