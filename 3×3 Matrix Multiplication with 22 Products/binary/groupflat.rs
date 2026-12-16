//! Enumerate all pair completions of one positive quotient profile, modulo
//! a common change of the inner basis and permutations with equal A.
mod space;mod line484;mod solve;mod complete;mod general;mod plan;
use complete::*;
use general::*;
use std::collections::BTreeSet;
type M=[u16;9];
type Sol=Vec<(usize,u16,u16)>;
struct All{
    nodes:u64,leaves:u64,early:u64,limit:u64,stop:bool,
    sol:Search, seen:BTreeSet<Sol>, grouped:BTreeSet<Vec<(usize,M)>>,
}
impl All{
    fn visit(&mut self,d:&Data,frame:&Frame,remaining:u64,stab:&[usize],f:&[usize],q:&space::Quotient){
        self.nodes+=1;
        if self.nodes>self.limit{self.stop=true;return}
        if remaining==0{
            self.leaves+=1;
            self.sol.check(d,(1u64<<f.len())-1);
            let mut cols=f.iter().enumerate().map(|(i,&x)|{let(b,c)=self.sol.get(i);(q.points[x],b,c)}).collect::<Sol>();
            cols.sort_unstable();
            let mut v:Vec<(usize,M)>=vec![];
            for &(a,b,c) in &cols{
                if v.last().map(|x|x.0)!=Some(a){v.push((a,[0;9]))}
                let last=&mut v.last_mut().unwrap().1;*last=solve::plus(last,&solve::prod(b,c));
            }
            self.grouped.insert(v);
            self.seen.insert(cols);return
        }
        let(i,opts)=frame.choose(d,remaining);
        if opts.is_empty(){self.early+=1;return}
        let mut buf=vec![d.original[0];128];let mut sub=vec![];
        'pairs:for(b,c)in opts{
            // A grouped optimum can always choose the least admissible atom
            // at each step, over remaining factorizations and the current
            // stabilizer. Check the implied inequalities on assigned subsets.
            let mut prev=Vec::new();
            for j in 0..f.len(){
                if remaining>>j&1==0&&f[j]==f[i]{prev.push(self.sol.get(j))}
            }
            prev.sort_unstable();
            assert!(prev.len()<=2);
            for (k,&(u,v))in prev.iter().enumerate(){
                if u>=b||u>=u^b||v>=v^c{continue 'pairs}
                if k+1<prev.len(){
                    let(e,g)=prev[k+1];
                    if u>=e^b||u>=u^e^b||v>=v^g^c{continue 'pairs}
                }
            }
            sub.clear();
            for &j in stab{
                let s=&d.sym[j];let im=(s.l[b as usize],s.r[c as usize]);
                if im<(b,c){continue 'pairs}
                if im==(b,c){sub.push(j)}
            }
            self.sol.set(i,b,c);
            let child=frame.step(d,i,b,c,&mut buf);
            self.visit(d,&child,remaining^(1<<i),&sub,f,q);
            if self.stop{return}
        }
    }
    fn solve(&mut self,d:&Data,m:u64,f:&[usize],q:&space::Quotient){
        let(t,s)=d.root.stat(m);
        let mut rows=vec![];
        let(i,n)=d.root.select(m,t,s,&mut rows);assert!(n>0);
        for (k,mut a) in rows.into_iter().enumerate(){
            while a!=0{
                let h=64*k+solve::bnext(&mut a);
                let(b,c)=d.root.pairs[h];self.sol.set(i,b,c);
                let v=m^(1<<i);let g=Frame::fill(d,v,i,h);
                self.visit(d,&g,v,&d.sub[h],f,q);
                if self.stop{return}
            }
        }
    }
}

use std::io::Write;
fn main(){
    let a=std::env::args().skip(1).collect::<Vec<_>>();
    let id:usize=a[0].parse().unwrap();
    let q=setup(&annihilator(id),&[210,240,241,363,400,409]);
    let mut saved=Saved::new(&q);
    let input=std::fs::read_to_string(format!("flat{}.profiles",id)).unwrap();
    let mut log=std::fs::File::create(format!("{}.transcript",a[3])).unwrap();
    let mut output=std::io::BufWriter::new(std::fs::File::create(format!("{}.bin",a[3])).unwrap());
    let limit=a[2].parse().unwrap();
    let mut totals=[0u64;6];let mut hash=0u64;
    for l in input.lines().take(a[1].parse().unwrap()){
        let nums=l.split_whitespace().map(|x|x.parse::<usize>().unwrap()).collect::<Vec<_>>();
        assert_eq!(nums.len(),20);
        let f=nums[3..].iter().map(|&x|q.index[x]).collect::<Vec<_>>();
        let m=saved.fill(&f);
        let mut r=All{nodes:0,leaves:0,early:0,limit,stop:false,sol:Search::default(),seen:BTreeSet::new(),grouped:BTreeSet::new()};
        r.solve(&saved.d,m,&f,&q);
        assert!(r.stop||nums[1]==0||!r.seen.is_empty());
        let st=[r.nodes,r.leaves,r.early,r.seen.len()as u64,r.grouped.len()as u64,r.stop as u64];
        for i in 0..6{totals[i]+=st[i]}
        if !r.stop{
            for s in &r.seen{
                for &(x,b,c)in s{
                    for v in [x as u16,b,c]{
                        hash=hash.wrapping_mul(16777619)^v as u64;
                        output.write_all(&v.to_le_bytes()).unwrap()
                    }
                }
            }
        }
        writeln!(log,"{} {} {} {} {} {} {} {:016x}",nums[0],st[0],st[1],st[2],st[3],st[4],st[5],hash).unwrap()
    }
    println!("{} {:?} {:016x}",id,totals,hash)
}
