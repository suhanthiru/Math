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

fn main(){
    use std::io::Write;
    let a:Vec<_>=std::env::args().skip(1).collect();
    let id:usize=a[0].parse().unwrap();let limit:u64=a[1].parse().unwrap();
    let q=setup(&annihilator(id),&[]);
    let mut saved=Saved::new(&q);
    let mut file=std::io::BufWriter::new(std::fs::File::create(&a[3]).unwrap());
    let mut totals=[0;4];
    for (j,line)in std::fs::read_to_string(&a[2]).unwrap().lines().enumerate(){
        let f:Vec<_>=line.split_whitespace().map(|x|x.parse().unwrap()).collect();
        assert_eq!(f.len(),q.lb);
        let m=saved.fill(&f);
        let mut r=All{nodes:0,leaves:0,early:0,limit,stop:false,sol:Search::default(),seen:BTreeSet::new(),grouped:BTreeSet::new()};
        r.solve(&saved.d,m,&f,&q);
        assert!(!r.stop);
        println!("profile {} nodes {} leaves {} unordered {} grouped {}",j,r.nodes,r.leaves,r.seen.len(),r.grouped.len());
        for (i,k) in [r.nodes,r.leaves,r.seen.len()as u64,r.grouped.len()as u64].into_iter().enumerate(){totals[i]+=k}
        for s in r.seen{
            for (i,(x,y,z))in s.into_iter().enumerate(){if i>0{write!(file," ").unwrap()}write!(file,"{} {} {}",x,y,z).unwrap()}
            writeln!(file).unwrap();
        }
    }
    println!("overall {:?}",totals)
}
