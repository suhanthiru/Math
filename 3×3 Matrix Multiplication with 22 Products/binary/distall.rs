//! Enumerate all pair completions of one positive quotient profile, modulo
//! a common change of the inner basis and permutations with equal A.
mod distinct;mod residualcap;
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
    let a:Vec<String>=std::env::args().skip(1).collect();
    if a.len()==4{return batch(&a)}
    let args:Vec<usize>=a[0].split(',').map(|x|x.parse().unwrap()).collect();
    let mut q=setup(&annihilator(args[0]),&args[1..]);residualcap::condition(&mut q,false);
    let cases=distinct::cases(&q);
    let (case,_)=cases[a[1].parse::<usize>().unwrap()].order();
    let f=case.full(a[2].parse::<u64>().unwrap());
    let mut saved=Saved::new(&q);
    let m=saved.fill(&f);let d=&saved.d;
    let mut results=All{nodes:0,leaves:0,early:0,limit:a[3].parse().unwrap(),stop:false,
      sol:Search::default(),seen:BTreeSet::new(),grouped:BTreeSet::new()};
    results.solve(d,m,&f,&q);
    println!("nodes {} leaves {} early {} unordered {} grouped {} stopped {}",results.nodes,results.leaves,results.early,results.seen.len(),results.grouped.len(),results.stop);
    if results.stop{return}
    let mut output=String::new();
    for sol in &results.seen{
        for &(x,b,c) in sol{output.push_str(&format!("{} {} {} ",x,b,c))}
        output.pop();output.push('\n')
    }
    std::fs::write(&a[4],output).unwrap();
}
fn batch(a:&[String]){
    use std::io::Write;
    let args:Vec<usize>=a[0].split(',').map(|x|x.parse().unwrap()).collect();
    let mut q=setup(&annihilator(args[0]),&args[1..]);residualcap::condition(&mut q,false);
    let cases=distinct::cases(&q);
    let mut saved=Saved::new(&q);let mut file=std::io::BufWriter::new(std::fs::File::create(&a[3]).unwrap());
    let s=std::fs::read_to_string(&a[1]).unwrap();
    let mut tasks=vec![];
    for l in s.lines(){
        let parts:Vec<_>=l.split_whitespace().take(3).map(|x|x.parse::<usize>().unwrap()).collect();
        tasks.push((parts[0],parts[2]as u64));
    }
    tasks.sort_unstable();
    let mut num=0;
    for (key,mask)in tasks{
        let(case,_)=cases[key].order();
        let f=case.full(mask);let m=saved.fill(&f);
        let mut results=All{nodes:0,leaves:0,early:0,limit:a[2].parse().unwrap(),stop:false,
          sol:Search::default(),seen:BTreeSet::new(),grouped:BTreeSet::new()};
        results.solve(&saved.d,m,&f,&q);
        println!("{} {} {} {} {} {} {} {}",key,mask,results.nodes,results.leaves,results.early,results.seen.len(),results.grouped.len(),results.stop as u8);
        assert!(!results.stop);
        for sol in &results.seen{
            for (j,&(x,b,c))in sol.iter().enumerate(){if j>0{write!(file," ").unwrap()}write!(file,"{} {} {}",x,b,c).unwrap()}
            writeln!(file).unwrap();num+=1;
        }
    }
    file.flush().unwrap();println!("total {}",num)
}



