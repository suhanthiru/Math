// Second overlap calculation. Enumerate target subsets first, then use isomorphism.
include!("../regular/multiple/graph.rs");
use std::{collections::HashMap,fs,io::Write};
fn read(name:&str)->Vec<Graph>{
    fs::read_to_string(name).unwrap().lines().filter(|s|!s.trim().is_empty()).map(|line|{
        let w:Vec<usize>=line.split_whitespace().map(|x|x.parse().unwrap()).collect();
        let n=w[0];let mut g=Graph{n,..Default::default()};
        for i in 0..n{g.row[i]=w[i+1] as u32}g.ok();g
    }).collect()
}
fn sub(g:&Graph,set:u32)->Graph{
    let mut a=Graph{n:set.count_ones() as usize,..Default::default()};
    let extract=|x:u32|{
        #[cfg(all(target_arch="x86_64",target_feature="bmi2"))]
        {unsafe{ std::arch::x86_64::_pext_u32(x,set)}}
        #[cfg(not(all(target_arch="x86_64",target_feature="bmi2")))]
        { Bits(set).enumerate().map(|(k,a)|((x>>a)&1)<<k).sum() }
    };
    for (i,x) in Bits(set).enumerate(){a.row[i]=extract(g.row[x])}
    a
}
fn sig(g:&Graph)->u64{
    let mut h=0;
    for i in 0..g.n {h+=1u64<<(g.row[i].count_ones()*5)}
    h
}
fn nextset(x:u32)->u32{
    let c=x&x.wrapping_neg();let r=x+c;
    r+(((r^x)>>2)/c)
}
fn main(){
    let name="discovery18.txt";
    let low=read(name);let mut bins=HashMap::<u64,Vec<usize>>::new();
    let mut targets=Vec::<Graph>::new();
    let mut which=vec![[0usize;21];low.len()];
    let mut f=fs::File::create("subset-check.txt").unwrap();
    for (i,g) in low.iter().enumerate(){
        assert_eq!(g.n,21);
        for x in 0..21{
            let p=sub(g,mask(21)^(1<<x)^g.row[x]).complement();
            let b=bins.entry(sig(&p)).or_default();
            let id=if let Some(&j)=b.iter().find(|&&j|same(&targets[j],&p,0)){j}else{
                let j=targets.len();b.push(j);targets.push(p);j
            };
            which[i][x]=id;
        }
        writeln!(f,"T {} {}",i,which[i].iter().map(|x|x.to_string()).collect::<Vec<_>>().join(" ")).unwrap();
    }
    println!("types {} distinct privates {}",low.len(),targets.len());
    let mut hits=vec![vec![0;low.len()];targets.len()];
    for (i,g) in low.iter().enumerate(){
        let mut total=[0;2];let mut emb=[0;2];
        let inv=g.complement();
        for n in [9usize,10]{
            let mut set=mask(n);
            while set<1<<21{
                let v=set;set=nextset(set);
                // The ten or nine vertices must have neither a clique
                // nor an independent set of size four.
                if inv.clique(v,4){continue}
                total[n-9]+=1;
                let q=sub(g,v);
                if let Some(bin)=bins.get(&sig(&q)){
                    for &j in bin{
                        if same(&targets[j],&q,0){
                            hits[j][i]+=1;
                            emb[n-9]+=1;
                            writeln!(f,"U {} {} {}",i,j,v).unwrap();break
                        }
                    }
                }
            }
        }
        println!("target {} no independent four {:?} matches {:?}",i,total,emb)
    }
    for i in 0..low.len(){
        let alive=which[i].map(|j|hits[j].iter().filter(|&&x|x>0).count());
        let mut can=vec![0;low.len()];
        for &j in &which[i]{for (k,&a) in hits[j].iter().enumerate(){if a>0{can[k]+=1}}}
        println!("host {} can use {} positions {:?} of target types {:?}",i,alive.iter().filter(|&&x|x>0).count(),alive,can);
    }
}
