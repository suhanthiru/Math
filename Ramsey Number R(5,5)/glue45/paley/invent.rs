include!("local17.rs");
use std::collections::{HashMap,BTreeMap};
use std::fs;
use std::io::Write;
mod records{
use super::*;
pub struct Mark {
    pub row:usize, pub e:usize, pub l:u32,
    pub labels:Perm, // canonical labels of L mapped to the catalogue record
    pub graph:Graph, // RED
}
pub struct Group {
    pub name:String, pub marks:Vec<Mark>, pub shape:Graph, pub aut:Vec<Perm>
}
// Enumerate k-subsets in a bitset.
fn subsets(pool:u32,k:u32,callback:&mut impl FnMut(u32)){
    fn go(mut v:u32,x:u32,k:u32,f:&mut impl FnMut(u32)){
        if k==0{f(x);return;}
        while v.count_ones()>=k{
            let bit=v&v.wrapping_neg();
            v^=bit;
            go(v,x|bit,k-1,f);
        }
    }
    go(pool,0,k,callback)
}
// Each 17-set without monochromatic fours is 8-regular in both colours.
// Its blue neighbours of a pivot are cubic in blue. Indeed they have
// blue degree <=3 and its red neighbours have red degree <=3, so equality
// follows by counting the 8*8 crossing pairs in the two colours.
fn marked(blue:&Graph,red:&Graph,mut callback:impl FnMut(u32)){
    let mut candidates=mask(24);
    for _ in 0..8{
        let v=Bits(candidates).min_by_key(|&j|(blue.row[j]&candidates).count_ones()).unwrap();
        candidates^=1<<v;
        let r=red.row[v]&candidates;
        if r.count_ones()<8{continue;}
        subsets(blue.row[v]&candidates,8,&mut |b|{
            if Bits(b).any(|w|(b&blue.row[w]).count_ones()!=3){return;}
            let mut allowed=0;
            for u in Bits(r){if (blue.row[u]&b).count_ones()==4{allowed|=1<<u;}}
            subsets(allowed,8,&mut |t|{
                let side=b|t|(1<<v);
                if Bits(side).all(|i|(blue.row[i]&side).count_ones()==8) && !red.clique(side,4){
                    callback(mask(24)^side);
                }
            });
        })
    }
}
fn key(g:&Graph)->u64{
    // 49-bit row-major word, most significant bit first.
    let mut z=0;
    for i in 0..7 {for j in 0..7{z=z*2+g.adj(i,j) as u64;}}
    z
}
fn identify(g:Graph,perms:&[Perm],known:&mut HashMap<u64,(u64,Perm)>)->(u64,Perm){
    let k=key(&g);
    if !known.contains_key(&k){
        let mut top=u64::MAX;
        for p in perms{
            if p.windows(2).all(|a|g.row[a[0]].count_ones()<=g.row[a[1]].count_ones()){
                top=top.min(key(&g.sub(p)));
            }
        }
        let canonical=perms.iter().find_map(|p|{
            let h=g.sub(p);(key(&h)==top).then_some(h)
        }).unwrap();
        for p in perms{
            let mut inv=[0;7];
            for (i,&x) in p.iter().enumerate(){inv[x]=i;}
            known.insert(key(&canonical.sub(p)),(top,inv));
        }
    }
    known[&k]
}
pub fn read(path:&str,start:&Instant)->Vec<Group>{
    let text=fs::read_to_string(path).unwrap();
    let mut unique:HashMap<u64,Vec<Graph>>=HashMap::new();
    let mut found:BTreeMap<u64,Vec<Mark>>=BTreeMap::new();
    let perms=permutations(7);
    let mut keys=HashMap::new();
    let mut num=0;let mut nm=0;
    let mut high=0;
    for (row,line) in text.lines().enumerate(){
        let blue=decode(line);let red=blue.complement();
        assert!(!blue.clique(mask(24),4)&&!red.clique(mask(24),5));
        let group=unique.entry(invariant(&blue,0)).or_default();
        for h in group.iter(){assert!(!same(&blue,h,0),"duplicate graph");}
        group.push(blue);num+=1;
        let e=blue.row.iter().map(|x|x.count_ones() as usize).sum::<usize>()/2;
        marked(&blue,&red,|l|{
            let points=Bits(l).collect::<Vec<_>>();
            assert_eq!(points.len(),7);
            let (name,mut labels)=identify(red.sub(&points),&perms,&mut keys);
            for x in &mut labels{*x=points[*x];}
            assert_eq!(key(&red.sub(&labels)),name);
            found.entry(name).or_default().push(Mark{row,e,l,labels,graph:red});
            nm+=1;high=high.max(e);
        });
    }
    assert_eq!(num,352366);
    assert_eq!((nm,high),(192585,129),"marking count mismatch");
    println!("Checked {num} pairwise nonisomorphic (4,5,24) graphs and reconstructed {nm} markings. Largest marked blue size {high}. {:.2?}",start.elapsed());
    let mut groups=Vec::new();
    for (name,mut marks) in found{
        marks.sort_unstable_by_key(|a|(usize::MAX-a.e,a.row,a.l));
        // At least one link must have >=124 edges, by the L degree sum.

        let shape=marks[0].graph.sub(&marks[0].labels);
        let aut=perms.iter().filter(|p|key(&shape.sub(&p[..]))==name).copied().collect();
        let s=(0..7).map(|i|format!("{:07b}",shape.row[i].reverse_bits()>>25)).collect::<Vec<_>>().join("/");
        groups.push(Group{name:s,marks,shape,aut});
    }
    println!("Reconstructed {} seven-vertex types at all densities, {} dense and {} other marked records.",
        groups.len(),groups.iter().flat_map(|g|&g.marks).filter(|m|m.e>=124).count(),
        groups.iter().flat_map(|g|&g.marks).filter(|m|m.e<124).count());
    
    assert_eq!(groups.iter().map(|g|g.marks.len()).sum::<usize>(),192585);
    groups
}
}
fn g6(g:&Graph)->String{
    let mut s=String::new();s.push((63+g.n as u8) as char);
    let mut v=0;let mut len=0;
    for j in 0..g.n{for i in 0..j{
        v=(v<<1)+u8::from(g.adj(i,j));len+=1;
        if len==6{s.push((63+v) as char);v=0;len=0}
    }}
    if len>0{s.push((63+(v<<(6-len))) as char)}
    s
}

fn mapping(g:&Graph,h:&Graph)->[usize;17]{
    fn dfs(g:&Graph,h:&Graph,v:&mut [usize;17],i:usize,b:u32)->bool{
        if i==17{return true}
        let mut w=b;
        for j in 0..i{w&=if g.adj(i,j){h.row[v[j]]}else{!h.row[v[j]]}}
        for j in Bits(w){v[i]=j;if dfs(g,h,v,i+1,b^(1<<j)){return true}}
        false
    }
    let mut v=[0usize;17];
    assert!(dfs(g,h,&mut v,0,mask(17)));v
}
fn main(){
    let start=Instant::now();let p=paley();
    let groups=records::read("../../upper/r45_24.g6",&start);
    let wants:BTreeSet<_>=std::env::args().skip(1).map(|x|x.parse::<u32>().unwrap()).collect();
    let orders=permutations(7);
    for a in groups{
        let q=orders.iter().min_by_key(|q|encoded(&a.shape,&q[..])).unwrap();
        let w=encoded(&a.shape,&q[..]);
        let z=&a.marks[0];
        println!("word {} eRed {} aut {} markings {} maximumBlue {} label {} mask {}",w,w.count_ones(),a.aut.len(),a.marks.len(),z.e,z.row,z.l);
        if !wants.contains(&w){continue}
        let mut rows=BTreeSet::new();
        let good:Vec<_>=orders.iter().filter(|q|encoded(&a.shape,&q[..])==w).collect();
        for z in &a.marks{
            let whole=z.graph.complement();
            let v:Vec<_>=Bits(mask(24)^z.l).collect();
            let order=mapping(&p,&whole.sub(&v));
            let q:[u32;7]=std::array::from_fn(|i|Bits(mask(17)).filter(|&j|whole.adj(z.labels[i],v[order[j]])).map(|j|1u32<<j).sum::<u32>());
            let mut best=std::collections::BTreeMap::new();
            for a in 1..=8{for b in 0..17{
                let record=q.map(|x|Bits(x).map(|j|1u32<<((j*a*a+b)%17)).sum::<u32>());
                let w=record;best.insert(w,());
            }}
            for &perm in &good{
                let t=best.keys().map(|v|perm.map(|j|v[j])).min().unwrap();
                full(&p,&small(7,w),&t);
                rows.insert(t);
            }
        }
        let mut out=fs::File::create(format!("b{}.rows",w)).unwrap();
        for a in &rows{
            for x in a{write!(out,"{} ",x).unwrap()}
            writeln!(out).unwrap()
        }
        println!("all positions fixed {} rows {}",w,rows.len());
    }
}
