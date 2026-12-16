use super::*;
use super::cores;
type Order = [u8;8];

#[derive(Clone,Copy)]
pub struct Mark{
    pub row:u32,
    pub e:u8,
    // Index of the shared vertices in the original graph, in group order.
    pub l:Order,
    pub outside:u32,
}
pub struct Group{
    pub shape:Graph,
    pub marks:Vec<Mark>,
    pub perms:Vec<Order>,
}

fn encoded(red:&Graph,labels:&Order)->u32{
    let mut word=0;
    for i in 1..8{
        for j in 0..i{
            let b=red.adj(labels[i] as usize,labels[j] as usize);
            word|=(b as u32)<<(i*(i-1)/2+j);
        }
    }
    word
}
fn inverse(p:&Order)->Order{
    let mut out=[0;8];
    for (i,&w) in p.iter().enumerate(){out[w as usize]=i as u8;}
    out
}
fn map(a:&Order,p:&Order)->Order{p.map(|i|a[i as usize])}
fn subgraph(g:&Graph,l:&Order)->Graph{
    g.sub(&l.map(|i|i as usize))
}

// Generate all permutations lexicographically (only once).
fn orders()->Vec<Order>{
    let mut p=[0,1,2,3,4,5,6,7];let mut v=vec![];
    loop{
        v.push(p);
        let Some(i)=(0..7).rev().find(|&i|p[i]<p[i+1]) else {break};
        let j=(i+1..8).rev().find(|&j|p[j]>p[i]).unwrap();
        p.swap(i,j);p[i+1..].reverse();
    }
    assert_eq!(v.len(),40320);
    v
}

// Work only with degree-sorted eight-sets. The first record of each
// type defines its labelling. Register every permutation within degrees,
// returning the inverse map to the first record and all automorphisms.
fn group(records:&[Graph],marked:&[(usize,u32)])->Vec<Group>{
    let mut known=HashMap::<u32,(usize,Order)>::new();
    let all=orders();
    let mut groups=Vec::<Group>::new();
    for &(row,private) in marked{
        let g=&records[row];
        let shared=mask(24)^private;
        let mut l=Order::default();
        assert_eq!(shared.count_ones(),8);
        for (t,u) in l.iter_mut().zip(Bits(shared)){*t=u as u8;}
        l.sort_unstable_by_key(|&u|(shared&g.row[u as usize]).count_ones());
        let k=encoded(g,&l);
        if !known.contains_key(&k) {
            let shape=subgraph(g,&l);
            let index=groups.len();let mut perms=vec![];
            let degrees=l.map(|v|(g.row[v as usize]&shared).count_ones());
            for p in &all{
                if p.iter().enumerate().any(|(i,&v)|degrees[i]!=degrees[v as usize]){continue;}
                let target=encoded(&shape,p);
                if target==k{perms.push(*p);}
                if let Some((t,_))=known.insert(target,(index,inverse(p))){assert_eq!(t,index);}
            }
            assert!(!perms.is_empty());
            groups.push(Group{shape,marks:vec![],perms});
        }
        let (index,m)=known[&k];
        l=map(&l,&m);
        let t=&mut groups[index];
        assert_eq!(subgraph(g,&l).row,t.shape.row);
        let red_edges=g.row.iter().map(|t|t.count_ones()).sum::<u32>()/2;
        let e=u8::try_from(276-red_edges).unwrap();
        t.marks.push(Mark{row:row as u32,e,l,outside:private});
    }
    for t in &mut groups{
        // Choose a different tie-break from the generator.
        t.marks.sort_unstable_by_key(|m|(255-m.e,m.outside,m.row));
    }
    groups
}

pub fn census(path:&str,workers:usize,clock:&Instant)->(Vec<Graph>,Vec<Group>){
    let source=fs::read_to_string(path).unwrap();
    let mut buckets=HashMap::<u64,Vec<usize>>::new();
    let mut red=vec![];
    for line in source.lines(){
        let blue=decode(line);let g=blue.complement();
        assert!(!g.clique(mask(24),5)&&!blue.clique(mask(24),4));
        let bucket=buckets.entry(invariant(&g,0)).or_default();
        for &k in bucket.iter(){assert!(!same(&g,&red[k],0),"duplicate catalogue record");}
        bucket.push(red.len());red.push(g);
    }
    drop(buckets);
    assert_eq!(red.len(),352366);
    println!("Confirmed all 352366 catalogue records valid and distinct. {:.2?}",clock.elapsed());

    let marked=std::thread::scope(|scope|{
        let mut handles=vec![];
        for job in 0..workers{
            let red=&red;
            handles.push(scope.spawn(move||{
                let mut v=vec![];
                for row in (job..red.len()).step_by(workers){
                    let g=&red[row];
                    let b=g.complement();
                    cores::find(&b,g,|set|{
                        assert_eq!(set.count_ones(),16);
                        let twice=Bits(set).map(|i|(b.row[i]&set).count_ones()).sum::<u32>();
                        assert_eq!(twice,120);
                        v.push((row,set));
                    });
                }
                v
            }));
        }
        let mut marks=Vec::new();
        for h in handles{marks.extend(h.join().unwrap());}
        marks
    });
    println!("Confirmed {} marked records with 60 internal blue edges. {:.2?}",marked.len(),clock.elapsed());
    assert_eq!(marked.len(),3656803);
    let mut groups=group(&red,&marked);
    assert_eq!(groups.len(),511);
    groups.sort_unstable_by_key(|g|std::cmp::Reverse(g.marks.len()));
    println!("Reconstructed {} eight-vertex types. {:.2?}",groups.len(),clock.elapsed());
    (red,groups)
}
