use super::*;
use super::boards::Proofs;
use super::records::{Group,Mark};

#[derive(Clone,Copy)]
struct Info{
    // For each L vertex the red contacts in its private part. The next
    // 21 entries of number count own-colour common contacts for pairs.
    red:[u32;7],
    number:[usize;28],
}
fn details(mark:&Mark,p:&Perm,shape:&Graph)->Info{
    let mut r=Info{red:[0;7],number:[0;28]};
    let private=mask(24)^mark.l;
    for i in 0..7{
        r.red[i]=mark.graph.row[mark.labels[p[i]]]&private;
        r.number[i]=r.red[i].count_ones() as usize;
    }
    let mut k=7;
    for i in 0..7{
        for j in 0..i{
            let meet=if shape.adj(i,j){r.red[i]&r.red[j]}else{private&!(r.red[i]|r.red[j])};
            r.number[k]=meet.count_ones() as usize;k+=1;
        }
    }
    r
}
fn capacities(g:&Graph)->[usize;28]{
    let mut c=[0;28];let mut k=7;
    for i in 0..7{
        c[i]=24-g.row[i].count_ones() as usize;
        for j in 0..i{
            let red=g.adj(i,j);
            let mut fixed=if red{0}else{2}; // the two endpoints count for blue
            for z in 0..7{
                if z!=i && z!=j && g.adj(i,z)==red && g.adj(j,z)==red{fixed+=1;}
            }
            c[k]=13-fixed;k+=1;
        }
    }
    c
}
// Filter on the 28 independent coordinate inequalities by bitset intersection.
// One bit for every marked right-hand graph at the current orientation.
struct Index{allowed:Vec<Vec<Vec<u64>>>}
impl Index{
    fn new(data:&[Info])->Self{
        let words=data.len().div_ceil(64);
        let mut allowed=vec![vec![vec![0u64;words];18];28];
        for (i,a) in data.iter().enumerate(){
            for k in 0..28{allowed[k][a.number[k]][i/64]|=1u64<<(i%64);}
        }
        for thresholds in &mut allowed{
            for v in 1..18{
                let (less,more)=thresholds.split_at_mut(v);
                for (dst,&src) in more[0].iter_mut().zip(&less[v-1]){*dst|=src;}
            }
        }
        Self{allowed}
    }
    fn hit(&self,start:usize,end:usize,left:&Info,cap:&[usize;28],mut visit:impl FnMut(usize)){
        if start>=end{return;}
        let mut ranges=[&[][..];28];
        for i in 0..28{
            if left.number[i]>cap[i]{return;}
            ranges[i]=&self.allowed[i][(cap[i]-left.number[i]).min(17)];
        }
        for word in start/64..end.div_ceil(64){
            let mut w=!0u64;
            if word==start/64{w<<=start%64;}
            if word==end/64 && end%64!=0{w&=(1u64<<(end%64))-1;}
            for b in ranges{
                w&=b[word];
                if w==0{break;}
            }
            while w!=0{
                let j=64*word+w.trailing_zeros() as usize;w&=w-1;
                visit(j);
            }
        }
    }
}
fn side(cache:&mut u32,proofs:&Proofs,g:&Graph,i:usize,a:&Mark,inf:&Info,p:&Perm)->u32{
    if *cache==0{
        let common=Bits(g.row[i]).map(|j|a.labels[p[j]]);
        let vertices=common.chain(Bits(inf.red[i])).collect::<Vec<_>>();
        let sub=a.graph.sub(&vertices);
        *cache=proofs.lookup(&sub,g.row[i].count_ones() as usize).unwrap_or(u32::MAX);
    }
    *cache
}
pub fn cover(groups:Vec<Group>,proofs:&mut Proofs,start:&Instant){
    let id=[0,1,2,3,4,5,6];
    let mut totals=[0u64;6];let mut types=0;
    println!("type marks aut 248+ before/after triangle, 249+ before/after, 250+ before/after");
    for (t,group) in groups.iter().enumerate(){
        let g=&group.shape;let marks=&group.marks;
        assert!(!group.aut.is_empty());
        let cap=capacities(g);
        let mut triangles=vec![];
        for i in 0..7{
            for j in 0..i{
                for k in 0..j{
                    if g.adj(i,j)&&g.adj(i,k)&&g.adj(j,k){
                        let base=(g.row[i]&g.row[j]&g.row[k]).count_ones();
                        triangles.push((i,j,k,base));
                    }
                }
            }
        }
        let mut stats=[0u64;6];
        let left=marks.iter().map(|m|details(m,&id,g)).collect::<Vec<_>>();
        let mut saved_left=vec![[0;7];marks.len()];
        let mut preference=[0,1,2,3,4,5,6];
        preference.sort_by_key(|&i|7-g.row[i].count_ones());
        for perm in &group.aut{
            let right=marks.iter().map(|m|details(m,perm,g)).collect::<Vec<_>>();
            let index=Index::new(&right);
            let mut saved_right=vec![[0;7];marks.len()];
            for (i,a) in marks.iter().enumerate(){
                if a.e<124{break;}
                let end=marks.partition_point(|b|b.e+a.e>=248);
                let aa=&left[i];
                index.hit(i,end,aa,&cap,|j|{
                    let b=&marks[j];let bb=&right[j];
                    let mut level=0;
                    while level<3 && a.e+b.e>=248+level{stats[2*level]+=1;level+=1;}
                    for &(r,s,k,base) in &triangles{
                        let count=|d:&Info|(d.red[r]&d.red[s]&d.red[k]).count_ones();
                        if base+count(aa)+count(bb)>4{return;}
                    }
                    for h in 0..level{stats[2*h+1]+=1;}
                    for &v in &preference{
                        let n=g.row[v].count_ones() as usize+aa.number[v]+bb.number[v];
                        if n<proofs.min_size{continue;}
                        let x=side(&mut saved_left[i][v],proofs,g,v,a,aa,&id);
                        if x==u32::MAX{continue;}
                        let y=side(&mut saved_right[j][v],proofs,g,v,b,bb,perm);
                        if proofs.forbids(x,y){return;}
                    }
                    panic!("missing refutation for {} at type {}, records {}:{:x} {}:{:x}, L map {:?}",
                        group.name,t+1,a.row,a.l,b.row,b.l,perm);
                });
            }
        }
        if stats[0]>0{types+=1;}
        println!("{:2} {:6} {:3} {:9} {:9} {:9} {:9} {:9} {:9}",
            t+1, marks.len(),group.aut.len(),stats[0],stats[1],stats[2],stats[3],stats[4],stats[5]);
        for k in 0..6{totals[k]+=stats[k];}
    }
    assert_eq!(types,12);
    assert_eq!(totals,[14341809,6529833,14304590,6510183,13881771,6323701]);
    println!("Covered {types} types, totals {totals:?}. {:.2?}",start.elapsed());
}
