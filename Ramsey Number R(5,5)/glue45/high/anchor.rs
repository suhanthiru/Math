// Standalone incidence audit, fully independent of the recorded overlap table.
// A signed star X(x) uses the less frequent colour for graph edges.
use std::collections::BTreeSet;
type U=u32;
const ALL:U=(1<<21)-1;
type Star=[U;21];

fn read_stars()->Vec<Star>{
    let file=std::fs::read_to_string("discovery18.txt").unwrap();
    let mut stars=vec![];
    let mut counts=[0;3];
    for line in file.lines(){
        let mut it=line.split_whitespace();
        assert_eq!(it.next(),Some("21"));
        let r:Star=std::array::from_fn(|_|it.next().unwrap().parse().unwrap());
        assert!(it.next().is_none());
        for i in 0..21{
            assert!(r[i]&(!ALL|1<<i)==0);
            assert!((10..=11).contains(&r[i].count_ones()));
            for j in 0..i{assert_eq!((r[i]>>j)&1,(r[j]>>i)&1)}
        }
        let l=excess(&r);
        assert!(matches!(l,0|2|4));
        counts[(l/2) as usize]+=1;
        stars.push(r)
    }
    assert_eq!(counts,[6,15,3]);
    stars
}
fn excess(a:&Star)->i64{
    a.iter().map(|r|r.count_ones() as i64-10).sum()
}
fn take(x:&mut U)->usize{
    let i=x.trailing_zeros() as usize;
    *x &= *x-1;i
}
// Directly extend partial injections from the non-neighbours of v in g
// into h. At each step the images of both edges and nonedges are forced.
fn embed(g:&Star,h:&Star,left:U,used:U,choices:&Star,first_only:bool,dst:&mut BTreeSet<U>)->bool{
    if left==0{dst.insert(used);return true}
    let mut t=left;let mut best=22;let mut from=0;
    while t!=0{
        let i=take(&mut t);
        let n=choices[i].count_ones();
        if n==0{return false}
        if n<best{best=n;from=i}
    }
    let rest=left^(1<<from);
    let mut to=choices[from];let mut valid=false;
    while to!=0{
        let i=take(&mut to);let mut current=*choices;let mut a=rest;
        while a!=0{
            let k=take(&mut a);
            // A pair in opposite-colour neighbourhoods changes edge status.
            if g[from]>>k&1==0{current[k]&=h[i]}
            else{current[k]&=!h[i]}
            current[k]&=!(1<<i);
        }
        if embed(g,h,rest,used|(1<<i),&current,first_only,dst){
            valid=true;if first_only{return true}
        }
    }
    valid
}
#[derive(Default)]
struct Contacts{
    // Each bit in these masks corresponds to a position of this star.
    potential:U,
    receives:Vec<U>,
    // Distinct subsets of this star induced by zero-excess roots.
    subsets:Vec<BTreeSet<U>>,
}
impl Contacts{
    fn cap(&self)->i64{self.potential.count_ones() as i64}
    fn bounds(&self,active:&[usize])->(i64,i64){
        let mut bits=0;let mut sets=BTreeSet::<U>::new();
        for &j in active{
            bits|=self.receives[j];
            sets.extend(&self.subsets[j]);
        }
        (bits.count_ones() as i64,sets.len() as i64)
    }
}
fn all_contacts(stars:&[Star])->Vec<Contacts>{
    let mut result:Vec<_>=stars.iter().map(|_|Contacts{
        receives:vec![0;stars.len()],subsets:vec![BTreeSet::new();stars.len()],..Default::default()
    }).collect();
    let unrestricted=[ALL;21];
    for (i,g) in stars.iter().enumerate(){
        let all=excess(g)==0;
        for v in 0..21{
            let dom=ALL&!(g[v]|1<<v);
            for (j,h) in stars.iter().enumerate(){
                let reg=excess(h)==0;
                if !all && !reg && result[i].potential>>v&1!=0{continue}
                let mut found=BTreeSet::new();
                if embed(g,h,dom,0,&unrestricted,!all,&mut found){
                    result[i].potential|=1<<v;
                    if reg&&g[v].count_ones()==10{result[i].receives[j]|=1<<v}
                    if all{result[j].subsets[i].extend(found)}
                }
            }
        }
    }
    for i in 0..stars.len(){
        println!("star {} low-side excess {} possible opposite positions {}",i,excess(&stars[i]),result[i].cap());
    }
    result
}
