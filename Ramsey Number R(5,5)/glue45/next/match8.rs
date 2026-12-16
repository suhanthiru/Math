use super::*;
use super::records8::{Group,Mark};

const ID:[u8;8]=[0,1,2,3,4,5,6,7];

#[derive(Copy,Clone)]
struct Rule{set:u32,red:bool,cap:usize}
// For a red singleton, red or blue pair, or red triangle in L, bound
// its number of same-colour common contacts in the private sets.
fn rules(g:&Graph)->Vec<Rule>{
    let mut out=vec![];
    for s in 1..256u32{
        let (red,mut cap)=match s.count_ones(){
            1=>(true,24),
            2=>{let c=g.adj(s.trailing_zeros() as usize, (31-s.leading_zeros()) as usize);
                (c, if c {13} else {11})}, // u,v are two extra common blue vertices
            3=>{if !g.clique(s,3){continue;}(true,4)},
            _=>continue
        };
        for z in Bits(255^s){
            if Bits(s).all(|x|g.adj(x,z)==red){cap-=1;}
        }
        out.push(Rule{set:s,red,cap});
    }
    assert!(out.len()<=64);out
}
struct Profile{
    red:[u32;8],
    values:[u8;64],
}
impl Profile{
    fn new(m:&Mark,catalogue:&[Graph],bounds:&[Rule])->Self{
        let g=&catalogue[m.row as usize];
        let red=m.l.map(|i|g.row[i as usize]&m.outside);
        let mut values=[0;64];
        for (k,r) in bounds.iter().enumerate(){
            let mut common=m.outside;
            for i in Bits(r.set){common&=if r.red{red[i]}else{!red[i]};}
            values[k]=common.count_ones() as u8;
        }
        Self{red,values}
    }
}

// One bit per prospective unpermuted right record. The interval of
// admissible right counts is always an initial segment. Store the
// relevant slices and put selective tests first.
struct Index{
    min:usize,
    levels:Vec<Vec<u64>>,
    weight:u64,
}
impl Index{
    fn new(k:usize,cap:usize,list:&[Profile])->Self{
        let min=list.iter().map(|a|a.values[k] as usize).min().unwrap();
        let max=list.iter().map(|a|a.values[k] as usize).max().unwrap();
        let mut levels=vec![vec![0u64;list.len().div_ceil(64)];max-min];
        let mut freq=[0u64;17];
        for (j,item) in list.iter().enumerate(){
            let v=item.values[k] as usize;
            freq[v]+=1;
            if v<max{levels[v-min][j>>6]|=1u64<<(j&63);}
        }
        for k in 1..levels.len(){
            let (a,b)=levels.split_at_mut(k);
            for (prev,now) in a[k-1].iter().zip(b[0].iter_mut()){*now|=prev;}
        }
        let mut weight=0;
        for (v,s) in freq.iter().enumerate(){
            for (w,t) in freq.iter().enumerate(){
                if w+v<=cap{weight+=s*t;}
            }
        }
        Self{min,levels,weight}
    }
}
fn side(cache:&mut u32,g:&Graph,col:&[Graph],proof:&boards::Proofs,m:&Mark,row:&Profile,p:&[u8;8],z:usize)->u32{
    if *cache!=0{return *cache;}
    let shared=g.row[z];
    let ordered=Bits(shared).map(|i|m.l[p[i] as usize] as usize);
    let other=Bits(row.red[p[z] as usize]);
    let order:Vec<_>=ordered.chain(other).collect();
    let side=col[m.row as usize].sub(&order);
    *cache=proof.lookup(&side,shared.count_ones() as usize).unwrap_or(u32::MAX);
    *cache
}

pub fn enumerate(group:&Group,col:&[Graph],cert:Option<&boards::Proofs>)->(u64,u64,usize){
    let g=&group.shape;
    let mut priority=ID;priority.sort_unstable_by_key(|&i|8-g.row[i as usize].count_ones());
    let tests=rules(g);
    let marks=&group.marks;
    let prof:Vec<_>=marks.iter().map(|a|Profile::new(a,col,&tests)).collect();
    let index:Vec<_>=tests.iter().enumerate().map(|(k,r)|Index::new(k,r.cap,&prof)).collect();
    let mut order:Vec<_>=(0..tests.len()).collect();
    order.sort_unstable_by_key(|&k|index[k].weight);
    let mut fired=0;let mut least=999;
    let n=marks.len();
    let mut saved_b=vec![[0u32;8];n];
    let mut raw=0;
    for p in &group.perms {
        let mut saved_a=vec![[0u32;8];n];
        // Permute the left shore. For each right test, find its
        // precomputed coordinate on the left shore.
        let mut moved=vec![];
        for &k in &order{
            let target=Bits(tests[k].set).fold(0u32,|z,i|z|(1u32<<p[i]));
            let l=tests.iter().position(|r|r.set==target).unwrap();
            assert_eq!((tests[k].red,tests[k].cap),(tests[l].red,tests[l].cap));
            moved.push((l,k));
        }
        // No cut on the number of blue edges is used here.
        raw+=(n as u64)*(n as u64+1)/2;
        'left:for i in 0..n{
            let a=&marks[i];let row=&prof[i];
            let mut cond=[&[][..];64];
            let mut count=0;
            for &(l,k) in &moved{
                let used=row.values[l] as usize;
                if used+index[k].min>tests[k].cap{continue 'left;}
                if let Some(slice)=index[k].levels.get(tests[k].cap-used-index[k].min){
                    cond[count]=slice;count+=1;
                }
            }
            for word in i/64..n.div_ceil(64){
                let mut hit=!0u64;
                if word==i/64{hit<<=i%64;}
                if word==n/64&&n%64!=0{hit&=(1u64<<(n%64))-1;}
                for c in &cond[..count]{
                    hit&=c[word];if hit==0{break;}
                }
                'right:while hit!=0{
                    let j=word*64+hit.trailing_zeros() as usize;hit&=hit-1;
                    let b=&marks[j];
                    fired+=1;
                    least=least.min(a.e as usize+b.e as usize);
                    let Some(proof)=cert else {continue 'right};
                    for &v in &priority{
                        let z=v as usize;
                        let x=side(&mut saved_a[i][z],g,col,proof,a,row,p,z);
                        if x==u32::MAX{continue;}
                        let y=side(&mut saved_b[j][z],g,col,proof,b,&prof[j],&ID,z);
                        if y!=u32::MAX&&proof.forbids(x,y){continue 'right;}
                    }
                    panic!("uncovered: {} {:?} via {:?} and {} {:?}",a.row,a.l,p,b.row,b.l);
                }
            }
        }
    }
    (raw,fired,least)
}
pub fn cover(groups:&[Group],col:&[Graph],proof:Option<&boards::Proofs>,threads:usize,clock:&Instant){
    let next=std::sync::atomic::AtomicUsize::new(0);
    let totals=std::thread::scope(|s|{
        let mut workers=vec![];
        for _ in 0..threads{
            let next=&next;
            workers.push(s.spawn(move||{
                let mut results=vec![];
                loop{
                    let i=next.fetch_add(1,std::sync::atomic::Ordering::Relaxed);
                    if i>=groups.len(){break;}
                    let (raw,accepted,least)=enumerate(&groups[i],col,proof);
                    if i<12{println!("Group of {} markings, {raw} raw and {accepted} accepted. {:.2?}",groups[i].marks.len(),clock.elapsed());}
                    results.push((raw,accepted,least));
                }
                results
            }));
        }
        let mut total=vec![];
        for w in workers{total.extend(w.join().unwrap());}
        total
    });
    assert_eq!(totals.len(),511);
    let raw:u64=totals.iter().map(|t|t.0).sum();
    let n:u64=totals.iter().map(|t|t.1).sum();
    let types=totals.iter().filter(|t|t.1>0).count();
    let least=totals.iter().map(|t|t.2).min().unwrap();
    println!("Unfiltered pairs {raw}. After the local bounds {types} types, {n} pairs, minimum e1 + e2 = {least}. {:.2?}",clock.elapsed());
    assert_eq!((raw,types,n,least),(464706080886,193,212134563,243));
}
