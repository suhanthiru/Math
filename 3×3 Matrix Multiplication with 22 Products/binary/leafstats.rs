#![allow(dead_code)]
mod space;
include!("fiber_core.rs");
include!("leafpart.rs");
fn main(){
    let mut it=std::env::args().skip(1);
    let r=std::fs::read(it.next().unwrap()).unwrap();
    let lim=it.next().unwrap().parse::<usize>().unwrap();
    let mut stats=BTreeMap::new();let mut sizes=BTreeMap::new();let mut mm=BTreeMap::new();
    let mut sums=[[0u128;5];2];
    for x in r.chunks_exact(104).take(lim){
        let(t,f)=row(x);
        let groups=decompose(&f);
        let mut cr=0;let mut tot=0;
        let mut reps=1u128;let mut full=1u128;
        let mut largest=0;
        for g in groups{
            let (u,v)=cross(&f,g.mask);cr+=u*v;
            let (d,opts)=choices(&g);tot+=d;
            let (a,b)=counts(&opts,[0;18],d);assert!(a>0);
            reps*=a as u128;full*=b as u128;
            let n=g.mask.count_ones();largest=largest.max(n);
            *stats.entry((n,d,u,v,a,b)).or_insert(0u64)+=1;
        }
        *sizes.entry((t&1,tot,largest)).or_insert(0usize)+=1;
        *mm.entry((t&1,cr.min(80))).or_insert(0usize)+=1;
        let y=&mut sums[t&1];
        y[0]+=1;y[1]+=reps;y[2]+=full;y[3]=y[3].max(reps);y[4]=y[4].max(full)
    }
    println!("totals {:?}",sums);
    println!("sizes {:?}",sizes);
    println!("cross {:?}",mm);
    println!("components {:?}",stats);
}
