type Assignment=[u32;7];
fn symmetry(p:&Graph)->Vec<[usize;17]>{
    fn rec(p:&Graph,n:usize,t:u32,q:&mut [usize;17],out:&mut Vec<[usize;17]>){
        if t==0{
            for i in 0..n{for j in 0..n{assert_eq!(p.adj(i,j),p.adj(q[i],q[j]))}}
            out.push(*q);return
        }
        let mut opts=t;
        for k in 0..n{opts&=if p.adj(k,n){p.row[q[k]]}else{!p.row[q[k]]}}
        for v in Bits(opts){
            if p.row[n].count_ones()!=p.row[v].count_ones(){continue}
            q[n]=v;rec(p,n+1,t^(1<<v),q,out);
        }
    }
    let mut set=vec![];
    rec(p,0,mask(p.n),&mut [0;17],&mut set);
    assert!(!set.is_empty());set
}
struct Domain{
    row:Vec<u32>,                // contact masks
    first:Vec<u64>,              // affine orbit representatives
    compatible:[Vec<u64>;2],    // blue or red pair
    triple:[Vec<Vec<u64>>;2],   // indexed by intersection or common misses
    stride:usize,
    mandatory:Vec<bool>,
    all:u32,
    group:Vec<[usize;17]>,
}
impl Domain{
    fn new(p:&Graph)->Domain{
        let all=mask(p.n);let r=p.complement();
        let forbidden=|g:&Graph,k| (0..=all).map(|s|g.clique(s,k)).collect::<Vec<_>>();
        let b3=forbidden(p,3);let b2=forbidden(p,2);
        let r3=forbidden(&r,3);let r2=forbidden(&r,2);
        let row:Vec<_>=(0..=all).filter(|&a|!b3[a as usize]).collect();
        assert!(row.iter().all(|x|x.count_ones()<=8));
        let len=row.len().div_ceil(64);
        let mut first=vec![0u64;len];let mut mandatory=vec![];
        // The image of any contact can be replaced by the least integer
        // in its orbit under x -> a^2 x + b on the single Paley block.
        let maps=symmetry(p);
        println!("{} symmetries of order {}",maps.len(),p.n);
        let mut compatible:[Vec<u64>;2]=std::array::from_fn(|_|vec![0;len*row.len()]);
        for (i,&x) in row.iter().enumerate(){
            if maps.iter().all(|f|Bits(x).map(|j|1u32<<f[j]).sum::<u32>()>=x){
                first[i/64]|=1u64<<(i%64);
            }
            let mut common=all;
            for (j,&y) in row.iter().enumerate(){
                let k=i*len+j/64;
                if !b2[(x&y) as usize]{compatible[0][k]|=1u64<<(j%64)}
                if !r3[(all^(x|y)) as usize]{compatible[1][k]|=1u64<<(j%64);common&=y}
            }
            mandatory.push(common!=0)
        }
        let mut triple:[Vec<Vec<u64>>;2]=std::array::from_fn(|_|vec![vec![];1<<17]);
        for t in 0..=all{
            if !b2[t as usize]{
                let mut v=vec![0;len];
                for (j,&y) in row.iter().enumerate(){
                    if t&y==0{v[j/64]|=1u64<<(j%64)}
                }
                triple[0][t as usize]=v;
            }
            if !r3[t as usize]{
                let mut v=vec![0;len];
                for (j,&y) in row.iter().enumerate(){
                    if !r2[(t&!y) as usize]{v[j/64]|=1u64<<(j%64)}
                }
                triple[1][t as usize]=v;
            }
        }
        println!("{} contacts, {} first positions",row.len(),first.iter().map(|x|x.count_ones()).sum::<u32>());
        Domain{row,first,compatible,triple,stride:len,mandatory,all,group:maps}
    }
    fn domains(&self,g:&Graph,first:bool)->Vec<Vec<u64>>{
        let mut out=vec![vec![0u64;self.stride];g.n];
        for v in 0..g.n{
            let d=g.row[v].count_ones();
            let claw=g.complement().clique(g.row[v],3);
            for (j,&x) in self.row.iter().enumerate(){
                if x.count_ones()<d || claw&&self.mandatory[j]{continue}
                out[v][j/64]|=1u64<<(j%64)
            }
        }
        if first{
            let root=(0..g.n).max_by_key(|&i|g.row[i].count_ones()).unwrap();
            for j in 0..self.stride{out[root][j]&=self.first[j]}
        }
        out
    }
}

fn decode16(s:&str)->Graph{
    let data=s.as_bytes();assert_eq!(data.len(),21);
    assert_eq!(data[0],79);let mut g=Graph{n:16,..Default::default()};
    let mut i=0;let mut j=1;
    for &v in &data[1..]{for bit in (0..6).rev(){
        if (v-63)>>bit&1==1{g.row[i]|=1<<j;g.row[j]|=1<<i}
        i+=1;if i==j{i=0;j+=1}
    }}
    g.ok();assert!(!g.clique(mask(16),4)&&!g.complement().clique(mask(16),4));g
}
