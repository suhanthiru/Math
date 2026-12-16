// Enumerate the two complete Paley neighbourhoods independently of the
// generating order, and check the application of every local refutation.
include!("local17.rs");
use std::{collections::{BTreeMap,HashMap,HashSet},fs};
include!("rectangle2.rs");
#[path="localboards.rs"] mod boards;

struct Enumeration<'a>{
    table:&'a Table,g:&'a Graph,chosen:[u32;6],rows:Vec<[u32;6]>,
}
impl Enumeration<'_>{
    fn walk(&mut self,left:u32,domains:&[Vec<u64>]){
        let t=self.table;
        if left==0{
            self.rows.push(self.chosen);return
        }
        // Use an adaptive order. Domain entries are all masks that remain
        // compatible with each pair and each monochromatic triple so far.
        let size=|i:usize|domains[i].iter().map(|x|x.count_ones()).sum::<u32>();
        let i=Bits(left).min_by_key(|&j|(size(j),7-self.g.row[j].count_ones())).unwrap();
        let rest=left^(1<<i);
        let mut child:Vec<_>=(0..6).map(|j|if rest>>j&1!=0{vec![0;t.stride]}else{vec![]}).collect();
        for (s,&bits) in domains[i].iter().enumerate(){
            let mut available=bits;
            'try_mask:while available!=0{
                let id=64*s+available.trailing_zeros() as usize;
                available&=available-1;let x=t.row[id];self.chosen[i]=x;
                for j in Bits(rest){
                    let c=self.g.adj(i,j) as usize;
                    let start=t.stride*id;
                    for k in 0..t.stride{child[j][k]=domains[j][k]&t.compatible[c][start+k]}
                    for k in Bits(mask(self.g.n)^left){
                        if self.g.adj(i,k) as usize!=c||self.g.adj(j,k) as usize!=c{continue}
                        let y=self.chosen[k];
                        let h=if c==1{mask(17)^(x|y)}else{x&y};
                        let filter=&t.triple[c][h as usize];assert_eq!(filter.len(),t.stride);
                        for a in 0..t.stride{child[j][a]&=filter[a]}
                    }
                    if child[j].iter().all(|v|*v==0){continue 'try_mask}
                }
                self.walk(rest,&child)
            }
        }
    }
}

// After the first orbit representative has been chosen, keep the least
// entire tuple under its stabilizer. This does not permute the shared set.
fn permute(v:u32,a:u32,b:u32)->u32{
    Bits(v).map(|j|1u32<<((a*a*j as u32+b)%17)).sum()
}
fn canonical(h:&Graph,v:&[u32;6])->bool{
    let root=(0..h.n).max_by_key(|&i|h.row[i].count_ones()).unwrap();
    for a in 1..=8{for b in 0..17{
        if permute(v[root],a,b)!=v[root]{continue}
        for &x in v{
            let y=permute(x,a,b);
            if y<x{return false}
            if y>x{break}
        }
    }}
    true
}
fn assignments(t:&Table,h:&Graph)->Vec<[u32;6]>{
    assert!(!h.clique(mask(h.n),4));
    let mut lists=t.domains(h,true);
    for i in 0..h.n{
        let least=2+h.row[i].count_ones(); // other private side has at least 9 red contacts
        for (j,&x) in t.row.iter().enumerate(){
            if x.count_ones()<least{lists[i][j/64]&=!(1u64<<(j%64))}
        }
    }
    let mut e=Enumeration{table:t,g:h,chosen:[mask(17);6],rows:vec![]};
    e.walk(mask(h.n),&lists);e.rows.retain(|v|canonical(h,v));e.rows
}
fn side(p:&Graph,h:&Graph,v:&[u32;6],z:usize)->Graph{
    let mut order:Vec<usize>=Bits(h.row[z]).map(|i|i+17).collect();
    order.extend(Bits(mask(17)^v[z]));
    // Use the known red adjacency on the projection. The only choices
    // omitted are the private-to-private crossings in the combined board.
    let mut r=p.complement();r.n=23;
    for i in 0..6{
        r.row[17+i]=(h.row[i]<<17)|(mask(17)^v[i]);
        for j in Bits(mask(17)^v[i]){r.row[j]|=1<<(17+i)}
    }
    r.sub(&order)
}
fn conditions(h:&Graph)->Vec<(u32,u32)>{
    let mut out=vec![];
    for a in 1..=mask(h.n){
        let k=a.count_ones();
        if k>3||Bits(a).any(|i|(a&h.row[i]).count_ones()!=k-1){continue}
        let also=Bits(a).fold(63,|m,i|m&h.row[i]).count_ones();
        out.push((a,match k{1=>24,2=>13,3=>4,_=>unreachable!()}-also))
    }
    // The three common red neighbours see at most two roots, sixteen
    // private vertices and the ends of at most two internal edges in total.
    // Their minimum degree of twenty forces >=2 edges to L.
    out
}
fn audit(p:&Graph,t:&Table,h:&Graph,proofs:&boards::Proofs,extra:&HashSet<Key>){
    let begin=Instant::now();
    let rows=assignments(t,h);
    println!("{} assignments in {:?}",rows.len(),begin.elapsed());
    let checks=conditions(h);
    let n=rows.len();let words=n.div_ceil(64);
    let mut marks=Vec::<[u32;6]>::new();
    let mut weights=vec![];
    let mut total=vec![];
    let mut inner=0;
    for i in 0..6{inner+=h.row[i].count_ones()}
    let mut buckets:Vec<Vec<Vec<u64>>>=checks.iter().map(|&(_,cap)|
        vec![vec![0u64;words];cap as usize+1]).collect();
    for (j,s) in rows.iter().enumerate(){
        let mut v=[0;6];
        for z in 0..6{
            let m=h.row[z].count_ones() as usize;
            if m<2{continue}
            let a=side(p,h,s,z);
            v[z]=proofs.lookup(&a,m).unwrap_or(0);
        }
        marks.push(v);
        total.push(s.iter().map(|x|17-x.count_ones()).sum::<u32>());
        let mut cost=vec![];
        for (index,&(set,cap)) in checks.iter().enumerate(){
            let val=17-Bits(set).fold(0u32,|m,i|m|s[i]).count_ones();
            cost.push(val);
            if val<=cap{buckets[index][val as usize][j/64]|=1u64<<(j%64)}
        }
        weights.push(cost);
    }
    for b in &mut buckets{for j in 1..b.len(){for k in 0..words{b[j][k]|=b[j-1][k]}}}
    let mut count=0u64;let mut tested=0u64;let mut whole=0u64;
    // Splitting by i<=j only exchanges the endpoints and the private sides.
    for i in 0..n{
        let mut candidates=vec![!0u64;words];
        for (k,&(_,cap)) in checks.iter().enumerate(){
            if weights[i][k]>cap{candidates.fill(0);break}
            let pick=&buckets[k][(cap-weights[i][k]) as usize];
            for j in i/64..words{candidates[j]&=pick[j]}
        }
        for word in i/64..words{
            let mut m=candidates[word];
            if word==i/64{m&=!0u64<<(i%64)}
            while m!=0{
                let j=word*64+m.trailing_zeros() as usize;
                m&=m-1;tested+=1;
                if h.n==6 && total[i]+total[j]+inner+2>144{continue}
                count+=1;
                let covered=(0..6).any(|z|proofs.forbids(marks[i][z],marks[j][z]));
                if !covered{whole+=1;assert!(extra.contains(&key(rows[i],rows[j])),"uncovered alignment {:?} {:?}",rows[i],rows[j])}
            }
        }
    }
    println!("VERIFIED {} unordered pairs, {} degree and common-neighbour survivors, {} after all numeric filters, {} required whole boards, {:?}",n as u64*(n+1) as u64/2,tested,count,whole,begin.elapsed())
}
fn main(){
    let start=Instant::now();
    let p=paley();check_cubics();unique(&p);
    let t=Table::new(&p);
    let mut args=std::env::args().skip(1);
    let file=args.next().expect("proof file");
    let proofs=boards::read(&file,&start);
    let mut cases=0;
    for s in args{
        let mut opts=s.split('=');let id=opts.next().unwrap();let (num,word)=id.split_once('/').unwrap_or(("6",id));
        let order=num.parse::<usize>().unwrap();assert!((3..=6).contains(&order));
        let w=word.parse::<u32>().unwrap();
        println!("checking word {}",w);
        let h=small(order,w);
        assert!(!h.clique(mask(order),4)&&!h.complement().clique(mask(order),4));
        let ext=opts.next().map(|f|read_cross(&p,&h,f)).unwrap_or_default();
        assert!(opts.next().is_none());
        audit(&p,&t,&h,&proofs,&ext);
        cases+=1
    }
    assert!(cases>0);
    println!("VERIFIED {} overlap classes, {:?}",cases,start.elapsed());
}
