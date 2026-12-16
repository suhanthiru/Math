//! Smith parity at a cut edge between the two circuits of a 2-factor.
//! Input is a sequence of census rows for connected simple cubic graphs, n <= 22.
//! Enumerate 2-factors by perfect matchings and near-spanning cycles by paths.
//! Also count unordered pairs of matchings with zero or one common edge.
use std::io::{self, BufRead};
const N:usize=22;
const M:usize=3*N/2;
struct Graph {
    n:usize, m:usize, adj:[u32;N], id:[[usize;N];N], ends:[(usize,usize);M]
}
fn take(bits:&mut u32)->usize {
    let i=bits.trailing_zeros() as usize;
    *bits&=*bits-1; i
}
impl Graph {
    fn parse(s:&str)->Self {
        let n=usize::from(s.as_bytes()[0]-63);
        let mut g=Graph{n,m:0,adj:[0;N],id:[[M;N];N],ends:[(N,N);M]};
        assert!((4..=N).contains(&n)&&n%2==0);
        let mut k=0;
        for v in 0..n {
            for u in 0..v {
                let b=s.as_bytes()[1+k/6]-63;
                if b&(32>>(k%6))!=0 {
                    g.adj[u]|=1<<v;g.adj[v]|=1<<u;
                    g.id[u][v]=g.m;g.id[v][u]=g.m;g.ends[g.m]=(u,v);g.m+=1;
                }
                k+=1;
            }
        }
        assert!(g.m==3*n/2 && g.adj[..n].iter().all(|x|x.count_ones()==3));
        g
    }
    fn matchings(&self,free:u32,mates:&mut [usize;N],mask:u64,t:&mut Factors) {
        if free!=0 {
            let mut q=free;
            let mut u=0;let mut deg=4;
            while q!=0 {
                let v=take(&mut q);
                let b=(self.adj[v]&free).count_ones();
                if b<deg {u=v;deg=b;if deg<=1{break;}}
            }
            let mut vset=free&self.adj[u];
            while vset!=0 {
                let v=take(&mut vset);
                mates[u]=v;mates[v]=u;
                self.matchings(free^(1<<u)^(1<<v),mates,mask|(1<<self.id[u][v]),t)
            }
            return;
        }
        t.all.push(mask);
        // Trace the component of 0. Only a second component is relevant.
        let cycle=|start:usize|->u32{
            let mut seen=0;
            let mut u=start;
            loop {
                seen|=1<<u;
                let mut next=self.adj[u]&!seen&!(1<<mates[u]);
                if next==0{return seen;}
                u=take(&mut next);
            }
        };
        let x=cycle(0);
        let y=((1<<self.n)-1)^x;
        if y==0 {t.hamilton+=1;return;}
        if cycle(y.trailing_zeros() as usize)!=y{return;}
        let mut join=0;
        let mut todo=x;
        while todo!=0 {
            let u=take(&mut todo);
            if y>>mates[u]&1==1 {join|=1<<self.id[u][mates[u]];}
        }
        t.two.push((mask,join));
    }
    fn path(&self,v:usize,end:usize,free:u32,mask:u64,res:&mut (u64,u64)) {
        if free==0 {
            if self.adj[v]>>end&1!=0 {
                res.0+=1;
                res.1^=mask|(1<<self.id[v][end]);
            }
            return;
        }
        if self.adj[end]&free==0{return;}
        let mut cand=self.adj[v]&free;
        while cand!=0 {
            let w=take(&mut cand);
            self.path(w,end,free^(1<<w),mask|(1<<self.id[v][w]),res)
        }
    }
    fn near(&self,e:usize)->(u64,u64) {
        let (u,v)=self.ends[e];
        let gone=(1<<u)|(1<<v);
        let mut left=self.adj[u]&!gone;
        if left&self.adj[v]!=0{return (0,0);}
        // In G-u-v the selected terminal has degree two. Its two neighbors
        // determine the first and last steps, so each cycle is seen once.
        let r=take(&mut left);
        let mut q=self.adj[r]&!gone;
        assert_eq!(q.count_ones(),2);
        let s=take(&mut q);let d=take(&mut q);
        let free=((1<<self.n)-1)&!(gone|(1<<r)|(1<<s)|(1<<d));
        let mut res=(0,0);
        self.path(s,d,free,(1<<self.id[r][s])|(1<<self.id[r][d]),&mut res);
        res
    }
}
#[derive(Default)]
struct Factors {hamilton:u64,two:Vec<(u64,u64)>,all:Vec<u64>}
fn main(){
    let mut stats=[[0u64;35];N+1];
    for line in io::stdin().lock().lines() {
        let row=line.unwrap();
        let cols:Vec<_>=row.split('\t').collect();
        let g=Graph::parse(cols[0]);
        let mut a=Factors::default();
        g.matchings((1<<g.n)-1,&mut [0;N],0,&mut a);
        let s=&mut stats[g.n];
        s[0]+=1;s[1]+=a.hamilton;s[2]+=a.two.len() as u64;
        let p:Vec<_>=a.two.iter().filter_map(|&(m,x)|(m==x).then_some(m)).collect();
        if !p.is_empty(){
            s[3]+=1;s[4]+=p.len() as u64;s[5]=s[5].max(p.len() as u64);
            let first=p.iter().fold(0,|t,&m|t^m)==0;
            let second=first&&(0..g.m).all(|i|p.iter().filter(|&&m|m>>i&1!=0).fold(0,|t,&m|t^m)==0);
            if first{s[6]+=1;assert!(p.len()>=4);}
            if second{s[7]+=1;assert!(p.len()>=8);}
            if a.hamilton==0{s[8]+=1;}
        }
        let w=if cols[4]=="-"{None}else{Some(u64::from_str_radix(cols[4],16).unwrap())};
        s[16]+=a.all.len() as u64;
        let (mut disjoint,mut pairs,mut singles)=(0u64,0u64,0u64);
        let mut single_edges=vec![0u64;a.all.len()];
        let mut extends=vec![false;a.all.len()];
        for (i,&x) in a.all.iter().enumerate(){
            for (j,&y) in a.all[..i].iter().enumerate(){
                let z=x&y;
                if z==0 {disjoint+=1;extends[i]=true;extends[j]=true;}
                else if z&(z-1)==0 {pairs+=1;singles|=z;single_edges[i]|=z;single_edges[j]|=z;}
            }
        }
        assert_eq!(disjoint>0,w.is_some());
        assert_eq!(disjoint%3,0);
        if let Some(white)=w{
            assert_eq!(singles&!white,0);
            let odd_gap=single_edges.iter().zip(extends).fold(0u64,|s,(&x,y)|if y{s|x}else{s});
            let k=singles.count_ones() as u64;
            let h=odd_gap.count_ones() as u64;
            s[17]+=1;s[18]+=disjoint;s[19]+=pairs;s[20]+=k;s[21]+=h;
            s[22]+=(k==0)as u64;s[23]+=(h==0)as u64;
            if cols[2].parse::<usize>().unwrap()>3{
                s[24]+=1;s[25]+=pairs;s[26]+=k;s[27]+=h;
                s[28]+=(k==0)as u64;s[29]+=(h==0)as u64;
                s[30]+=(singles==white)as u64;
                if s[24]==1||k<s[31]{s[31]=k;s[32]=0;}
                if s[24]==1||h<s[33]{s[33]=h;s[34]=0;}
                s[32]+=(k==s[31])as u64;
                s[34]+=(h==s[33])as u64;
            }
        }
        if a.hamilton!=0{continue}
        s[9]+=1;
        for i in 0..g.m {
            let mut b=0;let mut z=0u64;
            for &(m,x) in &a.two {
                if x>>i&1!=0 {b+=1;z^=m;}
            }
            let (count,trace)=g.near(i);
            assert!(b%2==0&&z==trace,"{} edge {i} join {b} {z:x} path {trace:x}",cols[0]);
            s[10]+=1;s[11]+=b;s[12]+=count;
            if count>0 {
                assert!(singles>>i&1!=0);
                s[13]+=1;
                if let Some(mask)=w {assert!(mask>>i&1!=0);s[14]+=1;}
            }
            if trace!=0{s[15]+=1;}
        }
    }
    println!("n,graphs,hamiltonian_cycles,two_circuit_factors,permutation_graphs,permutation_factors,max_per_graph,even_incidence,even_pairs,nonhamiltonian_permutation_graphs,nonhamiltonian_graphs,rows_checked,spoke_incidences,cycles_missing_ends,edges_with_such_cycles,of_those_colorable,nonzero_rows,perfect_matchings,colorable,disjoint_pairs,single_pairs,single_edges,odd_gap_edges,zero_single,zero_odd_gap,trianglefree_colorable,tf_single_pairs,tf_single_edges,tf_odd_gap_edges,tf_zero_single,tf_zero_odd_gap,tf_all_white_single,tf_min_single,tf_min_single_attained,tf_min_odd_gap,tf_min_odd_gap_attained");
    for (n,s) in stats.iter().enumerate().filter(|(_,s)|s[0]>0){
        print!("{n}");for j in s {print!(",{j}");}println!();
    }
}
