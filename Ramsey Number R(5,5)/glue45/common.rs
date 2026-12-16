// A simple graph, adjacency represented by the low n bits of each row.
#[derive(Clone,Copy,Debug,Default)]
struct Graph { n:usize, row:[u32;24] }

#[derive(Clone,Copy)]
struct Bits(u32);
impl Iterator for Bits {
    type Item=usize;
    fn next(&mut self)->Option<usize>{
        if self.0==0 {None} else {
            let i=self.0.trailing_zeros() as usize;
            self.0&=self.0-1;
            Some(i)
        }
    }
}
fn mask(n:usize)->u32 {(1u32<<n)-1}
impl Graph {
    fn ok(&self){
        assert!(self.n<=24);
        for i in 0..self.n {
            assert_eq!(self.row[i]&(!mask(self.n) | 1<<i),0);
            for j in 0..i {assert_eq!(self.adj(i,j),self.adj(j,i));}
        }
    }
    fn adj(&self,i:usize,j:usize)->bool {self.row[i]>>j&1==1}
    fn sub(&self,order:&[usize])->Graph{
        let mut g=Graph{n:order.len(),..Graph::default()};
        for (x,&i) in order.iter().enumerate(){
            for (y,&j) in order.iter().enumerate(){
                g.row[x]|=((self.row[i]>>j)&1)<<y;
            }
        }
        g
    }
    fn complement(&self)->Graph{
        let mut g=*self;
        for i in 0..g.n {g.row[i]^=mask(g.n)^(1<<i);}
        g
    }
    fn clique(&self, left:u32, size:u32)->bool{
        if size==1{return left!=0;}
        let mut x=left;
        while x.count_ones()>=size{
            let i=x.trailing_zeros() as usize;
            x&=x-1;
            if self.clique(x&self.row[i],size-1){return true;}
        }
        false
    }
}
// Backtracking isomorphism with m pointwise fixed initial vertices. The
// prefilter may collide. A successful identification always checks all edges.
fn same(a:&Graph,b:&Graph,m:usize)->bool{
    if a.n!=b.n{return false;}
    let mut poss=[0u32;24];
    for i in 0..a.n{
        for j in 0..a.n{
            if ((i>=m && j>=m)||i==j) && a.row[i].count_ones()==b.row[j].count_ones()
                && (a.row[i]^b.row[j])&mask(m)==0 {poss[i]|=1<<j;}
        }
        if poss[i]==0{return false;}
    }
    fn dfs(a:&Graph,b:&Graph,todo:u32,candidates:&[u32;24])->bool{
        if todo==0{return true;}
        let v=Bits(todo).min_by_key(|&i|candidates[i].count_ones()).unwrap();
        let rem=todo^(1<<v);
        'images:for j in Bits(candidates[v]){
            let mut q=*candidates;
            for i in Bits(rem){
                q[i]&=!(1<<j);
                q[i]&=if a.adj(v,i){b.row[j]}else{!b.row[j]};
                if q[i]==0{continue 'images;}
            }
            if dfs(a,b,rem,&q){return true;}
        }
        false
    }
    dfs(a,b,mask(a.n),&poss)
}
// This is used only as a bucket index. Modular arithmetic intentional.
fn invariant(g:&Graph,m:usize)->u64{
    fn mix(mut x:u64)->u64{
        x=x.wrapping_add(0x9e3779b97f4a7c15);
        x=(x^(x>>30)).wrapping_mul(0xbf58476d1ce4e5b9);
        x=(x^(x>>27)).wrapping_mul(0x94d049bb133111eb);
        x^(x>>31)
    }
    let mut h=[0u64;24];
    for i in 0..g.n{h[i]=mix(if i<m{100+i as u64}else{g.row[i].count_ones() as u64});}
    for _ in 0..3{
        let prev=h;
        for i in 0..g.n{
            let mut s=prev[i].rotate_left(11);
            for j in Bits(g.row[i]){s=s.wrapping_add(prev[j]);}
            h[i]=mix(s);
        }
    }
    h[..g.n].iter().fold(0,|s,&x|s.wrapping_add(x))
}

fn decode(line:&str)->Graph{
    let b=line.as_bytes();
    assert!(b.len()==47 && b[0]==b'W' && b.iter().all(|&c|(63..=126).contains(&c)));
    let mut g=Graph{n:24,..Default::default()};
    let mut i=0;let mut j=1;
    for &c in &b[1..]{
        for k in (0..6).rev(){
            if (c-63)>>k&1==1{g.row[i]|=1<<j;g.row[j]|=1<<i;}
            i+=1;
            if i==j{j+=1;i=0;}
        }
    }
    assert_eq!((i,j),(0,24));
    g
}

type Perm=[usize;7];
fn permutations(n:usize)->Vec<Perm>{
    assert!(n<=7);
    let mut p=[0,1,2,3,4,5,6];let mut v=Vec::new();
    fn step(n:usize,k:usize,p:&mut Perm,v:&mut Vec<Perm>){
        if k==n{v.push(*p);return;}
        for i in k..n{p.swap(i,k);step(n,k+1,p,v);p.swap(i,k);}
    }
    step(n,0,&mut p,&mut v);v
}
