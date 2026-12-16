include!("local17.rs");
include!("domain.rs");
fn shift(v:u32,q:&[usize;17])->u32{Bits(v).map(|j|1u32<<q[j]).sum()}
struct Mix<'a>{
    t:&'a Domain,g:&'a Graph,root:usize,cap:[i32;128],
    values:Assignment,rows:Vec<Assignment>,count:u64,visits:u64,limit:u64,store:bool,
    total:u32,
}
impl<'a> Mix<'a>{
    fn new(t:&'a Domain,g:&'a Graph)->Self{
        Self{t,g,root:(0..7).max_by_key(|&i|g.row[i].count_ones()).unwrap(),cap:[16;128],
        values:[0;7],rows:vec![],count:0,visits:0,limit:0,store:false,total:0}
    }
    fn canonical(&self)->bool{
        let first=self.values[self.root];
        for q in &self.t.group{
            if shift(first,q)!=first{continue}
            for &v in &self.values{
                let w=shift(v,q);
                if w<v{return false}
                if w>v{break}
            }
        }
        true
    }
    fn walk(&mut self,left:u32,d:&[Vec<u64>],used:u32){
        if used>self.total{return}
        if left==0{
            if self.canonical(){self.count+=1;if self.store{self.rows.push(self.values)}}
            return
        }
        self.visits+=1;
        let t=self.t;
        let i=Bits(left).min_by_key(|&j|(d[j].iter().map(|x|x.count_ones()).sum::<u32>(),7-self.g.row[j].count_ones())).unwrap();
        let next=left^(1<<i);let earlier=127^left;
        let mut child:Vec<_>=(0..7).map(|v|if next>>v&1==1{vec![0u64;t.stride]}else{vec![]}).collect();
        let mut checks=vec![];
        for j in Bits(earlier&self.g.row[i]){
            let pair=(1<<i)|(1<<j);
            let m=t.all^self.values[j];
            let c=self.cap[pair];
            if c<8{checks.push((m,c))}
            for k in Bits(earlier&mask(j)&self.g.row[i]&self.g.row[j]){
                let c=self.cap[pair|(1<<k)];
                if c<4{checks.push((m&!self.values[k],c))}
            }
        }
        for (chunk,&v) in d[i].iter().enumerate(){
            let mut options=v;
            'rows:while options!=0{
                let id=64*chunk+options.trailing_zeros() as usize;options&=options-1;
                let x=t.row[id];self.values[i]=x;
                let charge=used+(t.all^x).count_ones();
                if charge+next.count_ones()*(t.all.count_ones()-8)>self.total{continue}
                for &(m,c) in &checks{if (m&!x).count_ones() as i32>c{continue 'rows}}
                for j in Bits(next){
                    let c=self.g.adj(i,j) as usize;
                    let start=id*t.stride;
                    let pair=&t.compatible[c][start..start+t.stride];
                    for k in 0..t.stride{child[j][k]=d[j][k]&pair[k]}
                    for k in Bits(earlier){
                        if self.g.adj(i,k) as usize!=c||self.g.adj(j,k) as usize!=c{continue}
                        let y=self.values[k];
                        let hits=if c==1{t.all^(x|y)}else{x&y};
                        let p=&t.triple[c][hits as usize];assert_eq!(p.len(),t.stride);
                        for k in 0..t.stride{child[j][k]&=p[k]}
                    }
                    if child[j].iter().all(|x|*x==0){continue 'rows}
                }
                self.walk(next,&child,charge);
                if self.limit>0&&self.count>=self.limit{return}
            }
        }
    }
    fn run(&mut self,known:Option<&Assignment>,keep:bool,limit:u64){
        let t=self.t;
        assert_eq!(self.g.n,7);
        assert!(!self.g.clique(127,4)&&!self.g.complement().clique(127,4));
        self.rows.clear();self.count=0;self.visits=0;self.store=keep;self.limit=limit;
        let mut d=t.domains(self.g,true);
        let inner=(0..7).map(|j|self.g.row[j].count_ones()).sum::<u32>();
        self.total=7*24-inner-2;
        if let Some(a)=known{
            assert_eq!(t.all,mask(16));
            self.total-=a.iter().map(|x|17-x.count_ones()).sum::<u32>();
            for h in 1..128u32{
                let k=h.count_ones();
                if k>3||Bits(h).any(|j|(self.g.row[j]&h).count_ones()!=k-1){continue}
                let common=Bits(h).fold(127,|x,j|x&self.g.row[j]).count_ones();
                let miss=Bits(h).fold(mask(17),|x,j|x&!a[j]).count_ones();
                let cap=[0,24,13,4][k as usize]-(common+miss) as i32;
                self.cap[h as usize]=cap;
                if cap<0{return}
            }
        }else{
            assert_eq!(t.all,mask(17));
            self.total-=56;
            for i in 0..7{self.cap[1<<i]=16-self.g.row[i].count_ones() as i32}
        }
        for z in 0..7{
            for (i,&x) in t.row.iter().enumerate(){
                if (t.all^x).count_ones() as i32>self.cap[1<<z]{d[z][i/64]&=!(1u64<<(i%64))}
            }
        }
        self.walk(127,&d,0)
    }
}
fn main(){
    let start=Instant::now();
    let p=paley();
    let codes=std::fs::read_to_string("r44_16.g6").unwrap();
    let sides:Vec<_>=codes.lines().map(decode16).collect();
    let b=Domain::new(&p);
    let a:Vec<_>=sides.iter().map(Domain::new).collect();
    let mut args=std::env::args().skip(1);
    let cap=args.next().unwrap().parse::<u64>().unwrap();
    for s in args{
        let w=s.parse::<u32>().unwrap();let g=small(7,w);
        let mut t=Mix::new(&b,&g);
        t.run(None,true,0);println!("word {} first {} visited {} {:?}",w,t.count,t.visits,start.elapsed());
        for (k,q) in a.iter().enumerate(){
            let mut h=Mix::new(q,&g);
            let mut total=0;let mut used=0;let mut v=0;
            for row in &t.rows{
                h.run(Some(row),false,if cap>0{cap-total}else{0});
                total+=h.count;used+=1;v+=h.visits;
                if cap>0&&total>=cap{break}
            }
            println!("word {} side {} total {} over {} rows and {} nodes cut {} {:?}",w,k,total,used,v,cap>0&&total>=cap,start.elapsed());
        }
    }
}
