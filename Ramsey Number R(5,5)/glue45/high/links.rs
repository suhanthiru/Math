// Check allowable contact patterns directly on the fixed part of a link.
// No R(3,5) list, complete link permutations or generator dictionary used here.
use std::rc::Rc;
#[derive(Default)]
struct Book{
    single:[u64;4],
    multi:Vec<u32>,
    count:u64,
}
fn append_contact(mut input:u32,x:u8)->u32{
    assert_ne!(x,0);
    // Descending order from the least significant byte upward.
    let mut lo=0;let mut shift=0;
    while input&255>u32::from(x){
        lo|=(input&255)<<shift;input>>=8;shift+=8;
    }
    lo|=u32::from(x)<<shift;
    if input!=0{lo|=input<<(shift+8)}
    lo
}
impl Book{
    fn contains(&self,key:u32)->bool{
        if key<256{return self.single[key as usize/64]>>(key%64)&1!=0}
        self.multi.binary_search(&key).is_ok()
    }
    fn record(&mut self,data:&[u8]){
        self.count+=1;
        for sub in 1..1<<data.len(){
            let mut w=0;
            for i in Bits(sub){
                assert!(data[i]>0);
                w=(w<<8)|u32::from(data[i]);
            }
            if w<256{self.single[w as usize/64]|=1u64<<(w%64)}
            else{self.multi.push(w)}
        }
    }
}
fn make_book(mut g:Graph, p:usize)->Book{
    let l=g.n;
    let mut out=Book::default();
    let mut independent=vec![];
    for set in 0..1<<l{
        if !g.clique(set,2){
            assert!(set.count_ones()<=3);
            independent.push(set);
        }
    }
    let edges=g.edges();
    // The distinguished vertex x is isolated from T.
    g.n+=1;
    fn extend(out:&mut Book,g:&Graph,l:usize,sets:&[u32],data:&mut[u8],edges:i32,left:usize){
        if edges+4*(left as i32)<LIMIT{return}
        if left==0{
            assert_eq!(edges,g.edges());
            out.record(data);return
        }
        let n=g.n;
        let blue=g.complement();
        for (i,&v) in sets.iter().enumerate(){
            let row=v|(1<<l);
            if blue.clique(mask(n)^row,4){continue}
            let mut next=*g;next.n+=1;next.row[n]=row;
            for j in Bits(row){next.row[j]|=1<<n}
            data[n-l-1]=v as u8;
            extend(out,&next,l,&sets[i..],data,edges+row.count_ones() as i32,left-1)
        }
    }
    extend(&mut out,&g,l,&independent,&mut [0u8;4][..p],edges,p);
    out.multi.sort_unstable();out.multi.dedup();out
}
type Books=HashMap<(usize,usize,[u8;8]),Rc<Book>>;
struct OptionRow{
    row:u32,
    low:[u8;32],high:[u8;32],
    valid:Rc<Book>,
}
impl OptionRow{
    fn project(&self,v:u32)->u8{
        self.low[v as usize&31]|self.high[v as usize>>5]
    }
    fn build(row:u32,index:&[usize],valid:Rc<Book>)->Self{
        let mut o=Self{row,low:[0;32],high:[0;32],valid};
        for m in 0..32{
            for (j,&v) in index.iter().enumerate(){
                if (m<<(v/5*5))&(1<<v)!=0{
                    if v>=5{o.high[m]|=1<<j}else{o.low[m]|=1<<j}
                }
            }
        }
        o
    }
}
type Menu=[Vec<OptionRow>;5];
fn menu(graph:&Graph,k:usize,books:&mut Books)->Menu{
    let mut rows:Menu=std::array::from_fn(|_|vec![]);
    for w in 0u32..1<<graph.n{
        let n=w.count_ones() as usize;
        if !(5..=8).contains(&n)||graph.clique(w,3){continue}
        let mut map:Vec<usize>=Bits(w).collect();
        // A convenience for memoization. No assumption about canonical form.
        let deg=|v:usize|(graph.row[v]&w).count_ones();
        map.sort_unstable_by_key(|&v|(deg(v),Bits(graph.row[v]&w).map(deg).sum::<u32>()));
        let mut g=Graph{n,..Default::default()};
        let mut code=[0u8;8];
        for (i,&v) in map.iter().enumerate(){
            for (j,&u) in map.iter().enumerate(){
                if graph.adj(v,u){g.row[i]|=1<<j}
            }
            code[i]=g.row[i] as u8;
        }
        for p in 2..=4{
            if !(10..=k).contains(&(1+n+p)){continue}
            let list=books.entry((n,p,code)).or_insert_with(||Rc::new(make_book(g,p)));
            if list.count!=0{rows[p].push(OptionRow::build(w,&map,list.clone()))}
        }
    }
    rows
}
