// Check allowable contact patterns directly on the fixed part of a link.
// No R(3,5) list, complete link permutations or generator dictionary used here.
use std::rc::Rc;
#[derive(Default)]
struct Book{
    single:[u64;4],
    multi:Vec<u32>,
    mask:usize,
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
        if key==0{return false}
        if key<256{return self.single[key as usize/64]>>(key%64)&1!=0}
        let mut j=Self::head(key,self.mask);
        loop{
            let w=self.multi[j];if w==key{return true}if w==0{return false}
            j=(j+1)&self.mask
        }
    }
    #[inline]
    fn head(w:u32,m:usize)->usize{
        let v=w.wrapping_mul(0x9e3779b1);
        ((v>>16)^v) as usize&m
    }
    fn build(&mut self){
        self.multi.sort_unstable();self.multi.dedup();
        let n=(self.multi.len()*3+1).next_power_of_two();
        self.mask=n-1;
        let mut slots=vec![0;n];
        for key in self.multi.drain(..){
            assert!(key>=256);
            let mut k=Self::head(key,self.mask);
            while slots[k]!=0{k=(k+1)&self.mask}
            slots[k]=key
        }
        self.multi=slots;
        for &key in &self.multi{if key!=0{assert!(self.contains(key))}}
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
fn make_book(mut g:Graph, p:usize, filter:Rule)->Book{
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
    fn extend(out:&mut Book,g:&Graph,l:usize,sets:&[u32],data:&mut[u8],edges:i32,left:usize,filter:Rule){
        if edges+4*(left as i32)<filter.minimum(){return}
        if left==0{
            assert_eq!(edges,g.edges());
            if filter.accept(g){out.record(data)}return
        }
        let n=g.n;
        let blue=g.complement();
        for (i,&v) in sets.iter().enumerate(){
            let row=v|(1<<l);
            if blue.clique(mask(n)^row,4){continue}
            let mut next=*g;next.n+=1;next.row[n]=row;
            for j in Bits(row){next.row[j]|=1<<n}
            // Add one to the projected mask, so the empty mask has its own positive code.
            data[n-l-1]=u8::try_from(v+1).unwrap();
            extend(out,&next,l,&sets[i..],data,edges+row.count_ones() as i32,left-1,filter)
        }
    }
    extend(&mut out,&g,l,&independent,&mut [0u8;4][..p],edges,p,filter);
    out.build();out
}
type Books=HashMap<(usize,usize,[u8;8]),Rc<Book>>;
struct OptionRow{
    row:u32,
    low:[u8;32],high:[u8;64],
    valid:Rc<Book>,
}
impl OptionRow{
    fn project(&self,v:u32)->u8{
        (self.low[v as usize&31]|self.high[v as usize>>5]).checked_add(1).unwrap_or(0)
    }
    fn build(row:u32,index:&[usize],valid:Rc<Book>)->Self{
        let mut o=Self{row,low:[0;32],high:[0;64],valid};
        for m in 0..64{
            for (j,&v) in index.iter().enumerate(){
                if (v<5&&m<32&&m>>v&1!=0)||(v>=5&&m>>(v-5)&1!=0){
                    if v>=5{o.high[m]|=1<<j}else{o.low[m]|=1<<j}
                }
            }
        }
        o
    }
}
type Menu=[Vec<OptionRow>;5];
fn menu(graph:&Graph,filter:Rule,books:&mut Books,tight:&[u32;11])->Menu{
    let mut rows:Menu=std::array::from_fn(|_|vec![]);
    for w in 0u32..1<<graph.n{
        let n=w.count_ones() as usize;
        if !(5..=8).contains(&n)||graph.clique(w,3){continue}
        let missing=mask(graph.n)^w;
        if Bits(missing).any(|i|tight[i]&missing!=0){continue}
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
        let p=9-n;
        {
            let list=books.entry((n,p,code)).or_insert_with(||Rc::new(make_book(g,p,filter)));
            if list.count!=0{rows[p].push(OptionRow::build(w,&map,list.clone()))}
        }
    }
    rows
}
