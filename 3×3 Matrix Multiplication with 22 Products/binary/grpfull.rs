//! All lifts with six occurrences in a three-space and the center
//! anywhere in that space. The transverse term can be inside or outside.
//! Groups of equal projected first factors are represented by rank matrices.
#![allow(dead_code)]
include!("grp_core.rs");
use std::io::Write;
#[derive(Default,Debug)]
struct Total{
    st:Stats,balanced:u64,mixed:u64,inside:u64,external:u64,retest:u64,
}
impl Group {
    fn cuts(&self)->Vec<Pair>{
        let mut v=vec![];
        for a in 1..1<<self.len{for b in 1..1<<self.len{
            if !parity(a&b){continue}
            let mut x=0;let mut y=0;
            for k in 0..self.len{
                if a>>k&1!=0{x^=self.list[k].0}
                if b>>k&1!=0{y^=self.list[k].1}
            }
            v.push((x,y))
        }}
        assert_eq!(v.len(),[0,1,6,28][self.len]);v
    }
}
impl Grouping{
    fn restrict(&self,j:usize,choice:Pair)->Self{
        assert!(self.g[j].len>=2);
        let mut g=self.g.clone();
        let z=g[j].matrix()^atom(choice.0,choice.1);
        let u=Group::rank_factor(z);assert_eq!(u.len+1,g[j].len);
        g[j]=u;g.push(Group{len:1,list:[choice,(0,0),(0,0)]});
        Self::new(g)
    }
}
fn checklast(u:&Grouping,kind:usize,r:&Rules,v:M,pairs:[Pair;4],total:&mut Total)->bool{
    if kind&1!=0{
        for &choice in &pairs{
            total.inside+=1;
            if let Some(last)=tangent(u,r,v,choice,&pairs,&mut total.st){
                println!("HIT internal chosen {:?} pairs {:?} last {}",choice,pairs,last);
                return true
            }
        }
    }
    if kind&2!=0{
        for (j,z)in u.g.iter().enumerate(){
            for choice in z.cuts(){
                total.external+=1;
                // Relax compatibility of the last split with this specified
                // product, then require it on the positive cases.
                if let Some(mut last)=tangent(u,r,v,choice,&pairs,&mut total.st){
                    if z.len>1{
                        total.retest+=1;let f=u.restrict(j,choice);
                        if let Some(t)=tangent(&f,r,v,choice,&pairs,&mut total.st){last=t}
                        else{continue}
                    }
                    println!("HIT exterior chosen {:?} index {} pairs {:?} last {}",choice,j,pairs,last);
                    return true
                }
            }
        }
    }
    false
}
fn test(s:&[Term],v:[usize;3],z:[M;8],allow:&[usize],r:&Rules,total:&mut Total,kind:usize)->bool{
    total.st.starts+=1;
    let g=Grouping::initial(s);
    let engine=Engine::new(&g,r);
    let mut survives=false;
    let mut roots=vec![];
    for &a in allow{
        let masks=engine.scan(z[a],&g,r,&mut total.st);
        total.st.roots+=masks.len()as u64;
        if !masks.is_empty(){
            if !survives{total.st.survive+=1;survives=true}
            roots.push((a,masks))
        }
    }
    for &(a,ref ms)in &roots{
        for &m in ms{
            let x=z[a]^g.value(m);
            total.st.digest=total.st.digest.wrapping_mul(0x8348471d)^m;
            let h=g.refine(m);
            let q=Engine::new(&h,r);
            // A diagonal choice (two doubled directions).
            for &(t,_)in &roots{
                if t<=a{continue}
                let k=(1..8).find(|&i|!parity(i&t)&&!parity(i&a)).unwrap();
                let y=(1..8).find(|&i|parity(i&k)).unwrap();
                let point=(0..3).fold(0,|j,i|j^(v[i]*((k>>i)&1)));
                let second=q.scan(z[t],&h,r,&mut total.st);
                total.st.seconds+=second.len()as u64;
                for n in second{
                    let w=z[t]^h.value(n);let u=h.refine(n);total.balanced+=1;
                    for (i,j)in splits(x){for (l,d)in splits(w){
                        if checklast(&u,kind,r,z[y],[i,j,l,d],total){
                            println!("balanced point {} r {} t {} m {} n {}",point,a,t,m,n);
                            return true
                        }
                    }}
                }
            }
            // Two singletons and one doubled direction.
            for t in 1..8{
                if t>=t^a{continue}
                let k=(1..8).find(|&i|!parity(i&t)&&!parity(i&a)).unwrap();
                let y=(1..8).find(|&i|parity(i&k)).unwrap();
                let point=(0..3).fold(0,|j,i|j^(v[i]*((k>>i)&1)));
                for (left,right)in splits(x){for(i,j)in[(left,right),(right,left)]{
                    let wish=z[t]^atom(i.0,i.1);
                    let second=q.scan(wish,&h,r,&mut total.st);
                    total.st.seconds+=second.len()as u64;
                    for n in second{
                        let w=wish^h.value(n);let u=h.refine(n);total.mixed+=1;
                        for (l,d)in splits(w){
                            if checklast(&u,kind,r,z[y],[i,j,l,d],total){
                                println!("mixed point {} r {} t {} m {} n {}",point,a,t,m,n);
                                return true
                            }
                        }
                    }
                }}
            }
        }
    }
    false
}
fn main(){
    // id file start stop kind(1=inside,2=external,3=both) work [block size]
    let a=std::env::args().skip(1).collect::<Vec<_>>();
    let id=a[0].parse::<usize>().unwrap();
    let head=a[2].parse::<usize>().unwrap();
    let stop=a[3].parse::<usize>().unwrap();
    let kind=a[4].parse::<usize>().unwrap();assert!((1..=3).contains(&kind));
    let mut file=std::fs::File::create(&a[5]).unwrap();
    let step=a.get(6).map(|s|s.parse::<usize>().unwrap()).unwrap_or(128);
    let r=Rules::new();
    let (_,lb,b)=table()[id].clone();assert_eq!(lb,17);
    let w=reduce(&(1..512).filter(|&x|b.iter().all(|&y|!parity(x&y))).collect::<Vec<_>>());
    assert_eq!(w.len(),3);let v=[w[0],w[1],w[2]];
    let allow=(1..8).filter(|&z|(1..8).filter(|&j|!parity(z&j)&&rank((0..3).fold(0,|x,k|x^(((j>>k)&1)*v[k])))==1).count()>=2).collect::<Vec<_>>();
    println!("{} {:?} allowed {:?}",id,v,allow);
    let funcs=(0..512).map(|f|v.iter().enumerate().map(|(i,&p)|(parity(f&p)as usize)<<i).sum::<usize>()).collect::<Vec<_>>();
    let z=std::array::from_fn(|j|target(funcs.iter().position(|&i|i==j).unwrap()));
    let raw=std::fs::read(&a[1]).unwrap();assert_eq!(raw.len()%102,0);
    let last=stop.min(raw.len()/102);assert!(head<last);
    let time=std::time::Instant::now();
    for lo in (head..last).step_by(step){
        let hi=(lo+step).min(last);
        let mut total=Total::default();
        for (l,row)in raw[lo*102..hi*102].chunks_exact(102).enumerate(){
            let s=row.chunks_exact(6).map(|u|std::array::from_fn(|i|u16::from_le_bytes([u[2*i],u[2*i+1]])as usize)).collect::<Vec<Term>>();
            assert_eq!(s.len(),17);assert!(s.windows(2).all(|x|x[0][0]<=x[1][0]));
            assert!(s.iter().all(|t|t.iter().all(|&x|x>0&&x<512)));
            for &x in &b{assert_eq!(residual(&s,x),0)}
            if test(&s,v,z,&allow,&r,&mut total,kind){println!("index {} {:?}",lo+l,s);return}
        }
        let t=&total.st;
        assert_eq!(t.starts as usize,hi-lo);
        assert_eq!(total.balanced+total.mixed,t.seconds);
        assert_eq!(t.success,total.retest);
        let line=format!("{} {} {} {} {} {} {} {} {} {} {} {} {} {} {} {} {} {} {:016x}",lo,hi,t.starts,t.systems,t.solved,t.tries,t.adm,t.roots,t.survive,total.balanced,total.mixed,total.inside,total.external,total.retest,t.tan,t.relaxed,t.success,t.seconds,t.digest);
        writeln!(file,"{}",line).unwrap();
        println!("{} {} {:.3}",id,line,time.elapsed().as_secs_f64())
    }
}
