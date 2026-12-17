//! Plane of type 411/413 missing its center. Lists are reduced at equal B.
#![allow(dead_code)]
mod space;
include!("fiber_core.rs");
include!("plane_core.rs");
include!("leafpart.rs");
include!("leafbasis.rs");
include!("leafscan.rs");
use std::io::Write;
#[derive(Clone)]
struct Part{f:FVariant, singles:Vec<usize>}
fn variants(f:&Full,g:&Component,only:usize)->Vec<Part>{
    let p=points(g);
    let dim=g.mask.count_ones()as usize;
    let mut vals=vec![];
    for q in &p{
        let mut w=0;let mut h=q.m;
        while h!=0{let [a,b,_]=f[h.trailing_zeros()as usize];w^=av(a,b);h&=h-1}
        assert_eq!(w,av(q.a,q.b))
    }
    choose(&p,dim,[0;18],&mut vec![],&mut |u|{
        if u.windows(3).any(|w|w[0].b==w[2].b){return}
        let atoms=paired(f,u);
        let mut ranges=vec![];let mut s=0;
        let mut singles=vec![];
        while s<dim{
            let t=s+if s+1<dim&&u[s].b==u[s+1].b{2}else{1};
            ranges.push(s..t);
            if t==s+1{singles.push(atoms[s].1)}
            s=t
        }
        let mut cand=vec![];
        for r in &ranges{
            if r.len()!=1{continue}
            let i=r.start;let p=u[i].a;
            if (only==1&&p==1)||(only==2&&p!=1){continue}
            for y in &ranges{
                if i==y.start{continue}
                let a=ordered(&y.clone().map(|j|u[j].a).collect::<Vec<_>>());
                let Some(m)=a.iter().position(|&x|x==p)else{continue};
                let c=ordered(&y.clone().map(|j|atoms[j].1).collect::<Vec<_>>());
                for n in 1..c.len(){
                    if parity(m&n)&&atoms[i].1!=c[n]{cand.push((u[i].b,c[n]))}
                }
            }
        }
        cand.sort_unstable();cand.dedup();
        vals.push(Part{f:FVariant{atoms,cand},singles})
    });
    vals
}

// Each component contributing C column zero includes a point at the leaf.
fn gates(part:&Part,v:&Input)->(usize,[u8;512],usize){
    let mut e=[0;9];let mut w=[0usize;8];let mut r=0;
    let mut span=[[0;9];8];
    let mut n=0;
    for &(b,c)in &part.f.atoms{
        if c&73==0{continue}
        n+=1;r+=r9(b,&mut e);
        for u in 1..8{let s=(u&1)|((u&2)<<2)|((u&4)<<4);
            if parity(s&c){r9(b,&mut span[u]);w[u]+=1}
        }
    }
    let mut m=[0u8;512];
    if r>=4{
        for u in 1..8{
            let s=(u&1)|((u&2)<<2)|((u&4)<<4);
            for j in 1..4{let t=contract_c(v.lt[j],s);
                if r9(t,&mut span[u].clone())==0{m[0]|=1<<j}
            }
        }
    }
    (r,m,n)
}
fn minr(part:&Part,v:&Input,h:usize,extra:Pair)->usize{
    let mut ok=0;
    if h<5{
        if h<4||extra.1&73==0{return 0}
        let mut e=[0;9];for &(b,c)in &part.f.atoms{if c&73!=0{r9(b,&mut e);}}
        if r9(extra.0,&mut e)==0{return 0}
    }
    for u in 1..8{
        let s=(u&1)|((u&2)<<2)|((u&4)<<4);
        let mut e=[0;9];
        for &(b,c)in &part.f.atoms{if parity(s&c){r9(b,&mut e);}}
        let y=if parity(s&extra.1){extra.0}else{0};
        for j in 1..4{
            if r9(y^contract_c(v.lt[j],s),&mut e.clone())==0{ok|=1<<j}
        }
    }ok
}
fn main(){
    let raw=std::fs::read("leafall.bin").unwrap();let mut st=BTreeMap::new();
    let mut log=std::fs::File::create("mg.status").unwrap();let start=std::time::Instant::now();
    let mut total=[0u64;8];
    for (idx,a)in raw.chunks_exact(104).enumerate(){
        let (t,f)=row(a);let v=Input::new(t);let groups=decompose(&f);
        let g=groups.iter().find(|g|g.all.iter().any(|w|w.a==1)).unwrap();
        let parts=variants(&f,g,1);
        for j in 0..17{if f[j][2]&73!=0{assert_ne!(g.mask>>j&1,0)}}
        let mut valid=0;let mut oq=0;let mut iq=0;let mut used=0;
        for p in &parts{
            let(h,_,n)=gates(p,&v);
            let x=st.entry((t&1,h,n)).or_insert([0u64;4]);
            x[0]+=1;
            let o=minr(p,&v,h,(0,0))!=0;
            if o{oq+=1;x[1]+=1}
            let mut any=false;
            for &q in &p.f.cand{if minr(p,&v,h,q)!=0{iq+=1;x[2]+=1;any=true}}
            if any{x[3]+=1}
            if any||o{valid+=1}
            if h>=5{used+=1}
        }
        let mut others=1;let mut nq=0;
        if valid>0{for u in &groups{if u.mask!=g.mask{let w=variants(&f,u,1);others*=w.len() as u64;nq+=w.iter().map(|v|v.f.cand.len()).sum::<usize>()}}}
        total[0]+=1;total[1]+=parts.len()as u64;total[2]+=valid;total[3]+=oq;total[4]+=iq;total[5]+=(valid!=0)as u64;total[6]+=valid*others;total[7]+=iq*others;
        if idx<64||valid*others>200000||idx%4096==4095{writeln!(log,"{} {} {} {} {} {} {} {} {} {:?} {:.3}",idx,t,parts.len(),valid,oq,iq,used,others,nq,total,start.elapsed().as_secs_f64()).unwrap()}
    }
    println!("{:?} {:.3}",total,start.elapsed().as_secs_f64());
    for(x,a)in st{println!("{:?} {:?}",x,a)}
}
