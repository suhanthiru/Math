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
fn rank1(mut m:M)->bool{
    if m==0{return false}
    let b=m>>(9*(m.trailing_zeros()/9))&511;
    while m!=0{let t=m&511;if t!=0&&t!=b{return false}m>>=9}
    true
}
#[derive(Default,Debug)]
struct Cnt{trials:u64,qs:u64,both:u64,tail:u64,raw:u64,seen:u64}
fn cheap(z:&Batch)->Kernel{
    let p=(1usize..16).map(|v|{
        let i=v.trailing_zeros()as usize;
        let mut a=[0;4];let mut l=0;
        for j in 0..4{if j!=i{a[l]=(1<<j)|((v>>j&1)<<i);l+=1}}
        a
    }).collect::<Vec<_>>();
    Kernel::new(z,&p,5)
}
fn check_one(k:&Kernel,y:M,mask:u64,s:&mut Cnt)->Option<(M,u64)>{
    s.tail+=1;
    let mut a=[0u64;16];
    for i in 0..4{
        let v=contract_c(y,PROBE[i])as u64;
        for j in 0..1<<i{a[j+(1<<i)]=a[j]^v}
    }
    'row:for e in &k.rows{
        let mut v=0;
        for j in 0..3{v|=a[e.probe[j]]<<(9*j)}
        while v&((1u64<<27)-1)!=0{
            let r=e.p[v.trailing_zeros()as usize];if r==0{continue 'row}v^=r
        }
        let mut z=(v>>27)as u32;let mut x=y^Kernel::ev(&k.tables,z);
        s.raw+=1u64<<e.ker.len();
        for j in 0usize..1<<e.ker.len(){
            if j!=0{let (u,w)=e.ker[j.trailing_zeros()as usize];x^=u;z^=w}
            if rank1(x){let ok=k.maps.memberships(z)&mask;if ok!=0{return Some((x,ok))}}
        }
    }
    None
}
struct D{probes:Vec<Vec<[usize;4]>>,cut:usize,audit:u64,only:usize,mode:usize}
fn process(z:&Batch,v:&Input,c:&mut Counts,s:&mut Cnt,d:&D)->bool{
    c.batches+=1;c.bases+=z.fs.len()as u64;c.dimension+=z.basis.len()as u64;
    c.maxdim=c.maxdim.max(z.basis.len());
    let audit=c.batches<=d.audit;
    if audit||c.batches<=1{for f in &z.fs{v.audit(f)}}
    if d.mode==0{return false}
    let j=if z.basis.len()<=d.cut{4}else if z.basis.len()<=27{5}else{6};
    let eng=Kernel::new(z,&d.probes[j-4],j);
    let mut tail=None;
    let mut root:[Vec<Hit>;8]=std::array::from_fn(|_|vec![]);
    for &(q,m)in &z.qs{
        s.qs+=1;
        let b=atom(q.0,q.1);
        for r in 1..8{
            let y=v.lt[r]^b;
            eng.scan(y,&mut root[r],m,c);
            if audit{
                let mut all=BTreeMap::new();
                for (i,f)in z.fs.iter().enumerate(){if m>>i&1!=0{
                    let mut x=y;
                    for l in 0usize..1<<17{
                        if l!=0{x^=f[l.trailing_zeros()as usize]}
                        if ranktwo(x){*all.entry(x).or_insert(0u64)|=1<<i}
                    }
                }}
                assert_eq!(all.len(),root[r].len());
                for h in &root[r]{assert_eq!(all[&h.x],h.ok)}
            }
            c.roots+=root[r].len()as u64;
            for h in &root[r]{c.hash=c.hash.wrapping_mul(0x16951425)^h.ok^(h.x as u64)^((h.x>>64)as u64)}
        }
        for r in 1..8{for t in r+1..8{
            let h=(1..8).find(|&i|i!=r&&i!=t&&i!=r^t).unwrap();
            for &x in &root[r]{for &y in &root[t]{
                let m=x.ok&y.ok;
                if m==0{continue}
                s.both+=1;
                if d.mode==1{continue}
                let k=tail.get_or_insert_with(||cheap(z));
                for f in cuts(x.x){for g in cuts(y.x){for u in 0..2{
                    let last=v.lt[h]^atom(f.0,f.1)^atom(g.0,g.1)^(u*b);
                    if let Some((a,ok))=check_one(k,last,m,s){
                        println!("HIT t={} v={:?} rst={:?} q={:?} x={} y={} f={:?} g={:?} u={} a={} F={:?}",v.t,v.v,[r,t,h],q,x.x,y.x,f,g,u,a,z.fs[ok.trailing_zeros()as usize]);
                        return true
                    }
                }}}
            }}
        }}
    }
    false
}
fn unused_visit(parts:&[Vec<Part>],a:&mut FVariant,l:&mut Vec<usize>,z:&mut Batch,v:&Input,c:&mut Counts,s:&mut Cnt,d:&D)->bool{
    if parts.is_empty(){
        s.trials+=1;
        if a.cand.is_empty(){return false}
        let b=a.cand.clone();
        a.cand.retain(|&(_,k)|l.iter().filter(|&&x|x==k).count()<=1);
        if !a.cand.is_empty(){
            s.seen+=a.cand.len()as u64;
            if !z.add(a){
                assert!(!z.fs.is_empty());
                if process(z,v,c,s,d){return true}
                z.clear();assert!(z.add(a))
            }
        }
        a.cand=b;
        return false
    }
    let n=a.atoms.len();let m=a.cand.len();let w=l.len();
    for sub in &parts[0]{
        a.atoms.extend_from_slice(&sub.f.atoms);a.cand.extend_from_slice(&sub.f.cand);
        l.extend_from_slice(&sub.singles);
        if unused_visit(&parts[1..],a,l,z,v,c,s,d){return true}
        a.atoms.truncate(n);a.cand.truncate(m);l.truncate(w)
    }
    false
}
fn main(){
 let raw=std::fs::read("leafall.bin").unwrap();
 let mut h=BTreeMap::new();let mut c=[0u64;6];let mut f=std::fs::File::create("mj.status").unwrap();let start=std::time::Instant::now();
 for (idx,a)in raw.chunks_exact(104).enumerate(){
    let(t,s)=row(a);
    let groups=decompose(&s);
    let mut parts=groups.iter().map(|g|variants(&s,g,1)).collect::<Vec<_>>();
    if !parts.iter().any(|w|w.iter().any(|l|!l.f.cand.is_empty()))||parts.iter().any(|w|w.is_empty()){continue}
    let mut d=[0;81];let mut m=0;let mut all=1u64;let mut no=1u64;let mut choices=0;let mut nc=0;
    let mut hs=vec![];
    for w in &mut parts{
        let mut b=[0;81];let mut k=0;
        let mut qs=vec![];
        for l in &*w{for &(x,y) in &l.f.atoms{k+=put(&mut b,atom(x,y))as usize}
            for &q in &l.f.cand{if !qs.contains(&q){qs.push(q)}}
        }
        for &(x,y)in &qs{k+=put(&mut b,atom(x,y))as usize}
        for &v in &b{m+=put(&mut d,v)as usize}
        all*=w.len()as u64;no*=w.iter().filter(|a|a.f.cand.is_empty()).count()as u64;
        choices+=w.len();nc+=qs.len();
        hs.push((w.len(),k,qs.len()))
    }
    c[t&1]+=all-no;c[2]+=choices as u64;c[3]+=nc as u64;c[4]+=1;
    let x=h.entry((t&1,m)).or_insert([0u64;3]);x[0]+=1;x[1]+=all-no;x[2]+=nc as u64;
    if idx<128||all-no>200000{writeln!(f,"{} {} {} {} {:?}",idx,t,all-no,m,hs).unwrap()}
    if idx&4095==0{writeln!(f,"{} {:?} {:.3}",idx,c,start.elapsed().as_secs_f64()).unwrap()}
 }
 println!("{:?} {:.3}",c,start.elapsed().as_secs_f64());for(x,a)in h{println!("{:?} {:?}",x,a)}
}
