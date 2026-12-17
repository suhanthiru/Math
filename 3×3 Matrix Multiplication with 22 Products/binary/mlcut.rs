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
    let audit=d.audit>0&&c.batches==1;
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
            if audit&&c.calls<=d.audit{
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
fn visit(parts:&[Vec<Part>],a:&mut FVariant,l:&mut Vec<usize>,z:&mut Batch,v:&Input,c:&mut Counts,s:&mut Cnt,d:&D)->bool{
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
        if visit(&parts[1..],a,l,z,v,c,s,d){return true}
        a.atoms.truncate(n);a.cand.truncate(m);l.truncate(w)
    }
    false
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

fn run(f:&Full,v:&Input,z:&mut Batch,c:&mut Counts,s:&mut Cnt,d:&D)->bool{
    c.spaces+=1;
    let mut groups=decompose(f);
    let i=groups.iter().position(|g|g.all.iter().any(|w|w.a==1)).unwrap();
    let g=groups.swap_remove(i);
    for j in 0..17{if f[j][2]&73!=0{assert_ne!(g.mask>>j&1,0)}}
    let leaf=variants(f,&g,d.only);
    c.mixed+=leaf.len()as u64;
    let mut l1=vec![];let mut l0=vec![];
    for mut p in leaf{
        let mut e=[0;9];let mut h=0;
        for &(b,w)in &p.f.atoms{if w&73!=0{h+=r9(b,&mut e)}}
        if h<4{continue}
        let out=minr(&p,v,h,(0,0))!=0;
        let mut keep=vec![];
        for &q in &p.f.cand{
            if (q.1&73==0&&out)||(q.1&73!=0&&minr(&p,v,h,q)!=0){keep.push(q)}
        }
        p.f.cand=keep;
        if out{l1.push(p)}else if !p.f.cand.is_empty(){l0.push(p)}
    }
    if l1.is_empty()&&l0.is_empty(){return false}
    c.balanced+=(l1.len()+l0.len())as u64;
    let mut parts=groups.iter().map(|g|variants(f,g,d.only)).collect::<Vec<_>>();
    if parts.iter().any(|p|p.is_empty()){return false}
    parts.sort_by_key(|p|{
        let n=p.len();let k=p[0].f.atoms.len();
        if p.iter().any(|a|!a.f.cand.is_empty()){0}else if n==1{1}else if n==3&&k==2{5}else if n==28&&k==3{6}else{3}
    });
    let mut a=FVariant{atoms:vec![],cand:vec![]};
    if !l1.is_empty(){
        parts.insert(0,l1);
        if visit(&parts,&mut a,&mut vec![],z,v,c,s,d){return true}
        parts.remove(0);
    }
    if !l0.is_empty(){
        for w in &mut parts{for p in w{p.f.cand.clear()}}
        parts.insert(0,l0);
        if visit(&parts,&mut a,&mut vec![],z,v,c,s,d){return true}
    }
    if !z.fs.is_empty(){
        if process(z,v,c,s,d){return true}
        z.clear()
    }
    false
}
fn main(){
    // input id first stop maximum_dimension width d4_cutoff output
    let args=std::env::args().skip(1).collect::<Vec<_>>();
    assert_eq!(args.len(),11);
    let raw=std::fs::read(&args[0]).unwrap();
    assert_eq!(raw.len(),104*104017);
    let id=args[1].parse::<usize>().unwrap();
    assert!(id==411||id==413);let want=if id==411{0}else{1};
    let source=raw.chunks_exact(104).enumerate().filter(|(_,r)|r[0]as usize&1==want).collect::<Vec<_>>();
    assert_eq!(source.len(),[48761,55256][want]);
    let lo=args[2].parse::<usize>().unwrap();
    let hi=args[3].parse::<usize>().unwrap().min(source.len());
    assert!(lo<hi);
    let dim=args[4].parse::<usize>().unwrap();
    let size=args[5].parse::<usize>().unwrap();
    let cutoff=args[6].parse::<usize>().unwrap();
    let mut z=Batch::new(size,dim);let plan=D{probes:(4..=6).map(Kernel::parts).collect(),cut:cutoff,audit:args[8].parse().unwrap(),only:args[9].parse().unwrap(),mode:args[10].parse().unwrap()};
    let stem=&args[7];
    let mut out=std::fs::File::create(format!("{}.work",stem)).unwrap();
    let mut hit=std::fs::File::create(format!("{}.hit",stem)).unwrap();
    let start=std::time::Instant::now();let mut total=0;
    let mut log=std::fs::File::create(format!("{}.status",stem)).unwrap();
    for left in (lo..hi).step_by(64){
        let right=(left+64).min(hi);
        let mut c=Counts::default();let mut s=Cnt::default();
        let mut digest=0u64;
        for j in left..right{
            let (n,p)=source[j];
            let (t,f)=row(p);
            assert_eq!(t&1,want);
            let v=Input::new(t);
            let start_bases=c.bases;
            if run(&f,&v,&mut z,&mut c,&mut s,&plan){
                writeln!(hit,"{} {} {} {} {}",id,j,n,t,c.bases).unwrap();
                println!("HIT {} {} raw {} t {}",id,j,n,t);
                return
            }
            digest=digest.wrapping_mul(0x61913b1)^(((n as u64)<<32)|(c.bases-start_bases));
        }
        assert_eq!(c.spaces as usize,right-left);
        assert!(c.strict>=c.possible);total+=c.bases;
        writeln!(out,"{} {} {} {} {} {} {} {} {} {} {} {} {} {} {} {} {} {} {} {} {:016x} {:016x}",id,left,right,c.spaces,c.bases,c.batches,c.dimension,c.calls,c.raw,c.two,c.roots,s.trials,s.qs,s.seen,s.both,s.tail,s.raw,c.mixed,c.balanced,c.maxdim,c.hash,digest).unwrap();
        writeln!(log,"{} {} {} {:.3}",id,right,total,start.elapsed().as_secs_f64()).unwrap()
    }
    println!("{} {} {} {} {:.3}",id,lo,hi,total,start.elapsed().as_secs_f64())
}
#[cfg(test)]mod mltest;

