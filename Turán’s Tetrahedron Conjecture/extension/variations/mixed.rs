// Integer contribution of second variations with random signed directions.
// Run with overflow checks (Rust needs no external crates).
use std::fs::File;
use std::io::{Read, Write, BufWriter, BufReader, BufRead};
use std::convert::TryFrom;
type I=i128;
type Pair=(I,I);
fn perms(n:usize) -> Vec<Vec<usize>> {
    let mut ans=vec![vec![]];
    for i in 0..n {
        let mut b=vec![];
        for p in ans {
            for h in 0..=i {let mut q=p.clone();q.insert(h,i);b.push(q);}
        }
        ans=b;
    }
    ans
}
fn subsets(n:usize,k:usize)->Vec<Vec<usize>> {
    (0usize..1<<n).filter(|x|x.count_ones()==k as u32)
        .map(|x|(0..n).filter(|&i| x>>i&1==1).collect()).collect()
}
fn choice(a:usize,b:usize,c:usize)->usize{
    let mut v=[a,b,c];v.sort_unstable();
    let [i,j,k]=v;
    i+j*(j-1)/2+k*(k-1)*(k-2)/6
}
fn vbit(a:usize,b:usize,c:usize)->u64 {1u64<<choice(a,b,c)}
fn complement(root:&[usize])->Vec<usize>{(0..7).filter(|i|!root.contains(i)).collect()}
fn pair(a:usize,b:usize)->usize{let i=a.min(b);let j=a.max(b);i+j*(j-1)/2}
fn bit(h:u64,x:u64)->usize{((h&x)!=0) as usize}
fn reindex(j:usize,triples:&[Vec<usize>],p:&[usize])->usize{
    let mut ans=0;
    for (i,v) in triples.iter().enumerate(){
        if j>>i&1==1{ ans|=1<<choice(p[v[0]],p[v[1]],p[v[2]]); }
    }
    ans
}
// Build raw-root tables in the local coordinate order. The input signature
// labels k=4 types by their EDGE COUNT, i.e. the first j colex bits, and k=2 by 0.
fn read_matrices(k:usize,input:&mut impl Iterator<Item=I>)->Vec<Vec<I>>{
    let n=if k==4 {68}else{18};
    let triples=subsets(k,3);
    let mut q=vec![vec![0;n*n];1<<triples.len()];
    let group=perms(k);
    for _ in 0..input.next().unwrap(){
        let t=usize::try_from(input.next().unwrap()).unwrap();
        assert!(t<=triples.len());
        let typ=(1usize<<t)-1;
        let z:Vec<I>=(0..n).map(|_|input.next().unwrap()).collect();
        let w=input.next().unwrap();assert!(w>=0);
        let orbit:Vec<_>=group.iter().map(|p|reindex(typ,&triples,p)).collect();
        let aut=orbit.iter().filter(|&&u|u==typ).count();
        assert_eq!(group.len()%aut,0);
        let scale=w*((group.len()/aut) as I);
        for (p,j) in group.iter().zip(orbit){
            // push forward each supported flag coordinate from typ to j
            let mut v=vec![0;n];
            for i in 0..k{v[p[i]]=z[i];}
            for x in 0..n-k{
                let mut y=0usize;
                if k==4{
                    for a in 1..4{for b in 0..a{
                        y|=((x>>pair(a,b))&1)<<pair(p[a],p[b]);
                    }}
                } else{
                    y=x&3;
                    for i in 0..2{y|=((x>>(i+2))&1)<<(p[i]+2);}
                }
                v[k+y]=z[k+x];
            }
            for i in 0..n{for l in 0..n{q[j][n*i+l]+=scale*v[i]*v[l];}}
        }
    }
    q
}
struct FourType {
    // pair score (sum of anchor coefficients + f(x)) times the analogous y score;
    // endpoint correction from links to either remaining vertex.
    pp:Vec<Pair>,adj:Vec<I>,cross:Vec<I>
}
impl FourType{
    fn new(m:&[I])->Self{
        let q=|i:usize,j:usize|m[68*i+j];
        let mut g=0;
        for i in 0..4{for j in 0..4{g+=q(i,j);}}
        let gf=|x:usize|(0..4).map(|i|q(i,x+4)).sum::<I>();
        let mut pp=vec![(0,0);64*64];
        let mut adj=vec![0;64];
        let mut cross=vec![0;16*64];
        for x in 0..64 {
            for y in 0..64 {
                let ff=q(4+x,4+y);
                pp[64*x+y]=(ff,g+gf(x)+gf(y)+ff);
            }
            for i in 0..4 {
                for j in 0..i{
                    if x>>pair(i,j)&1==1{adj[x]+=2*q(i,j);}
                }
                for b in 0..16{if b>>i&1==1{cross[16*x+b]+=q(i,4+x);}}
            }
        }
        Self{pp,adj,cross}
    }
}
struct Four {
    typ:[u64;4],links:[[u64;6];3],cross:[[u64;4];3],out:u64
}
fn extract<const N:usize>(h:u64,m:&[u64;N])->usize{
    let mut r=0;
    for i in 0..N{r+=bit(h,m[i])<<i;}
    r
}
impl Four {
    fn build(r:&[usize])->Self{
        let v=complement(r);
        let mut plan=Self{typ:[0;4],links:[[0;6];3],cross:[[0;4];3],out:vbit(v[0],v[1],v[2])};
        for (h,t) in subsets(4,3).iter().enumerate(){
            plan.typ[h]=vbit(r[t[0]],r[t[1]],r[t[2]]);
        }
        for x in 0..3{for i in 0..4{
            for j in 0..i{plan.links[x][pair(i,j)]=vbit(r[j],r[i],v[x]);}
            plan.cross[x][i]=vbit(v[(x+1)%3],v[(x+2)%3],r[i]);
        }}
        plan
    }
    fn score(&self,h:u64,tables:&[FourType])->Pair{
        let table=&tables[extract(h,&self.typ)];
        let a=self.links.map(|p|extract(h,&p));
        let b=self.cross.map(|p|extract(h,&p));
        let mut l=0;
        let mut s=0;
        for i in 0..3{
            let x=a[i];
            let y=a[(i+1)%3];
            let (ff,pp)=table.pp[64*x+y];
            l+=table.adj[x]+table.cross[16*x+b[(i+1)%3]]+table.cross[16*x+b[(i+2)%3]];
            if h&self.out!=0{l+=ff;}
            s+=pp;
        }
        (l,s)
    }
}
struct TwoType {
    pp:Vec<Pair>,cross:Vec<I>,anc:I
}
impl TwoType{
    fn new(m:&[I])->Self{
        let q=|i:usize,j:usize|m[18*i+j];
        let g=q(0,0)+2*q(0,1)+q(1,1);
        let gf=|x:usize|q(0,2+x)+q(1,2+x);
        let mut pp=vec![(0,0);256];
        let mut cross=vec![0;64];
        for x in 0..16{
            for y in 0..16{
                let ff=q(2+x,2+y);pp[16*x+y]=(ff,g+gf(x)+gf(y)+ff);
            }
            for b in 0..4{
                let mut value=0;
                for i in 0..2{if b>>i&1==1{value+=2*q(i,2+x);}}
                cross[4*x+b]=value;
            }
        }
        Self{pp,cross,anc:24*q(0,1)}
    }
}
struct Two {
    link:[u64;5],cross:[[u64;2];10],edge:[u64;10]
}
impl Two {
    fn build(r:&[usize])->Self{
        let v=complement(r);
        let mut p=Self{link:[0;5],cross:[[0;2];10],edge:[0;10]};
        for i in 0..5{
            p.link[i]=vbit(r[0],r[1],v[i]);
            for j in 0..i{
                let pair=pair(i,j);
                p.cross[pair]=[vbit(v[i],v[j],r[0]),vbit(v[i],v[j],r[1])];
                let o:Vec<_>=(0..5).filter(|&k|i!=k&&j!=k).collect();
                p.edge[pair]=vbit(v[o[0]],v[o[1]],v[o[2]]);
            }
        }
        p
    }
    fn score(&self,h:u64,t:&TwoType)->Pair{
        let mut f=[[0;5];5];let mut g=[[0;5];5];
        let a=self.link.map(|e|bit(h,e));
        let mut l=t.anc*(a.iter().sum::<usize>() as I);
        let mut s=0;
        for i in 0..5{for j in 0..i{
            let r=extract(h,&self.cross[pair(i,j)]);
            g[i][j]=r;g[j][i]=r;
            f[i][j]=4*r+a[i]+2*a[j];
            f[j][i]=4*r+2*a[i]+a[j];
        }}
        // Choose the two witnesses as an unordered pair. The other three
        // vertices are the two targets and the independent last draw.
        for i in 0..5{for j in 0..i{
            let e=h&self.edge[pair(i,j)]!=0;
            let mut w=31usize ^ (1<<i) ^ (1<<j);
            while w!=0{
                let x=w.trailing_zeros() as usize;w&=w-1;
                let mut u=31usize ^ (1<<i) ^ (1<<j) ^ (1<<x);
                while u!=0{
                    let y=u.trailing_zeros() as usize;u&=u-1;
                    let (ff,ss)=t.pp[16*f[x][i]+f[y][j]];
                    s+=ss;
                    if e{l+=ff;}
                }
                // x = shared target for the mixed term, both possible witness orders.
                l+=t.cross[4*f[x][i]+g[x][j]]+t.cross[4*f[x][j]+g[x][i]];
            }
        }}
        (l,s)
    }
}
fn main(){
    let mut input=String::new();
    std::io::stdin().read_to_string(&mut input).unwrap();
    let mut inp=input.split_whitespace().map(|x|x.parse::<I>().unwrap());
    let four:Vec<_>=read_matrices(4,&mut inp).iter().map(|q|FourType::new(q)).collect();
    let two=TwoType::new(&read_matrices(2,&mut inp)[0]);
    assert_eq!(inp.next(),None);
    let plans4:Vec<_>=subsets(7,4).iter().map(|r|Four::build(r)).collect();
    let plans2:Vec<_>=subsets(7,2).iter().map(|r|Two::build(r)).collect();
    assert_eq!((plans4.len(),plans2.len()),(35,21));
    let args:Vec<_>=std::env::args().collect();
    let mut out=BufWriter::new(File::create(&args[2]).unwrap());
    for line in BufReader::new(File::open(&args[1]).unwrap()).lines(){
        let mask=line.unwrap().split_whitespace().next().unwrap().parse::<u64>().unwrap();
        let mut a=0;let mut b=0;let mut c=0;let mut d=0;
        for r in &plans4{let (l,s)=r.score(mask,&four);a+=l;b+=s;}
        for r in &plans2{let (l,s)=r.score(mask,&two);c+=l;d+=s;}
        out.write_all(&mask.to_le_bytes()).unwrap();
        for z in [a,b,c,d]{out.write_all(&z.to_le_bytes()).unwrap();}
    }
    out.flush().unwrap();
}
