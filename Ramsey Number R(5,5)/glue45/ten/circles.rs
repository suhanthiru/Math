// Independent reconstruction of the degree-five graph, followed by a
// search of ten rows in a weighted quotient. No files or supplied data.
fn bit(i:usize)->u32{1<<i}
fn has(x:u32,i:usize)->bool{x&bit(i)!=0}
fn singles(n:usize){
    assert!([6,8,10].contains(&n));
    fn visit(n:usize,k:usize,rows:&mut [u32;10])->usize{
        if k==n{
            for i in 0..n{
                assert_eq!(n,10,"unexpected size of the degree-five part");
                let own=if i<5{31}else{31<<5};
                assert_eq!(rows[i]&own,own^bit(i),"unexpected graph");
            }
            return 1
        }
        let mut total=0usize;
        let base=(0..k).filter(|&j|has(rows[j],k)).map(bit).sum::<u32>();
        if base.count_ones()>5{return 0}
        for tail in 0u32..bit(n-k-1){
            let row=base|(tail<<(k+1));
            if row.count_ones()!=5{continue}
            if (0..k).any(|j|{
                let expected=(k<n/2)==(j<n/2) && has(row,j);
                ((row&rows[j]).count_ones()%2==1)!=expected
            }){continue}
            rows[k]=row;
            total+=visit(n,k+1,rows)
        }
        total
    }
    let num=visit(n,0,&mut [0;10]);
    assert_eq!(num,if n==10{120}else{0});
    println!("Checked degree-five part {n}, labelled survivors {num}")
}
type Board=[u32;10];
fn structure(z:[usize;5])->Board{
    for i in 0..5{assert!(z.contains(&i)&&z[i]!=i)}
    // Use the parity argument in the note, with d_i gauged to zero.
    let mut g=[0;10];
    for i in 0..10{
        let a=i/2;
        for j in 0..10{
            let b=j/2;
            if a==b{
                if i!=j{g[i]|=bit(j)}
            }else{
                let delta=true^(z[a]==b)^(z[b]==a);
                if (i%2!=j%2)==delta {g[i]|=bit(j)}
            }
        }
        g[i]|=bit(10+i)|bit(10+2*z[a])|bit(11+2*z[a]);
    }
    for i in 0..10{
        assert_eq!(g[i].count_ones(),8);
        for j in 0..i{
            assert_eq!(has(g[i],j),has(g[j],i));
            assert_eq!((g[i]&g[j]).count_ones()%2,u32::from(!has(g[i],j)));
        }
    }
    g
}
#[derive(Clone,Copy)]
struct Row{entry:[i16;25]}
fn rows(g:&Board,i:usize)->Vec<Row>{
    // Last five coordinates represent the individual fixed vertices.
    let mut out=Vec::new();
    for val in 0u32..8192{
        let mut r=[0i16;25];r[i]=-1;
        let mut k=0;
        for j in 0..25{
            if j>=20||has(g[i],j){
                let a=if j>=20{1}else{2};
                r[j]=if has(val,k){a}else{-a};k+=1;
            }
        }
        assert_eq!(k,13);
        if r.iter().sum::<i16>()!=0{continue}
        if i==0&&!r[20..].windows(2).all(|w|w[0]<=w[1]){continue}
        assert_eq!(r[..20].iter().map(|x|x*x).sum::<i16>()+10,43);
        out.push(Row{entry:r});
    }
    assert_eq!(out.len(),if i==0{182}else{1036});out
}
#[inline]
fn compatible(i:usize,j:usize,x:&Row,y:&Row)->bool{
    let a=&x.entry;let b=&y.entry;
    if a[j]!=b[i]{return false}
    if a[j]==-2{
        // A red K4 has no common red neighbour.
        if (0..20).any(|h|a[h]==-2&&b[h]==-2){return false}
        if (20..25).any(|h|a[h]==-1&&b[h]==-1){return false}
    }
    let mut v=0;
    for k in 0..20{v+=a[k]*b[k]}
    for k in 20..25{v+=2*a[k]*b[k]}
    v == -2
}
const N:usize=17;
type Set=[u64;N];
struct State{ domain:[Set;10] }
struct Problem{
    // table[i][a][j] contains allowed options for row j.
    table:Vec<Vec<[Set;10]>>,
    visits:[u64;11],branches:[u64;11],
}
impl Problem{
    fn solve(&mut self,s:&State,assigned:u32,depth:usize){
        self.visits[depth]+=1;
        assert!(depth<10,"unresolved ten-row partial assignment");
        let mut index=0;
        let mut size=usize::MAX;
        for j in 0..10{
            if has(assigned,j){continue}
            let n=s.domain[j].iter().map(|x|x.count_ones() as usize).sum::<usize>();
            if n<size{size=n;index=j}
        }
        if size==0{return}
        let done=assigned|bit(index);
        for k in 0..N{
            let mut b=s.domain[index][k];
            'next:while b!=0{
                let a=k*64+b.trailing_zeros() as usize;b&=b-1;
                self.branches[depth]+=1;
                let ok=&self.table[index][a];
                let mut child=State{domain:[[0;N];10]};
                for j in 0..10{
                    if has(done,j){continue}
                    let mut any=0;
                    for h in 0..N{
                        let v=s.domain[j][h]&ok[j][h];
                        child.domain[j][h]=v;any|=v
                    }
                    if any==0{continue 'next}
                }
                self.solve(&child,done,depth+1)
            }
        }
    }
}
fn search(g:Board){
    let alternatives:Vec<_>=(0..10).map(|i|rows(&g,i)).collect();
    let mut table:Vec<_>=alternatives.iter().map(|r|vec![[[0u64;N];10];r.len()]).collect();
    let mut total=0u64;
    let mut initial=State{domain:[[0;N];10]};
    for i in 0..10{
        for (p,a) in alternatives[i].iter().enumerate(){
            initial.domain[i][p/64]|=1u64<<(p%64);
            for j in 0..i{
                for (q,b) in alternatives[j].iter().enumerate(){
                    if compatible(i,j,a,b){
                        table[i][p][j][q/64]|=1u64<<(q%64);
                        table[j][q][i][p/64]|=1u64<<(p%64);
                        total+=1;
                    }
                }
            }
        }
    }
    let mut problem=Problem{table,visits:[0;11],branches:[0;11]};
    problem.solve(&initial,0,0);
    println!("support {g:?} pairs {total} visits {:?} branches {:?}",problem.visits,problem.branches);
}
fn main(){
    for n in [6,8,10]{singles(n)}
    for z in [[1,2,3,4,0],[1,0,3,4,2]]{search(structure(z));}
    println!("VERIFIED two normalized ten-row systems")
}
