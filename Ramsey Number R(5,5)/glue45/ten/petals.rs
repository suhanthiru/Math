// One heavy vertex. Reconstruct each matrix and refute using ordinary
// modular Gaussian elimination. This does not use a path determinant formula.
const N:usize=45;
type Mat=[[i32;N];N];
struct Field{p:i32,inv:Vec<i32>,square:Vec<bool>}
impl Field{
    fn make(p:i32)->Self{
        assert!(p>50&&p<10000&&(2..=p.isqrt()).all(|v|p%v!=0));
        let mut inv=vec![0;p as usize];
        let mut square=vec![false;p as usize];
        for v in 0..p as usize{square[v*v%p as usize]=true}
        for v in 1..p as usize{
            let mut r=1i32;let mut a=v as i32;let mut n=p-2;
            while n>0{if n%2==1{r=r*a%p}a=a*a%p;n>>=1}
            assert_eq!(r*v as i32%p,1);inv[v]=r;
        }
        Self{p,inv,square}
    }
    fn excludes(&self,a:&Mat,n:usize)->bool{
        let p=self.p;let mut b=*a;
        let mut value=if n%2==0{1}else{45};
        for col in 0..n{
            let Some(pivot)=(col..n).find(|&i|b[i][col]!=0) else{return false};
            if col!=pivot{b.swap(pivot,col);value=-value}
            let x=b[col][col];value=value*x%p;
            let q=self.inv[x.rem_euclid(p) as usize];
            for i in col+1..n{
                if b[i][col]==0{continue}
                let c=b[i][col]*q%p;
                for j in col+1..n{
                    if b[col][j]!=0{b[i][j]=(b[i][j]-c*b[col][j])%p}
                }
            }
        }
        !self.square[value.rem_euclid(p) as usize]
    }
}
fn link(m:&mut Mat,a:usize,b:usize,w:i32){
    assert!(a!=b&&m[a][b]==0&&w.abs()==1);
    m[a][b]=4*w;m[b][a]=4*w;
}
#[derive(Clone,Copy,Debug)]
enum Part{Separate,EvenReturn,PositiveReturn,NegativeReturn}
use Part::*;
struct Proof{by_size:[u64;46],fields:Vec<Field>,max:i32}
impl Proof{
    fn test(&mut self,list:&[(usize,Part)],size:usize,h:usize){
        let mut m=[[0;N];N];
        let mut j=0;
        for &(len,kind) in list{
            let (first,start)=match kind{
                Separate=>(j,1),
                NegativeReturn=>(size-1,-1),
                _=>(size-1,1)
            };
            let mut v=first;
            for i in 0..len{
                let dest=if i==len-1{first}else if i==0&&first==j{j+=2;j-1}else{j+=1;j-1};
                link(&mut m,v,dest,if i%2==0{start}else{-start});
                v=dest
            }
        }
        assert_eq!(j,size-1);
        for i in 0..size{
            assert_eq!(m[i].iter().sum::<i32>(),0);
            assert_eq!(m[i].iter().filter(|&&v|v!=0).count(),if i==size-1{2*h}else{2});
            m[i][i]=45;
        }
        for field in &self.fields{
            if field.excludes(&m,size){
                self.by_size[size]+=1;
                self.max=self.max.max(field.p);return
            }
        }
        panic!("unresolved {list:?}")
    }
    // Walk the possible lengths in descending order. At each length
    // assign counts of each component type independently.
    fn step(&mut self,todo:usize,total:usize,h:usize,balance:i32,parts:&mut Vec<(usize,Part)>){
        if total>N||balance.unsigned_abs() as usize*2>N-total{return}
        if todo<3{
            if balance==0&&h>=2{self.test(parts,total,h)}
            return
        }
        let a=parts.len();
        if todo%2==0{
            for s in 0..=(N-total)/todo{
                parts.truncate(a);
                parts.extend(std::iter::repeat((todo,Separate)).take(s));
                let u=total+todo*s;
                for r in 0..=(N-u)/(todo-1){
                    if r>0{parts.push((todo,EvenReturn))}
                    self.step(todo-1,u+r*(todo-1),h+r,balance,parts)
                }
            }
        }else{
            for k in 0..=(N-total)/(todo-1){
                for p in 0..=k{
                    parts.truncate(a);
                    for i in 0..k{parts.push((todo,if i<p{PositiveReturn}else{NegativeReturn}))}
                    self.step(todo-1,total+k*(todo-1),h+k,balance+2*p as i32-k as i32,parts)
                }
            }
        }
        parts.truncate(a)
    }
}
fn main(){
    let mut check=Proof{by_size:[0;46],fields:(101i32..500).step_by(2)
        .filter(|&p|(2..=p.isqrt()).all(|j|p%j!=0)).map(Field::make).collect(),max:0};
    check.step(45,1,0,0,&mut vec![]);
    for (i,n) in check.by_size.iter().enumerate(){if *n>0{println!("{i} {n}")}}
    let total=check.by_size.iter().sum::<u64>();
    assert_eq!(total,487904);
    println!("VERIFIED {total} descriptions, largest certifying prime {}",check.max)
}
