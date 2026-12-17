// One-sided elimination. Every pivot test is decided by integer arithmetic.
// The bound of 31 is for the dimension of any single completion. The cache
// stores many alternatives, never simultaneously present in the same matrix.
mod eliminate {
    use super::{Graph,Menu};
    const SCALE:i64=110i64<<43;
    const MARGIN:i64=1_000_000_000;
    const CAP:i64=120_000_000;
    type Pair=[i64;4];
    #[inline(always)] fn div(diag:i64)->Option<i64>{
        if diag<0{return None}
        let y=diag+MARGIN;
        let approx=(y as f64).sqrt() as i64;
        let mut d=approx+i64::from(approx*approx<y);
        if !(d>0 && (d-1)*(d-1)<y && y<=d*d){d=(y-1).isqrt()+1}
        assert!((d-1)*(d-1)<y&&y<=d*d);
        assert!(d<=CAP);Some(d)
    }
    #[inline(always)] fn project(y:i64,d:i64)->Option<i64>{
        let v=y/d;
        if (-CAP..=CAP).contains(&v){Some(v)}else{None}
    }
    #[derive(Clone,Copy,Default)]
    struct Point{contact:u32,central:bool}
    impl Point{
        fn rest(self)->i64{10-i64::from(self.central)-self.contact.count_ones() as i64}
        fn form(self,v:Self,edge:bool,diag:bool)->i64{
            // Unprojected entries on the original left side, after taking means
            // over B and L and the ten not-yet-exposed C coordinates.
            let a=self.contact.count_ones() as i64;
            let b=v.contact.count_ones() as i64;
            let inner=(self.contact&v.contact).count_ones() as i64+i64::from(self.central&&v.central);
            let original=11*i64::from(diag)+10-i64::from(edge)-inner;
            original*SCALE - (a*b+(11-a)*(11-b))*(SCALE/11)-self.rest()*v.rest()*(SCALE/10)
        }
        fn direction(self,red:bool)->i64{SCALE*i64::from(red)-self.rest()*(SCALE/10)}
    }
    #[derive(Default)]
    struct Start{
        points:[Point;11],d:[i64;11],rows:[[i64;11];11],
    }
    impl Start{
        fn remove(&self,n:usize,mut diag:i64,mut a:[i64;11])->Option<(i64,[i64;11])>{
            for k in 0..n{
                let mut v=a[k];
                for j in 0..k{v-=a[j]*self.rows[k][j]}
                a[k]=project(v,self.d[k])?;
                diag+=MARGIN-a[k]*a[k];
                if diag<0{return None}
            }
            Some((diag,a))
        }
        fn new(g:&Graph)->Option<Self>{
            assert_eq!(g.n,11);
            let mut s=Self::default();
            for i in 0..11{
                let p=Point{contact:g.row[i],central:false};
                let values=std::array::from_fn(|j|p.form(s.points[j],g.adj(i,j),false));
                let (diag,a)=s.remove(i,p.form(p,false,true),values)?;
                s.d[i]=div(diag)?;s.rows[i]=a;s.points[i]=p
            }
            Some(s)
        }
        fn one(&self,w:u32)->Option<Column>{
            let p=Point{contact:w,central:true};
            let left=std::array::from_fn(|i|self.points[i].form(p,w>>i&1!=0,false));
            let right=std::array::from_fn(|i|self.points[i].direction(w>>i&1!=0));
            let (a,x)=self.remove(11,p.form(p,false,true),left)?;
            let (b,y)=self.remove(11,SCALE-SCALE/10,right)?;
            let c=p.direction(false)-dot11(&x,&y);
            let d=div(a)?;
            let q=project(c,d)?;
            let e=div(b+MARGIN-q*q)?;
            Some(Column{p,x,y,diag:[a,c,c,b],piv:[d,e,q]})
        }
    }
    fn dot11(x:&[i64;11],y:&[i64;11])->i64{
        x.iter().zip(y).map(|(a,b)|a*b).sum()
    }
    struct Column{p:Point,x:[i64;11],y:[i64;11],diag:Pair,piv:[i64;3]}
    pub struct Table{
        cols:Vec<Column>,blocks:Vec<Pair>,index:[usize;2048]
    }
    impl Table{
        pub fn new(g:&Graph,items:&mut Menu)->Option<Self>{
            let root=Start::new(g)?;
            let mut index=[usize::MAX;2048];let mut cols=vec![];
            for q in items{
                q.retain(|row|match root.one(row.row){
                    Some(c)=>{index[row.row as usize]=cols.len();cols.push(c);true},
                    None=>false
                })
            }
            let mut blocks=Vec::with_capacity(cols.len()*cols.len());
            for a in &cols{for b in &cols{
                blocks.push([a.p.form(b.p,false,false)-dot11(&a.x,&b.x),
                             a.p.direction(false)-dot11(&a.x,&b.y),
                             b.p.direction(false)-dot11(&a.y,&b.x),
                             -SCALE/10-dot11(&a.y,&b.y)])
            }}
            Some(Self{cols,blocks,index})
        }
        fn off(&self,i:usize,j:usize,red:bool)->Pair{
            let mut b=self.blocks[i*self.cols.len()+j];
            if red{b[0]-=SCALE;b[1]+=SCALE;b[2]+=SCALE}
            b
        }
        pub fn ordered_pair(&self,u:u32,v:u32,red:bool)->bool{
            let i=self.index[u as usize];let j=self.index[v as usize];
            let [dx,dy,c]=self.cols[i].piv;
            let [mut a,mut b,_,mut d]=self.cols[j].diag;
            let [x0,x1,y0,y1]=self.off(j,i,red);
            let (Some(p),Some(q))=(project(x0,dx),project(y0,dx))else{return false};
            let (Some(s),Some(t))=(project(x1-p*c,dy),project(y1-q*c,dy))else{return false};
            for (x,y) in [(p,q),(s,t)]{a+=MARGIN-x*x;d+=MARGIN-y*y;b-=x*y}
            a>=0&&d>=0&&a+d>=2*b.abs()
        }
    }
    pub struct Prefix{
        id:[usize;10],which:[usize;10],d:[i64;20],q:[[i64;20];20],
    }
    impl Default for Prefix{
        fn default()->Self{Self{id:[0;10],which:[0;10],d:[0;20],q:[[0;20];20]}}
    }
    impl Prefix{
        #[inline]
        pub fn step(&mut self,m:&Table,w:u32,k:usize,previous:u32,depth:usize)->Option<()>{
            let index=m.index[w as usize];
            let [mut a,mut b,_,mut c]=m.cols[index].diag;
            self.id[depth]=index;self.which[depth]=k;
            let n=2*depth;
            let (past,tail)=self.q.split_at_mut(n);
            let [x,y,..]=tail else{unreachable!()};
            for i in 0..depth{
                let [r,s,t,v]=m.off(index,self.id[i],previous>>self.which[i]&1!=0);
                x[i*2]=r;x[i*2+1]=s;y[i*2]=t;y[i*2+1]=v
            }
            for (i,u) in past.iter().enumerate(){
                // Values already projected lie in [-CAP,CAP]. The total
                // magnitude of all 31 products is below 4.5e17. The raw
                // unprojected entries are bounded by 60*SCALE. Every sum
                // fits i64, even when the input is not PSD.
                let (mut xx,mut yy)=(x[i],y[i]);
                for j in 0..i{
                    xx=xx.wrapping_sub(u[j].wrapping_mul(x[j]));
                    yy=yy.wrapping_sub(u[j].wrapping_mul(y[j]));
                }
                let v=project(xx,self.d[i])?;let t=project(yy,self.d[i])?;
                a+=MARGIN-v*v;c+=MARGIN-t*t;b-=v*t;
                if a<0||c<0{return None}
                x[i]=v;y[i]=t
            }
            self.d[n]=div(a)?;
            y[n]=project(b,self.d[n])?;
            self.d[n+1]=div(c+MARGIN-y[n]*y[n])?;
            Some(())
        }
    }
}
