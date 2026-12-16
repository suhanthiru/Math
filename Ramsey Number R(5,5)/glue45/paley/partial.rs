// Proof checking on a partial graph. This recomputes all deductions from
// coloured common neighbours. It neither builds CNF nor calls a SAT solver.
// Blue is 0 and red is 1. In a local red neighbourhood forbid red K4.
// In the whole 40-set forbid red K5. In both settings forbid blue K5.
#[derive(Clone,Copy)]
struct Rectangle {
    a:[[u64;40];2], x:usize, y:usize, offset:usize, local:bool
}
impl Rectangle {
    // Vertex order: shared set, left set, right set. The input is red.
    fn new(g:&Graph,h:&Graph,m:usize,local:bool)->Self{
        assert!(g.n>m&&h.n>m&&g.n+h.n<=40+m);
        let x=g.n-m;let y=h.n-m;
        let mut b=Self{a:[[0;40];2],x,y,offset:m,local};
        for (v,shift) in [(g,0),(h,x)]{
            for i in 0..v.n{
                for j in 0..i{
                    let s=if i<m{i}else{i+shift};
                    let t=if j<m{j}else{j+shift};
                    let c=v.adj(i,j) as usize;
                    assert_eq!((b.a[1-c][s]>>t)&1,0,"overlap mismatch");
                    b.paint(s,t,c);
                }
            }
        }
        b
    }
    #[inline]
    fn paint(&mut self,i:usize,j:usize,c:usize){
        self.a[c][i]|=1<<j;self.a[c][j]|=1<<i;
    }
    #[inline]
    fn blocks(&self,i:usize,j:usize,c:usize)->bool{
        let g=&self.a[c];
        let mut r=g[i]&g[j];
        while r!=0{
            let v=r.trailing_zeros() as usize;
            r&=r-1;
            let mut t=r&g[v];
            if self.local&&c==1{
                // A red edge in the common neighbourhood completes a four.
                if t!=0{return true}
            }else{
                // A triangle in the common neighbourhood completes a five.
                while t!=0{
                    let w=t.trailing_zeros() as usize;
                    t&=t-1;
                    if t&g[w]!=0{return true}
                }
            }
        }
        false
    }
    fn conflict(&mut self)->bool{
        let low=self.offset+self.x;
        let right=((1u64<<self.y)-1)<<low;
        loop{
            let mut changed=false;
            for i in self.offset..low{
                let mut free=right&!(self.a[0][i]|self.a[1][i]);
                while free!=0{
                    let j=free.trailing_zeros() as usize;
                    free&=free-1;
                    let blue=self.blocks(i,j,0);
                    let red=self.blocks(i,j,1);
                    if blue && red{return true}
                    if blue || red{
                        self.paint(i,j,blue as usize);
                        changed=true;
                    }
                }
            }
            if !changed{return false}
        }
    }
    // The full graph may force more edges than a projected search did.
    // Parse both children even if one has already been refuted.
    fn descend(mut self,code:&mut &[u16],leaf:u16,path:&mut [bool;289],mut dead:bool){
        let (&head,rest)=code.split_first().expect("missing child");
        *code=rest;
        if !dead{dead=self.conflict()}
        if head==leaf{
            assert!(dead,"leaf without contradiction");
            return
        }
        let k=head as usize;
        assert!(k<self.x*self.y&&!path[k],"illegal split {}",k);
        path[k]=true;
        let i=self.offset+k/self.y;let j=self.offset+self.x+k%self.y;
        for c in 0..=1{
            let mut b=self;
            let inconsistent=dead || (b.a[1-c][i]>>j&1!=0) || b.blocks(i,j,c);
            if !inconsistent{b.paint(i,j,c)}
            b.descend(code,leaf,path,inconsistent)
        }
        path[k]=false;
    }
    fn verify(self,s:&str)->usize{
        let width=if self.local{2}else{3};
        let leaf=if self.local{255}else{4095};
        assert!(s.is_ascii()&&s.len()%width==0);
        let code:Vec<_>=(0..s.len()).step_by(width).map(|j|u16::from_str_radix(&s[j..j+width],16).unwrap()).collect();
        let mut rest=code.as_slice();
        self.descend(&mut rest,leaf,&mut [false;289],false);
        assert!(rest.is_empty(),"trailing proof nodes");
        code.len()
    }
}
