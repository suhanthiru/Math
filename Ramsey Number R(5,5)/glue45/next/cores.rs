use super::*;

// Every admissible sixteen-set has minimum degree seven in blue.
// Keep the vertices in the active set with each residual blue degree
// exactly 7,8,...,13. A drop below seven forces a deletion. A selected
// vertex of degree seven forces all seven remaining neighbours.
#[derive(Clone,Copy)]
struct State {
    left:u32,
    fixed:u32,
    low:u32,
    deg:[u32;7],
}
impl State{
    fn remove(&mut self, v:usize, blue:&Graph){
        let bit=1<<v;
        self.left &= !bit;
        let drop=blue.row[v]&self.left;
        self.low=(self.low&!bit)|(self.deg[0]&drop);
        for d in 0..7{
            self.deg[d]&=!(bit|drop);
            if d<6 { self.deg[d]|=drop&self.deg[d+1]; }
        }
    }
    fn generate(mut self, blue:&Graph, red:&Graph, callback:&mut impl FnMut(u32)){
        loop {
            if self.fixed & self.low!=0 || (self.left&!self.low).count_ones()<16{return;}
            if self.low==0{break;}
            self.remove(self.low.trailing_zeros() as usize,blue);
        }
        if self.left.count_ones()==16{
            if !red.clique(self.left,4){callback(self.left);}
            return;
        }
        let mut todo=self.fixed&self.deg[0];
        while todo!=0{
            let i=todo.trailing_zeros() as usize;todo&=todo-1;
            let add=blue.row[i]&self.left&!self.fixed;
            self.fixed|=add;
            todo|=add&self.deg[0];
        }
        let size=self.fixed.count_ones();
        if size>16 || (size>=4&&red.clique(self.fixed,4)){return;}
        if size==16{callback(self.fixed);return;}
        let mut pick=0;
        for b in self.deg{
            pick=b&!self.fixed;
            if pick!=0 {break;}
        }
        assert!(pick!=0);
        let v=pick.trailing_zeros() as usize;
        let mut without=self;
        without.remove(v,blue);
        without.generate(blue,red,callback);
        self.fixed|=1<<v;
        self.generate(blue,red,callback);
    }
}
pub fn find(blue:&Graph, red:&Graph, mut callback:impl FnMut(u32)){
    let mut s=State{left:mask(24),fixed:0,low:0,deg:[0;7]};
    for i in 0..24{
        let d=blue.row[i].count_ones();
        if d<7{s.low|=1<<i;}else{s.deg[d as usize-7]|=1<<i;}
    }
    s.generate(blue,red,&mut callback);
}
