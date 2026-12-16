//! Directed de Casteljau midpoint subdivision, on upper integer controls.
//! Compile with overflow checks and panic=abort. No floating point.
const MAX_N: usize = 33;
const LIM: i64 = 1_i64<<59;
struct Search {
    n: usize,
    limit: usize,
    counts: [usize;6],
    path: [usize;3]
}

// 0 = inconclusive, 1 = strict objective, 2 = infeasible Gram,
// 3 = interval of nonnegative determinant multipliers has interior.
fn sign(g: &[i64], d: &[i64]) -> usize {
    let mut p = 0_i64;
    let mut q = 1_i64;
    let mut r = 1_i64;
    let mut s = 0_i64;
    let mut gm = i64::MIN;
    let mut dm = i64::MIN;
    for (&x,&y) in g.iter().zip(d) {
        gm = gm.max(x);
        dm = dm.max(y);
        if x>=0 {
            if y>=0 {return 0}
            if (x as i128)*(q as i128) > (p as i128)*(-y as i128) {
                p=x; q=-y;
            }
        } else if y>0 && (-x as i128)*(s as i128)<(r as i128)*(y as i128) {
            r=-x; s=y;
        }
    }
    if gm<0 {return 1}
    if dm<0 {return 2}
    if (p as i128)*(s as i128)<(q as i128)*(r as i128) {return 3}
    0
}
fn split(a: &[i64], n: usize)->(Vec<i64>,Vec<i64>) {
    let mut l=vec![0_i64; a.len()];
    let mut r=vec![0_i64; a.len()];
    let mut t=[0_i64;MAX_N];
    // Consecutive outputs index the old middle coordinate.
    for h in 0..n*n {
        for j in 0..n {t[j]=a[j*n*n+h];}
        for j in 0..n {
            l[h*n+j]=t[0];
            r[h*n+n-1-j]=t[n-1-j];
            // floor((x+y+1)/2) is ceil((x+y)/2), including negative values.
            for k in 0..n-1-j {t[k]=(t[k]+t[k+1]+1)>>1;}
        }
    }
    (l,r)
}
impl Search {
    fn run(&mut self, g: Vec<i64>,d: Vec<i64>,depth:usize,idx:[usize;3])->bool {
        self.counts[5]=self.counts[5].max(depth);
        if depth%3==0 && (idx[0]<idx[1] || idx[1]<idx[2]) {
            self.counts[4]+=1;
            return true
        }
        let j=sign(&g,&d);
        self.counts[j]+=1;
        if j!=0 {return true}
        if self.counts[0]>self.limit || depth>=75 {
            self.path=idx;
            return false
        }
        let (a,b)=split(&g,self.n);
        let (c,e)=split(&d,self.n);
        drop(g); drop(d);
        let mut v=idx;
        v[depth%3]*=2;
        if !self.run(a,c,depth+1,v) {return false}
        v[depth%3]+=1;
        self.run(b,e,depth+1,v)
    }
}

#[no_mangle]
pub unsafe extern "C" fn subdivision(n:usize, g:*const i64, d:*const i64, limit:usize, out:*mut usize)->i32 {
    if n<3 || n>MAX_N || g.is_null() || d.is_null() || out.is_null() {return -1}
    let v=std::slice::from_raw_parts(g,n*n*n).to_vec();
    let w=std::slice::from_raw_parts(d,n*n*n).to_vec();
    if v.iter().chain(&w).any(|&x|x< -LIM || x>LIM){return -2}
    let mut state=Search{n,limit,counts:[0;6],path:[0;3]};
    let ok=state.run(v,w,0,[0;3]);
    let stats=std::slice::from_raw_parts_mut(out,9);
    stats[..6].copy_from_slice(&state.counts);
    stats[6..].copy_from_slice(&state.path);
    if ok {1} else {0}
}
