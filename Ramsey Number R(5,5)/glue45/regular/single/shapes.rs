// Direct finite checks on the small parts, independent of the generator.
use std::collections::HashSet;
pub const W: [u8;8] = [224,208,168,84,42,21,11,7];
pub const R: [usize;8] = [0,2,1,4,3,6,5,7];

fn permutations(a: &mut [usize;8], pos:usize, images:&mut HashSet<([u8;8],u8)>) {
    if pos<8 {
        for i in pos..8 {
            a.swap(i,pos);
            permutations(a,pos+1,images);
            a.swap(i,pos);
        }
        return
    }
    let mut permuted=[0u8;8];
    let mut marked=0u8;
    for i in 0..8 {
        if i>=5 {marked|=1<<a[i]}
        for j in 0..8 {
            if (W[i]>>j)&1!=0 {permuted[a[i]]|=1<<a[j]}
        }
    }
    images.insert((permuted,marked));
}
fn independent(g:&[u8;8], set:u8)->bool {
    (0..8).all(|i| (set>>i)&1==0 || g[i]&set==0)
}
// Include or skip successive edges. Check degrees and triangles as early as possible.
fn cubic(g:&mut [u8;8], i:usize,j:usize, images:&HashSet<([u8;8],u8)>, stats:&mut [usize;2]){
    if i==8 {
        for m in 1u8..=255 {
            if m.count_ones()==4 && independent(g,m){return}
        }
        stats[0]+=1;
        for m in 1u8..=255 {
            if m.count_ones()==3 && independent(g,m){
                assert!(images.contains(&(*g,m)),"uncaptured marked graph");
                stats[1]+=1
            }
        }
        return
    }
    let deg=g[i].count_ones() as usize;
    if deg==3 {
        cubic(g,i+1,i+2,images,stats);
        return
    }
    if j>=8 || deg+8-j<3 {return}
    cubic(g,i,j+1,images,stats);
    if g[j].count_ones()<3 && g[i]&g[j]==0 {
        g[i]|=1<<j;g[j]|=1<<i;
        cubic(g,i,j+1,images,stats);
        g[i]^=1<<j;g[j]^=1<<i;
    }
}

pub fn verify() {
    let mut words=HashSet::new();
    let mut ids=std::array::from_fn(|i|i);
    permutations(&mut ids,0,&mut words);
    let mut stats=[0usize;2];
    cubic(&mut [0;8],0,1,&words,&mut stats);
    assert!(stats[1]==words.len() && stats[1]>0);
    assert!(independent(&W,224));
    let mut mask=0;
    for i in 0..8 {
        mask|=1<<R[i];
        assert_eq!(i>=5,R[i]>=5);
        for j in 0..8 {
            assert_eq!(W[i]>>j&1,W[R[i]]>>R[j]&1);
        }
    }
    assert_eq!(mask,255);
    assert_eq!((R[3],R[4]),(4,3));
    println!("cubic graphs {} marked {} relabelled images {}",stats[0],stats[1],words.len());

    // The sum-of-squares inequality at a full ten-set. Divide common-neighbour
    // counts into the two 11-vertex exclusive sets and the last 11 vertices.
    let minimum=|q:i64,n:i64| (0..n).map(|i| ((q+i)/n).pow(2)).sum::<i64>();
    let gap=|m:i64, s2:i64|1010-2*m-s2-2*minimum(90-2*m,11)-minimum(20+2*m,11);
    for m in 0..15 {
        assert!(gap(m,minimum(2*m,10))<0);
    }
    assert_eq!(gap(15,90),0);
    assert_eq!(gap(16,1+5*9+4*16),4);
    // Integers w in the three columns have target mean in (5,6) after
    // complementing the last block.
    for w in 0i64..=10 {
        let penalty=(w-5)*(w-6);
        assert!(penalty>=0);
        if !(4..=7).contains(&w){assert!(penalty>4)}
        if w!=5 && w!=6 {assert!(penalty>=2)}
    }
}
