//! Independent verifier of the all-order collar certificates.
//! Input: decompressed results/collar.gz. Uses neither face potentials nor
//! the GF(2) intersection matrix. All network variables are edge colors.
use std::io::{self,Read};
include!("dual.rs");
fn nets()->Vec<Net>{
    let mut a=Net::new("base",8);
    // Twelve-cycle. Every third vertex goes to x or y, alternately.
    let e:Vec<_>=(0..12).map(|_|a.var()).collect();
    let sp:Vec<_>=(0..4).map(|_|a.var()).collect();
    for i in 0..12{
        let z=if i%3==0{sp[i/3]}else{i/3*2+(i%3)-1};
        a.row(e[i],e[(i+1)%12],z);
    }
    let m=a.var();
    a.row(m,sp[0],sp[2]);a.row(m,sp[1],sp[3]);
    let mut ans=vec![a];
    let mut a=Net::new("fixed",6);
    a.out=[a.var(),a.var(),0,1,a.var(),a.var(),3,4];
    a.row(a.out[1],a.out[4],2);a.row(a.out[0],a.out[5],5);
    ans.push(a);
    for t in [1,2]{
        let mut a=Net::new(&format!("spike{t}"),2*t+2);
        let d=a.var();
        a.out=[d,a.var(),0,a.var(),d,a.var(),t+1,a.var()];
        a.path(a.out[3],a.out[1],1..t+1);
        a.path(a.out[7],a.out[5],t+2..2*t+2);
        ans.push(a);
    }
    for k in [3,5]{
        let mut a=Net::new(&format!("arc{k}"),k+7);
        for i in 0..8{a.out[i]=if (k..7).contains(&i){k+i}else{a.var()}}
        let mut start=a.out[7];
        for i in 0..k{
            if i>0{
                let u=a.var();
                a.row(start,a.out[i-1],u);
                start=u;
            }
            let end=if i+1==k{a.out[i]}else{a.var()};
            a.path(start,end,2*i..2*i+2);
            start=end;
        }
        ans.push(a);
        // Two fans sharing a chord. Each spoke list runs from next
        // to previous ring neighbor. Insert the shared triangles once.
        let size=|i:usize|if i==0||i+1==k{3}else{4};
        for i in 0..k{for j in i+2..k{
            let (r,s)=(size(i),size(j));
            for h in 1..r{for l in 1..s{
                if (h==1&&l==s-1)||(l==1&&h==r-1){continue}
                let mut a=Net::new(&format!("c{k}-{i}{j}-{h}{l}"),r+s);
                let x:Vec<_>=(0..=r).map(|_|a.var()).collect();
                let y:Vec<_>=(0..=s).map(|p|if p==l{x[h]}else{a.var()}).collect();
                a.out[i]=x[0];a.out[(i+7)%8]=x[r];
                a.out[j]=y[0];a.out[j-1]=y[s];
                a.row(x[h-1],x[h],y[l+1]);
                a.row(x[h+1],x[h],y[l-1]);
                let mut e=0;
                // Following the first path, depart along x and arrive
                // via the last spokes of y, both in increasing order.
                for u in 0..h-1{a.row(x[u],x[u+1],e);e+=1;}
                for u in l+1..s{a.row(y[u],y[u+1],e);e+=1;}
                for u in i+1..j-1{a.out[u]=e;e+=1;}
                for u in 0..l-1{a.row(y[u],y[u+1],e);e+=1;}
                for u in h+1..r{a.row(x[u],x[u+1],e);e+=1;}
                for u in j+1..i+7{a.out[u%8]=e;e+=1;}
                assert_eq!(e,r+s);
                ans.push(a);
            }}
        }}
    }
    for a in &ans{a.check()}
    ans
}

fn main(){
    let mut data=String::new();
    io::stdin().read_to_string(&mut data).unwrap();
    let mut tokens=data.split_whitespace();
    let mut base=vec![];
    let mut count=0;
    for net in nets(){
        let n=net.n;
        assert_eq!(tokens.next(),Some(net.key.as_str()));
        assert_eq!(tokens.next().unwrap().parse::<usize>().unwrap(),n);
        let mut rank=vec![0;3usize.pow(n as u32)];
        let mut audit=Vec::new();
        for u in 0..rank.len(){
            let mut value=u;
            let mut w:Word=[0;12];
            for i in (0..n).rev(){w[i]=(value%3) as u8;value/=3;}
            let t=&w[..n];
            if t.iter().fold(0,|r,&x|r^(x+1))!=0{continue}
            let mut colors=0;
            let mut canonical=true;
            for &x in t{
                if x>colors{canonical=false;break}
                colors=colors.max(x+1);
            }
            if !canonical{continue}
            let f=tokens.next().unwrap();
            let r=match f{"-"=>0,"+"=>KEEP,_=>{let v:usize=f.parse().unwrap();assert!(v>0&&v<256);v}};
            let level=if r==KEEP{KEEP}else{r.div_ceil(3)};
            for a in 0..3{for b in 0..3{if a==b{continue}
                let p=[a,b,3-a-b];
                let j=t.iter().fold(0usize,|q,&z|3*q+p[z as usize]);
                rank[j]=level;
            }}
            assert_eq!(net.contradicts(t,&base),r==0,"{} {:?}",net.key,t);
            if r!=0{audit.push((w,r))}
        }
        let mut game=Game{rank:&rank,level:0,torus:net.key=="arc5",
            dif:[0;12],active:0,mates:[0;12],orbit:[0;64]};
        let mut good=0;
        for (w,r) in audit{
            if r==KEEP{
                good+=1;
                game.level=KEEP;
                for d in 0..3{assert!(game.can(&w[..n],d))}
            }else{
                game.level=r.div_ceil(3);
                assert!(!game.can(&w[..n],(r-1)%3),"{} {:?} {}",net.key,w,r);
            }
        }
        if net.key=="base"{assert_eq!(good,141);base=rank;}
        else{assert_eq!(good,0)}
        count+=1;
    }
    assert!(tokens.next().is_none());
    println!("independent dual audit passed for {count} networks");
}
