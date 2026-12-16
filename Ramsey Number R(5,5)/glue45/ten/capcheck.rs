// Independent arithmetic verifier for the universal degree-profile inequalities.
// All maximisations are over integer rows, with no reliance on the LP solver.
// Run after the order-21 and order-23 price checks. See the note for notation.
use std::{cmp::{min,max},collections::BTreeMap,env,fs};
type I=i64;
type Row=[I;73];
#[derive(Clone,Copy)]
struct Case{r:I,p:I,z:I}
impl Case{
    fn sizes(self)->[I;5]{[self.z,self.p-self.z,self.r-self.p,45-self.r,self.r*3/2]}
    fn len(self)->usize{29+self.z as usize}
    fn limit(self)->Row{
        let Self{r,p,z}=self;
        let mut t=[0;73];
        t[..8].copy_from_slice(&[3*r,p*(r-p),48*r-(r-2*p).pow(2),21*z,0,0,9*z*(z-1),(2*r-24)*z]);
        t[8]=-match z{0=>45,1=>21,2..=11=>10,12..=22=>1,_=>0};
        t[13]=-3*r/2;
        t[23+z as usize]=-match z{0..=13=>45,14=>4,15=>2,_=>1};
        t
    }
    fn audit(self,coef:Option<&[I]>)->(I,u64){
        let Self{r,p,z}=self;
        let q=r-p;
        let l=self.len();
        let mut best=[I::MIN;5];
        let mut count=0;
        let dot=|a:&Row|->I{coef.map_or(0,|v|v.iter().zip(a).map(|(w,x)|w*x).sum())};
        let mut accept=|kind:usize,mut a:Row|{
            let s=a[0];let h=a[3];
            if kind<4 {
                let target=match kind{
                    0|1=>z*s/2,
                    2=>z*(s/2-1),
                    _=>z*(s/2-1)+h
                };
                if !(0..=s*z).contains(&target){return}
                for j in 1..=z{
                    a[22+j as usize]=s*(j-h).max(0)-(j*s-target).max(0)
                }
                let isolated=h==0&&s>0;
                let two=kind==2&&s==2;
                let cap=if !isolated{0}else if z>=14&&kind!=3{s.min(11)}else{s};
                let f=l-6;
                if isolated{a[f]=-1}
                a[f+1]=cap-2*I::from(two);
                if kind==1&&isolated{
                    a[f+2]=a[15];a[f+3]=a[9];a[f+4]=a[11];a[f+5]=a[15];
                }else if kind==2{
                    if !two{a[f+2]=a[16];a[f+3]=a[10];a[f+4]=a[12]}
                    a[f+5]=if isolated{s}else{a[16]};
                    a[f+5]-=2*I::from(two)
                }else if kind==3{a[f+5]=cap}
            }
            best[kind]=best[kind].max(dot(&a));count+=1;
        };
        // For an irregular vertex, loop on s, the low mass, the sum T+O
        // and the number h of red contacts with Z. Reconstruct both sign counts.
        for (kind,k) in [p,p,q].into_iter().enumerate(){
            if self.sizes()[kind]==0{continue}
            let n=r-k;
            for s in (0..=18.min(r)).step_by(2){
                if (kind==0)!=(s==0){continue}
                let d=k-(r+s)/2;
                for both in 0.max(r-24)..=21{
                    if (both-d)%2!=0{continue}
                    let o=(both-d)/2;let t=both-o;
                    if !(0..k).contains(&t)||!(0..=n).contains(&o){continue}
                    for low in [0,2,4]{
                        let high=s-low;
                        if !(0..=14).contains(&high){continue}
                        let floor=max(o,5*d-19);
                        // Maximum at most 3*delta per mark in K+2 phi except
                        // for opposite doubles, which contribute two more.
                        let early=r/2-6+(low+3*s)/2+I::from(low==2&&o>0)+min(n-o,high/2);
                        if early<floor{continue}
                        let dbl=low==2 && 5*d-7<=early && !(kind==1&&s==2&&z>0);
                        let sq_low=low+2*I::from(dbl);
                        let sq_high=match high{
                            10=>20,12=>22,14=>18,_=>9*(high/3)+(high%3).pow(2)
                        };
                        let square=min(sq_low+sq_high,r-12+s-2*low);
                        if square<s{continue}
                        let lower=floor-(r/2-6+(low+square)/2);
                        let base=18-2*s+(square+3*low)/2+o;
                        for h in 0..=z{
                            let u=if kind==2{z-h}else{h}; // Z contacts in U
                            let w=z-u-I::from(kind==0);
                            if w<0{continue}
                            if kind<2{
                                if u>t||w>k-1-t{continue}
                            }else if u>o||w>n-o{continue}
                            if (high==14&&w>11)||(high==12&&w>16)||(low==4&&u>17){continue}
                            let lu=min(low,o-if kind==2{u}else{0});
                            let hw=min(high,n-o-if kind==2{w}else{0});
                            let ld=I::from(dbl&&lu>0);
                            let hd=min(hw,min(high/2,if high==14{2}else{4}));
                            let x=min(low,lu+ld);
                            let y=min(high,hw+hd);
                            let mut upper=base;
                            // On the large side sum(-a_i) in its own orientation equals
                            // (n-O)-(k-1-T). This includes the full -s term.
                            let v=(n-o)-(k-1-t);
                            assert_eq!(v,1-d-s);
                            if high==14{
                                upper=min(upper,(base+2*x-11-v).div_euclid(3));
                                upper=min(upper,(base+x-14-2*v).div_euclid(2));
                            }
                            if high==12{
                                upper=min(upper,base-7-v);
                                upper=min(upper,(base+x-4-v).div_euclid(2));
                            }
                            if upper< -s || lower>upper || lower>x+y{continue}
                            let total=min(x+y,(upper+s)/2);
                            let mut a=[0;73];a[0]=s;a[1]=o;a[2]=s*(s+2);a[3]=h;
                            if kind==2{a[5]=h}else{a[4]=h}
                            a[6]=h*(h-1);a[7]=s*h;
                            if kind==0{a[4]-=t;a[5]-=o;a[6]-=h;a[7]+=2*o}
                            a[13]=-s;a[14]=s;a[17]=upper;a[18]=-lower;
                            if kind==2{
                                a[10]=y;a[12]=x;a[16]=total;
                                a[19..23].copy_from_slice(&[hw,hd,ld,lu])
                            }else{
                                a[9]=x;a[11]=y;a[15]=total;
                                a[19..23].copy_from_slice(&[ld,lu,hw,hd])
                            }
                            accept(kind,a)
                        }
                    }
                }
            }
        }
        // Regular roots. T,O are the numbers of red contacts of either sign.
        for t in 0..=min(p,22){for o in 0..=min(q,22-t){
            let s=p-q+2*(o-t);
            if s<0||s>min(16,r)||t+o<r-22{continue}
            for h in max(0,z+t-p)..=min(t,z){
                if s==0&&h!=z{continue}
                let mut a=[0;73];
                a[0]=s;a[2]=s*s;a[3]=h;a[6]=h*(h-1);a[7]=s*h;a[8]=-I::from(s==0);
                accept(3,a)
            }
        }}
        // One row per unit of E weight. Red X, blue X, same-sign Y, or other.
        accept(4,[0;73]);
        for class in 0..=2{
            let mut a=[0;73];a[13]=1;a[14]=-2;
            if class==2{a[2]=-8;a[17]=2;a[18]=-2}
            else{
                a[2]=8;a[17]=-2;a[18]=2;
                for j in [9+2*class,10+2*class,15,16,19+2*class,20+2*class,l-4,l-3+class,l-1]{a[j]=-1}
            }
            accept(4,a)
        }
        let mut bound=0;
        let empty=self.sizes().into_iter().enumerate().any(|(group,k)|k>0&&best[group]==I::MIN);
        if empty{assert!(coef.is_none(),"spurious certificate for empty case");return (0,count)}
        assert!(coef.is_some(),"false empty case r={} p={} z={}",r,p,z);
        for (i,k) in self.sizes().into_iter().enumerate(){if k>0{bound+=k*best[i]}}
        let gap=dot(&self.limit())-bound;
        assert!(gap>0,"no separation for r={} p={} z={} gap {}",r,p,z,gap);
        (gap,count)
    }
}
fn main(){
    let args=env::args().collect::<Vec<_>>();
    let path=args.get(1).map_or("degrees.cert",String::as_str);
    let mut weights=vec![];let mut proof=BTreeMap::new();
    for line in fs::read_to_string(path).unwrap().lines(){
        let mut record=line.split_whitespace();let tag=record.next().unwrap();
        let row:Vec<I>=record.map(|x|x.parse::<I>().unwrap()).collect();
        match tag{
            "W"=>{
                assert!((29..=73).contains(&row.len())&&row.iter().all(|&x|x.abs()<=1000000000));
                assert!(row[8..].iter().all(|&x|x>=0));weights.push(row)
            },
            "P"=>{assert_eq!(row.len(),4);assert!(proof.insert((row[0],row[1],row[2]),row[3]).is_none())},
            _=>panic!("bad tag")
        }
    }
    let mut seen=vec![false;weights.len()];
    let (mut empty,mut strict,mut gap,mut count)=(0,0,I::MAX,0u64);
    let now=std::time::Instant::now();
    for p in 1..=44{
        for q in 0..=44-p{
            let r=p+q;
            if r%2==1{continue}
            for z in 0..=p{
                if z==0&&p<q{continue}
                let case=Case{r,p,z};
                let j=proof.remove(&(r,p,z)).expect("case missing");
                let coeff=if j== -1{None}else{
                    assert!(j>=0,"open or unknown case");
                    seen[j as usize]=true;
                    let v=&weights[j as usize];assert_eq!(v.len(),case.len());Some(v.as_slice())
                };
                let (g,n)=case.audit(coeff);count+=n;
                if g==0{empty+=1}else{strict+=1;gap=gap.min(g)}
            }
        }
    }
    assert!(proof.is_empty());assert_eq!(empty+strict,8118);assert!(seen.iter().all(|&x|x));
    println!("VERIFIED {} integer profile rows in {} empty and {} strictly separated cases, {} distinct weight records, minimum gap {}, {:?}",count,empty,strict,weights.len(),gap,now.elapsed());
}
