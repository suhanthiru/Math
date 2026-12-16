//! Independent orbit count by recursive quotients of subsets.
//! No call to general::setup, marked.rs, or a precomputed atlas.
mod space;mod atlas;
use space::*;use atlas::*;
use std::collections::BTreeMap;
struct Count<'a>{
    models:&'a[Model],bound:Vec<usize>,sym:Vec<Vec<u128>>,labels:Vec<usize>,
    by_size:[u64;22],by_orbit:[u64;22],by_classes:BTreeMap<(usize,usize),u64>,
}
impl Count<'_>{
    fn visit(&mut self,mask:u128,valid:&[(usize,Vec<usize>,usize)],mut avail:u128){
        let n=mask.count_ones()as usize;
        self.by_size[n]+=1;
        if self.sym.iter().all(|p|{
            let mut v=0;let mut a=mask;
            while a!=0{v|=p[a.trailing_zeros()as usize];a&=a-1}
            v>=mask
        }){
            let l=self.labels.iter().enumerate().filter(|&(i,&t)|t==491&&mask>>i&1!=0).count();
            self.by_orbit[n]+=1;*self.by_classes.entry((n-l,l)).or_insert(0)+=1
        }
        'trial:while avail!=0{
            let j=avail.trailing_zeros()as usize;avail&=avail-1;
            for &(id,ref a,r)in valid{
                let e=&self.models[id].edges[a[j]];
                if self.bound[e.id]+r+1>21{continue 'trial}
            }
            let mut next=valid.to_vec();
            for &(id,ref a,r)in valid{
                let e=&self.models[id].edges[a[j]];
                next.push((e.id,a.iter().map(|&x|e.to[x]).collect(),r+1));
            }
            self.visit(mask|1<<j,&next,avail)
        }
    }
}
fn main(){
    let models=fresh();let a=&models[495];let edge=&a.edges[a.proj[273]];let q=&models[edge.id];
    let promos=[210,240,241,363,375,399,400,403,405,409,409,452,467,477,484];
    let bound:Vec<_>=models.iter().map(|m|m.rank+promos.iter().filter(|&&i|i==m.id).count()).collect();
    let points:Vec<_>=(1..512).filter(|&v|v<(v^273)&&rank(v)>1&&rank(v^273)>1&&bound[q.edges[edge.to[a.proj[v]]].id]<21).collect();
    let mut ix=[usize::MAX;512];
    let labels:Vec<_>=points.iter().enumerate().map(|(i,&v)|{
        ix[v]=i;ix[v^273]=i;
        let t=q.edges[edge.to[a.proj[v]]].id;assert!(t==488||t==491);t
    }).collect();
    let mut sym=vec![];let gl=gl();
    for &p in &gl{
        let g=*gl.iter().find(|&&x|mul(x,p)==273).unwrap();
        for k in 0..2{
            let s=points.iter().map(|&v|{let u=mul(mul(p,v),g);let y=if k==0{u}else{tr(u)};assert!(ix[y]<points.len());1u128<<ix[y]}).collect();
            sym.push(s)
        }
    }
    let index=points.iter().map(|&v|edge.to[a.proj[v]]).collect::<Vec<_>>();
    let state=(q.id,index.clone(),0);
    let m=points.len();assert_eq!(m,108);
    let mut c=Count{models:&models,bound,sym,labels,by_size:[0;22],by_orbit:[0;22],by_classes:BTreeMap::new()};
    c.visit(0,&[state],(1u128<<m)-1);
    println!("raw {:?}\ncanonical {:?}\nclasses {:?}",c.by_size,c.by_orbit,c.by_classes);
    println!("total {} orbits {}",c.by_size.iter().sum::<u64>(),c.by_orbit.iter().sum::<u64>());
}
