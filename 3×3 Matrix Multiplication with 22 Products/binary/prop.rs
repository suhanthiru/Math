mod space;
mod atlas;
mod propagate;
fn main(){
 let st=std::time::Instant::now();
 let ms=atlas::atlas();
 let bs=propagate::basic(&ms,9);
 for m in &ms{
 let b=&bs[m.id];
 if b.mu[0] as usize>m.rank{
   let label=m.edges.iter().enumerate().skip(1).map(|(p,e)|(p,e.id,ms[e.id].rank,bs[e.id].mu[0])).collect::<Vec<_>>();
   println!("higher {:?} lower {:?}",label.iter().filter(|e|e.3 as usize>m.rank).collect::<Vec<_>>(),label.iter().filter(|e|(e.3 as usize)<m.rank).collect::<Vec<_>>());
   let cnt=m.edges.iter().skip(1).filter(|e|ms[e.id].rank<m.rank).count();
   println!("{} dim {} from {} to {} reason {} direct available {} forms {:?}",m.id,m.dim,m.rank,b.mu[0],b.reason[0],cnt,&m.forms[1..=4]);
 }
}
 println!("time {:?}",st.elapsed());
}
