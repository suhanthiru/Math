#include "projection.hpp"
struct D{
    u64 h[7],r[7];int sz[7],nd[7];
};
int main(){
    load();
    vector<D> d(dataIndex.size());
    ifstream in("pass.txt");Instance c;
    map<pair<int,int>,set<u64>> sides,pairs,unrooted;
    map<pair<int,int>,int> mult;
    map<int,int> forced;
    set<tuple<int,int,int>> present;
    set<int> used;
    for(int t=1;t<=23;t++)for(auto&l:fam[t].links){
        auto &v=d[l.index];
        for(int i=0;i<7;i++){
            v.h[i]=sig(l.red,l.red[i],l.red[i]&127);
            v.r[i]=sig(l.red,l.red[i]&~127,0);
            v.sz[i]=count1(l.red[i]>>7);v.nd[i]=count1(l.red[i]&127);
        }
    }
    int j=0;
    while(in>>c){
        if(c.t!=19)continue;j++;
        auto &p=fam[c.t].aut[c.k];auto &a=d[c.a],&b=d[c.b];
        int nz=0,mask=0;
        used.insert(c.a);used.insert(c.b);
        for(int i=0;i<7;i++){
            int a0=a.sz[i],b0=b.sz[p[i]],l=a.nd[i];
            if(a0+b0+l!=24)continue;
            int x=max(a0,b0);
            pair<int,int> k={l,x};
            mult[k]++;
            sides[k].insert(a0<b0?b.h[p[i]]:a.h[i]);
            unrooted[k].insert(a0<b0?b.r[p[i]]:a.r[i]);
            pairs[k].insert(combine(a.h[i],b.h[p[i]]));
            nz++;mask|=1<<i;
        }
        forced[nz]++;
    }
    cout<<"Used links "<<used.size()<<" cases "<<j<<endl;
    for(auto &[k,x]:mult)cout<<k.first<<" "<<k.second<<" "<<x<<" "<<sides[k].size()<<" "<<unrooted[k].size()<<" "<<pairs[k].size()<<endl;
    for(auto &[n,x]:forced)cout<<n<<" "<<x<<endl;
}
