#pragma once
#include "base.hpp"
struct Small {
    int n; u32 red[13];
};
vector<Small> census[14];
// Compute stable local invariant by two rounds of neighbour labelling.
// Collisions can only weaken a necessary condition, not invalidate it.
inline u64 mix64(u64 x){
    x^=x>>30;x*=0xbf58476d1ce4e5b9ull;
    x^=x>>27;x*=0x94d049bb133111ebull;
    return x^(x>>31);
}
inline u64 sig(const u32* r,u32 verts,u32 marked){
    u64 a[24],b[24],c=0;
    for(u32 x=verts;x;){int i=take(x);a[i]=mix64(1+count1(r[i]&verts)+((marked>>i&1)<<4));}
    for(u32 x=verts;x;){int i=take(x);u64 s=a[i]*37;for(u32 y=r[i]&verts;y;)s+=a[take(y)];b[i]=mix64(s);}
    for(u32 x=verts;x;){int i=take(x);u64 s=b[i]*37;for(u32 y=r[i]&verts;y;)s+=b[take(y)];c+=mix64(s);}
    return c;
}
u64 combine(u64 x,u64 y){return min(x,y)*23+max(x,y);}
unordered_set<u64> possible[14];
void initcensus(int start){
    ifstream in("r35.txt");
    Small g={};
    while(in>>g.n){
        for(int i=0;i<g.n;i++)in>>g.red[i];
        census[g.n].push_back(g);
    }
    assert(census[13].size()==1);
    for(int n=start;n<=13;n++)for(auto &h:census[n]){
        u32 allm=(1u<<n)-1;
        for(int j=-1;j<n;j++){
            u32 m=j<0?0:1u<<j;
            u32 s=allm^m;
            for(u32 x=s;;x=(x-1)&s){
                u32 y=x^s;
                if(x>y && count1(x)<=8&&count1(y)<=8)possible[n].insert(combine(sig(h.red,x|m,m),sig(h.red,y|m,m)));
                if(!x)break;
            }
        }
    }
}
struct Local {
    u64 hash[21];
    u32 common[21];
    void init(const Link &link,const Family &f){
        for(int i=1;i<7;i++)for(int j=0;j<i;j++)if(f.red[i]>>j&1){
            int k=pairid(i,j);u32 x=link.red[i]&link.red[j];
            common[k]=x;hash[k]=sig(link.red,x,x&127);
        }
    }
};
