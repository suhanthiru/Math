#include "../base.hpp"
#include <cstdio>
using A4=array<int,4>;
using A6=array<int,6>;
constexpr int x[6]={0,0,0,1,1,2},y[6]={1,2,3,2,3,3};
int idx[4][4];
ofstream out("quad.txt");
struct Quad{
    A4 t{},a{},s{},left{};
    A6 d{},lim{};
    vector<A6> orbit;
    long long by[12]{};
    void gen(int j){
        if(j<6){
            int u=x[j],v=y[j];
            int m=min({lim[j],left[u],left[v]});
            for(int r=0;r<=m;r++){
                d[j]=r;left[u]-=r;left[v]-=r;
                gen(j+1);
                left[u]+=r;left[v]+=r;
            }
            return;
        }
        for(auto &perm:orbit){
            bool bad=false;
            for(int i=0;i<6;i++)if(d[i]!=d[perm[i]]){
                bad=d[i]>d[perm[i]];break;
            }
            if(bad)return;
        }
        int h=17;
        for(int i=0;i<4;i++)h-=t[i]+a[i];
        for(int i=0;i<6;i++)h+=d[i];
        assert(h<=11);
        if(h<0)return;
        by[h]++;
        for(int v:t)out<<v<<" ";
        for(int v:a)out<<v<<" ";
        for(int v:d)out<<v<<" ";
        out<<h<<'\n';
    }
    void vertex(int i){
        if(i<4){
            for(t[i]=i?t[i-1]:2;t[i]<=4;t[i]++){
                int lo=(i&&t[i]==t[i-1])?a[i-1]:-1;
                for(a[i]=lo;a[i]<=1;a[i]++)vertex(i+1);
            }
            return;
        }
        int sum=accumulate(t.begin(),t.end(),0);
        for(int j=0;j<4;j++){
            left[j]=sum-t[j]-8+a[j];
            if(left[j]<0)return;
        }
        for(int j=0;j<6;j++){
            int bound=3;
            for(int i=0;i<4;i++)if(i!=x[j]&&i!=y[j])bound=min(bound,t[i]-1);
            lim[j]=bound;
        }
        orbit.clear();
        A4 p={0,1,2,3};
        while(next_permutation(p.begin(),p.end())){
            bool ok=true;
            for(int i=0;i<4;i++)if(t[p[i]]!=t[i]||a[p[i]]!=a[i])ok=false;
            if(ok){
                A6 q;
                for(int j=0;j<6;j++)q[j]=idx[p[x[j]]][p[y[j]]];
                orbit.push_back(q);
            }
        }
        gen(0);
    }
};
int main(){
    for(int j=0;j<6;j++)idx[x[j]][y[j]]=idx[y[j]][x[j]]=j;
    Quad q;q.vertex(0);
    cout<<"quad "<<accumulate(q.by,q.by+12,0ll)<<endl;
    for(int h=0;h<=11;h++)cout<<h<<" "<<q.by[h]<<endl;
}
