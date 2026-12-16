#include "projection.hpp"
int main(int argc,char**argv){
    int start=argc>1?atoi(argv[1]):11;
    load();initcensus(start);cerr<<seconds()<<" loaded\n";
    for(int i=start;i<=13;i++)cerr<<i<<" "<<possible[i].size()<<" patterns\n";
    vector<Local> a(dataIndex.size());
    ofstream out("pass.txt");
    for(int t=1;t<=23;t++){
        auto &f=fam[t];
        vector<array<int,3>> redpairs;
        for(int i=1;i<7;i++)for(int j=0;j<i;j++)if(f.red[i]>>j&1){
            int m=count1(f.red[i]&f.red[j]);
            redpairs.push_back({i,j,m});
        }
        for(auto &g:f.links)a[g.index].init(g,f);
        u64 total=0,tri=0,h[14]={},s=0;
        enumerate(t,[&](Instance cx,const Link&A,const Link&B,const Perm&p){
            total++;
            for(auto [i,j,m]:redpairs)if(m){
                assert(m==1);int v=countr_zero(f.red[i]&f.red[j]);if(v>j)continue;
                if(count1(A.cross(i,1)&A.cross(j,1)&A.cross(v,1))+
                   count1(B.cross(p[i],1)&B.cross(p[j],1)&B.cross(p[v],1))>4)return;
            }
            tri++;
            int reject=0;
            for(auto [i,j,m]:redpairs){
                int u=pairid(i,j),v=pairid(p[i],p[j]);
                auto &x=a[cx.a],&y=a[cx.b];
                int n=count1(x.common[u])+count1(y.common[v])-m;
                if(n<start||n<=reject)continue;
                if(!possible[n].count(combine(x.hash[u],y.hash[v]))){reject=n;if(n==13)break;}
            }
            h[reject]++;
            if(!reject){
                ++s;
                if(s<=8000000)out<<cx<<"\n";
            }
        });
        if(total){
            cout<<t<<" "<<total<<" tri "<<tri<<" hits";
            for(int z=13;z>=start;z--)cout<<" "<<h[z];
            cout<<" remain "<<s<<" "<<seconds()<<endl;
        }
    }
}
