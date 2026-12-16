#include "base.hpp"
// Generate examples of each invariant signature of the forced red 24-links. Pilot only.
#include "projection.hpp"
int main(){
    load();
    ifstream in("pass.txt");Instance c;
    ofstream out("m3.txt");
    unordered_set<u64> used;
    vector<Link> d(dataIndex.size());
    vector<array<u64,7>> h(dataIndex.size());
    for(int t=1;t<=23;t++)for(auto &l:fam[t].links){
        for(int i=0;i<7;i++)h[l.index][i]=sig(l.red,l.red[i],l.red[i]&127);
        d[l.index]=l;
    }
    while(in>>c){
        auto&p=fam[c.t].aut[c.k];auto&a=d[c.a],&b=d[c.b];
        for(int i=0;i<7;i++){
            int m=count1(a.red[i]&127),x=count1(a.red[i]>>7),y=count1(b.red[p[i]]>>7);
            if(x+y+m!=22||m<3)continue;
            auto k=combine(h[c.a][i],h[c.b][p[i]]);
            if(!used.insert(k).second)continue;
            out<<c<<" "<<i<<" "<<m<<" "<<x<<" "<<y;
            vector<int> ax,bx;
            for(u32 L=a.red[i]&127;L;){int j=take(L);ax.push_back(j);bx.push_back(p[j]);}
            for(u32 A=a.red[i]&~127u;A;)ax.push_back(take(A));
            for(u32 B=b.red[p[i]]&~127u;B;)bx.push_back(take(B));
            for(int j:ax){u32 q=0;for(int r=0;r<int(ax.size());r++)q|=((a.red[j]>>ax[r])&1)<<r;out<<" "<<q;}
            for(int j:bx){u32 q=0;for(int r=0;r<int(bx.size());r++)q|=((b.red[j]>>bx[r])&1)<<r;out<<" "<<q;}
            out<<"\n";
        }
    }
    cout<<used.size()<<" links "<<seconds()<<endl;
}
