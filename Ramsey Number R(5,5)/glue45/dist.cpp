#include "projection.hpp"
int main(){
    load();
    ifstream in("pass.txt");Instance c;
    map<vector<int>,int> h,g;
    map<int,int> d1;
    vector<int> z;
    vector<Link> a(dataIndex.size());for(int t=1;t<=23;t++)for(auto &l:fam[t].links)a[l.index]=l;
    int series=0;
    while(in>>c){
        auto &f=fam[c.t];auto &p=f.aut[c.k];auto&A=a[c.a];auto&B=a[c.b];
        vector<int> v,d;
        for(int i=0;i<7;i++){
            int av=count1(A.cross(i,0)),bv=count1(B.cross(p[i],0));
            int surplus=av+bv+f.deg[i]-16;
            d.push_back(surplus);
            for(int j=0;j<i;j++)if(f.red[i]>>j&1){
                int x=count1(A.red[i]&A.red[j]),y=count1(B.cross(p[i],1)&B.cross(p[j],1));
                v.push_back(x+y);
            }
        }
        sort(v.rbegin(),v.rend());sort(d.rbegin(),d.rend());
        h[v]++;g[d]++;
        int num=0;
        for(int k=0;k<2;k++){
          int mx=0;
          for(int x=0;x<128;x++){
            if(count1(x)<2-k)continue;
            bool ok=true;
            for(int i=0;i<7 && ok;i++)if(x>>i&1){
                int surplus=f.deg[i]+count1(A.cross(i,0))+count1(B.cross(p[i],0))-16;
                if(surplus<1)ok=false;
                for(int j=0;j<i&&ok;j++)if((x>>j&1)&&(f.red[i]>>j&1)){
                    int y=count1(A.red[i]&A.red[j])+count1(B.cross(p[i],1)&B.cross(p[j],1));
                    if(y>=13)ok=false;
                }
            }
            if(ok)mx++;
          }
          num+=mx;
        }
        d1[num]++;
        if(c.t==19&&series++%200000==0){cout<<c<<" |";for(int s:v)cout<<" "<<s;cout<<" |";for(int s:d)cout<<" "<<s;cout<<" | "<<num<<endl;}
    }
    for(auto &m:{h,g}){
        vector<pair<int,vector<int>>> f;
        for(auto &[v,n]:m)f.emplace_back(n,v);
        sort(f.rbegin(),f.rend());
        cout<<"patterns "<<m.size()<<endl;
        int j=0;for(auto &[n,v]:f){
            cout<<n<<" = ";for(int t:v)cout<<t<<" ";cout<<"\n";
            if(++j>18)break;
        }
    }
    for(auto [n,v]:d1)cout<<n<<":"<<v<<" ";cout<<endl;
}
