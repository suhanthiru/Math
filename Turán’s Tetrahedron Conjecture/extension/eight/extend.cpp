/* Enumerate all unlabelled eight-vertex triple systems whose every
   vertex deletion belongs to a specified list of unlabelled 7-hosts.
   The list need not be hereditary. Index masks in colex order. */
#include <algorithm>
#include <array>
#include <cassert>
#include <chrono>
#include <cstdint>
#include <fstream>
#include <iostream>
#include <vector>
#include <numeric>
#include <map>
using namespace std;
using U=uint64_t;
using Perm=array<int,7>;
int two[8][8],three[8][8][8];
vector<Perm> P6,P7;
auto start=chrono::steady_clock::now();
double elapsed(){return chrono::duration<double>(chrono::steady_clock::now()-start).count();}
void setup(){
    int s=0,t=0;
    for(int k=0;k<8;k++)for(int j=0;j<k;j++){
        two[j][k]=two[k][j]=s++;
        for(int i=0;i<j;i++){
            three[i][j][k]=three[i][k][j]=three[j][k][i]=three[j][i][k]=three[k][i][j]=three[k][j][i]=t++;
        }
    }
    assert(s==28&&t==56);
    Perm p={0,1,2,3,4,5,6};
    do{P7.push_back(p);if(p[6]==6)P6.push_back(p);}while(next_permutation(p.begin(),p.end()));
    assert(P6.size()==720&&P7.size()==5040);
}
U sub(U g,const Perm &p,int n){
    U a=0;int b=0;
    for(int k=2;k<n;k++)for(int j=1;j<k;j++)for(int i=0;i<j;i++)
        a|=((g>>three[p[i]][p[j]][p[k]])&1)<<b++;
    return a;
}
int link(U g,const Perm &p,int n,int v){
    int a=0,t=0;
    for(int j=1;j<n;j++)for(int i=0;i<j;i++)
        a|=int((g>>three[p[i]][p[j]][v])&1)<<t++;
    return a;
}
int rearrange(int m,const Perm &p){
    int a=0,t=0;
    for(int j=1;j<7;j++)for(int i=0;i<j;i++)
        a|=((m>>two[p[i]][p[j]])&1)<<t++;
    return a;
}
struct Entry{
    int id=-1,key=0;
    void set(int x,const Perm &p){
        assert(id==-1||id==x);
        id=x;key=0;
        for(int i=0;i<7;i++)key|=p[i]<<(3*i);
    }
};
struct Group{
    vector<int> occupied;
    vector<Entry> table;
    Group():table(32768){}
};
struct Desc{
    int root;
    Perm p; // canonical 0..5 mapped to actual vertices, p[6] is omitted
};
struct Child{
    U g;
    Desc sub6[7];
    vector<Perm> aut;
};
map<int,int> roots;
vector<Group> groups;
vector<Child> H;
void add(U g){
    int id=H.size();
    assert(g<(U(1)<<35));
    H.emplace_back();Child &h=H.back();
    h.g=g;
    for(int d=0;d<7;d++){
        Perm r{};
        for(int i=0,j=0;i<7;i++)if(i!=d)r[j++]=i;
        r[6]=d;
        int best=1<<20;
        vector<Perm> pos;
        for(const auto &p:P6){
            Perm a;for(int i=0;i<7;i++)a[i]=r[p[i]];
            int s=int(sub(g,a,6));
            if(s<best){best=s;pos.clear();}
            if(s==best)pos.push_back(a);
        }
        auto [it,novel]=roots.emplace(best,int(roots.size()));
        if(novel)groups.emplace_back();
        int j=it->second;Group &g6=groups[j];
        h.sub6[d]={j,pos.front()};
        for(const auto &p:pos){
            int l=link(g,p,6,d);
            if(g6.table[l].id==-1)g6.occupied.push_back(l);
            g6.table[l].set(id,p);
        }
    }
    for(const Perm &p:P7)if(sub(g,p,7)==g)h.aut.push_back(p);
    assert(!h.aut.empty() && 5040%h.aut.size()==0);
}
struct Project{
    int low[1024],high[2048],perm[15];
    const Group*group;
    void init(Desc d){
        group=&groups[d.root];
        int a[21]={},b=0;
        for(int j=1;j<6;++j)for(int i=0;i<j;++i){
            int k=two[d.p[i]][d.p[j]];
            perm[b]=k;a[k]=1<<b++;
        }
        low[0]=high[0]=0;
        for(int j=1;j<1024;j++)low[j]=low[j&(j-1)]|a[__builtin_ctz(j)];
        for(int j=1;j<2048;j++)high[j]=high[j&(j-1)]|a[10+__builtin_ctz(j)];
    }
    int into(int g)const{return low[g&1023]|high[g>>10];}
    const Entry &row(int g)const{return group->table[into(g)];}
    int back(int l)const{
        int k=0;
        while(l){k|=1<<perm[__builtin_ctz(l)];l&=l-1;}

        return k;
    }
};
struct Out{
    U mask;
    uint16_t ids[8];
};
static_assert(sizeof(Out)==24);
U tests=0,good=0,unique8=0,labelled=0;
void run(int n,ofstream &out){
    const Child& h=H[n];
    Project J[7];
    Perm p;
    for(int d=0;d<7;d++){p[d]=d;J[d].init(h.sub6[d]);}
    sort(p.begin(),p.end(),[&](int a,int b){
        int u=J[a].group->occupied.size(),v=J[b].group->occupied.size();
        return u==v?a<b:u<v;
    });
    // Join the two shortest candidate lists along the ten common bits.
    int i=p[0],j=p[1],missing=1<<two[i][j],shared=0;
    for(int k=2;k<7;k++)for(int l=2;l<k;l++)shared|=1<<two[p[k]][p[l]];
    assert(__builtin_popcount(shared)==10);
    auto list=[&](int d){
        vector<pair<int,int>> v;
        for(int t:J[d].group->occupied)if(J[d].group->table[t].id>=n){
            int z=J[d].back(t);
            assert(J[d].into(z)==t && !(z&missing));
            v.emplace_back(z&shared,z);
        }
        sort(v.begin(),v.end());return v;
    };
    auto A=list(i),B=list(j);
    size_t pos=0;
    for(auto [common,f]:A){
        while(pos<B.size()&&B[pos].first<common)++pos;
        for(size_t r=pos;r<B.size()&&B[r].first==common;r++)for(int q=0;q<2;q++){
            int l=f|B[r].second|(q*missing);
            tests++;
            Out row;
            row.ids[7]=n;
            bool ok=true;
            for(int v:p){
                int m=J[v].row(l).id;
                if(m<n){ok=false;break;}
                row.ids[v]=m;
            }
            if(!ok)continue;
            good++;
            row.mask=h.g|(U(l)<<35);
            int fixes=0;
            // Canonical among all deletions giving the minimum list index.
            for(int d=7;d>=0&&ok;--d)if(row.ids[d]==n){
                int w=l;
                if(d!=7){
                    int key=J[d].row(l).key;
                    Perm a{};
                    for(int v=0;v<7;v++)
                        a[(key>>(3*v))&7]=v==6?7:h.sub6[d].p[v];
                    assert(sub(row.mask,a,7)==h.g);
                    w=link(row.mask,a,7,d);
                }
                for(auto &s:h.aut){
                    int z=rearrange(w,s);
                    if(z<l){ok=false;break;}
                    if(z==l)++fixes;
                }
            }
            if(!ok)continue;
            assert(fixes>0&&40320%fixes==0);
            labelled+=40320/fixes;
            unique8++;
            out.write(reinterpret_cast<const char*>(&row),sizeof(row));
        }
    }
}
int main(int argc,char**argv){
    assert(argc==3);
    setup();
    ifstream file(argv[1]);
    ofstream out(argv[2],ios::binary);
    assert(file&&out);
    U h;
    while(file>>h)add(h);
    assert(file.eof()&&!H.empty()&&H.size()<65536);
    cout<<H.size()<<" children, "<<roots.size()<<" six-roots, time "<<elapsed()<<endl;
    for(int j=0;j<int(H.size());j++){
        run(j,out);
        if(j%1000==999)cout<<"after "<<j+1<<" children, joins "<<tests<<" survivors "<<good<<" unlabelled "<<unique8<<" time "<<elapsed()<<endl;
    }
    out.close();assert(out);
    cout<<"8-hosts "<<unique8<<" labelled "<<labelled<<" time "<<elapsed()<<endl;
}
