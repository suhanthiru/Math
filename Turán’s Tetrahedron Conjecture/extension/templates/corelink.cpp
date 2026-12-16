/*
Verify a weighted inequality for every link on ordered balanced layers.
Three anchors, with one additional layer inserted at each position.
All masks are adjacency matrices of an UNDIRECTED link graph.
This checker never identifies different orders or signs.
Compile with C++20 and assertions on.
*/
#include <array>
#include <algorithm>
#include <cassert>
#include <bit>
#include <iostream>
#include <fstream>
#include <vector>
#include <map>
#include <tuple>
using namespace std;
using Triple=array<int,3>;
using Matrix=array<array<int,3>,3>;
struct Vertex {int i,r;};
constexpr int arcbit(int r,int t){return 1<<(3*r+t);}
constexpr int tick(int m){return popcount(unsigned(m));}
constexpr int loopbit(int i,int j){
    if(i>j)swap(i,j);
    return 1<<(j*(j+1)/2+i);
}
int sig;
bool goes(Vertex x,Vertex y){
    return (3+y.r-x.r)%3==(1+((sig>>min(x.i,y.i))&1));
}
bool edge(Vertex x,Vertex y,Vertex z){
    return !(x.r==y.r&&y.r==z.r)
        &&!(goes(x,y)&&goes(x,z))
        &&!(goes(y,x)&&goes(y,z))
        &&!(goes(z,x)&&goes(z,y));
}
int tr(int m){
    int v=0;
    for(int i=0;i<3;i++)for(int j=0;j<3;j++)if(m&arcbit(i,j))v|=arcbit(j,i);
    return v;
}
int inside(int mask){
    int d=0;
    for(int i=0;i<3;i++)for(int j=0;j<3;j++)if(mask&loopbit(i,j))d++;
    return d;
}
bool viable(int i,int h,int j=-1,int g=0) {
    // h is an internal block at i. g is the block from i to j.
    for(int a=0;a<3;a++)for(int b=0;b<3;b++)if(h&loopbit(a,b)){
        for(int c=0;c<3;c++){
            if((h&loopbit(a,c))&&(h&loopbit(b,c))&&edge({i,a},{i,b},{i,c}))return false;
            if(j>=0&&(g&arcbit(a,c))&&(g&arcbit(b,c))&&edge({i,a},{i,b},{j,c}))return false;
        }
    }
    return true;
}
Matrix shape(Triple u) {
    Matrix m={};
    m[0][1]=u[0];m[0][2]=u[1];m[1][2]=u[2];
    for(int i=1;i<3;i++)for(int j=0;j<i;j++)m[i][j]=tr(m[j][i]);
    return m;
}
bool possible(const Matrix&m,Triple lam,Triple &need,ostream& out) {
    int total=5*(lam[0]+lam[1]+lam[2]);
    bool good=true;
    array<vector<int>,3> choices;
    for(int i=0;i<3;i++){
        int q=total;
        for(int j=0;j<3;j++)if(i!=j)q-=lam[j]*tick(m[i][j]);
        if(q%lam[i]||q<0||q>5*lam[i])return false;
        need[i]=q/lam[i];
        for(int h=0;h<64;h++)if(inside(h)==need[i]){
            bool ok=true;
            for(int j=0;j<3;j++)if(i!=j&&!viable(i,h,j,m[i][j]))ok=false;
            if(ok)choices[i].push_back(h);
        }
        good&=!choices[i].empty();
    }
    if(good){
        for(int i: {sig,m[0][1],m[0][2],m[1][2]})out<<i<<' ';
        for(int i:lam)out<<i<<' ';
        for(auto v:choices){out<<v.size()<<' ';for(int h:v)out<<h<<' ';}
        out<<'\n';
    }
    return good;
}
struct Stat {int total=0,normal=0,weighted=0,eq=0;map<int,int> level;};
struct Actions { vector<Triple> rows; int best=0; };
Actions column(const Matrix&m,int pos,int z){
    // Enumerate independently the neighbourhood of slot z in the
    // fourth layer. A pair making an accepted triple cannot both occur.
    int ban[3][3][8]={};
    for(int i=0;i<3;i++)for(int j=i+1;j<3;j++){
        for(int a=0;a<3;a++)for(int b=0;b<3;b++){
            if(m[i][j]&arcbit(a,b) && edge({i+(i>=pos),a},{j+(j>=pos),b},{pos,z}))
                for(int l=0;l<8;l++)if(l>>a&1)ban[i][j][l]|=1<<b;
        }
    }
    bool exists[4][4][4]={};
    Actions r;
    for(int a=0;a<8;a++)for(int b=0;b<8;b++)if(!(b&ban[0][1][a])){
        int c=7^(ban[0][2][a]|ban[1][2][b]);
        // For these two sets include every possible subset of the third.
        for(int h=0;h<=tick(c);h++)exists[tick(a)][tick(b)][h]=true;
    }
    for(int i=0;i<4;i++)for(int j=0;j<4;j++)for(int k=0;k<4;k++)
        if(exists[i][j][k]){
            r.rows.push_back({i,j,k});
            r.best=max(r.best,i+j+k);
        }
    return r;
}
void inspect(Triple v,map<int,Stat>&all,ofstream&log){
    const Matrix m=shape(v);
    Triple w;
    for(int i=0;i<3;i++)w[i]=tick(v[i]);
    sort(w.begin(),w.end(),greater<int>());
    const int code=100*w[0]+10*w[1]+w[2];
    // When an edge has size seven, its endpoints need a third
    // layer contributing at least eleven in total. Skip weaker tests.
    if(w[0]==7&&w[1]+w[2]<11)return;
    assert(code==774||code==765||code==666||code==665);
    Stat&s=all[code];
    ++s.total;
    int center=-1;
    if(code==665){
        center=0;
        while(tick(v[2-center])!=5)++center;
        assert(center<=2);
    }
    int best=0,upper=0,twice=0;
    const int orig=sig;
    for(int pos=0;pos<=3;pos++)for(int h=0;h<2;h++){
        int low=(1<<pos)-1;
        sig=(orig&low)|((orig&~low)<<1)|(h<<pos);
        Actions a=column(m,pos,0),b=column(m,pos,1),c=column(m,pos,2);
        int level=a.best+b.best+c.best;
        best=max(best,level);
        if(code!=665||level<15)continue;
        // For a 665 the only relevant profiles have sum at least
        // 15, as all entries are at most 6 at this stage.
        for(Triple p:a.rows)for(Triple q:b.rows){
            int z=p[0]+q[0]+p[1]+q[1]+p[2]+q[2];
            if(z+c.best<15)continue;
            for(Triple t:c.rows){
                int sum=z+t[0]+t[1]+t[2];
                if(sum<15)continue;
                Triple x;
                for(int i=0;i<3;i++)x[i]=p[i]+q[i]+t[i];
                if(*max_element(x.begin(),x.end())>6)continue;
                bool ok=true;
                for(int i=0;i<3;i++)if(i!=center&&x[i]==6&&x[center]==6)ok=false;
                if(!ok)continue;
                upper=max(upper,sum);
                twice=max(twice,sum+x[center]);
            }
        }
    }
    sig=orig;
    s.level[best]++;
    if(code==774||code==765){assert(best<15);return;}
    if(code==666){assert(best<=15);upper=best;}
    Triple weights={1,1,1};
    if(upper<=15){
        s.normal++;
        if(upper<15)return;
    }else{
        s.weighted++;
        assert(center>=0&&twice<=20);
        if(twice<20)return;
        weights[center]=2;
    }
    Triple need;
    if(possible(m,weights,need,log))s.eq++;
}
int main(){
    ofstream log("live3.txt"),pairs("live2.txt");
    assert(log&&pairs);
    int count[6]={},pcount[10]={};
    for(sig=0;sig<2;sig++)for(int m=0;m<64;m++)if(viable(0,m)){
        assert(inside(m)<=5);++count[inside(m)];
    }
    cout<<"one layer";
    for(int x:count)cout<<' '<<x;
    cout<<endl;
    for(sig=0;sig<4;sig++)for(int x=0;x<512;x++)if(tick(x)>=6){
        int d=10-tick(x);
        for(int a=0;a<64;a++)if(inside(a)==d&&viable(0,a,1,x))
            for(int b=0;b<64;b++)if(inside(b)==d&&viable(1,b,0,tr(x))){
                pcount[tick(x)]++;
                pairs<<sig<<' '<<a<<' '<<b<<' '<<x<<'\n';
            }
    }
    for(int i=6;i<=9;i++)cout<<i<<" overlap, potential equalities "<<pcount[i]<<endl;
    assert(!pcount[7]&&!pcount[8]&&!pcount[9]);
    map<int,Stat> all;
    for(sig=0;sig<8;sig++){
        int hit[3][3]={};
        for(int a=0;a<3;a++)for(int b=0;b<3;b++)for(int c=0;c<3;c++)
            if(edge({0,a},{1,b},{2,c}))hit[b][c]|=1<<a;
        uint64_t valid=0;
        int pat[512][3]={};
        for(int x=0;x<512;x++)for(int a=0;a<3;a++)for(int b=0;b<3;b++)
            if(x&arcbit(a,b))pat[x][b]|=1<<a;
        for(int x=0;x<512;x++)for(int y=0;y<512;y++){
            int u=0;
            for(int b=0;b<3;b++)for(int c=0;c<3;c++)
                if(!(pat[x][b]&pat[y][c]&hit[b][c]))u|=arcbit(b,c);
            int sum=tick(x)+tick(y);
            assert(sum+tick(u)<=18);
            valid+=1ULL<<tick(u);
            if(max(tick(x),tick(y))>7||sum+tick(u)<17)continue;
            for(int z=u;z;z=(z-1)&u)
                if(tick(z)<=7&&sum+tick(z)>=17)inspect({x,y,z},all,log);
        }
        assert(valid==24300704);
    }
    for(auto &[code,s]:all){
        cout<<code<<" anchors "<<s.total<<" normal "<<s.normal<<" double "<<s.weighted<<" tight "<<s.eq<<" histogram";
        for(auto [a,b]:s.level)cout<<' '<<a<<':'<<b;
        cout<<endl;
    }
    pairs.close();log.close();assert(pairs&&log);
}
