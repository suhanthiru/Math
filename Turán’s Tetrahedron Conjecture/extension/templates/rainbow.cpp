// Independent rainbow-first enumeration of labelled maximal templates.
// The only shared data are the independently verified unlabelled K4-free
// seven-vertex hosts with their automorphism counts. No project code included.
#include <array>
#include <algorithm>
#include <atomic>
#include <cassert>
#include <chrono>
#include <cstdint>
#include <fstream>
#include <iostream>
#include <sstream>
#include <string>
#include <thread>
#include <vector>
using namespace std;
using U=uint64_t;
using Sets=array<U,7>;
constexpr U full=(U(1)<<35)-1;
int first(U q){assert(q);return __builtin_ctzll(q);}
int size7(U q){return __builtin_popcountll(q);}
constexpr int missing(int i,int j){return j-(j>i);}
U face[7][7][7],four[35],has[7][7],makes[7][64],both[7][7];
int outgoing[7][64];
void setup(){
    int n=0;
    for(int k=2;k<7;k++)for(int j=1;j<k;j++)for(int i=0;i<j;i++){
        U t=U(1)<<n++;
        face[i][j][k]=face[i][k][j]=face[j][i][k]=face[j][k][i]=face[k][i][j]=face[k][j][i]=t;
        both[i][j]|=t;both[j][i]|=t;both[i][k]|=t;both[k][i]|=t;both[j][k]|=t;both[k][j]|=t;
    }
    assert(n==35);
    n=0;
    for(int a=0;a<7;a++)for(int b=a+1;b<7;b++)for(int c=b+1;c<7;c++)for(int d=c+1;d<7;d++)
        four[n++]=face[a][b][c]|face[a][b][d]|face[a][c][d]|face[b][c][d];
    assert(n==35);
    for(int i=0;i<7;i++)for(int x=0;x<64;x++){
        int s=0;for(int j=0;j<7;j++)if(i!=j&&(x>>missing(i,j)&1)){s|=1<<j;has[i][j]|=U(1)<<x;}
        outgoing[i][x]=s;
        for(int j=0;j<7;j++)if(s>>j&1)for(int k=0;k<j;k++)if(s>>k&1)makes[i][x]|=face[i][j][k];
    }
}
struct Search{
    U h,req,unblocked[7][7];
    Sets filter[7][64];
    int assigned[7];
    U count=0,nodes=0;
    void solve(int live,Sets dom,U rest){
        ++nodes;
        if(!live){
            if(!rest)++count;
            return;
        }
        int best=65,i=-1;
        for(int m=live;m;m&=m-1){
            int j=first(m),p=size7(dom[j]);
            if(p<best){best=p;i=j;}
        }
        assert(i>=0);
        int rem=live^(1<<i);
        for(U v=dom[i];v;v&=v-1){
            int x=first(v);assigned[i]=x;
            U r=rest&~makes[i][x];
            Sets keep=dom;
            bool valid=true;
            for(int m=rem;m;m&=m-1){
                int j=first(m);
                keep[j]&=filter[i][x][j];
                if(!keep[j]){valid=false;break;}
            }
            if(!valid)continue;
            // A still uncovered required triple with two vertices chosen
            // must be covered at the third. Whenever a selected vertex
            // points to one of the other two, the first-order filters
            // have already forced this.
            for(int b=127^live;b && valid;b&=b-1){
                int k=first(b);
                if(!(r&both[i][k]))continue;
                if(r&both[i][k]&~([&](){U s=0;for(int d=rem;d;d&=d-1)s|=face[i][k][first(d)];return s;})()){
                    valid=false;break;
                }
                for(int d=rem;d;d&=d-1){
                    int j=first(d);
                    if(face[i][k][j]&r){
                        keep[j]&=has[j][i]&has[j][k];
                        if(!keep[j]){valid=false;break;}
                    }
                }
            }
            if(valid)solve(rem,keep,r);
        }
    }
    U run(U mask){
        h=mask;req=full^h;count=nodes=0;
        for(U f:four){
            U z=f&~h;
            assert(z);
            if((z&(z-1))==0)req&=~z;
        }
        Sets dom{};
        for(int i=0;i<7;i++){
            for(int j=0;j<7;j++)unblocked[i][j]=0;
            for(int x=0;x<64;x++){
                if(h&makes[i][x])continue;
                dom[i]|=U(1)<<x;
                for(int j=0;j<7;j++)if(i!=j&&!(x>>missing(i,j)&1)&&!(h&makes[i][x|(1<<missing(i,j))]))
                    unblocked[i][j]|=U(1)<<x;
            }
        }
        for(int i=0;i<7;i++){
            for(U z=dom[i];z;z&=z-1){
                int x=first(z),s=outgoing[i][x];
                auto& f=filter[i][x];
                for(int j=0;j<7;j++)if(i!=j){
                    if(s>>j&1)f[j]=~has[j][i];
                    else{
                        f[j]=((unblocked[i][j]>>x)&1)?has[j][i]:~unblocked[j][i];
                        for(int t=s;t;t&=t-1){
                            int k=first(t);
                            if(req&face[i][j][k])f[j]&=has[j][i]&has[j][k];
                        }
                    }
                }
            }
        }
        solve(127,dom,req);
        return count;
    }
};
struct Host{U h,aut;};
int main(int argc,char**argv){
    setup();
    int threads=argc>1?atoi(argv[1]):4;
    int rate=argc>2?atoi(argv[2]):1;
    if(threads<1||threads>20||rate<1)return 2;
    auto start=chrono::steady_clock::now();
    vector<Host> list;string ln;
    ifstream in("../../correia/hosts.txt");
    U hosts=0;
    while(getline(in,ln)){
        Host r;
        r.h=stoull(ln);r.aut=stoull(ln.substr(ln.find_last_of(' ')+1));
        assert((r.h&~full)==0&&r.aut>0&&5040%r.aut==0);
        hosts+=5040/r.aut;
        list.push_back(r);
    }
    assert(hosts==6328684392ULL && list.size()==1295600);
    vector<U> counts(list.size(),0),nodes(list.size(),0);
    atomic<int> ticket{0};
    vector<thread> work;
    for(int i=0;i<threads;i++)work.emplace_back([&]{
        Search check;
        for(;;){
            size_t from=ticket.fetch_add(48)*size_t(rate);
            if(from>=list.size())return;
            for(size_t j=from;j<min(from+48*rate,list.size());j+=rate){
                counts[j]=check.run(list[j].h);
                nodes[j]=check.nodes;
            }
        }
    });
    for(auto& w:work)w.join();
    U total=0,rep=0,allnodes=0,productive=0;
    array<U,36> hist{};
    for(size_t j=0;j<list.size();j+=rate){
        U m=counts[j]*(5040/list[j].aut);
        rep+=counts[j];total+=m;allnodes+=nodes[j];productive+=counts[j]>0;
        hist[size7(list[j].h)]+=m;
    }
    cout<<"rate "<<rate<<" productive "<<productive<<" representatives "<<rep<<" labelled "<<total<<" nodes "<<allnodes<<endl;
    for(int i=0;i<=35;i++)if(hist[i])cout<<i<<" "<<hist[i]<<endl;
    cout<<"elapsed "<<chrono::duration<double>(chrono::steady_clock::now()-start).count()<<endl;
    if(rate==1)assert(total==398344168371ULL);
}
