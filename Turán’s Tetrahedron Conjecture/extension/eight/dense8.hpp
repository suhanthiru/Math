#pragma once
// All maximal tetrahedron-free multiset templates on eight colours.
// Orientation first. No performance heuristics enter the coverage tests.
#include <algorithm>
#include <array>
#include <atomic>
#include <cassert>
#include <chrono>
#include <cstdint>
#include <cstdlib>
#include <cstring>
#include <fstream>
#include <functional>
#include <iostream>
#include <limits>
#include <map>
#include <numeric>
#include <stdexcept>
#include <thread>
#include <vector>
using namespace std;
using U=uint64_t;
using I=int64_t;
using Rows=array<int,8>;
static inline int pop(U v){return __builtin_popcountll(v);}
static inline int bitno(U v){return __builtin_ctzll(v);}
static inline U lo(U v){return v & -v;}
static constexpr int pairno(int i,int j){return (j*(j-1))/2+i;} // i<j
static constexpr int tri(int i,int j,int k){return k*(k-1)*(k-2)/6+pairno(i,j);} // i<j<k
static constexpr int pow3(int k){return k?3*pow3(k-1):1;}
static constexpr U all=(1ULL<<56)-1;

static U triple[8][8][8];
static int faces[56][3];
static U forb[70];
static void setup() {

    int it=0;
    for(int k=0;k<8;k++) for(int j=0;j<k;j++) for(int i=0;i<j;i++){
        int t=tri(i,j,k);
        faces[t][0]=i;faces[t][1]=j;faces[t][2]=k;
        triple[i][j][k]=triple[i][k][j]=triple[j][i][k]=triple[j][k][i]=triple[k][i][j]=triple[k][j][i]=1ULL<<t;
        for(int h=0;h<i;h++) forb[it++]=triple[h][i][j]|triple[h][i][k]|triple[h][j][k]|triple[i][j][k];
    }
    assert(it==70);
}
static bool arc(const Rows&r,int i,int j){return (r[i]>>j)&1;}
static int dir(const Rows&r,int i,int j){return arc(r,i,j)+2*arc(r,j,i);}
static U directed(const Rows&r){
    U a=0;for(int i=0;i<8;i++)a|=U(r[i])<<(8*i);return a;
}
// Depth-first enumeration of inclusion-maximal rainbow sets.
// Each missing arc must be blocked by its reverse or by a present rainbow.
// Every allowed but omitted rainbow has to complete a tetrahedron.
template<class Visitor> struct Enumeration {
    Visitor& visit;
    U need[56],bad[70],original;
    int nn,nb;
    U accepted;
    const Rows *rows;
    void branch(U e,U fixed,int start){
        for(int i=start;i<nb;i++){
            U t=bad[i];
            if((e&t)!=t)continue;
            for(U f=t&~fixed;f;f&=f-1){
                U bit=lo(f);
                branch(e^bit,fixed,i+1);
                fixed|=bit;
            }
            return;
        }
        for(int i=0;i<nn;i++)if(!(e&need[i]))return;
        // The fourth side is necessary for every deletion. Compute the union
        // of all single missing bits over the original forbidden four-sets.
        U omitted=original^e;
        for(int j=0;j<nb && omitted;j++){
            U miss=bad[j]&~e;
            if(!(miss&(miss-1)))omitted&=~miss;
        }
        if(omitted)return;
        ++accepted;
        visit.process(*rows,e);
    }
    U run(const Rows&r){
        rows=&r;nn=nb=0;
        U a=all;
        for(int i=0;i<8;i++)for(int s=r[i];s;s&=s-1)
            for(int t=s&(s-1);t;t&=t-1)a&=~triple[i][bitno(s)][bitno(t)];
        U fixed=0;
        for(int i=0;i<8;i++)for(int j=0;j<8;j++)if(i!=j && !dir(r,i,j)){
            U w=0;
            for(int t=r[i];t;t&=t-1)w|=triple[i][j][bitno(t)];
            w&=a;
            if(!w)return 0;
            if(!(w&(w-1)))fixed|=w;
            else need[nn++]=w;
        }
        for(U q:forb)if((a&q)==q){
            if((fixed&q)==q)return 0;
            bad[nb++]=q;
        }
        original=a;accepted=0;
        branch(a,fixed,0);
        return accepted;
    }
};


#include <cmath>
using Byte=uint8_t;
constexpr int m=8;
struct Tensor {
    int a[m][m][m];
    void fill(const Rows&r,U h){
        for(int i=0;i<m;i++) for(int j=0;j<m;j++)for(int k=0;k<m;k++){
            a[i][j][k]=i==j?arc(r,i,k):(i==k?arc(r,i,j):(j==k?arc(r,j,i):bool(h&triple[i][j][k])));
        }
    }
    bool paint(int i,int *color,const int *adj){
        if(i==8)return true;
        if(color[i]!=-1)return paint(i+1,color,adj);
        int bad=0;
        for(int b=adj[i];b;b&=b-1) if(color[bitno(b)]>=0)bad|=(1<<color[bitno(b)]);
        for(int c=0;c<3;c++)if(!(bad>>c&1)){
            color[i]=c;
            if(paint(i+1,color,adj))return true;
        }
        color[i]=-1;return false;
    }
    // Core anchors and an independent check on the caps after colouring.
    int anchor(const Rows&r,U e,int *color,bool &tight){
        for(U b=e;b;b&=b-1){
            int id=bitno(b);
            auto [i,j,k]=faces[id];
            if(!((arc(r,i,j)&&arc(r,j,k)&&arc(r,k,i))||(arc(r,i,k)&&arc(r,k,j)&&arc(r,j,i))))continue;
            int adj[8]{};bool ok=true;
            for(int u=0;u<m&&ok;u++) for(int v=0;v<=u;v++){
                int score=a[i][u][v]+a[j][u][v]+a[k][u][v];
                if(score>(u==v?1:2)){ok=false;break;}
                if(score==2){ adj[u]|=1<<v;adj[v]|=1<<u; }
            }
            if(!ok)continue;
            fill_n(color,m,-1);
            color[i]=0;color[j]=1;color[k]=2;
            if(!paint(0,color,adj))continue;
            tight=true;
            for(int u=0;u<m;u++) for(int v=0;v<=u;v++){
                int score=a[i][u][v]+a[j][u][v]+a[k][u][v],cap=2-(color[u]==color[v]);
                assert(score<=cap);
                if(score!=cap)tight=false;
            }
            return id;
        }
        return -1;
    }
};
struct Stats {
    U anchors=0,tight=0,trees=0,bad=0,nodes=0,curv=0,degree=0,mixed=0;
    int depth=0,length=0,tree=0;
    void merge(const Stats&s) {
        anchors+=s.anchors;tight+=s.tight;trees+=s.trees;bad+=s.bad;nodes+=s.nodes;
        curv+=s.curv;degree+=s.degree;mixed+=s.mixed;
        depth=max(depth,s.depth);length=max(length,s.length);tree=max(tree,s.tree);
    }
    ostream& write(ostream&f)const{
        return f<<"anchors "<<anchors<<" tight "<<tight<<" trees "<<trees<<" bad "<<bad<<" nodes "<<nodes<<" curvature "<<curv<<" degree "<<degree<<" mixed "<<mixed<<" depth "<<depth<<" length "<<length<<" largest "<<tree;
    }
};
// Nonnegative rays have L1 length <= 10000. All Q entries fit int32,
// absolute triple contractions <= 5*10^12 in int64. Floating point is
// used only to select the next exhaustive split, never to close a node.
struct alignas(32) Vector {
    int x[8];
    void add(const Vector &v){for(int k=0;k<8;k++)x[k]+=v.x[k];}
    void sub(const Vector &v){for(int k=0;k<8;k++)x[k]-=v.x[k];}
    I dot(const Vector &v) const{
        I s=0;for(int k=0;k<8;k++)s+=I(x[k])*v.x[k];return s;
    }
    int sign(int target)const{
        int mask=0;
        for(int k=0;k<8;k++) if(x[k]>=target)mask|=1<<k;
        return mask;
    }
};
struct Tree{
    static constexpr int np=28;
    static constexpr int maxlevel=80;
    static constexpr int maxlen=10000;
    static constexpr int maxsteps=50000;
    int p[np],q[np];
    Vector R[8],Q[8][8];
    int len[8],C[8][28],pos[8];
    int signs[8][8],ok[8];
    float score[8][8];
    Stats stats;
    int steps;
    unsigned int flat;
    vector<uint8_t> proof;
    Tree(){
        for(int j=0;j<8;j++)for(int i=0;i<j;i++){
            int t=pairno(i,j);p[t]=i;q[t]=j;
        }
    }
    void init(const Tensor& a){
        steps=0;flat=0;
        for(int i=0;i<8;i++){
            len[i]=1;R[i]={};R[i].x[i]=1;ok[i]=255;pos[i]=0;
            for(int j=0;j<8;j++){
                for(int k=0;k<8;k++) Q[i][j].x[k]=5-9*a.a[i][j][k];

                signs[i][j]=Q[i][j].sign(i==j);
                ok[i]&=signs[i][j];
            }
            for(int t=0;t<np;t++){
                int u=p[t],v=q[t];
                int z=2*a.a[i][u][v]-a.a[i][u][u]-a.a[i][v][v];
                C[i][t]=z;
                pos[i]|=(z>0)<<t;
            }
        }
        for(int i=0;i<8;i++)for(int j=0;j<i;j++)value(i,j);
    }
    void value(int i,int j){
        float si=1.f/len[i],sj=1.f/len[j];
        float w=0;
        for(int k=0;k<8;k++)
            w+=fabsf((si*si)*Q[i][i].x[k]+(sj*sj)*Q[j][j].x[k]-(2*si*sj)*Q[i][j].x[k]);
        score[i][j]=score[j][i]=w;
    }
    // Branch in place. Restore all arrays exactly, even on failure.
    bool child(int i,int j,int level) {
        len[i]+=len[j];stats.length=max(stats.length,len[i]);
        R[i].add(R[j]);
        int saved_pos=pos[i];pos[i]=0;
        for(int k=0;k<np;k++){C[i][k]+=C[j][k];pos[i]|=(C[i][k]>0)<<k;}
        int sig[8],save_ok[8];float cost[8];
        memcpy(save_ok,ok,sizeof(ok));
        for(int k=0;k<8;k++) Q[i][k].add(Q[j][k]);
        for(int k=0;k<8;k++) Q[k][i].add(Q[k][j]);
        for(int k=0;k<8;k++){
            sig[k]=signs[k][i];
            int s=Q[k][i].sign(k==i);
            signs[i][k]=signs[k][i]=s;
            // Signs can be gained or lost. Recompute each affected row.
            if(k!=i){cost[k]=score[i][k];value(i,k);}
        }
        for(int k=0;k<8;k++){
            int s=255;
            for(int l=0;l<8;l++)s&=signs[k][l];
            ok[k]=s;
        }
        bool result=node(level+1);
        for(int k=0;k<8;k++){
            signs[i][k]=signs[k][i]=sig[k];
            if(k!=i)score[i][k]=score[k][i]=cost[k];
        }
        memcpy(ok,save_ok,sizeof(ok));
        for(int k=0;k<8;k++) Q[k][i].sub(Q[k][j]);
        for(int k=0;k<8;k++) Q[i][k].sub(Q[j][k]);
        pos[i]=saved_pos;
        for(int k=0;k<np;k++) C[i][k]-=C[j][k];
        R[i].sub(R[j]);len[i]-=len[j];
        return result;
    }
    bool ray(int i)const{
        for(int a=0;a<8;a++)if(R[i].dot(Q[a][a])<=0)return false;
        for(int a=1;a<8;a++)for(int b=0;b<a;b++)if(R[i].dot(Q[a][b])<0)return false;
        return true;
    }
    bool node(int level){
        ++stats.nodes;++steps;
        stats.depth=max(stats.depth,level);
        if(steps>maxsteps||level>maxlevel)return false;
        int good=255,mask=0;
        for(int k=0;k<8;k++){good&=ok[k];mask|=pos[k];}
        if(good){++stats.degree;proof.push_back(96+bitno(good));return true;}
        if(mask!=((1<<np)-1)){
            ++stats.curv;flat|=lo((~mask)&((1<<np)-1));proof.push_back(32+bitno((~mask)&((1<<np)-1)));return true;
        }
        for(int i=0;i<8;i++) if(len[i]>1 && ray(i)){++stats.mixed;proof.push_back(104+i);return true;}
        int best=0;
        float maxval=-1;
        for(int t=0;t<np;t++){
            float x=score[p[t]][q[t]];
            if(x>maxval){maxval=x;best=t;}
        }
        if(maxval<=1.e-6f){
            for(int t=0;t<np;t++){
                int u=p[t],v=q[t];float s=0;
                for(int k=0;k<8;k++)s+=fabsf(float(R[u].x[k])/len[u]-float(R[v].x[k])/len[v]);
                if(s>maxval){maxval=s;best=t;}
            }
        }
        int i=p[best],j=q[best];
        if(len[i]+len[j]>maxlen)return false;
        proof.push_back(best);
        return child(i,j,level)&&child(j,i,level);
    }
    bool prove(const Tensor& a){
        init(a);
        bool success=node(0);
        stats.tree=max(stats.tree,steps);
        return success;
    }
};
