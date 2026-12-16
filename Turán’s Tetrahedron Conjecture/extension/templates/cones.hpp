#pragma once
#include "enumerate.hpp"
#include <cmath>
using Byte=uint8_t;
constexpr int m=7;
struct Tensor {
    int a[m][m][m];
    void fill(const Rows&r,U h){
        for(int i=0;i<m;i++) for(int j=0;j<m;j++)for(int k=0;k<m;k++){
            a[i][j][k]=i==j?arc(r,i,k):(i==k?arc(r,i,j):(j==k?arc(r,j,i):bool(h&triple[i][j][k])));
        }
    }
    bool paint(int i,int *color,const int *adj){
        if(i==7)return true;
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
            int adj[7]{};bool ok=true;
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
        I s=0;for(int k=0;k<7;k++)s+=I(x[k])*v.x[k];return s;
    }
    int sign(int target)const{
        int mask=0;
        for(int k=0;k<7;k++) if(x[k]>=target)mask|=1<<k;
        return mask;
    }
};
struct Tree{
    static constexpr int np=21;
    static constexpr int maxlevel=80;
    static constexpr int maxlen=10000;
    static constexpr int maxsteps=100000;
    int p[np],q[np];
    Vector R[7],Q[7][7];
    int len[7],C[7][24],pos[7];
    int signs[7][7],ok[7];
    float score[7][7];
    Stats stats;
    int steps;
    unsigned int flat;
    Tree(){
        for(int j=0;j<7;j++)for(int i=0;i<j;i++){
            int t=pairno(i,j);p[t]=i;q[t]=j;
        }
    }
    void init(const Tensor& a){
        steps=0;flat=0;
        for(int i=0;i<7;i++){
            len[i]=1;R[i]={};R[i].x[i]=1;ok[i]=127;pos[i]=0;
            for(int j=0;j<7;j++){
                for(int k=0;k<7;k++) Q[i][j].x[k]=5-9*a.a[i][j][k];
                Q[i][j].x[7]=0;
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
        for(int i=0;i<7;i++)for(int j=0;j<i;j++)value(i,j);
    }
    void value(int i,int j){
        float si=1.f/len[i],sj=1.f/len[j];
        float w=0;
        for(int k=0;k<7;k++)
            w+=fabsf((si*si)*Q[i][i].x[k]+(sj*sj)*Q[j][j].x[k]-(2*si*sj)*Q[i][j].x[k]);
        score[i][j]=score[j][i]=w;
    }
    // Branch in place. Restore all arrays exactly, even on failure.
    bool child(int i,int j,int level) {
        len[i]+=len[j];stats.length=max(stats.length,len[i]);
        R[i].add(R[j]);
        int saved_pos=pos[i];pos[i]=0;
        for(int k=0;k<np;k++){C[i][k]+=C[j][k];pos[i]|=(C[i][k]>0)<<k;}
        int sig[7],save_ok[7];float cost[7];
        memcpy(save_ok,ok,sizeof(ok));
        for(int k=0;k<7;k++) Q[i][k].add(Q[j][k]);
        for(int k=0;k<7;k++) Q[k][i].add(Q[k][j]);
        for(int k=0;k<7;k++){
            sig[k]=signs[k][i];
            int s=Q[k][i].sign(k==i);
            signs[i][k]=signs[k][i]=s;
            // Signs can be gained or lost. Recompute each affected row.
            if(k!=i){cost[k]=score[i][k];value(i,k);}
        }
        for(int k=0;k<7;k++){
            int s=127;
            for(int l=0;l<7;l++)s&=signs[k][l];
            ok[k]=s;
        }
        bool result=node(level+1);
        for(int k=0;k<7;k++){
            signs[i][k]=signs[k][i]=sig[k];
            if(k!=i)score[i][k]=score[k][i]=cost[k];
        }
        memcpy(ok,save_ok,sizeof(ok));
        for(int k=0;k<7;k++) Q[k][i].sub(Q[k][j]);
        for(int k=0;k<7;k++) Q[i][k].sub(Q[j][k]);
        pos[i]=saved_pos;
        for(int k=0;k<np;k++) C[i][k]-=C[j][k];
        R[i].sub(R[j]);len[i]-=len[j];
        return result;
    }
    bool ray(int i)const{
        for(int a=0;a<7;a++)if(R[i].dot(Q[a][a])<=0)return false;
        for(int a=1;a<7;a++)for(int b=0;b<a;b++)if(R[i].dot(Q[a][b])<0)return false;
        return true;
    }
    bool node(int level){
        ++stats.nodes;++steps;
        stats.depth=max(stats.depth,level);
        if(steps>maxsteps||level>maxlevel)return false;
        int good=127,mask=0;
        for(int k=0;k<7;k++){good&=ok[k];mask|=pos[k];}
        if(good){++stats.degree;return true;}
        if(mask!=((1<<np)-1)){
            ++stats.curv;flat|=lo((~mask)&((1<<np)-1));return true;
        }
        for(int i=0;i<7;i++) if(len[i]>1 && ray(i)){++stats.mixed;return true;}
        int best=0;
        float maxval=-1;
        for(int t=0;t<np;t++){
            float x=score[p[t]][q[t]];
            if(x>maxval){maxval=x;best=t;}
        }
        if(maxval<=1.e-6f){
            for(int t=0;t<np;t++){
                int u=p[t],v=q[t];float s=0;
                for(int k=0;k<7;k++)s+=fabsf(float(R[u].x[k])/len[u]-float(R[v].x[k])/len[v]);
                if(s>maxval){maxval=s;best=t;}
            }
        }
        int i=p[best],j=q[best];
        if(len[i]+len[j]>maxlen)return false;
        return child(i,j,level)&&child(j,i,level);
    }
    bool prove(const Tensor& a){
        init(a);
        bool success=node(0);
        stats.tree=max(stats.tree,steps);
        return success;
    }
};
