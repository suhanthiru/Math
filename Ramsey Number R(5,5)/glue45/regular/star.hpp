#pragma once
#include "../base.hpp"
#include <thread>
#include <mutex>
#include <cmath>
#include <atomic>
#include <functional>
#include <random>
#include <iomanip>
using i64=int64_t;
constexpr int N=11;
struct Part{
    int n=0,number=-1,e=0;
    int md=22,xd=0,sum2=0,n4=0,d[11]{};
    u32 r[11]{};
    void analyze(){
        for(int i=0;i<n;i++){
            int t=d[i]=count1(r[i]);
            md=min(md,t);xd=max(xd,t);sum2+=t*t;e+=t;n4+=t==4;
        }
        e/=2;
    }
    bool adj(int i,int j)const{return (r[i]>>j)&1;}
    u32 mask()const{return u32(low(n));}
    u32 neighbors(int i,bool red=true)const{return red?r[i]:r[i]^(1u<<i)^mask();}
    bool edge(u32 v,bool red=true)const{
        while(v){int i=take(v);if(neighbors(i,red)&v)return true;}return false;
    }
    bool tri(u32 v,bool red=true)const{
        while(v){int i=take(v);if(edge(v&neighbors(i,red),red))return true;}return false;
    }
    int triangles(bool red=true)const{
        int total=0;
        for(int i=0;i<n;i++)for(int j=0;j<i;j++)if(adj(i,j)==red)total+=count1(neighbors(i,red)&neighbors(j,red));
        assert(total%3==0);return total/3;
    }
    string degrees()const{
        string q;for(int i=0;i<n;i++)q+=char('0'+d[i]);sort(q.begin(),q.end());return q;
    }
    bool necessary()const{
        if(n==10){
            if(md<1||xd>4)return false;
        }else{
            if(md<2||xd>8)return false;
        }
        return true;
    }
};
vector<Part> readC(){
    ifstream f("../r35.txt");assert(f);
    int n;vector<Part> result;
    while(f>>n){
        Part p;p.n=n;
        for(int i=0;i<n;i++){u32 t;f>>t;if(n==10)p.r[i]=t;}
        if(n==10){p.number=int(result.size());p.analyze();result.push_back(p);}
    }
    assert(result.size()==313);return result;
}
vector<Part> readD(){
    ifstream f("r44_11.g6");assert(f);
    string s;vector<Part> result;result.reserve(546356);
    while(getline(f,s)){
        assert(s.size()>=11&&s[0]=='J');
        Part p;p.n=11;p.number=int(result.size());
        for(int j=1;j<11;j++)for(int i=0;i<j;i++){
            int k=pairid(i,j);
            if((s[1+k/6]-63)>>(5-k%6)&1){p.r[i]|=1u<<j;p.r[j]|=1u<<i;}
        }
        p.analyze();result.push_back(p);
    }
    assert(result.size()==546356);return result;
}
inline int lower(int s,int n){
    int k=s/n,r=s%n;
    if(r<0){r+=n;k--;}
    return k*k*n+r*(2*k+1);
}
struct Probe{
    int w[11]{};
    int norm=0,target=0;
    int dot(u32 set)const{
        int a=0;while(set)a+=w[take(set)];return a;
    }
};
struct Gram{
    const Part &g;
    int n;
    int size[3];
    int sums[3][11]{};
    int mat[11][11]{};
    int Z[11][11]{};
    int den;
    Gram(const Part &a):g(a),n(g.n){
        size[0]=n==10?11:10;size[1]=size[2]=11;
        den=n==10?11:110;
        for(int i=0;i<n;i++){
            int d=a.d[i];
            sums[0][i]=(n==10?9:10)-d;
            sums[1][i]=(n==10?9-d:d);
            sums[2][i]=11-sums[1][i];
        }
        for(int i=0;i<n;i++)for(int j=0;j<n;j++){
            int v=11*(i==j)+(n==10?9:10)-int(g.adj(i,j))-count1(g.r[i]&g.r[j]);
            mat[i][j]=v;Z[i][j]=v*den;
            for(int k=0;k<3;k++)Z[i][j]-=(den/size[k])*sums[k][i]*sums[k][j];
        }
    }
    int gap(Probe &p)const{
        int q=0;
        for(int i=0;i<n;i++)if(p.w[i])for(int j=0;j<n;j++)q+=mat[i][j]*p.w[i]*p.w[j];
        p.norm=q;
        for(int k=0;k<3;k++){
            int s=0;for(int i=0;i<n;i++)s+=sums[k][i]*p.w[i];
            q-=lower(s,size[k]);
            if(k==0)p.target=s;
        }
        return q;
    }
    int allgap()const{
        Probe p;fill_n(p.w,n,1);return gap(p);
    }
    double R[11][11]{};
    // Numerical factorization for exploration only.
    bool psd(){
        for(int i=0;i<n;i++)for(int j=i;j<n;j++){
            double v=Z[i][j];
            for(int k=0;k<i;k++)v-=R[k][i]*R[k][j];
            if(i==j){
                if(v<-1e-7)return false;
                R[i][i]=sqrt(max(v,1e-9));
            }else R[i][j]=v/R[i][i];
        }
        return true;
    }
    template<typename F> bool shortvectors(double cap,F &process,int maxnodes=50000){
        int nodes=0;
        Probe p;
        auto visit=[&](auto &&self,int i,double max2,bool zero)->bool{
            if(i<0){
                if(zero)return true;
                int q=gap(p);
                return process(q,p);
            }
            if(++nodes>maxnodes)return false;
            double h=0;
            for(int j=i+1;j<n;j++)h+=R[i][j]*p.w[j];
            double d=sqrt(max(0.0,max2));
            int lo=max(zero?0:-40,int(ceil((-d-h)/R[i][i]-1e-7)));
            int hi=min(40,int(floor((d-h)/R[i][i]+1e-7)));
            for(int t=lo;t<=hi;t++){
                p.w[i]=t;
                double x=t*R[i][i]+h;
                if(!self(self,i-1,max2-x*x,zero&&t==0))return false;
            }
            return true;
        };
        bool ok=visit(visit,n-1,cap*den+1e-6,true);
        return ok||nodes>maxnodes;
    }
};
