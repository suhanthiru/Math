#pragma once
#include "star.hpp"
// Exploratory only: inverse of ridge-regularized Schur complement.
struct Window{
    static constexpr int size=21;
    double inv[size][size]{};
    int m=11;
    u32 g[size]{};int t[size]{},b[size]{};
    static constexpr double eps=0.0000002;
    bool root(const Part& d){
        assert(d.n==11);m=11;
        Gram r(d);
        double L[11][22]{};
        for(int i=0;i<11;i++){
            g[i]=d.r[i];b[i]=d.d[i];t[i]=10-d.d[i];
            for(int j=0;j<11;j++)L[i][j]=double(r.Z[i][j])/110.0;
            L[i][i]+=eps;L[i][11+i]=1;
        }
        for(int i=0;i<11;i++){
            if(L[i][i]<1.e-9)return false;
            double u=1.0/L[i][i];
            for(int k=0;k<22;k++)L[i][k]*=u;
            for(int j=0;j<11;j++)if(i!=j){
                double f=L[j][i];
                for(int k=0;k<22;k++)L[j][k]-=f*L[i][k];
            }
        }
        for(int i=0;i<11;i++)for(int j=0;j<11;j++)inv[i][j]=L[i][11+j];
        return true;
    }
    // Extend by a vertex in the 10-set. z has its red neighbours
    // among the m already exposed vertices. k is its remaining C degree.
    bool feasible(u32 z,int k,Window *dst=nullptr)const{
        int r=size-m;
        assert(r>0);
        int d=count1(z&2047);
        assert(d+count1(z>>11)+k==9);
        if(k<0||k>=r)return false;
        double w[size],p[size],u[size],v[size];
        const double invr=1./r;
        const double rem=r==1?0:1./(r-1);
        const double a=1.0-2.*d/11;
        for(int j=0;j<m;j++){
            int x=(z>>j)&1;
            if(t[j]-x<0||t[j]-x>r-1)return false;
            w[j]=x-t[j]*invr;
            p[j]=d-1+a*b[j]-(j>=11)-x-count1(z&g[j])-k*(t[j]-x)*rem;
        }
        // Schur pivot for the rank-one update then new row.
        double w0=r==1?1.:1.-invr;
        double p0=2.*d-2.*d*d/11+k-k*k*rem+eps;
        double h=0;
        for(int i=0;i<m;i++){
            double a1=0,a2=0;
            for(int j=0;j<m;j++){
                double f=inv[i][j];
                a1+=w[j]*f;a2+=p[j]*f;
            }
            u[i]=a1;v[i]=a2;
            w0-=w[i]*a1;p0-=p[i]*a2;h+=w[i]*a2;
        }
        if(w0<=0||p0<=0||w0*p0<=h*h)return false;
        if(dst==nullptr)return true;
        double iw=1./w0,rr=h*iw;
        double ip=1./(p0-h*rr);
        for(int i=0;i<m;i++)v[i]+=rr*u[i];
        for(int i=0;i<m;i++){
            double a1=u[i]*iw,a2=v[i]*ip;
            for(int j=0;j<m;j++)dst->inv[i][j]=inv[i][j]+a1*u[j]+a2*v[j];
            dst->inv[i][m]=dst->inv[m][i]=-a2;
            dst->g[i]=g[i]|(((z>>i)&1)<<m);
            dst->b[i]=b[i];dst->t[i]=t[i]-((z>>i)&1);
        }
        dst->inv[m][m]=ip;dst->m=m+1;dst->g[m]=z;dst->b[m]=d;dst->t[m]=k;
        return true;
    }
};
struct Subsets{
    u8 nt[2048]{},ne[2048]{},rt[2048]{},re[2048]{};
    void setup(const Part& d){
        nt[0]=ne[0]=rt[0]=re[0]=0;
        for(u32 mask=1;mask<=2047;mask++){
            u32 rem=mask&(mask-1);
            int i=countr_zero(mask);
            u32 a=d.r[i]&rem,b=rem^a;
            nt[mask]=nt[rem]||ne[b];ne[mask]=ne[rem]||b;
            rt[mask]=rt[rem]||re[a];re[mask]=re[rem]||a;
        }
    }
};
struct Options{
    Window root;
    Subsets test;
    vector<u32> choices[5];
    bool setup(const Part &d,bool filter=true){
        for(auto &v:choices)v.clear();
        if(!root.root(d))return false;
        test.setup(d);
        for(u32 r=1;r<2048;r++)if(!test.rt[r]){
            int j=9-count1(r);
            if(j<1||j>4)continue;
            if(!filter||root.feasible(r,j))choices[j].push_back(r);
        }
        return true;
    }
    bool has(const Part& c)const{
        for(int i=0;i<10;i++)if(choices[c.d[i]].empty())return false;
        return true;
    }
};
