#pragma once
// Safe one-sided integer reduction of a matrix of dimension at most 31.
// After eliminating a pivot a, set D to ceil sqrt(a+R), z_i to trunc(M_i0/D).
// Replace B by B + R I - z z^t. If the input is PSD, so is this output.
// See the proof in the technical note. All arithmetic after the square-root
// estimate is checked or bounded. A valid result has |z_i| <= 120000000.
#include <cmath>
using I=int64_t;
constexpr I unit=I(1)<<43;
constexpr I scale=unit*110,ridge=1000000000,lim=120000000;
struct Pivot{
    I value;
    void init(I v){
        I goal=v+ridge;
        I x=I(sqrt(double(goal)));
        if(x*x<goal)++x;
        while((x-1)*(x-1)>=goal)--x;
        assert((x-1)*(x-1)<goal&&goal<=x*x&&x<=lim);value=x;
    }
    I divide(I x)const{return x/value;}
};
struct Block{I xx,xy,yx,yy;};
struct Condensed{
    I z[11][11]{};
    Pivot d[11];
    bool append(int k,I v,I *p){
        for(int i=0;i<k;i++){
            I x=p[i];for(int j=0;j<i;j++)x-=p[j]*z[i][j];
            I a=d[i].divide(x);if(a>lim||a< -lim)return false;
            v+=ridge-a*a;
            if(v<0)return false;
            z[k][i]=p[i]=a;
        }
        if(v<0)return false;
        d[k].init(v);return true;
    }
    bool column(I &v,I *p)const{
        for(int i=0;i<11;i++){
            I x=p[i];
            for(int j=0;j<i;j++)x-=p[j]*z[i][j];
            I a=d[i].divide(x);if(a>lim||a< -lim)return false;
            p[i]=a;v+=ridge-a*a;
            if(v<0)return false;
        }
        return true;
    }
};
struct Projector{
    struct Column{I left[11],right[11];I v,w;};
    struct Initial{Pivot a,b;I c;};
    int label[2048]{},n=0;
    vector<Block> b;
    vector<Initial> basis;
    vector<u32> val;
    static I dot(const I *x,const I*y){
        I s=0;for(int j=0;j<11;j++)s+=x[j]*y[j];return s;
    }
    static I base(int w,int v,int same,int cp){
        return (I(110)*(w+v-1-same)-20*w*v-11*cp)*unit;
    }
    bool setup(const G &d,vector<u32>*rows){
        Condensed t{};
        for(int i=0;i<11;i++){
            I p[11];int a=d.d[i];
            for(int j=0;j<=i;j++){
                int b=d.d[j];
                p[j]=base(a,b,d.a(i,j)+count1(d.r[i]&d.r[j]),(10-a)*(10-b));
            }
            if(!t.append(i,p[i]+11*scale,p))return false;
        }
        vector<Column> cols;val.clear();basis.clear();
        for(int p=1;p<=4;p++){
            auto& r=rows[p];
            r.erase(remove_if(r.begin(),r.end(),[&](u32 x){
                Column z{};int a=count1(x);
                for(int i=0;i<11;i++){
                    int b=d.d[i],h=(x>>i)&1;
                    z.left[i]=base(a,b,h+count1(x&d.r[i]),p*(10-b));
                    z.right[i]=(10*h-(10-b))*11*unit;
                }
                z.v=10*scale+base(a,a,a,p*p);
                z.w=99*unit;
                if(!t.column(z.v,z.left)||!t.column(z.w,z.right))return true;
                Initial init{};
                init.a.init(z.v);
                init.c=init.a.divide(-11*p*unit-dot(z.left,z.right));
                if(init.c>lim||init.c< -lim||z.w+ridge<init.c*init.c)return true;
                init.b.init(z.w+ridge-init.c*init.c);
                label[x]=int(cols.size());
                cols.push_back(z);val.push_back(x);basis.push_back(init);return false;
            }),r.end());
        }
        n=int(cols.size());b.clear();b.reserve(n*n);
        for(int i=0;i<n;i++)for(int j=0;j<n;j++){
            auto &x=cols[i],&y=cols[j];int a=count1(val[i]),c=count1(val[j]);
            int p=9-a,q=9-c;
            I xx=base(a,c,1+count1(val[i]&val[j]),p*q)-dot(x.left,y.left);
            I yy=-11*unit-dot(x.right,y.right);
            I xy=-11*p*unit-dot(x.left,y.right);
            I yx=-11*q*unit-dot(x.right,y.left);
            if(i==j){
                assert(xx+11*scale+11*ridge==x.v&&yy+scale+11*ridge==x.w);
                xx=x.v;yy=x.w;
            }
            b.push_back({xx,xy,yx,yy});
        }
        return true;
    }
    Block get(int i,int j,int adj,bool diag=false)const{
        Block m=b[i*n+j];
        if(!diag&&i==j)m.xx-=11*scale+11*ridge,m.yy-=scale+11*ridge;
        if(adj)m.xx-=scale,m.xy+=scale,m.yx+=scale;
        return m;
    }
    bool after(int i,int j,int a)const{
        auto f=basis[i];Block m=get(j,j,0,true),p=get(j,i,a);
        I s=f.a.divide(p.xx),t=f.a.divide(p.yx);
        if(s>lim||s< -lim||t>lim||t< -lim)return false;
        I u=f.b.divide(p.xy-s*f.c),v=f.b.divide(p.yy-t*f.c);
        if(u>lim||u< -lim||v>lim||v< -lim)return false;
        I xx=m.xx+2*ridge-s*s-u*u,yy=m.yy+2*ridge-t*t-v*v,xy=m.xy-s*t-u*v;
        if(xx<0||yy<0)return false;
        // Only cheaply necessary tests are needed here.
        return 2*xy<=xx+yy&& -2*xy<=xx+yy;
    }
};
struct Cholesky{
    int index[10],pos[10];
    I q[20][20]{};Pivot s[20];
    bool add(const Projector &h,int depth,int i,int k,u32 edges){
        index[depth]=i;pos[depth]=k;
        Block m=h.get(i,i,0,true);
        int n=2*depth;
        I *x=q[n],*y=q[n+1];
        for(int a=0;a<depth;a++){
            Block v=h.get(i,index[a],edges>>pos[a]&1);
            x[2*a]=v.xx;x[2*a+1]=v.xy;y[2*a]=v.yx;y[2*a+1]=v.yy;
        }
        for(int j=0;j<n;j++){
            I w=x[j],v=y[j];
            for(int a=0;a<j;a++){w-=q[j][a]*x[a];v-=q[j][a]*y[a];}
            I u=s[j].divide(w),b=s[j].divide(v);
            if(u>lim||u< -lim||b>lim||b< -lim)return false;
            x[j]=u;y[j]=b;
            m.xx+=ridge-u*u;m.xy-=u*b;m.yy+=ridge-b*b;
            if(m.xx<0||m.yy<0)return false;
        }
        s[n].init(m.xx);
        I a=s[n].divide(m.xy);
        if(a>lim||a< -lim||m.yy+ridge<a*a)return false;
        y[n]=a;s[n+1].init(m.yy+ridge-a*a);
        return true;
    }
};
