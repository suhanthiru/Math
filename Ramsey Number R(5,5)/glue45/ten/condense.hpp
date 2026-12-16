#pragma once
// Discovery filter only. Schur complement of the D rows, exposing a pair of
// coordinates for each C row. All remaining pair blocks are fixed once two
// masks and their adjacency are given. Floating point never certifies a cut.
#include <cmath>
struct Block{double xx,xy,yx,yy;};
struct Projector{
    static constexpr double eps=1.e-6;
    struct Column{double v[2][11]{},w[2][11]{};};
    int label[2048]{},n=0;
    vector<Block>b;
    vector<u32> val;
    bool setup(const G &d,vector<u32>*rows){
        double t[11][22]{};
        for(int i=0;i<11;i++){
            for(int j=0;j<11;j++){
                int p=d.d[i],q=d.d[j];
                t[i][j]=11*(i==j)-1+p+q-d.a(i,j)-count1(d.r[i]&d.r[j])
                         -2.*p*q/11.-(10-p)*(10-q)*.1;
            }
            t[i][i]+=eps;t[i][11+i]=1.;
        }
        for(int i=0;i<11;i++){
            if(t[i][i]<1.e-9)return false;
            double c=1./t[i][i];
            for(auto &x:t[i])x*=c;
            for(int j=0;j<11;j++)if(j!=i){
                double a=t[j][i];
                for(int k=0;k<22;k++)t[j][k]-=a*t[i][k];
            }
        }
        vector<Column> cols;val.clear();
        auto block=[&](u32 x,const Column &u,u32 y,const Column &v,bool diag){
            int a=count1(x),b=count1(y),p=9-a,q=9-b;
            Block m{(diag?11.+eps:0.)-2.+a+b-count1(x&y)-2.*a*b/11.-p*q*.1,
                    -p*.1,-q*.1,(diag?1.+eps:0.)-.1};
            for(int i=0;i<11;i++){
                m.xx-=u.v[0][i]*v.w[0][i];m.xy-=u.v[0][i]*v.w[1][i];
                m.yx-=u.v[1][i]*v.w[0][i];m.yy-=u.v[1][i]*v.w[1][i];
            }
            return m;
        };
        for(int p=1;p<=4;p++){
            auto& r=rows[p];
            r.erase(remove_if(r.begin(),r.end(),[&](u32 x){
                Column z;
                int a=count1(x);
                for(int i=0;i<11;i++){
                    int b=d.d[i],h=(x>>i)&1;
                    z.v[0][i]=-1+a+b-h-count1(x&d.r[i])-2.*a*b/11.-p*(10-b)*.1;
                    z.v[1][i]=h-(10-b)*.1;
                }
                for(int k=0;k<2;k++)for(int i=0;i<11;i++)for(int j=0;j<11;j++)
                    z.w[k][i]+=t[i][11+j]*z.v[k][j];
                Block m=block(x,z,x,z,true);
                if(m.xx<=0.||m.yy<=0.||m.xx*m.yy<=m.xy*m.xy)return true;
                label[x]=int(cols.size());cols.push_back(z);val.push_back(x);return false;
            }),r.end());
        }
        n=int(cols.size());
        b.clear();b.reserve(n*n);
        for(int i=0;i<n;i++)for(int j=0;j<n;j++)
            b.push_back(block(val[i],cols[i],val[j],cols[j],i==j));
        return true;
    }
    Block get(int i,int j,int adj,bool diag=false)const{
        Block m=b[i*n+j];
        if(!diag&&i==j)m.xx-=11.+eps,m.yy-=1.+eps;
        m.xx-=adj;m.xy+=adj;m.yx+=adj;
        return m;
    }
    bool pair(int i,int j,int a)const{
        Block m=get(i,i,0,true),n=get(j,j,0,true),p=get(i,j,a);
        double det=m.xx*m.yy-m.xy*m.xy;
        double x=n.xx*det-(p.xx*p.xx*m.yy-2*p.xx*p.yx*m.xy+p.yx*p.yx*m.xx);
        double y=n.yy*det-(p.xy*p.xy*m.yy-2*p.xy*p.yy*m.xy+p.yy*p.yy*m.xx);
        double z=n.xy*det-(p.xx*p.xy*m.yy-(p.xx*p.yy+p.yx*p.xy)*m.xy+p.yx*p.yy*m.xx);
        return x>0.&&y>0.&&x*y>z*z;
    }
};
struct Cholesky{
    int index[10],pos[10];
    double q[20][20]{},s[20]{};
    bool add(const Projector &h,int depth,int i,int k,u32 edges){
        index[depth]=i;pos[depth]=k;
        Block diag=h.get(i,i,0,true);
        int n=2*depth;
        double *x=q[n],*y=q[n+1];
        for(int a=0;a<depth;a++){
            Block v=h.get(i,index[a],edges>>pos[a]&1);
            x[2*a]=v.xx;x[2*a+1]=v.xy;y[2*a]=v.yx;y[2*a+1]=v.yy;
        }
        for(int j=0;j<n;j++){
            double w=x[j],v=y[j];
            for(int a=0;a<j;a++){w-=q[j][a]*x[a];v-=q[j][a]*y[a];}
            x[j]=w*s[j];y[j]=v*s[j];
            diag.xx-=x[j]*x[j];diag.xy-=x[j]*y[j];diag.yy-=y[j]*y[j];
            if(diag.xx<=0||diag.yy<=0)return false;
        }
        if(diag.xx*diag.yy<=diag.xy*diag.xy)return false;
        s[n]=1./sqrt(diag.xx);y[n]=diag.xy*s[n];s[n+1]=1./sqrt(diag.yy-y[n]*y[n]);
        return true;
    }
};
