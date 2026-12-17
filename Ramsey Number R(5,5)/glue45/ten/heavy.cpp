// Companion to the path-first Rust proof. Build signed heavy graphs first.
// Eliminate by one-sided rank tests and quadratic non-residues. No input.
#include <algorithm>
#include <array>
#include <cassert>
#include <cstdint>
#include <cstdlib>
#include <iostream>
#include <numeric>
#include <vector>
using namespace std;
#ifdef NDEBUG
#error Compile with assertions enabled
#endif
using U=uint64_t;
constexpr int N=32;
using Mat=array<array<int,N>,N>;
static bool prime(int a){
    for(int x=2;x*x<=a;x++)if(a%x==0)return false;
    return a>=2;
}
static int residue(int x,int p){return x%p<0?(x%p)+p:x%p;}
static int power(int x,int z,int p){
    int y=1;
    while(z){if(z&1)y=y*x%p; x=x*x%p; z/=2;}
    return y;
}
// Gaussian row operations over one small prime, without dividing.
// The accumulated determinant multiplier is recorded separately.
struct Elim{int rank,det;};
static Elim reduce_mod(const Mat& g,int n,int u,int v,int p,bool determinant){
    Mat a;
    for(int i=0;i<n;i++)for(int j=0;j<n;j++)
        a[i][j]=u*g[i][j]+v*(i==j);
    int t=0,d=1,q=1;
    for(int col=0;col<n;col++){
        int i=t;
        while(i<n&&a[i][col]%p==0)++i;
        if(i==n)continue;
        if(i!=t){
            for(int j=col;j<n;j++)swap(a[i][j],a[t][j]);
            d=-d;
        }
        int x=a[t][col];
        d=d*x%p;
        for(int k=t+1;k<n;k++){
            int y=a[k][col];
            if(y%p==0)continue;
            if(determinant)q=q*x%p;
            for(int j=col+1;j<n;j++)
                a[k][j]=(x*a[k][j]-y*a[t][j])%p;
        }
        t++;
    }
    if(!determinant||t<n)return {t,0};
    int qi=power(residue(q,p),p-2,p);
    assert(residue(q*qi,p)==1);
    return {n,residue(d*qi,p)};
}
struct Check {
    int W,s,h;
    Mat a{};
    array<int,10> w{},pn{},mn{};
    U heavy=0,completed=0,over=0,sub=0,det=0;
    static constexpr int field=1009;
    void certificate(int t){
        int c=(s-t)/4;
        assert(t+4*c==s && c>=0);
        ++completed;
        // Verify the candidate in place before testing.
        int sum=0;
        for(int i=0;i<t;i++){
            int balance=0,size=0;
            for(int j=0;j<t;j++){
                int x=a[i][j];assert(x==a[j][i] && -7<=x && x<=3);
                balance+=x; size+=abs(x);
            }
            assert(!a[i][i] && !balance && size==2*(i<h?w[i]:1));
            sum+=size;
        }
        assert(sum+8*c==4*W);
        // r is a LOWER bound on the even rank. p and q are UPPER
        // bounds on the two even multiplicities. This suffices.
        int r=2*c+reduce_mod(a,t,1,0,field,false).rank;
        r+=r%2;
        if(44*r>s*(s-2)+s%2){++over;return;}
        int p=c+t-reduce_mod(a,t,1,-2,field,false).rank;
        int q=c+t-reduce_mod(a,t,1, 2,field,false).rank;
        p-=p%2; q-=q%2;
        if(p<c||q<c||45*r-53*p-37*q>t*(t-1)){++sub;return;}
        for(int l=3;l<=4093;l+=2){
            if(!prime(l))continue;
            int d=reduce_mod(a,t,4,45,l,true).det;
            if(t&1)d=d*45%l;
            for(int i=0;i<c;i++)d=d*(37*53)%l;
            if(power(d,(l-1)/2,l)==l-1){++det;return;}
        }
        cerr<<"UNCERTIFIED "<<W<<" "<<s<<" "<<t<<" "<<h<<" "<<r<<" "<<p<<" "<<q<<endl;
        for(int i=0;i<t;i++){for(int j=0;j<t;j++)cerr<<a[i][j]<<" ";cerr<<endl;}
        exit(2);
    }
    // Fill a new light vertex with the two indicated signed links.
    void fresh(int x,int i,int sign,int j=-1){
        for(int k=0;k<=x;k++)a[k][x]=a[x][k]=0;
        a[x][i]=a[i][x]=sign;
        if(j>=0)a[x][j]=a[j][x]=-sign;
    }
    void paths(int t,int remaining){
        if(!remaining){
            if((s-t)%4==0)certificate(t);
            return;
        }
        int i=0;
        while(!(remaining>>i&1))i++;
        remaining^=1<<i;
        int x=pn[i],y=mn[i],k=x+y;
        if(!k){paths(t,remaining);return;}
        if(x==1&&y==1&&t+3<=s){
            fresh(t,i,1);fresh(t+1,i,-1);
            fresh(t+2,t,-1,t+1);
            paths(t+3,remaining);
        }
        for(int j=i+1;j<h;j++)if(remaining>>j&1){
            if(pn[j]==y&&mn[j]==x&&t+k<=s&&k<=s-24+2*a[i][j]){
                for(int z=0;z<k;z++)fresh(t+z,i,z<x?1:-1,j);
                paths(t+k,remaining^(1<<j));
            }
            if(k==1&&pn[j]==x&&mn[j]==y&&t+2<=s){
                fresh(t,i,x-y);
                fresh(t+1,j,x-y,t);
                paths(t+2,remaining^(1<<j));
            }
        }
    }
    void core(int i,int j){
        if(i==h){
            ++heavy;
            for(int b=0;b<h;b++){
                int u=pn[b],v=mn[b];
                if(max(u,v)>1){
                    bool ok=false;
                    for(int k=0;k<h;k++)
                        if(k!=b&&pn[k]==v&&mn[k]==u&&u+v<=s-24+2*a[b][k])ok=true;
                    if(!ok)return;
                }
            }
            paths(h,(1<<h)-1);
            return;
        }
        if(j==h){core(i+1,i+2);return;}
        int lo=-min({7,mn[i],mn[j]}),hi=min({3,pn[i],pn[j]});
        if(j>i+1&&w[j-1]==w[j]){
            bool tie=true;
            for(int k=0;k<i;k++)if(a[k][j]!=a[k][j-1])tie=false;
            if(tie)lo=max(lo,a[i][j-1]);
        }
        for(int v=lo;v<=hi;v++){
            a[i][j]=a[j][i]=v;
            auto& b=v>=0?pn:mn;
            b[i]-=abs(v);b[j]-=abs(v);
            core(i,j+1);
            b[i]+=abs(v);b[j]+=abs(v);
        }
    }
    void partition(int left,int cap,int pos){
        if(!left){
            h=pos;
            if(h==9){assert(W==17&&s==25&&w[0]==2);return;} // hand lemma
            pn=mn=w;
            core(0,1);
            return;
        }
        for(int k=min(cap,left);k>=1;k--){
            w[pos]=k+1;
            partition(left-k,k,pos+1);
        }
    }
    U run(int weight,int support){
        W=weight;s=support;
        int b=2*W-s;
        assert(b>=0 && b<=9 && 35-s>(3+b)/2);
        // The exceptional all-light case s=32 is settled separately.
        partition(b,b,0);
        assert(completed==over+sub+det);
        cout<<"W "<<W<<" s "<<s<<" cores "<<heavy<<" completions "<<completed
            <<" rank "<<over<<" subspace "<<sub<<" det "<<det<<endl;
        return completed;
    }
};
int main(){
    assert(prime(Check::field));
    U total=0;
    for(int w=13;w<=17;w++)
        for(int s=min(32,2*w-1);s>=25;s--)total+=Check{}.run(w,s);
    assert(total>0);
    cout<<"VERIFIED "<<total<<" heavy-first completions"<<endl;
}
