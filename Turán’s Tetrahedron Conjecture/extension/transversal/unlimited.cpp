// Certified box proof for the scalar reduction in the disjoint-block theorem.
// No dependencies or floating point. Build with Clang/GCC and -ftrapv.
#include <algorithm>
#include <array>
#include <cstdint>
#include <cstdlib>
#include <iostream>
using namespace std;
using I = __int128_t;
using J = int64_t;
using Box=array<J,5>;
constexpr J N=J(1)<<16, P=1000000;
constexpr J beta=180000, p=186000;
J cube(J a){return a*a*a;}
J sq(J a){return a*a;}
I floorRatio(I num,I den){
    if(den<=0) abort();
    return num>=0 ? num/den : -((-num+den-1)/den);
}
I ceilRatio(I x,I y){return -floorRatio(-x,y);}
long long hist[100],nodes=0,cut=0,bad=0;
bool valid(Box lo,Box hi,bool tail){
    auto [a,d,u,r,v]=lo;
    auto [A,D,U,R,V]=hi;
    a=max({a,u-D,(100*v+50)/51});
    if(!tail){
        d=max(d,u-A);
        U=min(U,A+D);
        V=min(V,51*A/100);
    }
    if(a>A || d>D || u>U || v>V) {cut++;return true;}
    if(!A)abort();
    J q=min(A,R);
    I k=tail?0:floorRatio(I(P)*sq(v),sq(A));
    I chi=tail||!q?0:ceilRatio(I(p)*max(J(0),q-max(J(0),a+d-U)),q);
    I c=P/4-beta-chi+k/4;
    J s=max({r,tail?J(0):cube(r)/sq(A),d+u});
    I L=floorRatio(c*cube(c>=0?r:R)+I(beta)*cube(u),P);
    L+=(d-U)*sq(d>=U?v:V);
    L+=5*cube(v)/9;
    if(D<=0){
        L+=max(J(0),3*a+d)*sq(D)/3-D*sq(r);
        if(q)L+=I(sq(r))*sq(r)/(4*q);
    } else if(d>=0){
        L+=max(J(0),a-R)*sq(d)+cube(d)/3;
        I y=max(J(0),sq(r)-2*q*D);
        if(q)L+=y*y/(4*q);
    } else abort();
    if(L>0)return true;
    I x=4*I(s)*sq(v), y=ceilRatio((2*P-k)*cube(R),P);
    if(x<=y)return false;
    I h=4*L+x+y;
    return h>0 && h*h>4*x*y;
}
void go(Box lo,Box hi,bool tail,int dep=0){
    nodes++;
    if(valid(lo,hi,tail)){hist[dep]++;return;}
    int j=tail?1:0;
    for(int i=j+1;i<5;i++)if(hi[i]-lo[i]>hi[j]-lo[j])j=i;
    if(hi[j]-lo[j]<2){
        if(++bad<=10){
            cout<<"failed "<<tail;
            for(J u:lo)cout<<" "<<u;
            cout<<" |";
            for(J u:hi)cout<<" "<<u;
            cout<<endl;
        }
        if(bad>=20)exit(2);
        return;
    }
    J m=(hi[j]+lo[j])/2;
    auto l=lo,h=hi;
    h[j]=l[j]=m;
    go(lo,h,tail,dep+1);
    go(l,hi,tail,dep+1);
}
int main(){
    for(bool tail:{true,false})for(int sign:{-1,1})for(int j=1;j<5;j++){
        Box lo={tail?4*N:0,sign<0?-N:0,0,0,0},hi={4*N,sign>0?N:0,N,N,N};
        lo[j]=hi[j]=j==1?sign*N:N;
        go(lo,hi,tail);
        cout<<"tail="<<tail<<" sign="<<sign<<" fixed="<<j<<" cumulative nodes "<<nodes<<endl;
    }
    J sum=0;int depth=0;
    for(int i=0;i<100;i++)if(hist[i]){sum+=hist[i];depth=i;}
    cout<<"nodes "<<nodes<<" closed "<<sum<<" infeasible "<<cut<<" depth "<<depth<<" bad "<<bad<<endl;
    if(2*(sum+bad)-16!=nodes || bad)abort();
}
