// Small exact tests on bipartite tournaments.  Weight a directed square
// by the reciprocal of the largest extension count of one of its paths.
#include <algorithm>
#include <array>
#include <bit>
#include <cassert>
#include <iostream>
#include <numeric>
#include <vector>
using namespace std;
using I=long long;
int a,b,A[17],B[17];
I lcm1=1, count1=0, exact1=0, nodes=0;
using U=__uint128_t;
static inline int popcount(U x){return std::popcount(uint64_t(x))+std::popcount(uint64_t(x>>64));}
static inline int countr_zero(U x){return uint64_t(x)?std::countr_zero(uint64_t(x)):64+std::countr_zero(uint64_t(x>>64));}
struct Proof{
    int n;
    array<array<int,4>,128> tr;
    array<U,12*12*12> cover;
    // Decide if at least k cherries are needed to hit these cycles.
    bool prove(U f,int k){
        ++nodes;
        if(k<=0)return true;
        if(popcount(f)<k)return false;
        int left=0;
        U rem=f;
        // Disjoint constraints give an integer lower bound.
        while(rem){
            int i=countr_zero(rem);left++;
            for(int p:tr[i])rem&=~cover[p];
        }
        if(left>=k)return true;
        // Fractional packing on the remaining system.
        int bound=0,worst=0,mx=0;
        for(U g=f;g;g&=g-1){
            int i=countr_zero(g),den=0,prod=1;
            for(int p:tr[i]){int d=popcount(cover[p]&f);den=max(d,den);prod*=d;}
            assert(den>0&&60%den==0);
            bound+=60/den;
            if(prod>mx)mx=prod,worst=i;
        }
        if(bound>60*(k-1))return true;
        array<U,4> masks;
        for(int j=0;j<4;j++)masks[j]=f&~cover[tr[worst][j]];
        for(int u=0;u<4;u++){
            bool skip=false;
            for(int v=0;v<4;v++)if((masks[v]&masks[u])==masks[v]&&(masks[u]!=masks[v]||v<u))skip=true;
            if(!skip&&!prove(masks[u],k-1))return false;
        }
        return true;
    }
    void cycle(int i,int k,int j,int l){
        if(j<l)swap(j,l);
        assert(n<128);
        tr[n]={i*144+j*12+l,k*144+j*12+l,(j+6)*144+i*12+k,(l+6)*144+i*12+k};
        // i>k and j>l. Identical keys are identical paths.
        for(int p:tr[n]){
            assert(p>=0&&p<12*12*12);
            cover[p]|=U(1)<<n;
        }
        ++n;
    }
} work;
struct Record{I gap=0,count=0; vector<int> row; I pack=0,cost=0;};
Record best[17];
void visit(){
    ++count1;
    fill_n(B,b,0);
    int r[17]{};
    for(int i=0;i<a;i++){
        r[i]=popcount((unsigned)A[i]);
        for(int j=0;j<b;j++)if(!(A[i]>>j&1))B[j]|=1<<i;
    }
    for(int j=0;j<b;j++)r[a+j]=popcount((unsigned)B[j]);
    auto distance=[](int u,int v){return max(popcount((unsigned)(u&~v)),popcount((unsigned)(v&~u)));};
    int tab[17][17]{};
    for(int j=0;j<b;j++)for(int l=0;l<j;l++)tab[j][l]=tab[l][j]=distance(B[j],B[l]);
    I sum=0;int goal=0;work.n=0;
    for(int i=0;i<a;i++)for(int k=0;k<i;k++){
        int d=distance(A[i],A[k]);
        for(unsigned x=A[i]&~A[k];x;x&=x-1)for(unsigned y=A[k]&~A[i];y;y&=y-1){
            int j=countr_zero(x),l=countr_zero(y);
            sum+=lcm1/max(d,tab[j][l]);work.cycle(i,k,j,l);
        }
    }
    for(int j=1;2*j<=a+b;j++){
        I z=0;
        for(int k=0;k<a+b;k++){int t=max(0,j-r[k]);z+=t*(t+1);}
        I dif=(z-I(j)*(j+1)*(2*j+1)/3)*lcm1+2*sum;
        if(dif<0){goal=max(goal,int((I(j)*(j+1)*(2*j+1)/3-z)/2));
            auto& rec=best[j];rec.count++;
            if(dif<rec.gap)rec={dif,rec.count,vector<int>(A,A+a),sum,z};
        }
    }
    if(goal){
        ++exact1;
        assert(work.n<128);
        if(!work.prove((U(1)<<work.n)-1,goal)){
            cout<<"counterexample to packing target goal "<<goal<<" rows";
            for(int i=0;i<a;i++)cout<<" "<<A[i];
            cout<<endl; abort();
        }
    }
    for(int i=0;i<work.n;i++)for(int p:work.tr[i])work.cover[p]=0;
}
void go(int i){
    if(i==a){visit();return;}
    for(int z=(i?A[i-1]:0);z<(1<<b);z++){
        if(!i && ((z+1)&z))continue; // first row supported on initial columns
        // Columns can be sorted reverse lex on their prefixes. Thus a tie
        // must have consecutive bits nonincreasing in the new row.
        int eq=(1<<(b-1))-1;
        for(int h=0;h<i;h++)eq&=~(A[h]^(A[h]>>1));
        if(((z>>1)&~z)&eq)continue;
        A[i]=z;go(i+1);
    }
}
int main(int argc,char**argv){
    assert(argc==3&&atoi(argv[1])<=6&&atoi(argv[2])<=6);
    // Order columns by decreasing lex of entries read from row 0,
    // order rows by increasing integer so rightmost column is most
    // significant. Both moves decrease the integer with row 0 first
    // (most significant block). A minimizer satisfies both orders.
    for(a=1;a<=atoi(argv[1]);a++)for(b=a;b<=atoi(argv[2]);b++)if(a+b<=16){
        count1=0;exact1=0;nodes=0;lcm1=1;for(int j=1;j<=b;j++)lcm1=lcm(lcm1,I(j));
        fill_n(best,17,Record{});
        go(0);
        cout<<"Sides "<<a<<" "<<b<<" candidates "<<count1<<" common "<<lcm1<<" exact "<<exact1<<" nodes "<<nodes<<endl;

    }
}
