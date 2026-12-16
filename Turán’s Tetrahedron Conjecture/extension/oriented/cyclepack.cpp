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
I lcm1=1, count1=0;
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
    I sum=0;
    for(int i=0;i<a;i++)for(int k=0;k<i;k++){
        int d=distance(A[i],A[k]);
        for(unsigned x=A[i]&~A[k];x;x&=x-1)for(unsigned y=A[k]&~A[i];y;y&=y-1){
            int j=countr_zero(x),l=countr_zero(y);
            sum+=lcm1/max(d,tab[j][l]);
        }
    }
    for(int j=1;2*j<=a+b;j++){
        I z=0;
        for(int k=0;k<a+b;k++){int t=max(0,j-r[k]);z+=t*(t+1);}
        I dif=(z-I(j)*(j+1)*(2*j+1)/3)*lcm1+2*sum;
        if(dif<0){
            auto& rec=best[j];rec.count++;
            if(dif<rec.gap)rec={dif,rec.count,vector<int>(A,A+a),sum,z};
        }
    }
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
    // Order columns by decreasing lex of entries read from row 0,
    // order rows by increasing integer so rightmost column is most
    // significant. Both moves decrease the integer with row 0 first
    // (most significant block). A minimizer satisfies both orders.
    for(a=1;a<=atoi(argv[1]);a++)for(b=a;b<=atoi(argv[2]);b++)if(a+b<=16){
        count1=0;lcm1=1;for(int j=1;j<=b;j++)lcm1=lcm(lcm1,I(j));
        fill_n(best,17,Record{});
        go(0);
        cout<<"Sides "<<a<<" "<<b<<" candidates "<<count1<<" common "<<lcm1<<endl;
        for(int j=1;2*j<=a+b;j++){
            auto& t=best[j];
            if(t.count){
                cout<<"   j "<<j<<" bad "<<t.count<<" gap "<<t.gap<<" cost "<<t.cost<<" pack "<<t.pack<<" rows";
                for(int x:t.row)cout<<" "<<x;
                cout<<endl;
            }
        }
    }
}
