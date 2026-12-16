// Check integer points in the parallelepipeds from five_proof.py.
// C++17, standard library only. All ranges used in arithmetic are checked.
// Rows are vectors. Z^16 coordinates encode the even-degree lattice.
#include <algorithm>
#include <array>
#include <cstdint>
#include <cstdlib>
#include <fstream>
#include <iostream>
#include <stdexcept>
#include <string>
#include <vector>
using namespace std;
using i64 = int64_t;
using u64 = uint64_t;
constexpr int n=16, ng=357, nh=2252, len=(ng+63)/64;
using Row=array<i64,n>;
using Mat=array<Row,n>;
using Tile=array<int,n>;
using Set=array<u64,len>;
void check(bool ok,const char *msg){if(!ok)throw runtime_error(msg);}
i64 get(istream& in,i64 a,i64 b){
    i64 z=0;in>>z;check(bool(in)&&a<=z&&z<=b,"out of range input");return z;
}
i64 dot(const Row& a,const Row& b){
    i64 z=0;
    for(int j=0;j<n;++j)z+=a[j]*b[j];
    return z;
}
Row operator*(const Row &x,const Mat &a){
    Row y={};
    for(int i=0;i<n;++i)for(int j=0;j<n;++j)y[j]+=x[i]*a[i][j];
    return y;
}
i64 bounded(i64 t){
    check(-1000000000LL<=t&&t<=1000000000LL,"elimination growth");
    return t;
}
// Fraction-free Gauss-Jordan. At every update both products are at most
// 10^18 in absolute value. The returned pair is verified by multiplication.
i64 inverse(const Mat& a,Mat& u){
    i64 d=1;
    array<array<i64,2*n>,n> w={};
    for(int i=0;i<n;++i){
        for(int j=0;j<n;++j)w[i][j]=a[i][j];
        w[i][i+n]=1;
    }
    for(int k=0;k<n;++k){
        int r=k;
        while(r<n&&!w[r][k])++r;
        check(r!=n,"dependent cell");
        swap(w[k],w[r]);
        i64 p=w[k][k];
        for(int i=0;i<n;++i)if(i!=k){
            i64 m=w[i][k];
            for(int j=0;j<2*n;++j)if(j!=k){
                i64 v=w[i][j]*p-m*w[k][j];
                check(v%d==0,"nonintegral elimination");
                w[i][j]=bounded(v/d);
            }
            w[i][k]=0;
        }
        d=p;
    }
    for(int i=0;i<n;++i)for(int j=0;j<n;++j)u[i][j]=(d>0?1:-1)*w[i][n+j];
    d=abs(d);
    for(int i=0;i<n;++i){
        auto q=a[i]*u;
        for(int j=0;j<n;++j)check(q[j]==(i==j?d:0),"inverse");
    }
    return d;
}
struct test {
    Row eq;
    int top;
    array<Set,17> allow;
};
array<Row,ng> v;
array<test,nh> h;
void read_cone(istream& in){
    for(auto& r:v)for(auto& x:r)x=get(in,-32,32);
    for(auto& t:h){
        for(auto& x:t.eq)x=get(in,-32,32);
        t.top=0;
        for(int i=0;i<ng;++i){
            int z=int(dot(t.eq,v[i]));
            check(0<=z&&z<=16,"generator gap");
            t.top=max(t.top,z);
            for(int b=z;b<=16;++b)t.allow[b][i/64]|=(u64(1)<<(i%64));
        }
    }
}
bool subtractable(const Row& x){
    Set a;
    a.fill(~u64(0));
    a.back()=(u64(1)<<(ng%64))-1;
    for(const auto& t:h){
        i64 z=dot(t.eq,x);
        check(z>=0,"negative remainder");
        if(z<t.top)for(int j=0;j<len;++j)a[j]&=t.allow[z][j];
    }
    for(auto y:a)if(y)return true;
    return false;
}
struct report {
    i64 cells=0,index=0,residues=0,maxd=0,maxheight=0,holes=0;
    void show(int type)const{
        cout<<"through "<<type<<" pyramids "<<cells<<" index sum "<<index
            <<" nonzero "<<residues<<" max index "<<maxd<<" max height "<<maxheight
            <<" failures "<<holes<<endl;
    }
} stats;
Tile plusmod(const Tile& x,const Tile& y,int d){
    Tile z;
    for(int i=0;i<n;++i){
        int c=x[i]+y[i];z[i]=c<d?c:c-d;
    }
    return z;
}
void test_cell(const Mat& a,const Mat& inv,int d){
    ++stats.cells;stats.index+=d;stats.maxd=max(stats.maxd,i64(d));
    if(d==1)return;
    // Generate the finite subgroup spanned by the rows of d A^{-1} modulo d.
    // Each new row adds cosets of the subgroup already constructed.
    vector<Tile> group(1,Tile{});
    group.reserve(d);
    for(auto& row:inv){
        Tile b;for(int j=0;j<n;++j)b[j]=int((row[j]%d+d)%d);
        auto z=b;
        size_t k=group.size();
        while(find(group.begin(),group.begin()+k,z)==group.begin()+k){
            check(k+group.size()<=size_t(d),"index overrun");
            for(size_t j=0;j<k;++j)group.push_back(plusmod(z,group[j],d));
            z=plusmod(z,b,d);
        }
        if(group.size()==size_t(d))break;
    }
    check(group.size()==size_t(d),"wrong group size");
    for(int j=1;j<d;++j){
        Row r;
        for(int k=0;k<n;++k)r[k]=group[j][k];
        Row x=r*a;
        for(auto& w:x){check(w%d==0,"fractional lattice point");w/=d;}
        check(x[n-1]>0,"unexpected height");
        ++stats.residues;stats.maxheight=max(stats.maxheight,x[n-1]);
        if(!subtractable(x)){
            if(++stats.holes<=30){
                cout<<"no subtraction";
                for(auto a:x)cout<<' '<<a;
                cout<<endl;
            }
        }
    }
}
void task(istream& in){
    int type=int(get(in,1,18)),p=int(get(in,0,nh-1));
    int na=int(get(in,1,ng)),nc=int(get(in,1,1000000));
    vector<int> apex(na);
    for(auto& j:apex)j=int(get(in,0,ng-1));
    auto& f=h[p].eq;
    int pivot=0;while(pivot<ng && dot(v[pivot],f)!=1)++pivot;
    check(pivot<ng,"nonprimitive supporting row");
    for(int l=0;l<nc;++l){
        Mat a,u;
        for(int i=0;i<n-1;++i){
            a[i]=v[get(in,0,ng-1)];
            check(dot(a[i],f)==0,"off face");
        }
        a[n-1]=v[pivot];
        i64 det=inverse(a,u);
        check(1<=det&&det<=50000,"unexpected base index");
        // Replacing the unit-height last row by an apex multiplies |det|
        // by its height m over this facet. Update the scaled inverse and
        // check it. The apex entries and normal entries are bounded by 32.
        for(int k:apex){
            a[n-1]=v[k];
            int m=int(dot(v[k],f));
            check(m>0&&m<=16,"bad apex");
            i64 d=det*m;
            Row t=v[k]*u;
            Mat w=u;
            // |t| <= 512*10^9, |w| <= (16+32*512)*10^9.
            for(int i=0;i<n;++i)
                for(int j=0;j<n-1;++j)w[i][j]=m*u[i][j]-f[i]*t[j];
            for(int i=0;i<n;++i){
                Row z=a[i]*w;
                for(int j=0;j<n;++j)check(z[j]==(i==j?d:0),"updated inverse");
            }
            test_cell(a,w,int(d));
        }
    }
    stats.show(type);
}
int main(int argc,char **argv){
    try{
        ifstream in(argc>1?argv[1]:"tmp/five_cells.txt");
        get(in,ng,ng);get(in,nh,nh);get(in,15,15);
        read_cone(in);
        for(int i=0;i<15;++i)task(in);
        string extra;check(!(in>>extra),"unexpected extra data");
        check(stats.cells==201580&&stats.residues==stats.index-stats.cells,"scope");
        check(stats.holes==0,"uncovered residues");
        cout<<"ok"<<endl;
    }catch(const exception& e){cerr<<e.what()<<endl;return 1;}
}
