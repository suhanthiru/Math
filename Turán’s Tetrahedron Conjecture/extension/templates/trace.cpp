#include "cones.hpp"
#include <sstream>
int main(int argc,char**argv){
    setup();
    ifstream input(argc>1?argv[1]:"seven.special");
    U id,d,e;int mode,why;
    while(input>>id>>d>>e>>mode>>why) {
        if(mode!=-1)continue;
        Rows r;for(int j=0;j<7;j++)r[j]=(d>>(7*j))&127;
        Tree t;Tensor a;a.fill(r,e);
        t.init(a);int level=0;
        while(1){
            t.steps=0;
            if(t.node(level))break;
            int best=0;float maxval=-1;
            for(int i=0;i<21;i++){
                float x=t.score[t.p[i]][t.q[i]];
                if(x>maxval){maxval=x;best=i;}
            }
            if(maxval<=1.e-6f){
                for(int i=0;i<21;i++){
                    int u=t.p[i],v=t.q[i];float s=0;
                    for(int k=0;k<7;k++)s+=fabsf(float(t.R[u].x[k])/t.len[u]-float(t.R[v].x[k])/t.len[v]);
                    if(s>maxval){maxval=s;best=i;}
                }
            }
            int i=t.p[best],j=t.q[best];
            if(t.len[i]+t.len[j]>10000 || level>=80)break;
            t.steps=0;
            if(t.child(i,j,level))swap(i,j);
            t.R[i].add(t.R[j]);t.len[i]+=t.len[j];
            for(int s=0;s<7;s++)t.Q[i][s].add(t.Q[j][s]);
            for(int s=0;s<7;s++)t.Q[s][i].add(t.Q[s][j]);
            for(int k=0;k<21;k++)t.C[i][k]+=t.C[j][k];
            t.pos[i]=0;
            for(int s=0;s<21;s++)if(t.C[i][s]>0)t.pos[i]|=1<<s;
            for(int s=0;s<7;s++){
                t.signs[i][s]=t.signs[s][i]=t.Q[s][i].sign(s==i);if(s!=i)t.value(i,s);
            }
            for(int s=0;s<7;s++) {t.ok[s]=127; for(int k=0;k<7;k++)t.ok[s]&=t.signs[s][k];}
            level++;
        }
        if(!t.steps)continue;
        cout<<id<<" "<<e<<" "<<level<<"\n";
        for(int i=0;i<7;i++){
            cout<<t.len[i]<<": ";
            for(int s=0;s<7;s++)cout<<t.R[i].x[s]<<" ";
            cout<<" ; ";
            for(int s=0;s<7;s++)cout<<t.Q[i][i].x[s]<<" ";
            cout<<"\n";
        }
    }
}
