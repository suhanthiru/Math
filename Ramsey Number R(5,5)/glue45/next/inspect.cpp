#include "local.hpp"
int main(int argc,char**argv){
    readentries();auto groups=read_table();int i,x,y,p;
    for(int arg=1;arg<argc;arg++){
        ifstream in(argv[arg]);
        while(in>>i>>x>>y>>p){
            auto &[w,v]=*next(groups.begin(),i-1);Summary s(i,w,v);Pilot a(s,100000);
            auto&u=v[x];auto&t=v[y];
            cout<<i<<" "<<x<<" "<<y<<" "<<p<<" e"<<u.edges<<"+"<<t.edges<<" row "<<u.row<<":"<<u.mask()<<" "<<t.row<<":"<<t.mask()<<"\n";
            for(int z=0;z<8;z++){
                auto k=a.h.key(x,y,p,z);
                Board b=a.h.board(k);
                auto cs=formula(b);Search solver(b.x*b.y,cs,100000);
                int r=solver.run();cout<<" "<<b.m<<"/"<<b.x+b.y+b.m<<":"<<r<<":"<<solver.visited;
            }
            cout<<endl;
        }
    }
}
