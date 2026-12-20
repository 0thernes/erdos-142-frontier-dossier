// SPDX-License-Identifier: Apache-2.0
// Independent size and completeness check for the family used by both solvers.
#include "Classes.hpp"
#include <omp.h>
using namespace std;
int main(){
    tables();
    int best=0;
    for(U m=0;m<128;++m) if(accepts(m))best=max(best,wt(m));
    check(best==4);
    vector<U> cs(23879184);
    ifstream f("small.dat",ios::binary);
    f.read((char*)cs.data(),cs.size()*8);
    check(f.good()&&f.peek()==EOF);
    check(is_sorted(cs.begin(),cs.end())&&adjacent_find(cs.begin(),cs.end())==cs.end());
    U total=0;
    #pragma omp parallel for reduction(+:total)
    for(int i=0;i<int(cs.size());++i){
        U s=cs[i];
        check(!(s&~H)&&wt(s)==18&&(s&1));
        for(int dx=0;dx<7;dx++)for(int dy=0;dy<7;dy++){
            if(dx==0 && dy==0)continue;
            U t=tr[7*dy+dx](s);
            check(t!=s && (!(t&1) || t>s));
        }
        check(accepts(s));
        for(U a=freeSites(s);a;a&=a-1)total+=wt(freeSites(s^(a&-a)));
    }
    cout<<"row maximum "<<best<<" translation classes "<<cs.size()<<" legal ordered starts "<<total<<endl;
    check(total==913395ULL*(49-1));
    cout<<"PASS"<<endl;
}
