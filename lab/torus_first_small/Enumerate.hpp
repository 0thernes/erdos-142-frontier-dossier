// SPDX-License-Identifier: Apache-2.0
// The enumeration and bit operations adapt Projection.cpp by Alexander Stephen Donahue.
// Source 0thernes/erdos-142-frontier-dossier @ 4f3fc672eab94e57084ed8b7331e3945a350e045.
// Added translation classes of size 18 and first-small-fibre branching, December 2026.
// No binary inputs, no solver, no dependence on assertions.
// Build with g++ -std=c++20 -O3 -Wall -Wextra -Werror -pedantic Projection.cpp -o projection
#include <algorithm>
#include <bit>
#include <cstdint>
#include <cstdlib>
#include <iostream>
#include <vector>
#include <ctime>
using U = std::uint64_t;
using namespace std;
constexpr U unit(int i) { return U(1)<<i; }
constexpr U H = unit(49)-1;
int indexOf(U s) {return countr_zero(s);}
int wt(U s) {return popcount(s);}
void check(bool value) {if(!value){cerr<<"verification failed"<<endl;exit(1);}}
// Solve x+y=2z directly by integer parity in each coordinate.
int center(int a,int b) {int s=(a+b)%7;return (s+(s%2)*7)/2;}
int mid(int x,int y) {return 7*center(x/7,y/7)+center(x%7,y%7);}
// Ten-site blocks deliberately straddle horizontal rows.
struct LUT {
    U bit[5][1024];
    void set(const U values[49]){
        for(int k=0;k<5;++k){
            bit[k][0]=0;
            for(int j=1;j<1024;++j){
                int t=10*k+indexOf(j);
                bit[k][j]=bit[k][j&(j-1)]|(t<49 ? values[t] : 0);
            }
        }
    }
    U operator()(U s) const {
        return bit[0][s&1023]|bit[1][(s>>10)&1023]|bit[2][(s>>20)&1023]|
               bit[3][(s>>30)&1023]|bit[4][s>>40];
    }
    void centers(U b){
        U p[49]={};
        for(int i=0;i<49;++i)
            for(U j=b;j;j&=j-1) p[i]|=unit(mid(i,indexOf(j)));
        set(p);
    }
};
LUT mate[49];
void setup(){
    for(int c=0;c<49;++c){
        U v[49]={};
        for(int x=0;x<49;++x)for(int y=0;y<49;++y)if(mid(x,y)==c){
            v[x]|=unit(y);
        }
        for(U y:v)check(wt(y)==1);
        mate[c].set(v);
    }
}
U freeSites(U m){
    U f=0;
    for(U x=m;x;x&=x-1){
        int p=indexOf(x);
        if((mate[p](m)&m)==unit(p))f|=unit(p);
    }
    return f;
}
struct Entry{ U sites, free; };
// Generate all 19-point sets, independently of any saved masks.
// Rows are indexed by y. Opposite rows can obstruct the initial peels.
vector<U> pairedRows[15];
U affineLines[56];
vector<U> normalSets;
void prepareRows(){
    for(int x=0;x<7;++x)for(int y=0;y<7;++y){
        int p=7*y+x;
        affineLines[x]|=unit(p);
        for(int m=0;m<7;++m)affineLines[7*(m+1)+(y+49-m*x)%7]|=unit(p);
    }
    for(U s:affineLines)check(wt(s)==7);
    for(U left=0;left<128;++left)for(U right=0;right<128;++right){
        if(wt(left)>4||wt(right)>4)continue;
        bool legal=true;
        for(U i=left;i;i&=i-1)for(U j=right;j;j&=j-1){
            if(center(indexOf(i),indexOf(j))<2)legal=false;
        }
        if(legal)pairedRows[wt(left)+wt(right)].push_back(left+128*right);
    }
    for(int n=7;n<=14;++n)check(pairedRows[n].empty());
}
bool accepts(U remainder){
    while(remainder){
        U f=freeSites(remainder);
        if(!f)return false;
        remainder^=f&-f;
    }
    return true;
}
void buildNormalized(int n){
    U tested=0,capped=0;
    for(U row=0;row<128;++row){
        if((row&3)!=3 || wt(row)>4)continue;
        if(!(freeSites(row)&1) || !(freeSites(row-1)&2))continue;
        int r=n-wt(row);
        for(int a=0;a<=6;++a)for(int b=0;b<=6;++b){
            int c=r-a-b;
            if(c<0||c>6)continue;
            for(U i:pairedRows[a])for(U j:pairedRows[b])for(U k:pairedRows[c]){
                ++tested;
                // The last two rows of a pair are opposite mod 7.
                U s=row+((i%128)<<7)+((i/128)<<42)+((j%128)<<14)+((j/128)<<35)+
                    ((k%128)<<21)+((k/128)<<28);
                bool cap=true;
                for(U line:affineLines)if(wt(s&line)>4){cap=false;break;}
                if(!cap)continue;
                ++capped;
                if(accepts(s))normalSets.push_back(s);
            }
        }
    }
    cout<<"size "<<n<<" candidates "<<tested<<" capped "<<capped<<" normalized "
        <<normalSets.size()<<endl;
    if(n==20)check(normalSets.empty());
    if(n==19)check(normalSets.size()==5460);
}
