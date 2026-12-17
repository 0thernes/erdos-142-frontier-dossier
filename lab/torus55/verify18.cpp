// SPDX-License-Identifier: Apache-2.0
// Independent partition check for the 18-site census. No project headers.
// Run with paths to representatives.txt and normal18.bin.
#include <algorithm>
#include <cstdint>
#include <fstream>
#include <iostream>
#include <stdexcept>
#include <string>
#include <vector>
using Mask = std::uint64_t;
using Points = std::vector<int>;
static void require(bool b, const char *why) {
    if (!b) throw std::runtime_error(why);
}
static int mod(int a) { return (a%7 + 7)%7; }
static bool legal(const Points &p, int x, int omit=-1) {
    for (int a : p) if (a!=x && a!=omit)
        for (int b : p) if (b>a && b!=x && b!=omit)
            if (mod(a%7+b%7-2*(x%7))==0 && mod(a/7+b/7-2*(x/7))==0)
                return false;
    return true;
}
static void checkReducible(Points p) {
    while (!p.empty()) {
        auto it = std::find_if(p.begin(),p.end(),[&](int x){return legal(p,x);});
        require(it!=p.end(), "irreducible core");
        p.erase(it);
    }
}
// Coordinates relative to x with basis d=y-x, w independent of d.
// Every affine map sending x,y to 0,e_1 is given exactly once by
// w -> (q,t) with q arbitrary and t nonzero in F_7.
static void transport(const Points &p, int x, int y, std::vector<Mask> &out) {
    int dx=mod(y%7-x%7), dy=mod(y/7-x/7);
    int wx=(dy!=0), wy=(dy==0);
    int det=mod(dx*wy-dy*wx), inv=1;
    while (inv<7 && mod(det*inv)!=1) ++inv;
    require(inv<7, "singular basis");
    int u[18],v[18];
    for(int i=0;i<18;++i) {
        int a=p[i]%7-x%7, b=p[i]/7-x/7;
        u[i]=mod((a*wy-b*wx)*inv);
        v[i]=mod((dx*b-dy*a)*inv);
    }
    for(int q=0;q<7;++q) for(int t=1;t<7;++t) {
        Mask m=0;
        for(int i=0;i<18;++i) m |= Mask(1) << ((u[i]+q*v[i])%7+7*((t*v[i])%7));
        out.push_back(m);
    }
}
int main(int argc, char **argv) try {
    require(argc==3, "usage: verify18 representatives.txt normal18.bin");
    std::ifstream reps(argv[1]), census(argv[2], std::ios::binary);
    require(reps && census,"input open error");
    std::vector<Mask> all, normal;
    std::uint64_t classes=0, mass=0, first=0, pairs=0;
    while (reps>>std::ws && !reps.eof()) {
        Mask m; int st;
        require(bool(reps>>m>>st), "invalid representatives");
        require((m>>49)==0 && (m&3)==3, "bad mask");
        require(st>0 && 98784%st==0, "bad stabilizer");
        Points p;
        for(int i=0;i<49;++i) if((m>>i)&1) p.push_back(i);
        require(p.size()==18 && legal(p,0) && legal(p,1,0), "bad anchors");
        checkReducible(p);
        std::vector<Mask> family;
        for(int x:p) if(legal(p,x)) {
            first+=98784/st;
            for(int y:p) if(y!=x && legal(p,y,x)) {
                transport(p,x,y,family);
                pairs+=98784/st;
            }
        }
        std::sort(family.begin(), family.end());
        require(std::binary_search(family.begin(), family.end(),m), "missing identity");
        for(std::size_t i=0;i<family.size();) {
            std::size_t j=i+1;
            while(j<family.size() && family[j]==family[i]) ++j;
            require(j-i==std::size_t(st), "wrong multiplicity");
            all.push_back(family[i]);
            i=j;
        }
        ++classes; mass+=98784/st;
    }
    require(reps.eof() && !reps.bad() && classes>0,"representatives read error");
    while(census.peek()!=std::char_traits<char>::eof()) {
        unsigned char data[8];
        require(bool(census.read(reinterpret_cast<char*>(data),8)), "truncated binary");
        Mask m=0;
        for(int i=7;i>=0;--i) m=(m<<8)|data[i];
        normal.push_back(m);
    }
    require(census.eof() && !census.bad(),"census read error");
    std::sort(all.begin(),all.end());
    std::sort(normal.begin(),normal.end());
    require(std::adjacent_find(all.begin(),all.end())==all.end(), "overlapping orbits");
    require(all==normal, "reconstructed normalized masks differ from census");
    require(pairs==49*48*normal.size(), "ordered first-pair mass error");
    std::cout<<"PASS normalized partition\nclasses "<<classes
             <<"\nnormalized "<<normal.size()<<"\nexpanded "<<mass
             <<"\nmarked_first "<<first<<"\nmarked_first_pair "<<pairs
             <<"\nassignments_for_89_A "<<89*mass<<'\n';
    return 0;
} catch(const std::exception& e) {
    std::cerr<<"FAIL "<<e.what()<<'\n'; return 1;
}
