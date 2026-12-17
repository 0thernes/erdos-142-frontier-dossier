// Integer search around the 64-site ternary seed, on [0,365).
// g++ -std=c++20 -O3 -mpopcnt cuts.cpp -o cuts
// cuts maxBudget [firstLeft lastLeft]   search all radii <= maxBudget.
// 0 means all requested rows finished, 7 a verified witness, 2 bad input.
#include <algorithm>
#include <array>
#include <bit>
#include <cstdint>
#include <cstdio>
#include <cstdlib>
#include <ctime>
#include <string>
#include <vector>
using namespace std;
using B=uint32_t;
using U=uint64_t;
constexpr B bit(int i){return B(1)<<i;}
constexpr U one(int i){return U(1)<<i;}
template<int W> struct Bits {
    U a[W]={};
    void put(int i){a[i>>6]|=one(i&63);}
    void erase(int i){a[i>>6]&=~one(i&63);}
    int size()const{int n=0;for(auto m:a)n+=popcount(m);return n;}
    bool any()const{for(auto m:a)if(m)return true;return false;}
    int take(){for(int i=0;i<W;++i)if(a[i]){int j=countr_zero(a[i]);a[i]&=a[i]-1;return 64*i+j;}abort();}
    void remove(const Bits& z){for(int i=0;i<W;++i)a[i]&=~z.a[i];}
    void merge(const Bits& z){for(int i=0;i<W;++i)a[i]|=z.a[i];}
    Bits both(const Bits& z)const{Bits out;for(int i=0;i<W;++i)out.a[i]=a[i]&z.a[i];return out;}
};
using Pool=Bits<3>;
using Tail=Bits<5>;
int t[64],id[365],v[300],left[33],nL;
B crossHit[150][32],crossPair[150][150];
B rr[150][10];int ne[150];
Pool pairKill[32][4][256],oneKill[150][4][256],extraKill[150][150];
Tail rightPair[32][32],bothKill[365][365],unary[32];
template<class A> void aggregate(A& tab){
    for(auto& row:tab)for(auto& block:row)for(int i=1;i<256;++i){
        int r=i&(i-1);
        if(r) {block[i]=block[r];block[i].merge(block[i^r]);}
    }
}
inline Pool from(Pool tab[4][256],B m){
    Pool out=tab[0][m&255];
    out.merge(tab[1][m>>8&255]);out.merge(tab[2][m>>16&255]);out.merge(tab[3][m>>24]);
    return out;
}
inline bool ap(int a,int b,int c){return a+c==b+b || a+b==c+c || b+c==a+a;}
int k,b,lim;
U masks,prefixes,rights,tails,calls;
B rightForce[150][4][256];
B usedR[150], leftCharge[150];
constexpr U GAP=one(60)-1;
struct alignas(64) Load {U exact[8];};
Load firstHalf[65536],secondHalf[65536];
void buildBound(){
    for(int x=0;x<150;++x) {
        B q=0;
        for(int j=0;j<ne[x];++j)usedR[x]|=rr[x][j];
        for(int i=0;i<32;++i) {
            B f=crossHit[x][i];
            if(popcount(f)>1||(q&f))abort();
            q|=f;
            if(f&~usedR[x])leftCharge[x]|=bit(i);
        }
        if(x>=60 && (q||ne[x]))abort();
    }
    // For each gap point count disjoint RR pairs plus obligatory
    // right labels not already charged through such a pair.
    for(int m=0;m<65536;++m){
        for(int x=0;x<60;++x){
            int a=ne[x]+popcount(leftCharge[x]&B(m));
            int c=popcount(leftCharge[x]&(B(m)<<16));
            if(a<8)firstHalf[m].exact[a]|=one(x);
            if(c<8)secondHalf[m].exact[c]|=one(x);
        }
        for(int i=1;i<8;++i)secondHalf[m].exact[i]|=secondHalf[m].exact[i-1];
    }
}
template<int J=0>
inline U allowed(const Load& a,const Load& c,int budget){
    U r=a.exact[J]&c.exact[budget-J];
    if constexpr(J<7)if(budget>J)r|=allowed<J+1>(a,c,budget);
    return r;
}
void init(){
    fill(id,id+365,-1);
    for(int i=0;i<64;++i) {
        int q=i,p=1;
        for(;q;q>>=1,p*=3)t[i]+=(q&1)*p;
        if(id[t[i]]!=-1)abort();
        id[t[i]]=i;
    }
    for(int i=0;i<32;++i)if(t[i]+t[63-i]!=364)abort();
    // Index newcomers with the left gap first, then left band, then reflected copy.
    int h=0;
    for(int i=122;i<182;++i)v[h++]=i;
    for(int i=0;i<122;++i)if(id[i]<0)v[h++]=i;
    if(h!=150)abort();
    for(int i=0;i<h;++i)v[150+i]=364-v[i];
    for(int x=0;x<300;++x) {
        for(int z=0;z<365;++z)if(z!=v[x]){
            int y[3]={2*v[x]-z,2*z-v[x],(v[x]+z)%2?-1:(v[x]+z)/2};
            for(int r:y)if(0<=r&&r<365)bothKill[z][r].put(x);
        }
    }
    for(int i=0;i<32;++i)for(int j=0;j<32;++j)
        rightPair[i][j]=bothKill[t[i+32]][t[j+32]];
    for(int x=0;x<150;++x) {
        B used=0;
        for(int i=0;i<32;++i){
            for(int j=0;j<i;++j) {
                if(ap(v[x],t[i],t[j]))pairKill[i][j/8][1<<(j%8)].put(x);
                if(ap(v[x],t[i+32],t[j+32])) {
                    B q=bit(i)|bit(j);if(used&q || ne[x]>=10)abort();
                    used|=q;rr[x][ne[x]++]=q;
                }
            }
            for(int j=0;j<32;++j)if(ap(v[x],t[i],t[32+j])) {
                crossHit[x][i]|=bit(j);
                rightForce[x][i/8][1<<(i%8)]|=bit(j);
            }
            for(int y=0;y<150;++y)if(y!=x) {
                if(ap(v[x],v[y],t[i]))oneKill[x][i/8][1<<(i%8)].put(y);
                if(ap(v[x],v[y],t[i+32]))crossPair[x][y]|=bit(i);
            }
        }
        for(int y=0;y<150;++y)if(y!=x)for(int z=0;z<150;++z)
            if(ap(v[x],v[y],v[z]))extraKill[x][y].put(z);
    }
    aggregate(pairKill);aggregate(oneKill);
    for(auto& row:rightForce)for(auto& q:row)for(int i=1;i<256;++i)q[i]=q[i&(i-1)]|q[i&-i];
}
inline B forced(int x,B keep){
    auto& q=rightForce[x];
    return q[0][keep&255]|q[1][keep>>8&255]|q[2][keep>>16&255]|q[3][keep>>24];
}
int stackA[65];
void finish(Tail avail,int n){
    tails++;
    if(n==65){
        sort(stackA,stackA+65);
        for(int i=0;i<65;++i)for(int j=0;j<i;++j){
            if(stackA[i]==stackA[j])abort();
            for(int a=0;a<j;++a)if(ap(stackA[i],stackA[j],stackA[a]))abort();
        }
        printf("WITNESS");for(int x:stackA)printf(" %d",x);puts("");exit(7);
    }
    while(n+avail.size()>=65){
        int y=v[avail.take()];
        stackA[n]=y;
        Tail z=avail;
        for(int i=0;i<n;++i)z.remove(bothKill[y][stackA[i]]);
        finish(z,n+1);
    }
}
void enumerateRight(B optional,B present,int gone,Tail pool){
    if(pool.size()<gone)return;
    while(optional) {
        int i=countr_zero(optional);
        optional&=optional-1;
        if(gone<b)enumerateRight(optional,present,gone+1,pool);
        pool.remove(unary[i]);
        for(B q=present;q;q&=q-1)pool.remove(rightPair[i][countr_zero(q)]);
        present|=bit(i);
        if(pool.size()<gone)return;
    }
    rights++;
    int n=33;
    for(B q=present;q;q&=q-1)stackA[n++]=t[32+countr_zero(q)];
    if(65-n!=gone)abort();
    finish(pool,n);
}
void right(B forcedR){
    int n=popcount(forcedR);
    Tail avail;
    for(int i=0;i<300;++i)avail.put(i);
    for(int i=0;i<33;++i){
        if(id[stackA[i]]<0) {
            int x=int(find(v,v+150,stackA[i])-v);if(x==150)abort();
            avail.erase(x);
        }
        for(int j=0;j<i;++j)avail.remove(bothKill[stackA[i]][stackA[j]]);
    }
    B optional=~forcedR;
    for(int i=0;i<32;++i)if(optional&bit(i)){
        unary[i]=Tail{};
        for(int y=0;y<33;++y)unary[i].merge(bothKill[t[32+i]][stackA[y]]);
    }
    B edges[200];int nEdges=0;
    for(int i=0;i<nL;++i)for(int j=0;j<ne[left[i]];++j){
        B e=rr[left[i]][j];if(!(e&forcedR))edges[nEdges++]=e;
    }
    auto cover=[&](auto& rec,int start,B rest,B must,int d)->void{
        if(d>b)return;
        for(int i=start;i<nEdges;++i)if(!(edges[i]&~(rest|must))){
            B u=edges[i]&rest;
            if(!u)return;
            B lo=u&-u;
            rec(rec,i+1,rest^lo,must,d+1);
            if(u!=lo)rec(rec,i+1,rest^u,must|lo,d+1);
            return;
        }
        Tail pool=avail;
        for(B q=must;q;q&=q-1){
            int i=countr_zero(q);
            pool.remove(unary[i]);
            for(B f=q&(q-1);f;f&=f-1)pool.remove(rightPair[i][countr_zero(f)]);
        }
        enumerateRight(rest,must,d,pool);
    };
    cover(cover,0,optional,0,n);
}
inline bool pack(B keep,Pool p,int surplus);
void extend(B keep,Pool pool,int depth,B cost){
    calls++;
    if(depth==k+1) {
        prefixes++;nL=depth;
        int n=0;
        for(B q=keep;q;q&=q-1)stackA[n++]=t[countr_zero(q)];
        for(int i=0;i<nL;++i)stackA[n++]=v[left[i]];
        if(n!=33)abort();
        right(cost);
        return;
    }
    while(pool.size()+depth>k){
        int x=pool.take();
        B debt=cost|forced(x,keep);
        for(int i=0;i<depth;++i)debt|=crossPair[x][left[i]];
        if(popcount(debt)>b)continue;
        if(x<60 && ne[x]+popcount(debt&~usedR[x])>b)continue;
        Pool branch=pool;
        branch.remove(from(oneKill[x],keep));
        for(int i=0;i<depth;++i)branch.remove(extraKill[x][left[i]]);
        int surplus=depth+branch.size()-k;
        if(surplus<0)continue;
        if(k>=8 && depth+4<k && !pack(keep,branch,surplus))continue;
        left[depth]=x;
        extend(keep,branch,depth+1,debt);
    }
}
inline bool pack(B keep,Pool p,int surplus){
    while(p.any()){
        int x=p.take();
        Pool block=p.both(from(oneKill[x],keep));
        while(block.any()){
            if(--surplus<0)return false;
            int y=block.take();
            p.erase(y);
            block=block.both(from(oneKill[y],keep));
        }
    }
    return true;
}
void masksLeft(int pos,int missing,B keep,Pool pool){
    if(pool.size()<=k)return;
    if(pos==32){
        masks++;
        if(b<8){
            pool.a[0]&=~GAP|allowed(firstHalf[keep&65535],secondHalf[keep>>16],b);
            if(pool.size()<=k)return;
        }
        if(k>=6&&!pack(keep,pool,pool.size()-k-1))return;
        extend(keep,pool,0,0);
        return;
    }
    if(missing)masksLeft(pos+1,missing-1,keep,pool);
    if(missing<32-pos){
        pool.remove(from(pairKill[pos],keep));
        masksLeft(pos+1,missing,keep|bit(pos),pool);
    }
}
int parse(const char* str){
    for(int i=0;i<=15;++i)if(to_string(i)==str)return i;
    return -1;
}
int main(int argc,char** argv){
    if(argc!=2&&argc!=4)return 2;
    lim=parse(argv[1]);if(lim<0)return 2;
    int first=argc==2?0:parse(argv[2]),last=argc==2?lim:parse(argv[3]);
    if(first<0||last<first||last>lim)return 2;
    init();buildBound();
    puts("left_budget candidates allowed_prefixes tail_roots tail_calls prefix_calls");
    for(k=first;k<=last;++k){
        double start=clock();
        b=lim-k;
        Pool p;for(int x=0;x<150;++x)if(ne[x]<=b)p.put(x);
        masks=prefixes=rights=tails=calls=0;
        masksLeft(0,k,0,p);
        printf("%d %llu %llu %llu %llu %llu\n",k,(unsigned long long)masks,(unsigned long long)prefixes,
               (unsigned long long)rights,(unsigned long long)tails,(unsigned long long)calls);
        fflush(stdout);
        fprintf(stderr,"k %d seconds %.3f\n",k,(clock()-start)/CLOCKS_PER_SEC);
    }
    puts(first==0&&last==lim?"EXHAUSTED":"PARTIAL");
}
