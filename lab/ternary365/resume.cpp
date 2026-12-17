#define main search_in_one_pass
#include "cuts.cpp"
#undef main

int main(int argc,char** argv){
    if(argc!=3)return 2;
    lim=parse(argv[1]);
    k=parse(argv[2]);
    if(lim<0||k<0||k>lim)return 2;
    init();buildBound();b=lim-k;
    int m;
    while(scanf("%d",&m)==1){
        if(m<0||m>255)return 2;
        Pool p;
        for(int x=0;x<150;++x)if(ne[x]<=b)p.put(x);
        masks=prefixes=rights=tails=calls=0;
        int d=k-8+popcount(B(m));
        if(0<=d&&d<=24){
            B held=0;
            for(int i=0;i<8;++i)if(B(m)&bit(i)){
                p.remove(from(pairKill[i],held));held|=bit(i);
            }
            masksLeft(8,d,held,p);
        }
        printf("%d %d %d %llu %llu %llu %llu %llu\n",lim,k,m,
            (unsigned long long)masks,(unsigned long long)prefixes,
            (unsigned long long)rights,(unsigned long long)tails,(unsigned long long)calls);
        fflush(stdout);
    }
    return 0;
}
