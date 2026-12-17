// Independent literal checks against the precomputed tables in cuts.cpp.
#define main unused_main
#include "cuts.cpp"
#undef main

void require(bool ok){if(!ok){puts("CONTROL ERROR");exit(1);}}
bool line3(int x,int y,int z){
    int s[3]={x,y,z};sort(s,s+3);
    return s[0]!=s[1]&&(s[2]-s[1]==s[1]-s[0]);
}
template<int W> bool member(const Bits<W>& x,int i){return (x.a[i/64]>>(i%64))&1;}
bool seed(int x){
    for(;x;x/=3)if(x%3==2)return false;
    return true;
}
int main(){
    init();buildBound();
    int n=0;
    for(int i=0;i<365;++i)if(seed(i))require(t[n++]==i);
    require(n==64);
    bool seen[365]={};
    for(int x:v){require(0<=x&&x<365&&x!=182&&!seed(x)&&!seen[x]);seen[x]=true;}
    for(int i=0;i<64;++i)for(int j=0;j<i;++j)for(int l=0;l<j;++l)
        require(!line3(t[i],t[j],t[l]));
    unsigned long long pair_checks=0,singletons=0,table_cells=0;
    for(int i=0;i<365;++i)for(int j=0;j<i;++j)for(int a=0;a<300;++a){
        bool valid=line3(i,j,v[a]);
        require(member(bothKill[i][j],a)==valid&&member(bothKill[j][i],a)==valid);
        ++pair_checks;
    }
    for(int a=0;a<150;++a){
        int x=v[a];
        vector<B> edges;
        B support=0;
        for(int i=0;i<32;++i){
            for(int j=0;j<i;++j){
                require(member(from(pairKill[i],bit(j)),a)==line3(x,t[i],t[j]));
                if(line3(x,t[i+32],t[j+32]))edges.push_back(bit(i)|bit(j));
            }
            for(int j=0;j<32;++j)if(line3(x,t[i],t[j+32]))support|=bit(i);
            for(int j=0;j<150;++j)if(j!=a){
                require(member(from(oneKill[a],bit(i)),j)==line3(x,t[i],v[j]));
                require(bool(crossPair[a][j]&bit(i))==line3(x,t[i+32],v[j]));
            }
        }
        for(int i=0;i<150;++i)if(i!=a)for(int j=0;j<150;++j)
            require(member(extraKill[a][i],j)==line3(x,v[i],v[j]));
        require(int(edges.size())==ne[a]);
        for(B hold=support;;hold=(hold-1)&support) {
            B must=0;
            for(B z=hold;z;z&=z-1)
                for(int j=0;j<32;++j)if(line3(x,t[countr_zero(z)],t[j+32]))must|=bit(j);
            require(must==forced(a,hold));
            int best=32;
            for(int code=0;code<(1<<ne[a]);++code){
                B coverMask=must;
                for(int j=0;j<ne[a];++j){
                    B e=edges[j],first=e&-e;
                    coverMask|=(code&(1<<j))?first:(first^e);
                }
                best=min(best,popcount(coverMask));
            }
            int charge=ne[a]+popcount(leftCharge[a]&hold);
            require(charge<=best);
            // The bound is exact for a single candidate when no selected
            // left pair is already incompatible with the candidate.
            bool ok=true;
            for(B z=hold;z;z&=z-1)for(B q=z&(z-1);q;q&=q-1)
                if(line3(x,t[countr_zero(z)],t[countr_zero(q)]))ok=false;
            if(ok)require(charge==best);
            if(a<60)for(int j=0;j<8;++j)
                require(bool(allowed(firstHalf[hold&65535],secondHalf[hold>>16],j)&one(a))==(charge<=j));
            ++singletons;
            if(!hold)break;
        }
        if(a<60)for(B m=0;m<65536;++m){
            int lo=ne[a]+popcount(m&leftCharge[a]);
            int hi=popcount((m<<16)&leftCharge[a]);
            for(int j=0;j<8;++j){
                require(bool(firstHalf[m].exact[j]&one(a))==(lo==j));
                require(bool(secondHalf[m].exact[j]&one(a))==(hi<=j));
                table_cells+=2;
            }
        }
    }
    printf("PASS %llu pair-site tests, %llu singleton cases, %llu table cells\n",pair_checks,singletons,table_cells);
}
