// SPDX-License-Identifier: Apache-2.0
// Two known layers, with the first 18-point deletion assigned to B.
#define main originalProjection
#include "../torus7/Projection.cpp"
#undef main
#include <fstream>
#include <sstream>
#include <array>
#include <omp.h>
#include <atomic>
#include <chrono>
#include <mutex>
#include <memory>
using namespace std;
struct Stats{
 U pairs=0, reached[40]={},checked=0,exact=0;
 void join(const Stats&o){
  pairs+=o.pairs;checked+=o.checked;exact+=o.exact;
  for(int i=0;i<40;i++)reached[i]+=o.reached[i];
 }
};
struct Ainfo{
 U a,fa;
 U after[49]={},after2[49][49]={};
 LUT common;
 unique_ptr<LUT> g1[49],g2[49][49];
 explicit Ainfo(U mask) : a(mask),fa(freeSites(a)){
  common.centers(a);
  for(U i=fa;i;i&=i-1){
   int x=indexOf(i); U a1=a^unit(x);
   g1[x]=make_unique<LUT>();g1[x]->centers(a1);
   after[x]=freeSites(a1);
   for(U j=after[x];j;j&=j-1){
    int y=indexOf(j);U a2=a1^unit(y);
    after2[x][y]=freeSites(a2);
    g2[x][y]=make_unique<LUT>();g2[x][y]->centers(a2);
   }
  }
 }
};
inline U notj(U s){return s&(s-1);}
struct Side{
 U b,fb;
 int idx;
};
struct Child{U fb1; int x; int idx;};
struct Second{U fb2;int y;};
struct Batch{
 vector<Side> roots;
 vector<Child> children;
 vector<Second> seconds;
 void build(const vector<U>& sets,size_t lo,size_t hi){
  roots.clear();children.clear();seconds.clear();
  for(size_t i=lo;i<hi;i++){
   U b=sets[i],fb=freeSites(b);
   check(fb!=0);
   roots.push_back({b,fb,int(children.size())});
   for(U j=fb;j;j=notj(j)){
    int x=indexOf(j);U b1=b^unit(x),fb1=freeSites(b1);
    children.push_back({fb1,x,int(seconds.size())});
    for(U k=fb1;k;k=notj(k)){
     int y=indexOf(k);
     seconds.push_back({freeSites(b1^unit(y)),y});
    }
   }
  }
 }
};
struct Search{
 Stats s;
 U A,B;
 static bool reduce(U a,U b,U c){
  while(a|b|c){
   bool any=false;
   auto sweep=[&](U& x,U y,U z){
    for(U m=x;m;m=notj(m)){
      int k=indexOf(m);
      if((mate[k](x)&x)==unit(k)&&!(mate[k](y)&z)){
        x^=unit(k);any=true;
      }
    }
   };
   sweep(a,b,c);sweep(b,c,a);sweep(c,a,b);
   if(!any)return false;
  }
  return true;
 }
 void complete(U pool,int spare,U choices){
  if(spare==0){
    ++s.checked;
    if(wt(A|B|pool)<=45)++s.exact;
    if(reduce(A,B,pool)){
       #pragma omp critical
       {
        cerr<<"WITNESS "<<A<<" "<<B<<" "<<pool<<endl;
        ofstream out("witness.txt",ios::app);
        out<<A<<" "<<B<<" "<<pool<<endl;out.close();
        exit(42);
       }
    }
    return;
  }
  while(choices){
    U p=choices&-choices;choices^=p;complete(pool^p,spare-1,choices);
  }
 }
 void deep(U a,U b,U pool,int depth){
   check(depth<=37&&wt(pool)>=18);
   s.reached[depth]++;
   if(wt(pool)==18 || (depth>=6 && wt(pool)<=21) || depth==15){
     complete(pool,wt(pool)-18,pool);return;
   }
   U keep=0;
   for(U t=pool;t;t=notj(t))if(!(mate[indexOf(t)](a)&b)) keep|=t&-t;
   for(U f=freeSites(a);f;f=notj(f)){
      U q=pool&(keep|~mate[indexOf(f)](b));
      if(wt(q)>=18)deep(a^(f&-f),b,q,depth+1);
   }
   for(U f=freeSites(b);f;f=notj(f)){
      U q=pool&(keep|~mate[indexOf(f)](a));
      if(wt(q)>=18)deep(a,b^(f&-f),q,depth+1);
   }
 }
 inline void third(U a,U b,U fa,U fb,U pool,U keep,U initialA,U initialB){
   ++s.reached[2];
   for(U f=fa;f;f=notj(f)){
      U q=pool&(keep|~mate[indexOf(f)](b));
      if(wt(q)>=18){
       A=initialA;B=initialB;
       deep(a^(f&-f),b,q,3);
      }
   }
   for(U f=fb;f;f=notj(f)){
      U q=pool&(keep|~mate[indexOf(f)](a));
      if(wt(q)>=18){
       A=initialA;B=initialB;
       deep(a,b^(f&-f),q,3);
      }
   }
 }
 void run(const Ainfo& fixed,const Batch& batch){
  const U a=fixed.a,fa=fixed.fa;
  s.pairs+=batch.roots.size();
  for(auto row:batch.roots){
   const U b=row.b,fb=row.fb;
   const U u=H&~(a&b);
   // A then A or A then B. No intervening deletion from C.
   for(U m=fa;m;m=notj(m)){
     int x=indexOf(m);
     U a1=a^unit(x),pool=u&~mate[x](b);
     if(wt(pool)<18)continue;
     for(U f=fixed.after[x];f;f=notj(f)){
       int y=indexOf(f);
       U q=pool&~mate[y](b);
       // Both deletions in A, so C is still intact at step three.
       if(wt(q)>=18)third(a1^unit(y),b,fixed.after2[x][y],fb,q,0,a,b);
     }
     int ci=row.idx;
     for(U f=fb;f;f=notj(f)){
       auto v=batch.children[ci++];
       U q=pool&~mate[v.x](a1);
       if(wt(q)>=18){
        U b1=b^unit(v.x);
        third(a1,b1,fixed.after[x],v.fb1,q,~(*fixed.g1[x])(b1),a,b);
       }
     }
   }
   // B first. C may now lose points only in current gap.
   int ci=row.idx;
   for(U f=fb;f;f=notj(f)){
     auto v=batch.children[ci++]; U b1=b^unit(v.x);
     U pool=u&~mate[v.x](a);
     if(wt(pool)<18)continue;
     U exempt=~fixed.common(b1);
     for(U m=fa;m;m=notj(m)){
       int x=indexOf(m);U q=pool&(exempt|~mate[x](b1));
       if(wt(q)>=18)third(a^unit(x),b1,fixed.after[x],v.fb1,q,~(*fixed.g1[x])(b1),a,b);
     }
     int si=v.idx;
     for(U m=v.fb1;m;m=notj(m)){
       auto w=batch.seconds[si++];
       U q=pool&(exempt|~mate[w.y](a));
       if(wt(q)>=18){
         U b2=b1^unit(w.y);
         third(a,b2,fa,w.fb2,q,~fixed.common(b2),a,b);
       }
     }
   }
  }
 }
};
vector<U> expand(U b,int st){
 vector<U> sets; sets.reserve(98784);
 for(int i=0;i<7;i++)for(int j=0;j<7;j++)
 for(int k=0;k<7;k++)for(int l=0;l<7;l++){
   if((i*l-j*k)%7==0)continue;
   U m=0;
   for(U t=b;t;t=notj(t)){
      int x=indexOf(t)%7,y=indexOf(t)/7;
      m|=unit((i*x+j*y)%7+7*((k*x+l*y)%7));
   }
   for(int r=0;r<7;r++){
    U z=0;
    for(U t=m;t;t=notj(t)){
      int p=indexOf(t);z|=unit(7*(p/7)+(p%7+r)%7);
    }
    for(int v=0;v<49;v+=7)sets.push_back(((z<<v)&H)|(z>>(49-v)));
   }
 }
 check(sets.size()==98784);
 if(st>1){sort(sets.begin(),sets.end());sets.erase(unique(sets.begin(),sets.end()),sets.end());}
 check(sets.size()*st==98784);return sets;
}
int main(int argc,char**argv){
 check(argc==5);
 int lo=stoi(argv[1]),hi=stoi(argv[2]),workers=stoi(argv[3]);
 ifstream in("representatives.txt");U m;int st;
 vector<pair<U,int>> reps;
 while(in>>m>>st){check(wt(m)==18&&st>0);reps.emplace_back(m,st);}
 check(reps.size()==11863&&0<=lo&&lo<hi&&hi<=int(reps.size()));
 setup();prepareRows();buildNormalized(19);
 vector<Ainfo> fixed;
 sort(normalSets.begin(),normalSets.end());
 while(!normalSets.empty()){
  U b=normalSets.front();fixed.emplace_back(b);
  auto o=orbitOf(b);vector<U> work;
  for(U z:normalSets)if(!binary_search(o.begin(),o.end(),z))work.push_back(z);
  normalSets.swap(work);
 }
 check(fixed.size()==89);
 ofstream log(argv[4],ios::app);check(bool(log));
 double start=omp_get_wtime();int done=0; Stats all;
 #pragma omp parallel for schedule(dynamic) num_threads(workers)
 for(int i=lo;i<hi;i++){
   auto v=expand(reps[i].first,reps[i].second);
   Search s{};Batch batch;
   for(size_t t=0;t<v.size();t+=1024){
     batch.build(v,t,min(t+1024,v.size()));
     for(auto& a:fixed)s.run(a,batch);
   }
   check(s.s.pairs==v.size()*89);
   #pragma omp critical
   {
    log<<i<<" "<<reps[i].first<<" "<<s.s.pairs<<" "<<s.s.checked<<" "<<s.s.exact;
    for(int j=2;j<=15;j++)log<<" "<<s.s.reached[j];
    log<<endl;check(bool(log));
    all.join(s.s);
    ++done;
    if(done%50==0||done==hi-lo)cout<<done<<" classes, "<<all.pairs<<" pairs, "<<(omp_get_wtime()-start)<<" seconds"<<endl;
   }
 }
 cout<<"depth counts";for(int j=2;j<=15;j++)cout<<" "<<all.reached[j];
 cout<<"\ncomplete "<<all.checked<<" exact "<<all.exact<<endl;
}
