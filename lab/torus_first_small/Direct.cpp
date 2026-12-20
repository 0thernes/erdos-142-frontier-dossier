// SPDX-License-Identifier: Apache-2.0
// Alternative proof after the same enumeration. Enumerate the actual
// deletions of the third fibre, with no projection or final rank calculation.
#include "Classes.hpp"
#include <omp.h>
using namespace std;
U two[49][49],halfset[49][49];
void init(){
 for(int i=0;i<49;i++)for(int j=0;j<49;j++){
   int y=(14+2*(i/7)-j/7)%7,z=(14+2*(i%7)-j%7)%7;
   two[i][j]=unit(7*y+z);
   halfset[i][j]=unit(7*((4*(i/7+j/7))%7)+(4*(i%7+j%7))%7);
 }
}
U mask(U a,int i){U r=0;while(a){r|=two[i][indexOf(a)];a&=a-1;}return r;}
U shift(U a,int i){
 U r=0;
 for(int j=0;j<7;j++){
   U t=(a>>(7*j))&127;
   int k=i%7;
   r|=(((t<<k)|(t>>(7-k)))&127)<<(7*((j+i/7)%7));
 }
 return r;
}
U inside(U a){
 U out=a;
 for(U s=a;s;s&=s-1)
  for(U t=s&(s-1);t;t&=t-1)out&=~halfset[indexOf(s)][indexOf(t)];
 return out;
}
struct Tail{
 U counts[56]={},start[20]={},ent[20]={};
 U big;
 // a is already deleted, U contains only candidates for future A points.
 void rec(U a,U b,U c,U pool,int rem,U fb,U fc,int depth){
   ++counts[depth];
   if(depth==55){
     #pragma omp critical
     {cout<<"ORDER EXISTS "<<big<<" "<<a<<endl;exit(4);}
   }
   check(rem+wt(b)+wt(c)==55-depth&&wt(a)+rem==18);
   if(rem)for(U t=pool;t;t&=t-1){
     int i=indexOf(t);
     if(mask(b,i)&c)continue;
     U v=pool^unit(i);
     for(U j=a;j;j&=j-1)v&=~two[indexOf(j)][i];
     if(wt(v)-wt(mask(v,i)&v)/2<rem-1)continue;
     rec(a|unit(i),b,c,v,rem-1,fb,fc,depth+1);
   }
   for(U t=fb;t;t&=t-1){
     int i=indexOf(t);
     U v=pool&~mask(c,i);
     if(wt(v)<rem)continue;
     U w=b^unit(i);
     rec(a,w,c,v,rem,inside(w),fc,depth+1);
   }
   for(U t=fc;t;t&=t-1){
     int i=indexOf(t);
     U v=pool&~mask(b,i);
     if(wt(v)<rem)continue;
     U w=c^unit(i);
     rec(a,b,w,v,rem,fb,inside(w),depth+1);
   }
 }
 void seed(U b,U c,U u,int level){
   for(int t=0;t<49;t++){
     U actual=shift(c,t);
     U v=shift(u,negxy(t))&~(big&actual);
     if(wt(v)<18)continue;
     for(U p=v;p;p&=p-1){
       int i=indexOf(p);
       if((mask(b,i)&actual) || wt(v)-wt(mask(v,i)&v)/2<18)continue;
       ++start[level];
       rec(unit(i),b,actual,v^unit(i),17,inside(b),inside(actual),level+1);
     }
   }
 }
 // Scan all translation representatives in each admissible first prefix.
 void visit(U b, const vector<pair<U,U>>& candidates,int level){
   ent[level]+=candidates.size();
   U f=inside(b);
   LUT misses,block;U temp[49]={};
   for(int i=0;i<49;i++)for(U t=b;t;t&=t-1)temp[i]|=halfset[i][indexOf(t)];
   misses.set(temp);
   for(auto [c,u]:candidates)if(misses(c)!=H)seed(b,c,u,level);
   for(;f;f&=f-1){
     int i=indexOf(f);block.set(two[i]);
     vector<pair<U,U>> sub;
     for(auto [c,u]:candidates){
       U v=u&~block(c);
       if(wt(v)>=18)sub.emplace_back(c,v);
     }
     if(!sub.empty())visit(b^unit(i),sub,level+1);
   }
 }
};
int main(int argc,char**argv){
 init();
 vector<U> bs(89),cs(23879184);
 for(auto v:{&bs,&cs}){
   ifstream f(v==&bs?"large.dat":"small.dat",ios::binary);
   f.read((char*)v->data(),v->size()*8);
   check(f.good()&&f.peek()==EOF);
 }
 int limit=argc>1?stoi(argv[1]):89;
 check(limit<=89 && limit>0);
 // Chunking bounds live memory.
 #pragma omp parallel for schedule(dynamic,1)
 for(int j=0;j<limit;j++){
   Tail t;t.big=bs[j];
   for(size_t lo=0;lo<cs.size();lo+=32768){
     vector<pair<U,U>> v;
     for(size_t h=lo;h<min(cs.size(),lo+32768);h++)v.emplace_back(cs[h],H);
     t.visit(t.big,v,0);
   }
   #pragma omp critical
   {
    cout<<"case "<<j;
    for(int k=0;k<20;k++)cout<<" "<<t.ent[k]<<":"<<t.start[k];
    cout<<" |";
    for(int k=0;k<56;k++)cout<<" "<<t.counts[k];
    cout<<endl;
   }
 }
 cout<<"DONE "<<limit<<endl;
}
