// SPDX-License-Identifier: Apache-2.0
#include "Enumerate.hpp"
#include <string>
#include <fstream>
#include <numeric>
#include <array>
LUT tr[49];
int plusxy(int a,int b){return ((a%7+b%7)%7)+7*((a/7+b/7)%7);}
int negxy(int a){return (7-a%7)%7+7*((7-a/7)%7);}
void tables(){
 setup();
 for(int a=0;a<49;a++){
    U v[49]={};
    for(int i=0;i<49;i++)v[i]=unit(plusxy(a,i));
    tr[a].set(v);
 }
}
// Every translation class has a representative with 0 present.
// Minimize among those 18 or 19 translates.
U canonical(U c){
 check(c&1);
 U best=c;
 for(U i=c-1;i;i&=i-1)best=min(best,tr[negxy(indexOf(i))](c));
 return best;
}
vector<U> classes(int n){
 normalSets.clear();buildNormalized(n);
 if(n==18)check(normalSets.size()==913395);
 vector<U> v;v.reserve(normalSets.size()*42);
 for(int d=1;d<49;d++){
    int e=d%7?7:1;
    U bits[49]={};U cover=0;
    for(int y=0;y<7;y++)for(int x=0;x<7;x++){
       int h=((d%7*x+e%7*y)%7)+7*((d/7*x+e/7*y)%7);
       bits[7*y+x]=unit(h);
       cover|=unit(h);
    }
    check(cover==H);LUT transform;transform.set(bits);
    for(U z:normalSets)v.push_back(canonical(transform(z)));
 }
 sort(v.begin(),v.end());
 v.erase(unique(v.begin(),v.end()),v.end());
 cout<<"translation classes "<<n<<" "<<v.size()<<" sets "<<v.size()*49<<endl;
 if(n==19)check(v.size()*49==8742384);
 return v;
}
vector<U> representatives(const vector<U>& v){
 vector<U> reps;
 vector<bool> marked(v.size());
 for(size_t j=0;j<v.size();j++)if(!marked[j]){
  U b=v[j];reps.push_back(b);
  for(int d=1;d<49;d++)for(int e=1;e<49;e++){
   if((d%7*(e/7)-d/7*(e%7))%7==0)continue;
   U w=0;
   for(U i=b;i;i&=i-1){
    int a=indexOf(i),x=a%7,y=a/7;
    w|=unit(((d%7*x+e%7*y)%7)+7*((d/7*x+e/7*y)%7));
   }
   U z=canonical(w);auto it=lower_bound(v.begin(),v.end(),z);
   check(it!=v.end() && *it==z);marked[it-v.begin()]=true;
  }
 }
 check(reps.size()==89);return reps;
}
#ifdef GENERATE
int main(){
 tables();prepareRows();buildNormalized(20);
 auto b=representatives(classes(19));
 auto c=classes(18);
 for(auto& v:{&b,&c}){
  ofstream f(v==&b?"large.dat":"small.dat",ios::binary);
  f.write(reinterpret_cast<const char*>(v->data()),v->size()*sizeof(U));
  check(f.good());
 }
}
#endif
