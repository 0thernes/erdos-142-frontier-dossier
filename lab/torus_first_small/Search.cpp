// SPDX-License-Identifier: Apache-2.0
// 19+18+18. No assumption about the vertical union size.
#include "Classes.hpp"
#include <omp.h>
using Vec=vector<U>;
Vec readset(string filename,size_t expected,int size) {
 ifstream f(filename,ios::binary);
 Vec v(expected);
 f.read(reinterpret_cast<char*>(v.data()),v.size()*sizeof(U));
 check(f.good()&&f.peek()==EOF);
 check(is_sorted(v.begin(),v.end())&&adjacent_find(v.begin(),v.end())==v.end());
 for(U x:v)check((x&1)&&!(x&~H)&&wt(x)==size);
 return v;
}
U removable(U a,U b,U c){
 for(U r=a;r;r&=r-1){
  int i=indexOf(r);
  if((mate[i](a)&a)==unit(i) && !(mate[i](b)&c))return unit(i);
 }
 return 0;
}
bool reduces(U a,U b,U c){
 while(a||b||c){
  if(U m=removable(a,b,c))a^=m;
  else if(U m=removable(b,a,c))b^=m;
  else if(U m=removable(c,a,b))c^=m;
  else return false;
 }
 return true;
}
struct Node{
 U b,fb;
 LUT centers;
 vector<pair<int,int>> steps;
};
struct Search{
 U B,C;
 int x;
 U rows[20]={},gaps[20]={},seeds[20]={},proj[56]={},tests=0;
 vector<Node> tree;
 int make(U b){
  for(unsigned j=0;j<tree.size();j++)if(tree[j].b==b)return int(j);
  int n=int(tree.size());
  tree.emplace_back();tree[n].b=b;tree[n].fb=freeSites(b);tree[n].centers.centers(b);
  for(U f=tree[n].fb;f;f&=f-1){
   int i=indexOf(f);
   int child=make(b^unit(i));
   tree[n].steps.emplace_back(i,child);
  }
  return n;
 }
 void finish(U a,U u,int n){
  if(!n){
   ++tests;
   if(reduces(a,B,C)){
    #pragma omp critical
    {cout<<"COUNTEREXAMPLE "<<a<<" "<<B<<" "<<C<<endl;exit(3);}
   }
   return;
  }
  while(wt(u)>=n){U h=u&-u;u^=h;finish(a|h,u&~mate[x](h),n-1);}
 }
 void project(U b,U c,U u,U fb,U fc,int depth){
  ++proj[depth];
  // u contains x and all of the original A. No pair may average to x.
  if(wt(u)==18 || depth>=12){finish(unit(x),u^unit(x),17);return;}
  U g=0;
  for(U i=u;i;i&=i-1)if(!(mate[indexOf(i)](b)&c))g|=i&-i;
  for(U f=fb;f;f&=f-1){
   U v=u&(g|~mate[indexOf(f)](c));
   if(wt(v)>=18 && wt(v)-wt(mate[x](v)&v)/2>=18){
    U d=b^(f&-f); project(d,c,v,freeSites(d),fc,depth+1);
   }
  }
  for(U f=fc;f;f&=f-1){
   U v=u&(g|~mate[indexOf(f)](b));
   if(wt(v)>=18 && wt(v)-wt(mate[x](v)&v)/2>=18){
    U d=c^(f&-f); project(b,d,v,fb,freeSites(d),depth+1);
   }
  }
 }
 void expand(const Node& node,U c,U u,U gap,int k){
  // Shift C by 2t. The gap moves by t, the pool by -2t.
  gaps[k]+=wt(gap);
  for(int t=0;t<49;t++){
   int d=plusxy(t,t);
   C=tr[d](c);
   U v=tr[negxy(d)](u)&~(B&C);
   if(wt(v)<18)continue;
   for(U j=tr[t](gap)&v;j;j&=j-1){
    x=indexOf(j);
    if(wt(v)-wt(mate[x](v)&v)/2<18)continue;
    ++seeds[k];
    project(node.b,C,v,node.fb,freeSites(C),k);
   }
  }
 }
 void walk(U c,U u,int id,int k){
  ++rows[k];
  const Node& node=tree[id];
  U gap=H^node.centers(c);
  if(gap)expand(node,c,u,gap,k);
  for(auto [i,d]:node.steps){
   U v=u&~mate[i](c);
   if(wt(v)>=18)walk(c,v,d,k+1);
  }
 }
 void run(int id,U mask,const Vec& v,size_t end){
  B=mask;make(B);
  for(size_t j=0;j<end;j++)walk(v[j],H,0,0);
  #pragma omp critical
  {
   cout<<"row "<<id<<" mask "<<B<<" nodes "<<tree.size()<<" checks "<<tests;
   for(int k=0;k<20 && rows[k];k++)cout<<" "<<rows[k]<<":"<<gaps[k]<<":"<<seeds[k];
   cout<<" |";for(int k=0;k<38;k++)cout<<" "<<proj[k];cout<<endl;
  }
 }
};
int main(int argc,char**argv){
 tables();
 auto bs=readset("large.dat",89,19);
 auto cs=readset("small.dat",23879184,18);
 int begin=argc>1?stoi(argv[1]):0,end=argc>2?stoi(argv[2]):89;
 size_t count=argc>3?stoull(argv[3]):cs.size();
 check(0<=begin&&begin<end&&end<=89&&count>0&&count<=cs.size());
 cout<<"interval "<<begin<<" "<<end<<" count "<<count<<" threads "<<omp_get_max_threads()<<endl;
 double start=omp_get_wtime();
 #pragma omp parallel for schedule(dynamic,1)
 for(int i=begin;i<end;i++){Search t;t.run(i,bs[i],cs,count);}
 cout<<"finished interval "<<begin<<" "<<end<<" count "<<count<<" elapsed "<<omp_get_wtime()-start<<endl;
}
