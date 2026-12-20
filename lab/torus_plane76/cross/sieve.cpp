// SPDX-License-Identifier: Apache-2.0
#include <algorithm>
#include <array>
#include <bit>
#include <cstdlib>
#include <cstdint>
#include <string>
#include <iostream>
#include <map>
#include <set>
#include <vector>
#include <numeric>
using namespace std;
// A mask uses bit 9*x + 3*y + z for (x,y,z) in F_3^3.
using M=uint32_t;
const M full=(1u<<27)-1;
int add[27][27], neg[27];
M perm[27][3][512];
int id(int x,int y,int z){return (x%3)*9+(y%3)*3+(z%3);}
void init(){
  for (int i=0;i<27;i++) for(int j=0;j<27;j++) add[i][j]=id(i/9+j/9,i/3+j/3,i+j);
  for(int i=0;i<27;i++) neg[i]=add[i][i];
  for(int t=0;t<27;t++) for(int k=0;k<3;k++) for(M u=0;u<512;u++){
   M out=0; for(M v=u;v;v&=v-1) out|=1u<<add[t][neg[9*k+countr_zero(v)]];
   perm[t][k][u]=out;
  }
}
// reflect(m,t) = t - m and cover(m,n,t) = t - m - n.
M reflect(M m,int t){return perm[t][0][m&511]|perm[t][1][m>>9&511]|perm[t][2][m>>18];}
M shift(M m,int t){return reflect(reflect(m,0),t);}
M canon(M m){M out=m; for(int t=1;t<27;t++) out=min(out,shift(m,t));return out;}
M cover(M m,M n,int t){
  M out=0; while(m){int i=countr_zero(m); m&=m-1;out|=reflect(n,add[t][neg[i]]);}
  return out;
}
vector<M> nine,eight;
// Increasing-point cap search. Adding b forbids -b-u for every previously selected u.
void dfs(M m, M allowed,int size){
  if(size==8)eight.push_back(m);
  if(size==9)nine.push_back(m);
  while(size+popcount(allowed)>=8 && allowed){
    M b=allowed&-allowed; allowed-=b;
    dfs(m|b,allowed&~reflect(m,neg[countr_zero(b)]),size+1);
  }
}
// In normalized line coordinates, the three target sums are d,-d,0.
bool peel(M a,M b,M c,int d){
  for(;;){
    M x=a & cover(b,c,d),y=b & cover(a,c,neg[d]),z=c & cover(a,b,0);
    if(!x||!y||!z)return true;
    if(a==x&&b==y&&c==z)return false;
    a=x;b=y;c=z;
  }
}
struct Entry{M a,b,c;};
// Invertible linear transport sending (0,0,1) to d in {1,3,4,5}.
M trans(M m,int d){
  M out=0;
  for(;m;m&=m-1){int t=countr_zero(m);int u=d==3?id(t/9,0,t/3):id(t/9,t/3,0);for(int i=t%3;i;i--)u=add[u][d];out|=1u<<u;}
  return out;
}

int align(M from,M to){
  for(int i=0;i<27;i++)if(shift(from,i)==to)return i;
  cout<<"Alignment failure "<<from<<" "<<to<<endl; exit(20);
}
using Grid=array<M,9>;
// For the pair of endpoints in fibres i,j, use the inverse of 2 mod 9 on low digits.
Grid core; bool survives(Grid g){
 for(;;){
  Grid q{};
  for(int i=0;i<9;i++) if(g[i]) for(int j=i+1;j<9;j++)if(g[j]){
    int y=(5*(i/3+j/3))%9,z=(5*(i%3+j%3))%9;
    int k=y%3*3+z%3;
    if(g[k])q[k]|=cover(g[i],g[j],3*(y/3)+z/3)&g[k];
  }
  if(q==Grid{})return false;
  if(q==g){core=q;return true;}
  g=q;
 }
}
void require(bool ok,const char* what){
  if(!ok){cerr<<"FAIL: "<<what<<"\n"; exit(1);}
}
int main(int argc,char** argv){
 const bool direct=argc==2 && string(argv[1])=="--direct";
 require(argc==1 || direct,"usage: plane [--direct]");
 init();dfs(0,full,0);
 require(nine.size()==2106 && eight.size()==63180,"caps");
 // Check the accelerated midpoint formula on every pair of distinct fibres
 // and all choices of their two points against the original group coordinates.
 for(int i=0;i<9;i++)for(int j=i+1;j<9;j++)
 for(int p=0;p<27;p++)for(int q=0;q<27;q++){
  int y=5*(i/3+j/3)%9,z=5*(i%3+j%3)%9;
  int Y=5*(i/3+j/3+3*(p/3%3+q/3%3))%9;
  int Z=5*(i%3+j%3+3*(p%3+q%3))%9;
  int Q=id(2*(p/9+q/9),Y/3,Z/3);
  require(y%3==Y%3 && z%3==Z%3 &&
          cover(1u<<p,1u<<q,3*(y/3)+z/3)==(1u<<Q),"midpoint");
 }
 cout<<"nine="<<nine.size()<<" eight="<<eight.size()<<endl;
 vector<M> forms;for(M m:nine)if(m==canon(m))forms.push_back(m);
 vector<Entry> entries;map<M,int> centres;
 set<pair<M,M>> pairs;
 // Fix the third basis vector and try every image of the first two.
 using Perm=array<int,27>;
 vector<Perm> group;
 for(int i=0;i<27;i++)for(int j=0;j<27;j++){
  Perm p{};M covered=0;
  for(int v=0;v<27;v++){
   int u=v%3;
   for(int k=v/9;k;k--)u=add[u][i];
   for(int k=v/3%3;k;k--)u=add[u][j];
   p[v]=u;covered|=1u<<u;
  }
  if(covered==full)group.push_back(p);
 }
 auto act=[](const Perm &p,M m){
  M out=0;for(;m;m&=m-1)out|=1u<<p[countr_zero(m)];return out;
 };
 require(group.size()==432 && forms.size()==78,"group and forms");
 if(direct){
  Perm identity{};
  iota(identity.begin(),identity.end(),0);
  group={identity};
 }
 // Applying one invertible map per destination pair suffices. The completion
 // map on 8-caps is a bijection, including the compensating translation.
 set<pair<M,M>> done;
 int reps=0;
 for(M a:forms){
  for(M b:forms){
   if(done.count({a,b})) continue;
   reps++;
   vector<M> cs;
   for(M c:eight)if(peel(a,b,c,1))cs.push_back(c);
   for(auto &p:group){
    M u=act(p,a),v=act(p,b),A=canon(u),B=canon(v);
    if(!done.insert({A,B}).second)continue;
    int t=neg[add[align(u,A)][align(v,B)]];
    for(M c:cs){
     M C=shift(act(p,c),t);
     if(!peel(A,B,C,1)){cout<<"Invalid transport"<<endl;return 6;}
     entries.push_back({A,B,C});centres[canon(C)]++;pairs.insert({A,B});
    }
   }
  }
 }
 cout<<"pair_reps="<<reps<<" covered="<<done.size()<<" forms="<<forms.size()<<endl;
 cout<<"extendible_pairs="<<pairs.size()<<" lines="<<entries.size()<<" centre_classes="<<centres.size()<<endl;
 require(done.size()==6084 && reps==(direct?6084:24) && pairs.size()==2268 &&
         entries.size()==32616 && centres.size()==1962,"line catalogue");
 // Each diagonal is stored with a common canonical translate of the centre.
 map<M,vector<pair<M,M>>> diag[2];
 set<pair<M,M>> side[2];
 for(auto [a,b,c]:entries){
  for(int i:{0,1}){
   int d=4+i;
   M A=trans(a,d),B=trans(b,d),C=shift(trans(c,d),4);
   M C0=canon(C); int t=align(C,C0);
   // Put both the leading corner and the common centre at their canonical translates.
   M anchor=canon(A);
   int u=align(A,anchor);
   diag[i][C0].emplace_back(anchor,shift(B,neg[add[t][u]]));
   d=i?3:1;
   A=trans(a,d);B=trans(b,d);C=shift(trans(c,d),d);
   M A0=canon(A),B0=canon(B);
   require(!survives(i ? Grid{A,0,0,B,0,0,C,0,0} : Grid{A,B,C,0,0,0,0,0,0}),"side transport");
   side[i].insert({A0,B0});
  }
 }
 // The third cap on each side may translate independently of its two endpoints.
 auto lookup=[&](M a,M b,int di){
  return side[di].count({canon(a),canon(b)})!=0;
 };
 long long joint=0;int ct=0;long long count[16]={};
 for(auto &[c,v]:diag[0]) if(diag[1].count(c)){
  ct++; joint+=(long long)v.size()*diag[1][c].size();
  for(auto [a,b]:v) for(auto [p,q]:diag[1][c]){
   Grid g{a,p,0,q,b,0,0,0,c};
   if(survives({a,0,0,0,b,0,0,0,c})||survives({0,p,0,q,0,0,0,0,c})){cout<<"BUG "<<a<<" "<<b<<" "<<p<<" "<<q<<" "<<c<<endl;return 2;}

   auto v2=lookup(a,p,0),v6=lookup(a,q,1),v5=lookup(q,b,0),v7=lookup(p,b,1);
   if(v2&&v6&&v5&&v7){
    if(!survives(g))return 10;
    cout<<"C "<<a<<" "<<p<<" "<<q<<" "<<b<<" "<<c<<" "<<core[0]<<" "<<core[1]<<" "<<core[3]<<" "<<core[4]<<" "<<core[8]<<"\n";
   }
   ++count[v2+2*v6+4*v5+8*v7];
  }
 }
 cout<<"shared="<<ct<<" joint="<<joint<<endl;
 long long passed=accumulate(count,count+16,0LL);
 cout<<"pairs_before_cross_test="<<passed<<"\nside_mask_histogram=";
 for(int i=0;i<16;i++)cout<<(i?",":"")<<count[i];
 cout<<"\nall_four_sides="<<count[15]<<endl;
 require(ct==1647 && joint==420138 && passed==420138 && count[15]==6732,"side-first join");
 return 0; }
