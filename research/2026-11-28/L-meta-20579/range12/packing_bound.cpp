#include <algorithm>
#include <array>
#include <bit>
#include <chrono>
#include <cmath>
#include <cstdio>
#include <cstdint>
#include <fstream>
#include <numeric>
#include <random>
#include <vector>
using namespace std;using U=uint64_t;using V=uint32_t;
U words[32];mt19937 gen;int roll(int n){return gen()%n;}
struct Choice{V mask;vector<int> order;};
vector<int> arms[64];
int score(array<int,64> const&o,array<V,64>*certificate=nullptr){
 U less=0;int ans=0;
 for(int h:o){
  U avail[32];int ids[32];int m=0;
  for(int j:arms[h])if(words[j]&less){avail[m]=words[j]&less;ids[m++]=j;}
  int best=0;V id=0;
  auto rec=[&](auto&& self,int i,U seen,int sz,V mask)->void{
    if(sz+m-i<=best)return;
    if(i==m){best=sz;id=mask;return;}
    if(!(seen&avail[i]))self(self,i+1,seen|avail[i],sz+1,mask|(V(1)<<ids[i]));
    self(self,i+1,seen,sz,mask);
  };rec(rec,0,0,0,0);ans+=best;less|=U(1)<<h;if(certificate)(*certificate)[h]=id;
 }
 return ans;
}
int main(int argc,char**argv){
 for(int i=0;i<32;i++)if(scanf("%lu",&words[i])!=1)return 1;
 for(int i=0;i<32;i++)for(int j=0;j<64;j++)if((words[i]>>j)&1)arms[j].push_back(i);
 gen.seed(atoi(argv[1]));int secs=atoi(argv[2]);auto start=chrono::steady_clock::now();int best=0;
 array<int,64> champ{},cur{};iota(cur.begin(),cur.end(),0);int val=score(cur),k=0;
 while(chrono::duration<double>(chrono::steady_clock::now()-start).count()<secs){
  if(k%2000==0){if(k&&roll(3))cur=champ;else shuffle(cur.begin(),cur.end(),gen);val=score(cur);}
  auto tri=cur;int a=roll(64),b=roll(64);
  if(roll(2))swap(tri[a],tri[b]);else {if(a>b)swap(a,b);rotate(tri.begin()+a,tri.begin()+b,tri.begin()+b+1);}
  int t=score(tri);
  if(t>best){best=t;champ=tri;array<V,64> cert;score(champ,&cert);ofstream out(argv[3]);for(int h:champ)out<<h<<' '<<cert[h]<<'\n';printf("%d score %d\n",k,best);fflush(stdout);}
  double temp=.09+1.2*(2000-k%2000)/2000.;
  if(t>=val||gen()/4294967296.<exp((t-val)/temp)){val=t;cur=tri;}k++;
 }
 printf("orders %d certified %d\n",k,best);
}
