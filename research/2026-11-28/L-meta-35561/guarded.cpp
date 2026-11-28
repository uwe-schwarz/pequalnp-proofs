#include <algorithm>
#include <array>
#include <bitset>
#include <cstdint>
#include <iostream>
#include <map>
#include <vector>
using namespace std;
constexpr int N=1<<15;
const int edges[15]={9,17,18,33,34,48,65,72,80,96,129,130,132,136,144};
struct Shape{int a,b,weight,good;uint32_t bad;};
struct Signal{bitset<256> value;int cost;string name;};
int main(){
 int on[256]={};for(int x=0;x<256;x++)for(int i=0;i<15;i++)if((x&edges[i])==edges[i])on[x]|=1<<i;
 vector<int> holes;for(int i=0;i<8;i++)for(int j=0;j<i;j++){int e=(1<<i)|(1<<j);if(!on[e])holes.push_back(e);}
 vector<Shape> rect;
 for(int a=1;a<256;a++)for(int b=a+1;b<256;b++)if(!(a&b)){
  int cov=0;uint32_t bad=0;
  for(int i=0;i<15;i++)if(a&edges[i] && b&edges[i])cov|=1<<i;
  if(!cov)continue;
  for(int i=0;i<(int)holes.size();i++)if(a&holes[i] && b&holes[i])bad|=1<<i;
  rect.push_back({a,b,__builtin_popcount(unsigned(a|b)),cov,bad});
 }
 vector<Signal> h;for(int i=0;i<8;i++){bitset<256> v;for(int x=0;x<256;x++)v[x]=x>>i&1;h.push_back({v,0,to_string(i)});}
 map<string,int> sig;for(int i=0;i<8;i++)sig[h[i].value.to_string()]=i;
 for(int cost=1;cost<=3;cost++){
  int n=h.size();for(int i=0;i<n;i++)for(int j=0;j<i;j++)if(h[i].cost+h[j].cost+1==cost)for(int op=0;op<2;op++){
   auto f=op?h[i].value|h[j].value:h[i].value&h[j].value;auto key=f.to_string();if(sig.count(key))continue;
   sig[key]=h.size();h.push_back({f,cost,"("+h[i].name+(op?"|":"&")+h[j].name+")"});
  }
 }
 array<int,N> dp;dp.fill(88);dp[0]=0;
 for(int m=0;m<N;m++)if(dp[m]!=88)for(auto &r:rect)if(!r.bad)dp[m|r.good]=min(dp[m|r.good],dp[m]+r.weight);
 map<uint32_t,vector<unsigned char>> cache;int best=999;string winner;long long counted=0;
 for(auto &s:h){
  uint32_t bad=0;for(int i=0;i<(int)holes.size();i++)if(s.value[holes[i]])bad|=1<<i;
  if(!bad)continue;
  if(!cache.count(bad)){
   vector<pair<int,int>> by[15];array<unsigned char,N> cheapest;cheapest.fill(88);
   for(auto &r:rect)if(!(r.bad&~bad))cheapest[r.good]=min<int>(cheapest[r.good],r.weight);
   for(int m=1;m<N;m++)if(cheapest[m]!=88)for(int i=0;i<15;i++)if(m>>i&1)by[i].push_back({m,cheapest[m]});
   vector<unsigned char> costs(N,88);costs[0]=0;
   for(int m=1;m<N;m++)for(auto [e,w]:by[__builtin_ctz(unsigned(m))])costs[m]=min<int>(costs[m],costs[m&~e]+w);
   cache.emplace(bad,move(costs));
  }
  auto &d=cache[bad];vector<int> essential;
  int forced=0;for(int i=0;i<15;i++)if(s.value[edges[i]])forced|=1<<i;
  for(int x=0;x<256;x++)if(s.value[x] && on[x] && !(on[x]&forced)){
   bool minimal=true;for(auto c:essential)if((c&on[x])==c){minimal=false;break;}
   if(minimal)essential.push_back(on[x]);
  }
  int free=(N-1)^forced;for(int part=free; ;part=(part-1)&free){
   int a=part|forced,b=(N-1)^a;
   if(a && b && all_of(essential.begin(),essential.end(),[a](int c){return c&a;})){
    counted++;int total=dp[a]+d[b]+s.cost+1;
    if(total<best){best=total;winner=s.name;cout<<"gates "<<best<<" guard "<<s.name<<" A "<<a<<" B "<<b<<endl;}
   }
   if(!part)break;
  }
 }
 cout<<"targets "<<h.size()<<" augmented graphs "<<cache.size()<<" valid partitions "<<counted<<" best "<<best<<" guard "<<winner<<endl;
}
