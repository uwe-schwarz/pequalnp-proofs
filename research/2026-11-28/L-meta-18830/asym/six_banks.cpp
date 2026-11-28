#include <algorithm>
#include <array>
#include <bit>
#include <cstdint>
#include <cstdio>
#include <map>
#include <vector>
#include <set>
using namespace std;using U=uint64_t;using Pair=pair<int,int>;
array<int,8>D,L,R;array<vector<Pair>,8>choices;array<vector<Pair>,64> splits;
U raw;map<U,pair<int,array<int,6>>> kept;long long nodes=0,oriented=0,fit=0;int rowid=0;
bool seek(U need,int lim){
 if(popcount(need)>lim)return false;U avail=need|raw;vector<U> best;bool lack=false;
 for(U rest=need;rest;rest&=rest-1){int m=countr_zero(rest);set<U> ex;bool ok=false;
  for(auto[a,b]:splits[m]){U missing=((1ull<<a)|(1ull<<b))&~avail;if(!missing){ok=true;break;}
   if(popcount(need)+popcount(missing)<=lim)ex.insert(missing);}
  if(ok)continue;if(ex.empty())return false;
  if(!lack||ex.size()<best.size()){best.assign(ex.begin(),ex.end());lack=true;}
 }
 if(!lack)return true;
 for(U a:best)if(seek(need|a,lim))return true;return false;
}
void directions(int k,bool first,int cost){
 if(k<8){directions(k+1,first&&(L[k]==R[k]),cost);if(!first&&L[k]!=R[k]){swap(L[k],R[k]);directions(k+1,false,cost);swap(L[k],R[k]);}return;}
 oriented++;U all=0;for(int i=0;i<8;i++)for(int j=0;j<8;j++)if(i!=j)all|=1ull<<(L[i]|R[j]);
 U minimal=all;for(U e=all;e;e&=e-1){int m=countr_zero(e);for(int a=(m-1)&m;a;a=(a-1)&m)if(all>>a&1){minimal&=~(1ull<<m);break;}}
 auto it=kept.find(minimal);if(it!=kept.end()&&it->second.first<=cost)return;
 array<int,6>cols{};for(int j=0;j<6;j++)for(int i=0;i<8;i++){if(L[i]>>j&1)cols[j]|=1<<i;if(R[i]>>j&1)cols[j]|=1<<(8+i);}
 kept[minimal]={cost,cols};
}
void choose(int k,U need,bool asym){
 if(popcount(need)>11)return;
 if(k<8){for(auto[a,b]:choices[k]){L[k]=a;R[k]=b;choose(k+1,need|(((1ull<<a)|(1ull<<b))&~raw),asym||a!=b);}return;}
 if(!asym)return;nodes++;int cost=popcount(need);for(;cost<=11&&!seek(need,cost);cost++);if(cost<=11){fit++;directions(0,true,cost+10);}
}
int main(){for(int j=0;j<6;j++)raw|=1ull<<(1<<j);
 for(int m=1;m<64;m++)for(int a=(m-1)&m;a;a=(a-1)&m)for(int b=(m-1)&m;b>a;b=(b-1)&m)if((a|b)==m)splits[m].push_back({a,b});
 unsigned long long cnt;while(scanf("%llu",&cnt)==1){
  for(int &v:D)if(scanf("%d",&v)!=1)return 3;
  for(int i=0;i<8;i++){choices[i].clear();vector<int> ps;for(int p=D[i];p;p=(p-1)&D[i])if(all_of(D.begin(),D.end(),[&](int v){return v==D[i]||(p&v)!=p;}))ps.push_back(p);
   for(int a:ps)for(int b:ps)if(a<=b&&(a|b)==D[i])choices[i].push_back({a,b});}
  kept.clear();choose(0,0,false);
  for(auto &[m,p]:kept){printf("%d %d 6",rowid++,25-p.first);for(int v:p.second)printf(" %d",v);puts("");}
 }
 fprintf(stderr,"tested %lld cheap %lld directed %lld output %d\n",nodes,fit,oriented,rowid);}
