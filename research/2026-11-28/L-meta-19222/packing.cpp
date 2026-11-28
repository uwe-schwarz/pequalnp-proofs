#include <algorithm>
#include <array>
#include <bit>
#include <cstdint>
#include <fstream>
#include <iostream>
#include <map>
#include <set>
#include <vector>
using namespace std;
using U=unsigned;
using Temp=array<int,8>;
using Shape=array<int,10>; // loop counts on diagonal, ordinary multiplicities off-diagonal
vector<Temp> tm;vector<pair<int,int>> key;set<Shape> shapes;
void enumerate(int k,Shape &s,array<int,4> rem){
 if(k==10){if(rem!=array<int,4>{})return;array<int,4> pp{0,1,2,3};Shape low=s;
 do{Shape tr{};for(int j=0;j<10;j++){auto [u,v]=key[j];int x=pp[u],y=pp[v];if(x>y)swap(x,y);tr[find(key.begin(),key.end(),pair{x,y})-key.begin()]=s[j];}low=min(low,tr);}while(next_permutation(pp.begin(),pp.end()));shapes.insert(low);return;}
 auto [u,v]=key[k];int maxn=u==v?rem[u]/2:min(rem[u],rem[v]);
 for(int t=0;t<=maxn;t++){s[k]=t;auto b=rem;b[u]-=t;b[v]-=t;enumerate(k+1,s,b);}
}
struct Choice{array<int,8> all{};vector<int> need;int t;};
int best=40;long long tested=0;Shape cur;array<Choice,4> choose;vector<Choice> opts[4];
int pairCover(const vector<int>& trip,int i,vector<int>& pairs,int lim){
 while(i<(int)trip.size()&&any_of(pairs.begin(),pairs.end(),[&](int p){return (p&trip[i])==p;}))i++;
 if(i==(int)trip.size())return 0;if(lim==0)return 100;
 int v=trip[i],best=100;
 for(int a=v;a;a&=a-1){int p=v^(1<<countr_zero((U)a));pairs.push_back(p);best=min(best,1+pairCover(trip,i+1,pairs,lim-1));pairs.pop_back();}
 return best;
}
void dfs(int i,const vector<int>&set){
 if((int)set.size()>=best)return;
 if(i<4){for(auto &opt:opts[i]){vector<int> n=set;for(auto v:opt.need)if(find(n.begin(),n.end(),v)==n.end())n.push_back(v);choose[i]=opt;dfs(i+1,n);}return;}
 tested++;vector<int> pairs,trip;for(int v:set)(popcount((U)v)==2?pairs:trip).push_back(v);
 int extras=pairCover(trip,0,pairs,best-set.size()-1),total=set.size()+extras;
 if(total<best){best=total;cerr<<"transposed "<<best<<" total "<<best+31<<" shape";for(int t:cur)cerr<<" "<<t;cerr<<endl;
 ofstream out("packing-"+to_string(best+31)+".txt");for(int t:cur)out<<t<<" ";out<<"\n";for(auto&c:choose){for(int v:c.all)out<<v<<" ";out<<"\n";}}
}
int main(){ifstream f("templates.dat");Temp t;while(f>>t[0]){for(int i=1;i<8;i++)f>>t[i];tm.push_back(t);}for(int i=0;i<4;i++)for(int j=i;j<4;j++)key.push_back({i,j});
 Shape s{};enumerate(0,s,{4,4,4,4});cerr<<"shapes "<<shapes.size()<<endl;
 for(auto shape:shapes){cur=shape;array<vector<int>,4> slots;int e=0;
 for(int k=0;k<10;k++)for(int m=0;m<shape[k];m++){
 auto [a,b]=key[k];slots[a].push_back(2*e);slots[b].push_back(2*e+1);e++;}
 for(int i=0;i<4;i++){opts[i].clear();for(int z=0;z<(int)tm.size();z++){Choice c;c.t=z;bool valid=true;
 for(int j=0;j<8;j++){int v=0;for(int h=0;h<4;h++)if(tm[z][j]>>h&1)v|=1<<(slots[i][h]^(j/4));
 c.all[j]=v;if((v&(v>>1)&0x5555)!=0){valid=false;break;}if(popcount((U)v)>1)c.need.push_back(v);}
 if(valid)opts[i].push_back(c);}
 sort(opts[i].begin(),opts[i].end(),[](auto&x,auto&y){return x.need.size()<y.need.size();});}
 dfs(0,{});}
 cerr<<"final covers "<<tested<<" best "<<best+31<<endl;}
