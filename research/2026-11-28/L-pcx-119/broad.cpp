#include <algorithm>
#include <array>
#include <bit>
#include <cstdint>
#include <fstream>
#include <iostream>
#include <unordered_map>
#include <vector>
using namespace std;using U=uint64_t;
struct Row{U c,m;int ax,inc,seed;};
using Basis=array<uint16_t,13>;
struct H {size_t operator()(const Basis& b)const{U h=1;for(auto q:b)h=(h^q)*0x9e3779b185ebca87ULL;return h;}};
void insert(Basis&b,int x){for(int i=12;i>=0;i--)if(x>>i&1){if(b[i])x^=b[i];else{for(int j=i-1;j>=0;j--)if(x>>j&1)x^=b[j];b[i]=x;for(int j=i+1;j<13;j++)if(b[j]>>i&1)b[j]^=x;return;}}}
using Edge=array<int,3>;
int main(int ac,char**av){string tag=av[2];ifstream f(av[1]);int n,t;f>>n>>t;vector<int> forms(t);for(auto&v:forms)f>>v;vector<Row> p(n);vector<Basis> basis(n);unordered_map<Basis,vector<int>,H> src;
unordered_map<U,int> ids;vector<int> axs,base;int goal=-1;for(int i=0;i<n;i++){auto&[c,m,a,d,s]=p[i];f>>c>>m>>a>>d>>s;ids[c]=i;if(a)axs.push_back(i);if(d)base.push_back(i);if(!c)goal=i;for(U z=c;z;z&=z-1){int j=countr_zero(z);int k=forms[j/2]|((1^j%2)<<12);insert(basis[i],k);}if(s)src[basis[i]].push_back(i);}
vector<Edge> es;es.reserve(3000000);vector<char> usable(n);
for(int z=0;z<n;z++){auto [c,m,a,d,s]=p[z];if(a){usable[z]=true;continue;}
auto connect=[&](const Basis& b){auto it=src.find(b);if(it==src.end())return;for(int j:it->second){auto&x=p[j];if(j==z||!(x.c&~c)||(!x.ax&&x.m!=m))continue;if(popcount(x.c)>2 && popcount(x.c&c)<1)continue;es.push_back({z,j,j});usable[z]=true;}};
connect(basis[z]);vector<int> v;for(auto x:basis[z])if(x)v.push_back(x);
for(int h=1;h<(1<<(int)v.size());h++){Basis b{};int k=countr_zero((unsigned)h);for(int j=0;j<(int)v.size();j++)if(j!=k)insert(b,v[j]^(h>>j&1?v[k]:0));connect(b);}
}
long long weak=es.size();
unordered_map<U,vector<pair<int,int>>> rest;
for(int j=0;j<n;j++)if(p[j].seed||usable[j])for(U a=p[j].c;a;a&=a-1){int k=countr_zero(a);rest[p[j].c^(1ULL<<k)].push_back({j,k});}
for(int z=0;z<n;z++){auto r=p[z];if(!r.seed||r.ax)continue;for(U L=r.c;;L=(L-1)&r.c){
auto it=rest.find(L);if(it!=rest.end())for(auto [a,k]:it->second){auto&x=p[a];if(k%2 || !(r.m&~x.m)||!(r.m&x.m)||((3ULL<<(k-1*(k%2)))&r.c))continue;
U rem=r.c^L;for(U S=L;;S=(S-1)&L){U key=rem|S|(1ULL<<(k^1));auto jt=ids.find(key);if(jt!=ids.end()){int b=jt->second;auto&y=p[b];if((r.m&~y.m)&&(r.m&y.m)&&(x.seed||y.seed)&&(y.seed||usable[b]))es.push_back({z,a,b});}if(!S)break;}}
if(!L)break;}}
cerr<<"nodes "<<n<<" weak "<<weak<<" resolution "<<(es.size()-weak)<<endl;
vector<char> reach(n),use(n);for(int a:axs)reach[a]=true;bool change=true;while(change){change=false;for(auto [z,a,b]:es)if(!reach[z]&&reach[a]&&reach[b]){reach[z]=true;change=true;}}
use[goal]=true;change=true;while(change){change=false;for(auto [z,a,b]:es)if(use[z]&&reach[a]&&reach[b]){if(!use[a]){use[a]=true;change=true;}if(!use[b]){use[b]=true;change=true;}}}
vector<int> map(n),to;for(int i=0;i<n;i++)if(use[i]){map[i]=to.size();to.push_back(i);}
vector<Edge> out;for(auto [z,a,b]:es)if(use[z]&&reach[a]&&reach[b])out.push_back({map[z],map[a],map[b]});
ofstream o(tag+".dat");o<<to.size()<<" "<<out.size()<<" "<<axs.size()<<" "<<map[goal]<<" "<<base.size()<<"\n";for(int a:axs)o<<map[a]<<" ";o<<"\n";for(int a:base)o<<map[a]<<" ";o<<"\n";for(auto [z,a,b]:out)o<<z<<" "<<a<<" "<<b<<"\n";
ofstream q(tag+".ids");for(int a:to)q<<a<<"\n";cerr<<"active "<<to.size()<<" inferences "<<out.size()<<endl;
}
