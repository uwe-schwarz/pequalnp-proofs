#include <algorithm>
#include <array>
#include <bit>
#include <cstdint>
#include <cstdio>
#include <cstdlib>
#include <vector>
using namespace std;
const int E[]={9,17,18,33,34,48,65,72,80,96,129,130,132,136,144};
struct Rect{int a,b,c;};
vector<Rect> rects;array<vector<int>,15> through;int minterms[1<<15],cap=14;long long calls=0,complete=0,hard=0;
array<int,256> req;vector<int> inputs,rs;
vector<pair<int,int>> splits[256];bool solution=false;
int cnt(int m){return popcount((unsigned)m);}
void dump(){
 array<int,256> id;id.fill(-1);for(int i=0;i<8;i++)id[1<<i]=i; vector<array<int,3>> gs;auto add=[&](int a,int b,int op){gs.push_back({a,b,op});return 7+(int)gs.size();};
 for(int pc=2;pc<=8;pc++)for(auto m:inputs)if(cnt(m)==pc){
  for(auto [a,b]:splits[m])if(id[a]>=0&&id[b]>=0){id[m]=add(id[a],id[b],0);break;}
  if(id[m]<0)abort();
 }
 int out=-1;for(auto i:rs){auto r=rects[i];int v=add(id[r.a],id[r.b],1);out=out<0?v:add(out,v,0);}
 for(int x=0;x<256;x++){bool w[40];for(int i=0;i<8;i++)w[i]=(x>>i)&1;for(int i=0;i<(int)gs.size();i++){auto [a,b,o]=gs[i];w[8+i]=o?(w[a]&&w[b]):(w[a]||w[b]);}bool f=false;for(int e:E)f|=(e&x)==e;if(f!=w[out])abort();}
 printf("FOUND %zu gates\n",gs.size());for(auto [a,b,o]:gs)printf("%d %d %d\n",a,b,o);fflush(stdout);solution=true;
}
bool available(int m){return cnt(m)==1||req[m]>0;}
bool assemble(int budget){
 if((int)inputs.size()>budget)return false;
 int target=0,score=1000;
 for(auto m:inputs){bool good=false;int num=0;
  for(auto [a,b]:splits[m]){int extra=!available(a)+!available(b);if(!extra){good=true;break;}if((int)inputs.size()+extra<=budget)num++;}
  if(!good&&num<score){target=m;score=num;}
 }
 if(!target){dump();return true;}
 if(!score)return false;
 for(auto [a,b]:splits[target]){
  int old=inputs.size();for(int t:{a,b})if(!available(t)){inputs.push_back(t);req[t]++;}
  if(assemble(budget))return true;
  while((int)inputs.size()>old){--req[inputs.back()];inputs.pop_back();}
 }
 return false;
}
void search(int todo, array<bool,180> banned){
 calls++;if(2*((int)rs.size()+minterms[todo])-1+(int)inputs.size()>cap)return;
 if(!todo){complete++;assemble(cap-(int)rs.size()*2+1);return;}
 int pivot=countr_zero((unsigned)todo),score=10000;
 for(int z=todo;z;z&=z-1){int e=countr_zero((unsigned)z),n=0;for(int i:through[e])if(!banned[i])n++;if(n<score){score=n;pivot=e;}}
 for(int j:through[pivot])if(!banned[j]){
  auto r=rects[j];int old=inputs.size();for(int m:{r.a,r.b})if(cnt(m)>1&&!req[m]){req[m]++;inputs.push_back(m);}
  rs.push_back(j);search(todo&~r.c,banned);if(solution)return;rs.pop_back();while((int)inputs.size()>old){--req[inputs.back()];inputs.pop_back();}banned[j]=true;
 }
}
int main(int argc,char**argv){if(argc>1)cap=atoi(argv[1]);
 int lookup[256]={};for(int i=0;i<15;i++)lookup[E[i]]=1<<i;
 for(int m=1;m<256;m++)for(int a=(m-1)&m;a;a=(a-1)&m)for(int b=(m-1)&m;b>a;b=(b-1)&m)if((a|b)==m)splits[m].push_back({a,b});
 for(int a=1;a<256;a++)for(int b=a+1;b<256;b++)if(!(a&b)){
  bool good=true;int covered=0;for(int x=a;x;x&=x-1)for(int y=b;y;y&=y-1){int e=lookup[(x&-x)|(y&-y)];good=good&&e;covered|=e;}
  if(good)rects.push_back({a,b,covered});
 }
 sort(rects.begin(),rects.end(),[](auto x,auto y){return cnt(x.c)>cnt(y.c);});
 for(int j=0;j<(int)rects.size();j++)for(int m=rects[j].c;m;m&=m-1)through[countr_zero((unsigned)m)].push_back(j);
 for(int m=1;m<(1<<15);m++){int best=20;for(int i:through[countr_zero((unsigned)m)])best=min(best,minterms[m&~rects[i].c]+1);minterms[m]=best;}
 search(32767,{});printf("cap %d complete %lld visited %lld solved %d\n",cap,complete,calls,solution);}
