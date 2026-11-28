#include <algorithm>
#include <array>
#include <bit>
#include <cstdint>
#include <cstdio>
#include <cstdlib>
#include <unordered_map>
#include <vector>
using namespace std;using U=uint64_t;
struct Node{U sig; int a,b,op;};
int main(int argc,char**argv){int limit=atoi(argv[1]);unordered_map<U,int> ids;vector<Node> data;vector<vector<int>> levels(limit+1);
 for(int i=0;i<6;i++){U t=0;for(int j=0;j<64;j++)if(j>>i&1)t|=1ull<<j;levels[0].push_back(i);data.push_back({t,i,-1,-1});ids[t]=i;}
 for(int k=1;k<=limit;k++){
  for(int j=0;j*2<k;j++)for(int a:levels[j])for(int b:levels[k-1-j]){
   if(2*j+1==k&&a>=b)continue;for(int o=0;o<2;o++){U t=o?(data[a].sig&data[b].sig):(data[a].sig|data[b].sig);
   if(!ids.count(t)){int id=data.size();ids[t]=id;levels[k].push_back(id);data.push_back({t,a,b,o});}}
  }
  fprintf(stderr,"level %d %zu\n",k,levels[k].size());
 }
 int id,k,n;int extra=atoi(argv[2]),total=0;
 while(scanf("%d%d%d",&id,&k,&n)==3){int cols[6],l[8]={},r[8]={};for(int i=0;i<6;i++){if(scanf("%d",cols+i)!=1)return 3;for(int j=0;j<8;j++){if(cols[i]>>j&1)l[j]|=1<<i;if(cols[i]>>(j+8)&1)r[j]|=1<<i;}}
  U P=0,N=0;for(int i=0;i<8;i++)for(int j=0;j<8;j++)(i==j?N:P)|=1ull<<(l[i]|r[j]);
  int cap=k+extra;for(int a=0;a<=cap&&a<=limit;a++)for(int v:levels[a]){
   if((data[v].sig&P)!=P||(data[v].sig&N))continue;
   auto show=[&](auto&&show,int t)->void{auto q=data[t];if(q.op<0){printf(" %d",q.a);return;}printf(" %c",q.op?'A':'O');show(show,q.a);show(show,q.b);};
   printf("FOUND id %d limit %d gates %d cols",id,k,a);for(int j:cols)printf(" %d",j);printf(" formula");show(show,v);puts("");fflush(stdout);total++;goto end;
  }
  end:;
 } fprintf(stderr,"matches %d\n",total);
}
