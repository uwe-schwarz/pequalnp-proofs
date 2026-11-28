#include <algorithm>
#include <bit>
#include <cstdint>
#include <cstdio>
#include <cstdlib>
#include <vector>
using namespace std;
using U=uint32_t;
struct Sig{int p;U z;int leaf;};
struct Expr{int src,a,b;};
struct Record{U z;int expr;};
struct Solver{
 int nP,nZ,budget,posAll;
 U negAll;
 vector<Sig> atoms;
 vector<Expr> expr;
 vector<vector<vector<Record>>> dp;
 void insert(vector<Record>&dst,U z,int src,int a,int b){
  if(!z)return;
  for(auto r:dst)if(!(z&~r.z))return;
  dst.erase(remove_if(dst.begin(),dst.end(),[&](const Record&r){return !(r.z&~z);}),dst.end());
  dst.push_back({z,(int)expr.size()});expr.push_back({src,a,b});
 }
 void show(int i){
  auto x=expr.at(i);if(x.src>=0){printf(" %d",x.src);return;}printf(x.src==-1?" OR":" AND");show(x.a);show(x.b);
 }
 int run(){
  posAll=(1<<nP)-1;negAll=(1u<<nZ)-1;
  dp.assign(budget+1,vector<vector<Record>>(posAll+1));
  for(int p=1;p<=posAll;p++)for(auto a:atoms)if(!(p&~a.p))insert(dp[1][p],a.z,a.leaf,0,0);
  for(int k=2;k<=budget;k++){
   for(int p=1;p<=posAll;p++){
    auto&dst=dp[k][p];dst=dp[k-1][p];
    if(dst.size()==1&&dst.front().z==negAll)continue;
    for(int j=1;j<=k/2;j++){
     auto &a=dp[j][p],&b=dp[k-j][p];
     for(auto r:a)for(auto s:b)insert(dst,r.z|s.z,-2,r.expr,s.expr);
    }
    if(!(dst.size()==1&&dst.front().z==negAll))
     for(int s=(p-1)&p;s;s=(s-1)&p)if(s&(p&-p)){
      for(int j=1;j<k;j++)for(auto x:dp[j][s])for(auto y:dp[k-j][p^s])insert(dst,x.z&y.z,-1,x.expr,y.expr);
     }
   }
   auto &last=dp[k][posAll];if(last.size()==1&&last[0].z==negAll){printf("FOUND formula %d gates:",k-1);show(last[0].expr);puts("");return k-1;}
  }
  return 100;
 }
};
int main(){int id,k,n;
 while(scanf("%d%d%d",&id,&k,&n)==3){
  int c[12];int neg[8]={};
  for(int j=0;j<n;j++){if(scanf("%d",&c[j])!=1)return 3;for(int i=0;i<8;i++)if((c[j]>>i)&1)neg[i]|=1<<j;}
  vector<int>ps;for(int i=0;i<8;i++)for(int j=0;j<i;j++)ps.push_back(neg[i]|neg[j]);
  sort(ps.begin(),ps.end());ps.erase(unique(ps.begin(),ps.end()),ps.end());
  vector<int>minimal;
  for(int a:ps)if(!any_of(ps.begin(),ps.end(),[&](int b){return b!=a&&!(b&~a);}))minimal.push_back(a);
  Solver s;s.nP=8;s.nZ=minimal.size();s.budget=k+1;
  if(s.nZ>31)continue;
  for(int a=0;a<n;a++){U z=0;for(int i=0;i<s.nZ;i++)if(minimal[i]&(1<<a))z|=1u<<i;s.atoms.push_back({255^c[a],z,a});}
  int r=s.run();if(r<=k){printf("ENCODED %d %d %d : ",id,k,r);for(int i=0;i<n;i++)printf("%d ",c[i]);puts("");fflush(stdout);}
  if(!(id%500))fprintf(stderr,"bank %d budget %d\n",id,k);
 }
}