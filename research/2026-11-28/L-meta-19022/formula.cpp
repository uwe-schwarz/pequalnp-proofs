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
int main(int argc,char**argv){
 int n,m,k,shared=argc>1?atoi(argv[1]):0;
 if(scanf("%d%d%d",&n,&m,&k)!=3||n>20||m>31)return 2;
 Solver solver;solver.nP=n;solver.nZ=m;Sig a;while(scanf("%d%u%d",&a.p,&a.z,&a.leaf)==3)solver.atoms.push_back(a);
 vector<Sig>raw=solver.atoms;int trials=0,best=100;
 auto check=[&](int bonus,int op,int a,int b){
  solver.expr.clear();solver.budget=k+1-bonus;int value=solver.run();trials++;
  if(value+bonus<best){best=value+bonus;printf("total %d bonus operation %d sources %d %d\n",best,op,a,b);fflush(stdout);}
 };
 check(0,0,0,0);
 if(shared && best>k)for(int i=0;i<(int)raw.size();i++)for(int j=0;j<i;j++)for(int op=0;op<2;op++){
  auto x=raw[i],y=raw[j];Sig u={op?x.p|y.p:x.p&y.p,op?x.z&y.z:x.z|y.z,(int)raw.size()};
  if(!u.p||!u.z)continue;bool bad=false;for(auto r:raw)if(!(u.p&~r.p)&&!(u.z&~r.z))bad=true;if(bad)continue;
  solver.atoms.push_back(u);check(1,op,i,j);solver.atoms.pop_back();
  if(best<=k)break;
 }
 printf("complete %d trials, circuits with <=%d gates: %s\n",trials,k,best<=k?"found":"none");
}
