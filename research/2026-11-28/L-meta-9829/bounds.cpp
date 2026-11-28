#include <algorithm>
#include <bit>
#include <cstdint>
#include <cstdio>
#include <vector>
using namespace std;
constexpr unsigned N=1u<<24;
unsigned neighbors[24];
struct Result{unsigned char lower,action,pivot;};
int main(){
 int x,y;while(scanf("%d%d",&x,&y)==2){neighbors[x]|=1u<<y;neighbors[y]|=1u<<x;}
 vector<Result> dp(N);
 for(unsigned S=1;S<N;S++){
  unsigned active=0;
  for(unsigned u=S;u;u&=u-1){int i=countr_zero(u);if(neighbors[i]&S)active|=1u<<i;}
  if(active!=S){dp[S]=dp[active];dp[S].action=4;continue;}
  Result best{(unsigned char)(popcount(S)-1),0,0};
  for(unsigned u=S;u;u&=u-1){
   int i=countr_zero(u);unsigned zero=S^(1u<<i),adj=neighbors[i]&zero,pos=zero&~adj;
   int degree=popcount(adj),a=dp[zero].lower,b=dp[pos].lower;
   int high=b>0?degree+b:degree-1;
   // Positive residual is the OR of the neighbors and the residual edge function.
   int opts[4]={0,a>0?a+1:0,high+1,a>0?2+min(a,high):0};
   for(int t=1;t<=3;t++)if(opts[t]>best.lower)best={(unsigned char)opts[t],(unsigned char)t,(unsigned char)i};
  }
  dp[S]=best;
 }
 auto r=dp.back();printf("cofactor lower bound %d, action %d, pivot %d\n",r.lower,r.action,r.pivot);
 vector<bool> used(N);
 auto trace=[&](auto&&self,unsigned S)->void{
   if(used[S])return;used[S]=true;
   auto r=dp[S];unsigned act=0;
   if(r.action==4){for(unsigned u=S;u;u&=u-1){int i=countr_zero(u);if(neighbors[i]&S)act|=1u<<i;}self(self,act);}
   else{unsigned z=S&~(1u<<r.pivot),h=z&~neighbors[r.pivot];if(r.action==1||r.action==3)self(self,z);if(r.action==2||r.action==3)self(self,h);}
   printf("%u %d %d %d\n",S,r.lower,r.action,r.pivot);
 };
 trace(trace,N-1);
}
