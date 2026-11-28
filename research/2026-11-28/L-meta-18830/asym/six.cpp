#include <algorithm>
#include <array>
#include <bit>
#include <cstdint>
#include <cstdio>
#include <unordered_set>
#include <vector>
using namespace std;
array<int,8> d;array<uint64_t,64>valid;vector<array<int,64>> perm;unordered_set<uint64_t> seen;
long long all=0,orbits=0;uint64_t completeChoices=0;
void emit(){
 all++;uint64_t key=0;for(int x:d)key|=1ull<<x;if(seen.count(key))return;orbits++;
 for(auto &mp:perm){uint64_t k=0;for(int x:d)k|=1ull<<mp[x];seen.insert(k);}
 uint64_t ways=1;for(int x:d){vector<int>opts;
  for(int a=x;a;a=(a-1)&x)if(all_of(d.begin(),d.end(),[&](int b){return b==x||(b&a)!=a;}))opts.push_back(a);
  int count=0;for(int a:opts)for(int b:opts)if((a|b)==x)count++;ways*=count;
 }
 completeChoices+=ways;
 printf("%llu",(unsigned long long)ways);for(int x:d)printf(" %d",x);puts("");
}
void chain(int k,uint64_t rem){
 if(k==8){emit();return;}
 while(popcount(rem)>=8-k){int m=countr_zero(rem);rem&=rem-1;d[k]=m;chain(k+1,rem&valid[m]);}
}
int main(){array<int,6> p={0,1,2,3,4,5};do{array<int,64> t{};for(int j=1;j<64;j++)t[j]=t[j&(j-1)]|(1<<p[countr_zero((unsigned)j)]);perm.push_back(t);}while(next_permutation(p.begin(),p.end()));
 for(int a=1;a<63;a++)for(int b=a+1;b<63;b++)if((a&b)!=a&&(a&b)!=b)valid[a]|=1ull<<b;
 chain(0,(~uint64_t(0))>>1&~uint64_t(1));fprintf(stderr,"antichains %lld orbits %lld pairs %llu\n",all,orbits,(unsigned long long)completeChoices);}
