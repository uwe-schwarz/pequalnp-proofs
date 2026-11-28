#include <algorithm>
#include <array>
#include <bit>
#include <cstdio>
#include <cstdlib>
#include <set>
#include <vector>
using namespace std;
int budget=11,req=8,fc=4;
int cube[256]={};vector<int> options,chosen;vector<array<int,256>>actions;
long long canonical[6]={},constructible[6]={};int best=0;
int count(int a){return popcount((unsigned)a);}
bool raw(int s){return s&&!(s&(s-1));}
void examine(){
 for(auto &a:actions){vector<int>v;for(int s:chosen)v.push_back(a[s]);sort(v.begin(),v.end());if(v<chosen)return;}
 ++canonical[chosen.size()];vector<int>bank;for(int i=0;i<8;i++)bank.push_back(1<<i);
 vector<int>sorted=chosen;sort(sorted.begin(),sorted.end(),[](int a,int b){return count(a)<count(b);});
 for(int s:sorted){bool can=false;for(int a:bank)for(int b:bank)if((a|b)==s)can=true;if(!can)return;bank.push_back(s);}
 ++constructible[chosen.size()];vector<int> words;bool allowed[65536]={};
 for(int a:bank)for(int b:bank){int w=cube[a|b];if(w&&!allowed[w]){allowed[w]=true;words.push_back(w);}}
 auto success=[&](){printf("FOUND at %zu helpers:",chosen.size());for(auto i:chosen)printf(" %d",i);puts("");exit(0);};
 if(budget-(int)chosen.size()==7){
  printf("HALF");for(int q:chosen)printf(" %d",q);puts("");
  for(int i=0;i<8;i++){
   int half=65535^cube[1<<i],spare=0;
   for(int bits=half;bits;bits&=bits-1){int w=bits&-bits;if(!allowed[w])spare|=w;}
   if(count(spare)<=1 || (count(spare)==2&&allowed[spare]))success();
  }
  return;
 }
 if(budget-(int)chosen.size()<8)return;
 vector<int>lists[16];for(int w:words)for(int j=0;j<16;j++)if(w>>j&1)lists[j].push_back(w);
 signed char memo[65536];fill(memo,memo+65536,-1);memo[0]=0;
 auto pack=[&](auto&& rec,int s)->int{
  if(memo[s]>=0)return memo[s];
  int j=countr_zero((unsigned)s),m=rec(rec,s^(1<<j));
  for(int w:lists[j])if((s&w)==w)m=max(m,1+rec(rec,s^w));
  memo[s]=m;return m;
 };
 int trans=0;for(int h=1;h<65536;h++){if(count(h)>7)continue;bool ok=true;for(int q:words)if(!(q&h)){ok=false;break;}if(ok){trans=h;break;}}
 printf("CERT");for(int q:chosen)printf(" %d",q);printf(" : %d\n",trans);
 int m=pack(pack,65535);best=max(best,m);if(m>=8)success();
}
void choose(int next,int size){
 if((int)chosen.size()==size){examine();return;}
 for(int p=next;p+(size-(int)chosen.size())<=(int)options.size();p++){
  chosen.push_back(options[p]);choose(p+1,size);chosen.pop_back();}
}
int main(int argc,char**argv){if(argc>1)budget=atoi(argv[1]);
 for(int s=1;s<256;s++){bool valid=true;for(int j=0;j<4;j++)if((s>>(2*j)&3)==3)valid=false;
  if(!valid)continue;int w=0;for(int x=0;x<16;x++){bool ok=true;for(int j=0;j<4;j++)if((s>>(2*j))& (1<<(1-(x>>j&1))))ok=false;if(ok)w|=1<<x;}cube[s]=w;
  if(count(s)==2||count(s)==3)options.push_back(s);
 }
 array<int,4>p={0,1,2,3};do{for(int f=0;f<16;f++){array<int,256>a;for(int s=0;s<256;s++){
  int v=0;for(int j=0;j<8;j++)if(s>>j&1)v|=1<<(2*p[j/2]+((j%2)^(f>>(j/2)&1)));a[s]=v;}actions.push_back(a);}}while(next_permutation(p.begin(),p.end()));
 for(int h=0;h<=min(4,budget-7);h++){choose(0,h);printf("helpers %d: %lld canonical banks, %lld constructible, best unrestricted packing so far %d\n",h,canonical[h],constructible[h],best);fflush(stdout);}
}
