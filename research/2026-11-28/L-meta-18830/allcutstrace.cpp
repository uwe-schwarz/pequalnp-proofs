#include <algorithm>
#include <array>
#include <bit>
#include <cstdint>
#include <cstdio>
#include <cstdlib>
#include <set>
#include <vector>
using namespace std;
using M=uint32_t;using U=uint64_t;using B=array<U,8>;
constexpr int K=13;M opp(M v){return ((v&0x55555555u)<<1)|((v&0xaaaaaaaau)>>1);}
vector<M>helpers,terms,solution; FILE *trace=nullptr;B adj[512];int required=8,maxHelpers=3;long long checked[6]={},calls=0;
set<vector<M>> seen[6];
bool nonempty(B b){for(U w:b)if(w)return true;return false;}
int take(B &b){for(int i=0;i<8;i++)if(b[i]){int k=countr_zero(b[i]);b[i]&=b[i]-1;return i*64+k;}return -1;}
void erasebit(B &b,int k){b[k/64]&=~(U(1)<<(k%64));}
bool clique(B possible,int depth){
 ++calls;if(depth==required)return true;
 vector<int>order,colors;B rest=possible;int color=0;
 while(nonempty(rest)){color++;B independent=rest;while(nonempty(independent)){
  int j=take(independent);erasebit(rest,j);order.push_back(j);colors.push_back(color);
  for(int b=0;b<8;b++)independent[b]&=~adj[j][b];
 }}
 vector<M> cover;int first=(int)order.size();
 for(int i=0;i<(int)order.size();i++){
  if(colors[i]>=required-depth){first=i;break;}
  while((int)cover.size()<colors[i])cover.push_back(0);
  cover[colors[i]-1]|=terms[order[i]];
 }
 fprintf(trace,"%d %zu %d",depth,cover.size(),(int)order.size()-first);
 for(M x:cover){int word=0;for(int j=0;j<K;j++)if(x&(2u<<(2*j)))word|=1<<j;fprintf(trace," %d",word);}
 for(int i=int(order.size())-1;i>=first;i--)fprintf(trace," %u",terms[order[i]]);
 fputc('\n',trace);
 for(int i=int(order.size())-1;i>=0;i--){
  if(depth+colors[i]<required)return false;int j=order[i];B next;
  for(int b=0;b<8;b++)next[b]=possible[b]&adj[j][b];
  solution.push_back(terms[j]);if(clique(next,depth+1))return true;solution.pop_back();erasebit(possible,j);
 }return false;
}
void check(){
 vector<M>key=helpers;sort(key.begin(),key.end());if(!seen[helpers.size()].insert(key).second)return;checked[helpers.size()]++;
 vector<M>bank;for(int i=0;i<2*K;i++)bank.push_back(1u<<i);bank.insert(bank.end(),helpers.begin(),helpers.end());
 terms.clear();for(M a:bank)for(M b:bank){M s=a|b;if(!(s&opp(s))&&popcount(s)>=2)terms.push_back(s);}
 sort(terms.begin(),terms.end());terms.erase(unique(terms.begin(),terms.end()),terms.end());int n=terms.size();
 auto degree=[&](M s){int d=0;for(M v:bank)d+=popcount(s&opp(v));return d;};
 sort(terms.begin(),terms.end(),[&](M a,M b){return make_pair(degree(a),a)>make_pair(degree(b),b);});
 B all{};for(int i=0;i<n;i++){adj[i]={};all[i/64]|=U(1)<<(i%64);
  for(int j=0;j<n;j++)if(terms[i]&opp(terms[j]))adj[i][j/64]|=U(1)<<(j%64);}
 fprintf(trace,"BANK");for(M m:helpers)fprintf(trace," %u",m);fputc('\n',trace);solution.clear();if(clique(all,0)){
  printf("FOUND");for(M a:helpers)printf(" %u",a);printf("\nOUTPUTS");for(M a:solution)printf(" %u",a);puts("");fflush(stdout);exit(0);}
}
void walk(int used){
 check();if((int)helpers.size()==maxHelpers)return;
 vector<M>bank;for(int i=0;i<2*min(K,used+2);i++)bank.push_back(1u<<i);bank.insert(bank.end(),helpers.begin(),helpers.end());
 set<M>children;
 for(M a:bank)for(M b:bank){M v=a|b;if((v&opp(v))||find(bank.begin(),bank.end(),v)!=bank.end()||!children.insert(v).second)continue;
  int num=used;bool ok=true;for(int j=used;j<min(K,used+2);j++){int sig=v>>(2*j)&3;
   if(!sig)continue;if(j!=num||sig!=1){ok=false;break;}num++;}
  if(!ok)continue;
  helpers.push_back(v);walk(num);helpers.pop_back();}
}
int main(int argc,char**argv){if(argc>1)required=atoi(argv[1]);if(argc>2)maxHelpers=atoi(argv[2]);trace=fopen(argv[3],"w");if(!trace)return 2;walk(0);fclose(trace);
 for(int i=0;i<=maxHelpers;i++)printf("helpers %d checked %lld\n",i,checked[i]);printf("clique subproblems %lld\n",calls);}
