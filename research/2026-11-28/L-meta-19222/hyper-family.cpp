#include <algorithm>
#include <array>
#include <bit>
#include <cstdint>
#include <fstream>
#include <iostream>
#include <numeric>
#include <vector>
using namespace std;
struct Term{int len;array<unsigned char,4> w;unsigned pos;};
int limit=13; unsigned bits[256],want;vector<Term> terms[4096];vector<int> goals;unsigned long long calls,matched;
using Triple=array<int,3>;
bool usable(const vector<int>&nodes,int x,vector<Triple>*ops=nullptr){
 for(int a:nodes)if(a!=x && !(a&~x))for(int b:nodes)if(b>a && b!=x && (a|b)==x){if(ops)ops->push_back({1,a,b});return true;}
 return false;
}
bool chain(vector<int> nodes,int budget){
 if((int)nodes.size()-8>budget)return false;
 vector<pair<int,int>> best;int bx=0;
 for(int x:nodes)if(popcount((unsigned)x)>1 && !usable(nodes,x)){
  vector<pair<int,int>> opt;
  for(int a=(x-1)&x;a;a=(a-1)&x)for(int b=(x-1)&x;b>a;b=(b-1)&x)if((a|b)==x){
   int add=(!binary_search(nodes.begin(),nodes.end(),a))+(!binary_search(nodes.begin(),nodes.end(),b));
   if((int)nodes.size()-8+add<=budget)opt.push_back({a,b});
  }
  if(opt.empty())return false;
  if(!bx||opt.size()<best.size()){bx=x;best.swap(opt);}
 }
 if(!bx){cerr<<"OR nodes:";for(int x:nodes)cerr<<" "<<x;cerr<<endl;return true;}
 for(auto [a,b]:best){auto nn=nodes;nn.push_back(a);nn.push_back(b);sort(nn.begin(),nn.end());nn.erase(unique(nn.begin(),nn.end()),nn.end());if(chain(nn,budget))return true;}
 return false;
}
void term(int len,array<unsigned char,4> w,unsigned p){
 if(!p||(p&~want))return;
 for(int i=0;i<len;i++){unsigned all=~0u;for(int j=0;j<len;j++)if(i!=j)all&=bits[w[j]];if(all==p)return;}
 int cls=p&4095;if(!cls)abort();terms[cls].push_back({len,w,(unsigned)cls});
}
bool verify(vector<const Term*>&tt){
 int K=0;vector<int>nodes={1,2,4,8,16,32,64,128};
 for(auto t:tt){K+=t->len;for(int i=0;i<t->len;i++)nodes.push_back(t->w[i]);}
 sort(nodes.begin(),nodes.end());nodes.erase(unique(nodes.begin(),nodes.end()),nodes.end());
 if((int)nodes.size()-8>limit-K)return false;
 calls++;if(!chain(nodes,limit-K))return false;
 for(auto t:tt){cerr<<"term "<<t->pos;for(int i=0;i<t->len;i++)cerr<<" "<<(int)t->w[i];cerr<<endl;}return true;
}

int netlb(vector<int>nd){
 sort(nd.begin(),nd.end());nd.erase(unique(nd.begin(),nd.end()),nd.end());
 nd.erase(remove_if(nd.begin(),nd.end(),[](int m){return !m||!(m&(m-1));}),nd.end());
 int lb=nd.size();
 for(int m:nd){int k=popcount((unsigned)m)-1;for(int x:nd)if(x&~m)k++;lb=max(lb,k);}
 return lb;
}
vector<int> allw(const Term&t){return vector<int>(t.w.begin(),t.w.begin()+t.len);}
long long trials;
bool searchTerms(const vector<int>&arities,int budget){
 array<vector<const Term*>,5> ok;
 for(int i:goals)for(auto&t:terms[i])if(netlb(allw(t))<=budget)ok[t.len].push_back(&t);
 auto lens=arities;sort(lens.begin(),lens.end(),[&](int a,int b){return ok[a].size()<ok[b].size();});
 // Use a superset index in the final slot.
 vector<vector<const Term*>> last(4096);
 for(auto t:ok[lens.back()])for(int x=t->pos;x;x=(x-1)&t->pos)last[x].push_back(t);
 vector<const Term*> cur;vector<int> nd;trials=0;
 auto dfs=[&](auto&&self,int i,int cov)->bool{
  if(cov==4095)return false;
  auto &options=i+1==(int)lens.size()?last[4095^cov]:ok[lens[i]];
  for(auto t:options){
   if(!(t->pos&~cov))continue;
   if(!cur.empty()&&lens[i]==lens[i-1]&&t<=cur.back())continue;
   vector<int>nn=nd;nn.insert(nn.end(),t->w.begin(),t->w.begin()+t->len);
   if(netlb(nn)>budget)continue;
   cur.push_back(t);nd.swap(nn);bool found;
   if(i+1==(int)lens.size()){trials++;found=verify(cur);}
   else found=self(self,i+1,cov|t->pos);
   nd.swap(nn);cur.pop_back();if(found)return true;
  }
  return false;
 };
 bool r=dfs(dfs,0,0);cerr<<"arity";for(auto l:arities)cerr<<" "<<l;cerr<<" budget "<<budget<<" complete "<<trials<<" found "<<r<<endl;return r;
}

int main(int ac,char**av){
 int fee=ac>1?atoi(av[1]):3,mpos=ac>2?atoi(av[2]):3; if(ac>3)limit=atoi(av[3])+1;
 vector<int> pairs;for(int good:{1,0})for(int i=0;i<8;i++)for(int j=i+1;j<8;j++)if((i/4!=j/4 && i%4!=j%4)==good)pairs.push_back((1<<i)|(1<<j));
 want=4095;for(int m=1;m<256;m++)for(int i=0;i<28;i++)if(m&pairs[i])bits[m]|=(1u<<i);
 for(int a=1;a<255;a++)for(int b=a+1;b<255;b++)if((a&b)!=a && (a&b)!=b){
  unsigned s=bits[a]&bits[b];if(popcount(s&want)<mpos)continue;
  term(2,{(unsigned char)a,(unsigned char)b,0,0},s);
  if(!(s&~want))continue;
  for(int c=b+1;c<255;c++)if((a&c)!=a && (a&c)!=c && (b&c)!=b && (b&c)!=c){
   unsigned t=s&bits[c];if(popcount(t&want)<mpos)continue;
   term(3,{(unsigned char)a,(unsigned char)b,(unsigned char)c,0},t);
   if(fee==3 || !(t&~want))continue;
   for(int d=c+1;d<255;d++){unsigned u=t&bits[d];if(popcount(u&want)>=mpos)term(4,{(unsigned char)a,(unsigned char)b,(unsigned char)c,(unsigned char)d},u);}
  }
 }
 unsigned long long num=0;array<unsigned long long,13> hist{};for(int i=1;i<4096;i++)if(!terms[i].empty()){goals.push_back(i);num+=terms[i].size();hist[popcount((unsigned)i)]+=terms[i].size();}
 cerr<<"terms "<<num<<" nonempty supports "<<goals.size()<<" histogram";for(auto x:hist)cerr<<" "<<x;cerr<<endl;

 for(int q=2;q<=5;q++){
 vector<int>ns;
 auto types=[&](auto&&self,int l,int k)->bool{
  if((int)ns.size()==q){if(k>=limit)return false;return searchTerms(ns,limit-k);}
  for(int i=l;i<=fee;i++){ns.push_back(i);if(self(self,i,k+i))return true;ns.pop_back();}return false;
 };if(types(types,2,0))return 0;
 }
}
