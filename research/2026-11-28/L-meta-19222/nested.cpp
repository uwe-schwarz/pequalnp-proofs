#include <algorithm>
#include <array>
#include <bit>
#include <chrono>
#include <cmath>
#include <fstream>
#include <iostream>
#include <numeric>
#include <random>
#include <vector>
using namespace std;using U=uint64_t;using V=array<U,4>;
struct Gate{int o,a,b;};using Tape=vector<Gate>;
mt19937 rng;int n,m,M;V tgt{},valid{};vector<V> raw;Tape initial;
int randn(int k){return rng()%k;}
V eval(const V&a,const V&b,int op){V r;for(int i=0;i<4;i++)r[i]=op?(a[i]|b[i]):(a[i]&b[i]);return r;}
int err(const V&a,const V&b){int z=0;for(int i=0;i<4;i++)z+=popcount(a[i]^b[i]);return z;}
vector<V> run(const Tape&t){auto w=raw;for(auto [op,a,b]:t)w.push_back(eval(w[a],w[b],op));return w;}
V force(const Tape&t,vector<V>w,int k,V v){w[n+k]=v;for(int j=k+1;j<(int)t.size();j++){auto [op,a,b]=t[j];w[n+j]=eval(w[a],w[b],op);}return w.back();}
Tape remove_gate(int k,int ref){Tape t;for(int j=0;j<(int)initial.size();j++)if(j!=k){auto g=initial[j];auto shift=[&](int a){return a==n+k?ref:a-(a>n+k);};g.a=shift(g.a);g.b=shift(g.b);t.push_back(g);}return t;}
void shuffle_tape(Tape&t){int c=t.size();vector<vector<int>> users(c);vector<int> deg(c),ready,map(n+c);iota(map.begin(),map.end(),0);
 for(int i=0;i<c;i++){for(int j:{t[i].a,t[i].b})if(j>=n){deg[i]++;users[j-n].push_back(i);}if(!deg[i]&&i!=c-1)ready.push_back(i);}
 Tape fresh;auto add=[&](int i){auto g=t[i];g.a=map[g.a];g.b=map[g.b];map[n+i]=n+fresh.size();fresh.push_back(g);for(int j:users[i])if(!--deg[j]&&j!=c-1)ready.push_back(j);};
 while(!ready.empty()){int r=randn(ready.size()),j=ready[r];ready[r]=ready.back();ready.pop_back();add(j);}add(c-1);t.swap(fresh);}
int main(int ac,char**av){rng.seed(stoul(av[2]));int maxs=stoi(av[3]);ifstream f(av[1]);f>>n>>m>>M;raw.resize(n);for(int i=0;i<m;i++){U mask;int b;f>>mask>>b;valid[i/64]|=1ull<<(i%64);if(b)tgt[i/64]|=1ull<<(i%64);for(int j=0;j<n;j++)if(mask>>j&1)raw[j][i/64]|=1ull<<(i%64);}
 initial.resize(M);for(auto&g:initial)f>>g.o>>g.a>>g.b;
 int best=999,it=0;vector<pair<int,Tape>> bank;for(int i=0;i<M-1;i++)for(int a=0;a<n+i;a++){Tape t=remove_gate(i,a);int e=err(run(t).back(),tgt);bank.push_back({e,t});}sort(bank.begin(),bank.end(),[](auto&a,auto&b){return a.first<b.first;});bank.resize(min(250,(int)bank.size()));best=bank[0].first;cerr<<"start "<<best<<endl;auto start=chrono::steady_clock::now();int restarts=0,plateaus=0,flats=0;string tag=av[4];
 for(;;){if(chrono::duration<double>(chrono::steady_clock::now()-start).count()>maxs)break;restarts++;auto [current,t]=bank[randn(bank.size())];shuffle_tape(t);
  V weights[12]{};for(int j=0;j<12;j++)for(int h=0;h<4;h++)weights[j][h]=((U)rng()<<32)|rng();
  int stuck=0;for(int round=0;round<220;round++){it++;int k=randn(t.size());auto w=run(t);V o0=force(t,w,k,V{}),o1=force(t,w,k,valid),influence{},need{};int fixed=0;
  for(int h=0;h<4;h++){influence[h]=o1[h]^o0[h];need[h]=tgt[h]&influence[h];fixed+=popcount((o0[h]^tgt[h])&~influence[h]);}
  bool irrelevant=all_of(influence.begin(),influence.end(),[](U x){return !x;});int lim=n+k,aa,bb,op;
  if(irrelevant || (stuck>=12&&randn(100)<7)){
   aa=randn(lim);bb=randn(lim-1);if(bb>=aa)bb++;op=randn(2);
  }else{
   int bs=99999,count=0;int iw=randn(12);bool tilt=randn(100)<18;
   for(int a=0;a<lim;a++)for(int b=a+1;b<lim;b++)for(int o=0;o<2;o++){
    int s=0;for(int h=0;h<4;h++){U v=(o?(w[a][h]|w[b][h]):(w[a][h]&w[b][h]));U d=(v&influence[h])^need[h];s+=2*popcount(d)+(tilt?popcount(d&weights[iw][h]):0);}
    if(s<bs){bs=s;count=0;}if(s==bs&&!randn(++count)){aa=a;bb=b;op=o;}
   }
  }
  auto old=t[k];t[k]={op,aa,bb};int now=err(run(t).back(),tgt);
  if(now>current+1 && randn(100)>=10){t[k]=old;stuck++;continue;}
  if(now<current)stuck=0;else stuck++;current=now;
  if(now<best){best=now;cerr<<"new errors "<<now<<" iterations "<<it<<endl;ofstream out(tag+"-"+to_string(now)+".txt");for(auto g:t)out<<g.o<<" "<<g.a<<" "<<g.b<<"\n";}
  if(!now)return 0;
  if(now<=best+1 && !randn(22)){plateaus++;bank[randn(bank.size())]={now,t};}
  if(stuck>28){shuffle_tape(t);stuck=0;flats++;}
 }}
 cerr<<"done "<<it<<" restarts "<<restarts<<" best errors "<<best<<" accepted "<<plateaus<<endl;
}
