#include <algorithm>
#include <array>
#include <bit>
#include <cmath>
#include <cstdio>
#include <cstdlib>
#include <numeric>
#include <random>
#include <vector>
using namespace std;
const vector<int> lines={0,2,5,6,11,12},diff={0,1,3,9};using U=unsigned long long;using Mask=array<U,3>;struct G{int a,b,op;};
using Net=vector<G>;
mt19937 rng;vector<Mask>in;Mask target{};vector<int> active,linesNow,raw,rows;int n,k,global=1000;Net elite;int randn(int m){return rng()%m;}

const int adj[]={71,282,564,1128,417,1666};
void init(int profile){
 for(int i=0;i<17;i++)raw.push_back(i);n=17;k=28;
 linesNow={0,1,2,3,4,5};
 rows={65,80,129,130,160,257,260,514,520,1026,1028,2052,2056,2064,4097,4104,8208,8224,16386,16400,32772,32800,65544,65568,110,314,362,565,1081,1336,1432,1585,1888,2402,2752,2912,2944,3264,3617,3680,4150,4198,4402,4660,4756,5728,5936,6242,6434,7264,7296,8207,8270,8396,8900,9416,9544,9608,9792,10624,10880,11392,11777,12868,12932,14464,14594,16429,16492,16588,16933,17248,17449,17768,18816,18977,19232,19489,21092,21280,21600,21792,22656,22816,23584,24589,24716,24968,25864,28804,28928,29188,32795,33050,33176,33680,33817,33944,33992,35008,35456,37520,37648,37952,38032,38416,38978,39040,40971,41290,42056,42497,43011,43521,45122,45314,45568,47106,49352,49480,49544,49920,50248,51328,51713,57608,57857,58377,65559,66069,66196,66244,66368,66448,66960,67344,67776,67906,67968,68736,69654,69780,70800,70928,73735,74050,74308,75008,75265,75779,76034,76801,77894,78082,82116,82500,84096,84993,86084,86148,87040,90629,91137,94212,98323,98626,99088,99857,100355,100418,102466,102674,103440,114752,115201,115713,116737};
 in.resize(n);for(int t=0;t<(int)rows.size();t++){for(int j=0;j<n;j++)if(rows[t]>>j&1)in[j][t/64]|=1ull<<(t%64);if(t<24)target[t/64]|=1ull<<(t%64);}
}
int id(int label){return find(raw.begin(),raw.end(),label)-raw.begin();}
int comb(Net&v,int op,vector<int>xs){while(xs.size()>1){int a=randn(xs.size());int l=xs[a];xs.erase(xs.begin()+a);int b=randn(xs.size());int r=xs[b];xs.erase(xs.begin()+b);v.push_back({l,r,op});xs.push_back(n+v.size()-1);}return xs[0];}
Net make(){Net ans;auto ls=linesNow;shuffle(ls.begin(),ls.end(),rng);vector<int>outs;
 for(int j:ls){vector<int>ins;for(int d=0;d<11;d++)if(adj[j]>>d&1)ins.push_back(d+6);int v=comb(ans,0,ins);outs.push_back(comb(ans,1,{v,j}));}
 comb(ans,0,outs);int drop=randn(ans.size());int wire=randn(2)?ans[drop].a:ans[drop].b;
 if(drop==k){drop=randn(k);wire=randn(2)?ans[drop].a:ans[drop].b;}
 ans.erase(ans.begin()+drop);auto fix=[&](int a){return a==n+drop?wire:a>n+drop?a-1:a;};for(auto&g:ans)g={fix(g.a),fix(g.b),g.op};return ans;
}
Mask eval(const Net &v){Mask w[96];copy(in.begin(),in.end(),w);for(int i=0;i<k;i++)for(int j=0;j<3;j++)w[i+n][j]=v[i].op?(w[v[i].a][j]&w[v[i].b][j]):(w[v[i].a][j]|w[v[i].b][j]);return {w[n+k-1][0]^target[0],w[n+k-1][1]^target[1],w[n+k-1][2]^target[2]};}
int main(int argc,char**argv){int seed=atoi(argv[1]),prof=atoi(argv[2]),runs=atoi(argv[3]);rng.seed(seed);init(prof);int steps=8000;
 printf("profile %d inputs %d gates %d complete boundary %zu\n",prof,n,k,rows.size());fflush(stdout);array<vector<Net>,8> bank;
 for(int run=0;run<runs;run++){Net g=make();if(run>2&&randn(3)){if(randn(5)&&!elite.empty())g=elite;else{int b=randn(8);if(!bank[b].empty())g=bank[b][randn(bank[b].size())];}}
  Mask focus{};for(int t=0;t<(int)rows.size();t++)if(randn(5)==0)focus[t/64]|=1ull<<(t%64);auto cost=[&](Mask e){return (prof-1)*popcount(e[0]&target[0])+popcount(e[0])+popcount(e[1])+popcount(e[2])+popcount(e[0]&focus[0])+popcount(e[1]&focus[1])+popcount(e[2]&focus[2]);};int val=cost(eval(g));int local=999;
  for(int s=0;s<steps;s++){Net h=g;int m=1+(randn(5)==0)+(randn(21)==0);while(m--){
    int i=randn(k),choice=randn(13);if(choice==0)h[i].op^=1;else{int &p=choice%2==0?h[i].a:h[i].b;int o=choice%2==0?h[i].b:h[i].a;int z=randn(n+i);if(choice<3){for(int j=0;j<6;j++)if(randn(4)&&z<n)z=randn(n+i);}if(z!=o)p=z;}
   }
   auto err=eval(h);int miss=popcount(err[0])+popcount(err[1])+popcount(err[2]);int sc=cost(err);
   int fn=popcount(err[0]&target[0]);int fp=miss-fn;int pq=fn*prof+fp;
   static int bestFalse=1000; if(fn==0&&fp<bestFalse){bestFalse=fp;printf("positive complete, false violations %d, restart %d\n",fp,run);fflush(stdout);char path[80];snprintf(path,sizeof(path),"good-%d-%d.txt",seed,fp);FILE*o=fopen(path,"w");for(auto q:h)fprintf(o,"%d %d %d\n",q.a,q.b,q.op);fclose(o);}
   if(pq<global||(pq==global&&randn(100)==0)){if(pq<global){printf("restart %d loss %d positive misses %d negatives %d\n",run,pq,fn,fp);fflush(stdout);}global=pq;elite=h;}
   if(!miss)return 0;
   if(pq<8&&(pq<local||randn(500)==0)){auto&b=bank[pq];if(b.size()<30)b.push_back(h);else b[randn(b.size())]=h;local=min(local,pq);}
   double temp=0.25+(1.5+0.22*prof)*(1.-double(s)/steps);if(sc<=val||randn(100000)<100000*exp((val-sc)/temp))g=move(h),val=sc;
  }
 }
}
