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
extern "C"{void *ccadical_init();void ccadical_release(void*);void ccadical_set_option(void*,const char*,int);void ccadical_limit(void*,const char*,int);void ccadical_add(void*,int);int ccadical_solve(void*);int ccadical_val(void*,int);}
struct Sat{void*s=ccadical_init();int nv=0;~Sat(){ccadical_release(s);}int var(){return ++nv;}void add(vector<int> v){for(int x:v)ccadical_add(s,x);ccadical_add(s,0);}void one(vector<int>v){add(v);int p=0;for(int x:v){int y=var();add({-x,y});if(p){add({-p,y});add({-x,-p});}p=y;}}};
int main(int argc,char**argv){int seed=atoi(argv[1]),prof=atoi(argv[2]),tries=atoi(argv[3]),cap=atoi(argv[4]);rng.seed(seed);init(prof);vector<Net> bank;int st[3]={},best=10;
 for(int run=0;run<tries;run++){
  Net base=make();if(bank.size()&&randn(3)!=0)base=bank[randn(bank.size())];auto err=eval(base);vector<int>bad;for(int t=0;t<(int)rows.size();t++)if((err[t/64]>>(t%64))&1)bad.push_back(t);
  int skip=-1;if(randn(3)==0){skip=(bad.size()&&randn(3)==0)?bad[randn(bad.size())]:randn(rows.size());}
  if(bad.size()==1&&bank.size()<512)bank.push_back(base);
  Sat sol;ccadical_set_option(sol.s,"quiet",1);ccadical_limit(sol.s,"conflicts",cap);
  int T=rows.size();vector<vector<int>> val;vector<int> ops;vector<vector<pair<int,int>>> lsel,rsel;
  int loose=18+randn(52),keep=30+randn(40);
  auto opts=[&](int a,int w,int alt=0){vector<int>v{a};if(alt&&alt!=a)v.push_back(alt);
   if(randn(100)<loose)for(int j=0;j<w;j++)if(j!=a&&j!=alt&&(randn(100)<keep||j==n-1))v.push_back(j);return v;};
  for(int i=0;i<k;i++){int o=sol.var();ops.push_back(o);if(randn(100)>=loose)sol.add({base[i].op?-o:o});auto aa=opts(base[i].a,i+n),bb=opts(base[i].b,i+n);
   vector<pair<int,int>>av,bv;for(auto v:aa)av.emplace_back(sol.var(),v);for(auto v:bb)bv.emplace_back(sol.var(),v);lsel.push_back(av);rsel.push_back(bv);
   for(auto vs:{av,bv}){vector<int>cl;for(auto[s,w]:vs)cl.push_back(s);sol.one(cl);}
   for(auto[x,a]:av)for(auto[y,b]:bv)if(a==b)sol.add({-x,-y});
   vector<int>yy;for(int t=0;t<T;t++){int va=sol.var(),vb=sol.var(),z=sol.var();yy.push_back(z);auto bind=[&](const auto&vs,int w){for(auto[s,j]:vs){if(j<n)sol.add({-s,((in[j][t/64]>>(t%64))&1)?w:-w});else{int u=val[j-n][t];sol.add({-s,-u,w});sol.add({-s,u,-w});}}};bind(av,va);bind(bv,vb);
    sol.add({-o,-va,z});sol.add({-o,-vb,z});sol.add({-o,va,vb,-z});sol.add({o,va,-z});sol.add({o,vb,-z});sol.add({o,-va,-vb,z});
    if(i==k-1&&t!=skip)sol.add({((target[t/64]>>(t%64))&1)?z:-z});
   }val.push_back(yy);
  }
  if(skip<0)for(int j=0;j<n;j++){vector<int>cl;for(int i=0;i<k;i++)for(const auto*v:{&lsel[i],&rsel[i]})for(auto[s,w]:*v)if(w==j)cl.push_back(s);sol.add(cl);}
  int res=ccadical_solve(sol.s);st[res/10]++;
  if(res==10){Net h;for(int i=0;i<k;i++){int a=-1,b=-1;for(auto[s,w]:lsel[i])if(ccadical_val(sol.s,s)>0)a=w;for(auto[s,w]:rsel[i])if(ccadical_val(sol.s,s)>0)b=w;h.push_back({a,b,ccadical_val(sol.s,ops[i])>0?0:1});}auto e=eval(h);int miss=popcount(e[0])+popcount(e[1])+popcount(e[2]);if(miss>(skip>=0))abort();
   if(miss<best){best=miss;char path[100];snprintf(path,sizeof(path),"sat-best-%d-%d-%d.txt",prof,seed,miss);FILE*f=fopen(path,"w");for(auto g:h)fprintf(f,"%d %d %d\n",g.a<n?raw[g.a]:17+g.a-n,g.b<n?raw[g.b]:17+g.b-n,g.op);fclose(f);printf("run %d misses %d\n",run,miss);fflush(stdout);}
   if(miss==0)return 0;if(bank.size()<512)bank.push_back(h);else bank[randn(bank.size())]=h;
  }
  if(run%200==0){printf("run %d unsat %d timeout %d sat %d\n",run,st[2],st[0],st[1]);fflush(stdout);}
 }
}
