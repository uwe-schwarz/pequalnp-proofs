#include <array>
#include <vector>
#include <algorithm>
#include <bit>
#include <cstdio>
#include <cstdlib>
#include <cmath>
#include <random>
#include <numeric>
using namespace std; using U=unsigned long long;using W=array<U,3>;struct Gate{int a,b,op;};using Net=array<Gate,17>;
const int adj[]={71,282,564,1128,417,1666},tests[]={1,2,4,8,16,32,64,128,256,512,1024,1,4,5,8,16,20,22,24,29,37,43,45,46,51,56,57,64,65,68,72,74,89,92,97,100,113,114,128,129,131,139,147,149,150,153,166,170,178,184,201,202,226,228,256,257,259,264,269,272,277,294,296,300,304,329,332,337,340,354,356,368,384,386,390,404,450,452,456,512,516,518,526,528,530,531,547,554,586,588,593,594,600,609,610,640,645,657,664,672,680,705,708,712,736,771,773,774,780,785,802,808,900,904,912,1024,1032,1034,1035,1037,1038,1046,1052,1059,1061,1062,1074,1088,1090,1106,1108,1152,1157,1161,1172,1176,1184,1188,1200,1217,1220,1283,1289,1314,1328,1345,1346,1360,1416,1424,1472,1536,1541,1548,1560,1568,1569,1601,1604,1616,1793,1800,1808,1824};
mt19937 rng;int r(int n){return rng()%n;}W in[11]{},ps[6]{},ns[6]{};int wgt=1;
void setup(){for(int j=0;j<164;j++){int v=tests[j];for(int p=0;p<11;p++)if(v>>p&1)in[p][j/64]|=1ull<<(j%64);
for(int h=0;h<6;h++){if(j<11&&(adj[h]>>j&1))ps[h][j/64]|=1ull<<(j%64);if(!(adj[h]&v))ns[h][j/64]|=1ull<<(j%64);}}}
int ev(const Net& g,array<int,6>&out,int singles,int scoreWeight){W w[28];copy(in,in+11,w);array<int,6>best;best.fill(100000);int total=0;
 for(int i=0;i<17;i++){auto [a,b,op]=g[i];W v;for(int k=0;k<3;k++)v[k]=op?(w[a][k]&w[b][k]):(w[a][k]|w[b][k]);w[11+i]=v;
  for(int h=0;h<6;h++){int fp=popcount((v[0]^adj[h])&2047ull);int x=fp*scoreWeight;if(!singles){for(int k=0;k<3;k++)x+=popcount(v[k]&ns[h][k])+popcount(ps[h][k]&~v[k]);}if(x<best[h]){best[h]=x;out[h]=i+11;}}}
 return accumulate(best.begin(),best.end(),0);}
Net generate(){vector<Gate>g;vector<int>ls{0,1,2,3,4,5};shuffle(ls.begin(),ls.end(),rng);for(int j:ls){vector<int>v;for(int h=0;h<11;h++)if(adj[j]>>h&1)v.push_back(h);
 while(v.size()>1){shuffle(v.begin(),v.end(),rng);int a=v.back();v.pop_back();int b=v.back();v.pop_back();g.push_back({a,b,0});v.push_back(10+g.size());}}
 int k=r(18),z=(r(2)?g[k].a:g[k].b);g.erase(g.begin()+k);for(auto&v:g){auto fix=[&](int x){return x==k+11?z:x>k+11?x-1:x;};v.a=fix(v.a);v.b=fix(v.b);}Net x;copy(g.begin(),g.end(),x.begin());return x;}
extern "C"{void *ccadical_init();void ccadical_release(void*);void ccadical_set_option(void*,const char*,int);void ccadical_limit(void*,const char*,int);void ccadical_add(void*,int);int ccadical_solve(void*);int ccadical_val(void*,int);}
struct Sat{void*s=ccadical_init();int nv=0;~Sat(){ccadical_release(s);}int var(){return ++nv;}void add(vector<int> v){for(int x:v)ccadical_add(s,x);ccadical_add(s,0);}void one(vector<int>v){add(v);int p=0;for(int x:v){int y=var();add({-x,y});if(p){add({-p,y});add({-x,-p});}p=y;}}};

int main(int ac,char**av){int seed=atoi(av[1]),runs=atoi(av[2]),cap=atoi(av[3]);rng.seed(seed);setup();vector<Net>bank;int bestS=999,bestC=999;int stat[3]{};for(int rr=0;rr<runs;rr++){Net base=bank.empty()||r(4)==0?generate():bank[r(bank.size())];array<int,6>best;ev(base,best,0,2);
 int loose=25+r(56),keep=25+r(60);
 vector<int>care(11);iota(care.begin(),care.end(),0);int ww=r(4);if(ww==1)for(int t=11;t<164;t++)if(r(16)==0)care.push_back(t);if(ww==2)for(int t=11;t<164;t++)if(r(4)==0)care.push_back(t);if(ww==3)for(int t=11;t<164;t++)care.push_back(t);
 int skip=r(3)==0?r(66):-1;
 Sat sol;ccadical_set_option(sol.s,"quiet",1);ccadical_limit(sol.s,"conflicts",cap);
 auto choose=[&](int original,int max){vector<pair<int,int>>vs;vs.emplace_back(sol.var(),original);if(r(100)<loose)for(int j=0;j<max;j++)if(j!=original&&r(100)<keep)vs.emplace_back(sol.var(),j);vector<int>cl;for(auto [a,b]:vs)cl.push_back(a);sol.one(cl);return vs;};
 vector<vector<int>>vals;vector<vector<pair<int,int>>>as,bs;vector<int>ops;
 for(int i=0;i<17;i++){as.push_back(choose(base[i].a,11+i));bs.push_back(choose(base[i].b,11+i));for(auto[x,a]:as[i])for(auto[y,b]:bs[i])if(a==b)sol.add({-x,-y});
 int op=sol.var();ops.push_back(op);if(r(100)>loose)sol.add({base[i].op?op:-op});vector<int>vs;
 for(int t=0;t<(int)care.size();t++){int a=sol.var(),b=sol.var(),z=sol.var();vs.push_back(z);
 auto bind=[&](const auto&opt,int q){for(auto [v,h]:opt){if(h<11)sol.add({-v,tests[care[t]]>>h&1?q:-q});else{int c=vals[h-11][t];sol.add({-v,-c,q});sol.add({-v,c,-q});}}};bind(as[i],a);bind(bs[i],b);
 sol.add({-op,a,-z});sol.add({-op,b,-z});sol.add({-op,-a,-b,z});sol.add({op,-a,z});sol.add({op,-b,z});sol.add({op,a,b,-z});}vals.push_back(vs);}
 for(int l=0;l<6;l++){vector<int>options;for(int i=0;i<17;i++)if(i==best[l]-11||r(5)!=0){int k=sol.var();options.push_back(k);for(int t=0;t<(int)care.size();t++){int z=care[t];if(z<11){if(11*l+z!=skip)sol.add({-k,adj[l]>>z&1?vals[i][t]:-vals[i][t]});}else if(!(tests[z]&adj[l]))sol.add({-k,-vals[i][t]});}}sol.add(options);}
 int res=ccadical_solve(sol.s);stat[res/10]++;if(res==10){Net h;for(int i=0;i<17;i++){for(auto[v,a]:as[i])if(ccadical_val(sol.s,v)>0)h[i].a=a;for(auto[v,b]:bs[i])if(ccadical_val(sol.s,v)>0)h[i].b=b;h[i].op=ccadical_val(sol.s,ops[i])>0;}array<int,6>out;int direct=ev(h,out,1,1),careScore=ev(h,out,0,0);if(direct<bestS||careScore<bestC){bestS=min(bestS,direct);bestC=min(bestC,careScore);printf("restart %d single errors %d care errors %d\n",rr,direct,careScore);fflush(stdout);char f[100];snprintf(f,sizeof(f),"point-sat-%d-%d.net",seed,careScore);auto *p=fopen(f,"w");for(auto q:h)fprintf(p,"%d %d %d\n",q.a,q.b,q.op);for(int x:out)fprintf(p,"%d ",x);fprintf(p,"\n");fclose(p);}if(careScore==0)return 0;if(bank.size()<128)bank.push_back(h);else bank[r(bank.size())]=h;}
 if(rr%250==0){printf("trials %d SAT %d UNSAT %d timeout %d\n",rr,stat[1],stat[2],stat[0]);fflush(stdout);}
}}
