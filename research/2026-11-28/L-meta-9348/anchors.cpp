#include <algorithm>
#include <array>
#include <bit>
#include <cstdio>
#include <cstdlib>
#include <numeric>
#include <random>
#include <vector>
extern "C"{void* ccadical_init();void ccadical_release(void*);void ccadical_add(void*,int);int ccadical_solve(void*);int ccadical_val(void*,int);void ccadical_limit(void*,const char*,int);void ccadical_set_option(void*,const char*,int);}
using namespace std;using U=uint64_t;using Bits=array<U,6>;struct Rec{int a,b;Bits t{};vector<int>cell;};vector<Rec>rs;int rows[]={1179809,262467,524934,1049868,2585,5170,10340,20680,41360,82720,165440,330880,661760,1323520,549889,1099778,102405,204810,409620,819240,1638480};
int main(int argc,char**argv){int seed=atoi(argv[1]),runs=atoi(argv[2]),cap=atoi(argv[3]);mt19937 rng(seed);int ix[21][21],u=0;
 for(int i=0;i<21;i++)for(int j=0;j<21;j++)ix[i][j]=(rows[i]>>j&1)?-1:u++;
 FILE*f=fopen("maximal.txt","r");int a,b;while(fscanf(f,"%d%d",&a,&b)==2){Rec w{a,b};for(int i=0;i<21;i++)if(a>>i&1)for(int j=0;j<21;j++)if(b>>j&1){int e=ix[i][j];w.cell.push_back(e);w.t[e/64]|=1ull<<(e%64);}rs.push_back(w);}fclose(f);vector<vector<int>>seeds;
 for(int j=4;j<argc;j++){auto f=fopen(argv[j],"r");if(!f)continue;vector<int>v;while(fscanf(f,"%d",&a)==1)v.push_back(a);fclose(f);
  if(v.size()==28){vector<int>q;for(int k=0;k<28;k+=2){int i=0;while((rs[i].a&v[k])!=v[k]||(rs[i].b&v[k+1])!=v[k+1])i++;q.push_back(i);}v=q;}
  if(v.size()==14)seeds.push_back(v);}
 int best=3,stats[3]={};for(int z=0;z<runs;z++){
  auto base=seeds[rng()%seeds.size()];array<int,336>cnt{};for(int n:base)for(int e:rs[n].cell)cnt[e]++;
  vector<int>holes;Bits bad{};for(int i=0;i<336;i++)if(!cnt[i]){holes.push_back(i);bad[i/64]|=1ull<<(i%64);}
  int ignore=holes.size()>1&&rng()%3==0?holes[rng()%holes.size()]:-1;
  void*s=ccadical_init();ccadical_set_option(s,"quiet",1);ccadical_limit(s,"conflicts",cap);int N=0;vector<vector<int>>covered(336);vector<vector<pair<int,int>>>choices(14);
  int count=0;int density=1+rng()%3,extra=rng()%3;
  for(int i=0;i<14;i++){
   int r=base[i];vector<int> priv=rs[r].cell;
   shuffle(priv.begin(),priv.end(),rng);
   stable_sort(priv.begin(),priv.end(),[&](int x,int y){return cnt[x]<cnt[y];});
   vector<int> rr,cc;for(int x=0;x<21;x++){if(rs[r].a>>x&1)rr.push_back(x);if(rs[r].b>>x&1)cc.push_back(x);}
   shuffle(rr.begin(),rr.end(),rng);shuffle(cc.begin(),cc.end(),rng);int a=0,b=0;
   int na=min<int>(rr.size(),1+rng()%density+extra),nb=min<int>(cc.size(),1+rng()%density+extra);
   for(int x=0;x<na;x++)a|=1<<rr[x];for(int x=0;x<nb;x++)b|=1<<cc[x];
   vector<pair<int,int>>rank;
   for(int j=0;j<(int)rs.size();j++)if((rs[j].a&a)==a&&(rs[j].b&b)==b)rank.emplace_back(0,j);
   count+=rank.size();shuffle(rank.begin(),rank.end(),rng);int prev=0;
   for(auto[_,j]:rank){int v=++N;choices[i].emplace_back(v,j);for(int e:rs[j].cell)covered[e].push_back(v);
    int p=++N;ccadical_add(s,-v);ccadical_add(s,p);ccadical_add(s,0);if(prev){ccadical_add(s,-prev);ccadical_add(s,p);ccadical_add(s,0);ccadical_add(s,-v);ccadical_add(s,-prev);ccadical_add(s,0);}prev=p;}
  }
  for(int e=0;e<336;e++)if(e!=ignore){for(int v:covered[e])ccadical_add(s,v);ccadical_add(s,0);}
  int st=ccadical_solve(s);stats[st/10]++;
  if(st==10){vector<int>found;array<int,336>hit{};for(auto&opts:choices){int j=opts[0].second;for(auto[v,r]:opts)if(ccadical_val(s,v)>0)j=r;found.push_back(j);for(int e:rs[j].cell)hit[e]++;}
   int errors=count_if(hit.begin(),hit.end(),[](int x){return !x;});if(errors>(ignore<0?0:1))abort();
   if(errors<best){best=errors;char p[80];snprintf(p,sizeof(p),errors?"one-anchors-%d.txt":"verified14-anchors-%d.txt",seed);auto f=fopen(p,"w");for(int r:found)fprintf(f,"%d %d\n",rs[r].a,rs[r].b);fclose(f);printf("run %d misses %d from %zu-hole seed\n",z,best,holes.size());fflush(stdout);}
   if(!errors)return 0;if(seeds.size()<130)seeds.push_back(found);else seeds[40+rng()%(seeds.size()-40)]=found;
  }
  ccadical_release(s);if(z%100==0){printf("run %d budget %d UNSAT %d timeout %d SAT %d\n",z,count,stats[2],stats[0],stats[1]);fflush(stdout);}
 }
}
