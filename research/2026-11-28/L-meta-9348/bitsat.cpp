#include <algorithm>
#include <array>
#include <bit>
#include <cstdio>
#include <cstdlib>
#include <random>
#include <string>
#include <vector>
extern "C"{void* ccadical_init();void ccadical_release(void*);void ccadical_add(void*,int);int ccadical_solve(void*);int ccadical_val(void*,int);void ccadical_limit(void*,const char*,int);void ccadical_set_option(void*,const char*,int);}
using namespace std;using Rect=pair<int,int>;const int rows[]={1179809,262467,524934,1049868,2585,5170,10340,20680,41360,82720,165440,330880,661760,1323520,549889,1099778,102405,204810,409620,819240,1638480};constexpr int all=(1<<21)-1;
int main(int argc,char**argv){int seed=atoi(argv[1]),tries=atoi(argv[2]),limit=atoi(argv[3]);mt19937 rng(seed);
 vector<Rect> maximal;auto f=fopen("maximal.txt","r");int a,b;while(fscanf(f,"%d%d",&a,&b)==2)maximal.emplace_back(a,b);fclose(f);
 vector<vector<Rect>>seeds;
 for(int j=4;j<argc;j++){f=fopen(argv[j],"r");if(!f)continue;vector<int>v;while(fscanf(f,"%d",&a)==1)v.push_back(a);fclose(f);vector<Rect>rs;
  if(v.size()==14)for(int i:v)rs.push_back(maximal.at(i));if(v.size()==28)for(int i=0;i<28;i+=2)rs.emplace_back(v[i],v[i+1]);if(rs.size()==14)seeds.push_back(rs);}
 int statuses[3]={},best=3;
 for(int run=0;run<tries;run++){
  auto orig=seeds[rng()%seeds.size()];bool flip=rng()%2;array<int,21>inc{},rc{};
  for(int i=0;i<21;i++)for(int j=0;j<21;j++)if(rows[flip?j:i]>>(flip?i:j)&1)inc[j]|=1<<i;
  for(int i=0;i<21;i++)for(int c=0;c<14;c++)if((flip?orig[c].second:orig[c].first)>>i&1)rc[i]|=1<<c;
  vector<pair<int,int>> holes;for(int j=0;j<21;j++){int bad=0;for(int p=0;p<21;p++)if(inc[j]>>p&1)bad|=rc[p];for(int i=0;i<21;i++)if(!(inc[j]>>i&1)&&!(rc[i]&~bad))holes.emplace_back(i,j);}
  int ignore=-1; if(holes.size()>1&&rng()%3==0){auto[i,j]=holes[rng()%holes.size()];ignore=i*21+j;}
  int density=20+rng()%52,sz=0;array<int,14> freeBits{};
  for(int c=0;c<14;c++)for(int i=0;i<21;i++)if(rng()%100<density)freeBits[c]|=1<<i;
  for(auto[i,j]:holes)if(i*21+j!=ignore){vector<pair<int,int>> cand;for(int c=0;c<14;c++){
   int bits=0;for(int a=inc[j];a;a&=a-1){int r=countr_zero((unsigned)a);if(rc[r]>>c&1)bits++;}
   bits+=!(rc[i]>>c&1);cand.emplace_back(5*bits+(rng()%12),c);}
   sort(cand.begin(),cand.end());for(int k=0;k<1+int(rng()%5);k++){int c=cand[k].second;freeBits[c]|=1<<i;
    for(int a=inc[j];a;a&=a-1){int r=countr_zero((unsigned)a);if(rc[r]>>c&1)freeBits[c]|=1<<r;}}
  }
  auto s=ccadical_init();ccadical_set_option(s,"quiet",1);ccadical_limit(s,"conflicts",limit);
  int N=0;int var[21][14]={};for(int i=0;i<21;i++)for(int c=0;c<14;c++)if(freeBits[c]>>i&1){var[i][c]=++N;sz++;}
  auto lit=[&](int i,int c){return (rc[i]>>c&1)?var[i][c]:-var[i][c];};
  int cond[21][14]={};for(int j=0;j<21;j++)for(int c=0;c<14;c++){
   int free=freeBits[c];int potential=inc[j]&free;bool blocked=false;for(int a=inc[j]&~free;a;a&=a-1)if(rc[countr_zero((unsigned)a)]>>c&1)blocked=true;
   if(blocked)cond[j][c]=-1;else if(potential){int y=++N;cond[j][c]=y;for(int a=potential;a;a&=a-1){ccadical_add(s,-y);ccadical_add(s,-lit(countr_zero((unsigned)a),c));ccadical_add(s,0);}}
  }
  bool impossible=false;
  for(int j=0;j<21&&!impossible;j++)for(int i=0;i<21&&!impossible;i++)if(!(inc[j]>>i&1)&&i*21+j!=ignore){
   bool done=false;vector<int> alternatives;
   for(int c=0;c<14;c++){if(cond[j][c]<0)continue;int x=var[i][c]?lit(i,c):0;if(!x&&!(rc[i]>>c&1))continue;int y=cond[j][c];
    if(!x&&!y){done=true;break;}if(!x||!y){alternatives.push_back(x?x:y);continue;}int z=++N;
    ccadical_add(s,-z);ccadical_add(s,x);ccadical_add(s,0);ccadical_add(s,-z);ccadical_add(s,y);ccadical_add(s,0);alternatives.push_back(z);
   }
   if(!done){if(alternatives.empty())impossible=true;for(int z:alternatives)ccadical_add(s,z);ccadical_add(s,0);}
  }
  int res=impossible?20:ccadical_solve(s);statuses[res/10]++;
  if(res==10){for(int i=0;i<21;i++){int dst=rc[i];for(int c=0;c<14;c++)if(var[i][c]){if(ccadical_val(s,lit(i,c))==lit(i,c))dst|=1<<c;else dst&=~(1<<c);}rc[i]=dst;}
   vector<Rect> found;for(int c=0;c<14;c++){int a=0,b=all;for(int i=0;i<21;i++)if(rc[i]>>c&1)a|=1<<i;for(int j=0;j<21;j++)if(inc[j]&a)b&=~(1<<j);found.push_back(flip?Rect{b,a}:Rect{a,b});}
   int miss=0;for(int i=0;i<21;i++)for(int j=0;j<21;j++){bool cov=false;for(auto[a,b]:found)cov|=((a>>i)&(b>>j)&1);if(cov&&(rows[i]>>j&1))abort();miss+=!cov&&!(rows[i]>>j&1);}
   if(miss>(ignore<0?0:1))abort();if(miss<best){best=miss;char filename[100];snprintf(filename,sizeof(filename),miss?"one-bitsat-%d.txt":"verified14-bitsat-%d.txt",seed);auto out=fopen(filename,"w");for(auto[a,b]:found)fprintf(out,"%d %d\n",a,b);fclose(out);printf("run %d missing %d free %d\n",run,miss,sz);fflush(stdout);}
   if(miss==0)return 0;if(seeds.size()<180)seeds.push_back(found);else seeds[20+rng()%(seeds.size()-20)]=found;
  }ccadical_release(s);if(run%300==0){printf("run %d incomplete %d sat %d unsat %d best %d\n",run,statuses[0],statuses[1],statuses[2],best);fflush(stdout);}
 }
}
