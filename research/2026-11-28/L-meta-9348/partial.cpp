#include <algorithm>
#include <array>
#include <bit>
#include <cstdio>
#include <cstdlib>
#include <random>
#include <vector>
using namespace std;int rows[]={1179809,262467,524934,1049868,2585,5170,10340,20680,41360,82720,165440,330880,661760,1323520,549889,1099778,102405,204810,409620,819240,1638480};
using Colors=array<int,336>;vector<int>bad[336];vector<pair<int,int>>cell,all;mt19937 rng;int roll(int n){return rng()%n;}
int main(int argc,char**argv){int seed=atoi(argv[1]),runs=atoi(argv[2]),C=atoi(argv[3]);rng.seed(seed);
 for(int a=0;a<21;a++)for(int b=0;b<21;b++)if(!(rows[a]>>b&1))cell.emplace_back(a,b);
 for(int i=0;i<336;i++)for(int j=0;j<336;j++){auto[a,b]=cell[i];auto[c,d]=cell[j];if((rows[a]>>d&1)||(rows[c]>>b&1))bad[i].push_back(j);}
 FILE*f=fopen("maximal.txt","r");int a,b;while(fscanf(f,"%d%d",&a,&b)==2)all.emplace_back(a,b);fclose(f);
 vector<vector<int>> seeds;
 for(int i=4;i<argc;i++){f=fopen(argv[i],"r");if(!f)continue;vector<int>v;int a;while(fscanf(f,"%d",&a)==1)v.push_back(a);fclose(f);if((int)v.size()>=C)seeds.push_back(v);}
 Colors bestSol;int global=336;
 for(int run=0;run<runs;run++){
  Colors col;col.fill(-1);vector<int> free,loc(336);int conflict[336][16]={},tabu[336][16]={};
  auto add=[&](int v,int c){col[v]=c;for(int w:bad[v])conflict[w][c]++;int k=loc[v];if(k>=0){int l=free.back();free[k]=l;loc[l]=k;free.pop_back();loc[v]=-1;}};
  auto del=[&](int v){int c=col[v];col[v]=-1;for(int w:bad[v])conflict[w][c]--;loc[v]=free.size();free.push_back(v);};
  for(int i=0;i<336;i++){free.push_back(i);loc[i]=i;}
  if(run>3&&roll(3)==0){for(int i=0;i<336;i++)if(bestSol[i]>=0&&roll(16)>0)add(i,bestSol[i]);}
  else{auto rs=seeds[roll(seeds.size())];shuffle(rs.begin(),rs.end(),rng);rs.resize(C);for(int i=0;i<336;i++){
   vector<int> poss;for(int c=0;c<C;c++){auto[a,b]=all[rs[c]];if((a>>cell[i].first)&(b>>cell[i].second)&1)poss.push_back(c);}if(!poss.empty())add(i,poss[roll(poss.size())]);}}
  int local=free.size(),stall=0;
  for(int step=1;step<65000;step++){
   int miss=free.size();if(miss<global){global=miss;bestSol=col;printf("%d %d free %d\n",run,step,global);fflush(stdout);
    if(!miss){char filename[80];snprintf(filename,sizeof(filename),"verified%d-partial-%d.txt",C,seed);auto out=fopen(filename,"w");for(int c=0;c<C;c++){int a=0,b=0;for(int i=0;i<336;i++)if(col[i]==c){a|=1<<cell[i].first;b|=1<<cell[i].second;}fprintf(out,"%d %d\n",a,b);}fclose(out);return 0;}}
   if(miss<local)local=miss,stall=0;else stall++;
   if(stall>6500)break;
   int best=9999,pv=-1,pc=-1,ties=0;
   for(int v:free)for(int c=0;c<C;c++){int n=conflict[v][c];if(tabu[v][c]>step&&miss-1+n>=local)continue;
    int s=n;if(s<best){best=s;pv=v;pc=c;ties=1;}else if(s==best&&roll(++ties)==0){pv=v;pc=c;}}
   if(pv<0||roll(190)==0){pv=free[roll(miss)];pc=roll(C);}
   int old=miss;add(pv,pc);for(int w:bad[pv])if(col[w]==pc){del(w);tabu[w][pc]=step+3+roll(11)+old/3;}
  }
 }
}
