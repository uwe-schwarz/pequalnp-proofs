#include <algorithm>
#include <array>
#include <bit>
#include <cstdio>
#include <cstdlib>
#include <random>
#include <vector>
using namespace std;
using Coloring=array<int,336>;
const int rows[]={1179809,262467,524934,1049868,2585,5170,10340,20680,41360,82720,165440,330880,661760,1323520,549889,1099778,102405,204810,409620,819240,1638480};
vector<int> adj[336];
vector<pair<int,int>> cell,rect;
mt19937 rng;
int rnd(int n){return rng()%n;}
int main(int argc,char**argv){
 int seed=atoi(argv[1]),runs=atoi(argv[2]),steps=atoi(argv[3]);rng.seed(seed);
 for(int i=0;i<21;i++)for(int j=0;j<21;j++)if(!(rows[i]>>j&1))cell.emplace_back(i,j);
 for(int i=0;i<336;i++)for(int j=0;j<336;j++){auto[a,b]=cell[i];auto[c,d]=cell[j];if((rows[a]>>d&1)||(rows[c]>>b&1))adj[i].push_back(j);}
 int a,b;FILE*f=fopen("maximal.txt","r");while(fscanf(f,"%d%d",&a,&b)==2)rect.emplace_back(a,b);fclose(f);
 vector<vector<int>> bases;f=fopen("pool.txt","r");while(fscanf(f,"%d",&a)==1){vector<int>s{a};for(int j=1;j<14;j++){if(fscanf(f,"%d",&a)!=1)return 2;s.push_back(a);}bases.push_back(s);}fclose(f);
 vector<Coloring> pop;vector<int> score;int record=1000,holes=4;
 for(int run=0;run<runs;run++){
  Coloring col;col.fill(-1);array<int,336>order;for(int i=0;i<336;i++)order[i]=i;shuffle(order.begin(),order.end(),rng);
  if(pop.size()<8||rnd(4)==0){auto x=bases[rnd(bases.size())];for(int i:order){auto[a,b]=cell[i];int n=0;for(int c=0;c<14;c++)if((rect[x[c]].first>>a)&(rect[x[c]].second>>b)&1)if(rnd(++n)==0)col[i]=c;}}
  else if(rnd(4)==0){col=pop[rnd(pop.size())];for(int i:order)if(rnd(21)==0)col[i]=-1;}
  else{
   int p0=rnd(pop.size()),p1=rnd(pop.size());if(p0==p1)p1=(p1+1)%pop.size();
   int pp[2]={p0,p1};
   for(int k=0;k<14;k++){auto &p=pop[pp[k%2]];int counts[14]={};for(int i:order)if(col[i]<0)counts[p[i]]++;
    int chosen=0;for(int c=1;c<14;c++)if(counts[c]+rnd(5)>counts[chosen]+rnd(5))chosen=c;
    for(int i:order)if(col[i]<0&&p[i]==chosen)col[i]=k;
   }
  }
  int conflict[336][14]={},tabu[336][14]={};
  for(int i:order)if(col[i]>=0)for(int j:adj[i])conflict[j][col[i]]++;
  for(int i:order)if(col[i]<0){int best=9999,win=0,n=0;for(int c=0;c<14;c++){if(conflict[i][c]<best)best=conflict[i][c],win=c,n=1;else if(conflict[i][c]==best&&rnd(++n)==0)win=c;}col[i]=win;for(int j:adj[i])conflict[j][win]++;}
  int count=0;for(int i:order)count+=conflict[i][col[i]];count/=2;int best=count,stuck=0;Coloring bestCol=col;
  for(int t=1;t<steps;t++){
   if(count<best)best=count,bestCol=col,stuck=0;else stuck++;
   if(count<record){record=count;printf("run %d step %d edges %d\n",run,t,record);fflush(stdout);}
   if(count<=7){Coloring valid=col;int dropped=0;
    while(true){int worst=0,win=-1,n=0;for(int i:order)if(valid[i]>=0){int bad=0;for(int j:adj[i])bad+=valid[j]==valid[i];if(bad>worst)worst=bad,win=i,n=1;else if(bad&&bad==worst&&rnd(++n)==0)win=i;}
     if(win<0)break;valid[win]=-1;if(++dropped>=holes)break;}
    if(dropped<holes){holes=dropped;char buf[80];snprintf(buf,sizeof(buf),dropped?"near-tabucol-%d-%d.txt":"verified14-tabucol-%d-%d.txt",seed,dropped);auto out=fopen(buf,"w");for(int c=0;c<14;c++){int a=0,b=0;for(int i:order)if(valid[i]==c){a|=1<<cell[i].first;b|=1<<cell[i].second;}fprintf(out,"%d %d\n",a,b);}fclose(out);printf("run %d step %d certified holes at most %d\n",run,t,holes);fflush(stdout);if(!dropped)return 0;}
   }
   if(stuck>3000)break;
   int delta=9999,win=-1,into=-1,n=0;
   for(int i:order){int c=col[i],m=conflict[i][c];if(!m)continue;
    for(int d=0;d<14;d++)if(d!=c){int v=conflict[i][d]-m;if(tabu[i][d]>=t&&count+v>=best)continue;if(v<delta)delta=v,win=i,into=d,n=1;else if(v==delta&&rnd(++n)==0)win=i,into=d;}}
   if(win<0)break;int old=col[win];col[win]=into;for(int j:adj[win]){conflict[j][old]--;conflict[j][into]++;}
   int tenure=3+rnd(10)+count/2;if(stuck>500)tenure+=rnd(stuck/100);tabu[win][old]=t+tenure;count+=delta;
  }
  if(pop.size()<32)pop.push_back(bestCol),score.push_back(best);
  else{int chosen=rnd(pop.size());for(int j=0;j<4;j++){int i=rnd(pop.size());if(score[i]>score[chosen])chosen=i;}if(best<=score[chosen]||rnd(9)==0)pop[chosen]=bestCol,score[chosen]=best;}
 }
}
