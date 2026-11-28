#include <algorithm>
#include <array>
#include <bit>
#include <cstdio>
#include <cstdlib>
#include <numeric>
#include <random>
#include <set>
#include <utility>
#include <vector>
using namespace std;using U=uint64_t;using Bits=array<U,6>;struct Rec{int a,b;Bits m{};};
const int rows[]={1179809,262467,524934,1049868,2585,5170,10340,20680,41360,82720,165440,330880,661760,1323520,549889,1099778,102405,204810,409620,819240,1638480};
vector<Rec>rect;vector<pair<int,int>>cells;array<Bits,336>edge;vector<int>active,anchor;int n,q,maxNodes,nodes;bool timeout;array<Bits,20>allowed;array<int,336>assigned, sat;mt19937 rng;
bool solve(Bits un,int last,int left,bool skip){
 if(!left)return true;if(++nodes>maxNodes){timeout=true;return false;}
 int v=-1,best=-1,blocked=0;for(int b=0;b<6;b++)for(U x=un[b];x;x&=x-1){int i=64*b+countr_zero(x);
  if(sat[i]==(1<<q)-1 && ++blocked>int(skip))return false;int d=0;for(int k=0;k<6;k++)d+=popcount(edge[i][k]&un[k]);int rank=popcount((unsigned)sat[i])*512+d;if(rank>best){best=rank;v=i;}}
 int idx=v/64;U bit=1ull<<(v%64);un[idx]^=bit;
 for(int c=0;c<min(last+1,q);c++){if(sat[v]>>c&1)continue;
  auto saved=allowed[c];Bits change{};bool ok=true;for(int i=0;i<6;i++){change[i]=edge[v][i]&un[i]&~saved[i];allowed[c][i]|=change[i];for(U z=change[i];z;z&=z-1){int j=64*i+countr_zero(z);sat[j]|=1<<c;if(!skip&&sat[j]==(1<<q)-1)ok=false;}}
  assigned[v]=c;if(ok&&solve(un,max(last,c+1),left-1,skip))return true;
  for(int i=0;i<6;i++)for(U z=change[i];z;z&=z-1)sat[64*i+countr_zero(z)]^=1<<c;allowed[c]=saved;if(timeout)return false;
 }
 if(skip){assigned[v]=-1;if(solve(un,last,left-1,false))return true;}
 return false;
}
int main(int argc,char**argv){int seed=atoi(argv[1]),lo=atoi(argv[2]),hi=atoi(argv[3]);maxNodes=atoi(argv[4]);int stop=atoi(argv[5]);rng.seed(seed);
 int ids[21][21];for(int a=0;a<21;a++)for(int b=0;b<21;b++)if(!(rows[a]>>b&1)){ids[a][b]=cells.size();cells.emplace_back(a,b);}else ids[a][b]=-1;
 for(int i=0;i<336;i++)for(int j=0;j<336;j++){auto[a,b]=cells[i];auto[c,d]=cells[j];if((rows[a]>>d&1)||(rows[c]>>b&1))edge[i][j/64]|=1ull<<(j%64);}
 FILE*f=fopen("maximal.txt","r");int a,b;while(fscanf(f,"%d%d",&a,&b)==2){Rec r{a,b};for(int i=0;i<336;i++)if((a>>cells[i].first)&(b>>cells[i].second)&1)r.m[i/64]|=1ull<<(i%64);rect.push_back(r);}fclose(f);

 vector<int> hyper;for(int i=0;i<(int)rect.size();i++)if(popcount((unsigned)rect[i].a)==6&&popcount((unsigned)rect[i].b)==6)hyper.push_back(i);
 vector<vector<int>> bases;for(int arg=6;arg<argc;arg++){FILE*g=fopen(argv[arg],"r");if(!g)continue;vector<int>h;int v;while(fscanf(g,"%d",&v)==1)if(find(hyper.begin(),hyper.end(),v)!=hyper.end())h.push_back(v);fclose(g);if(h.size()>=6)bases.push_back(h);}
 int to=0,solves=0;
 for(int t=0;t<stop;t++){
   q=lo+rng()%(hi-lo+1);int k=14-q;auto cur=bases[rng()%bases.size()];shuffle(cur.begin(),cur.end(),rng);
   int changed=1+rng()%4;cur.resize(min<int>(cur.size(),max(0,k-changed)));
   while(cur.size()<k){int r=hyper[rng()%hyper.size()];if(find(cur.begin(),cur.end(),r)==cur.end())cur.push_back(r);}
   Bits un;un.fill(~U(0));un[5]=(1ull<<16)-1;for(int r:cur)for(int z=0;z<6;z++)un[z]&=~rect[r].m[z];
   int n=0;for(auto w:un)n+=popcount(w);nodes=0;timeout=false;for(auto &u:allowed)u.fill(0);sat.fill(0);
   bool permit=(t%3!=0);if(solve(un,0,n,permit)){
    array<pair<int,int>,20>newr{};bool vac=false;for(int z=0;z<6;z++)for(U x=un[z];x;x&=x-1){int j=64*z+countr_zero(x);if(assigned[j]<0){vac=true;continue;}auto &[a,b]=newr[assigned[j]];a|=1<<cells[j].first;b|=1<<cells[j].second;}
    char buf[120];snprintf(buf,sizeof(buf),vac?"one14-hyper-%d-%d.txt":"verified14-hyper-%d-%d.txt",seed,t);FILE*out=fopen(buf,"w");for(int r:cur)fprintf(out,"%d %d\n",rect[r].a,rect[r].b);for(int j=0;j<q;j++)if(newr[j].first)fprintf(out,"%d %d\n",newr[j].first,newr[j].second);fclose(out);printf("candidate %s\n",buf);fflush(stdout);if(!vac||++solves>=10)return 0;
   }to+=timeout;
   if(t%10000==0){printf("trial %d timeouts %d\n",t,to);fflush(stdout);}
 }
}
