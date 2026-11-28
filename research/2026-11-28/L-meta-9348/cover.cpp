#include <algorithm>
#include <array>
#include <bit>
#include <cstdint>
#include <cstdio>
#include <cstdlib>
#include <random>
#include <vector>
using namespace std;using U=uint64_t;using Bits=array<U,6>;
struct Rect{int a,b,id,area;Bits m{};vector<int> cells;};
const int rows[]={1179809,262467,524934,1049868,2585,5170,10340,20680,41360,82720,165440,330880,661760,1323520,549889,1099778,102405,204810,409620,819240,1638480};
vector<Rect>g;vector<int>cover[336];int ids[21][21];mt19937 rng;int rr(int n){return rng()%n;}
int main(int argc,char**argv){int seed=atoi(argv[1]),cap=atoi(argv[2]),area=atoi(argv[3]),iters=atoi(argv[4]);rng.seed(seed);int m=0;
 for(int i=0;i<21;i++)for(int j=0;j<21;j++)ids[i][j]=(rows[i]>>j&1)?-1:m++;
 FILE*f=fopen("maximal.txt","r");int a,b,id=0;
 while(fscanf(f,"%d%d",&a,&b)==2){int t=popcount((unsigned)a)*popcount((unsigned)b);Rect R{a,b,id++,t};if(t<area)continue;
  for(int i=0;i<21;i++)if(a>>i&1)for(int j=0;j<21;j++)if(b>>j&1){int v=ids[i][j];if(v<0)abort();R.cells.push_back(v);R.m[v/64]|=1ull<<(v%64);cover[v].push_back(g.size());}g.push_back(R);}
 fclose(f);int best=337;vector<int>elite;vector<int> freq(m,1);
 for(int restart=0;restart<iters;restart++){
  vector<int>net;array<int,336> cnt{};vector<int> tabu(g.size(),-100),since(cap,-100);
  auto put=[&](int r,int sign){for(int p:g[r].cells)cnt[p]+=sign;};
  if(!elite.empty()&&rr(3)){net=elite;for(int i=0;i<1+rr(5);i++)net[rr(cap)]=rr(g.size());for(int r:net)put(r,1);}
  else{for(int j=0;j<cap;j++){int bestId=0,score=-1;for(int n=0;n<300;n++){int r=rr(g.size()),s=0;for(int p:g[r].cells)if(!cnt[p])s+=6;s+=rr(17);if(s>score)score=s,bestId=r;}net.push_back(bestId);put(bestId,1);}}
  for(int step=0;step<700;step++){
   vector<int>un;Bits uncovered{},hard{};int hfreq=1;
   for(int i=0;i<m;i++)if(!cnt[i]){un.push_back(i);uncovered[i/64]|=1ull<<(i%64);if(freq[i]>hfreq)hfreq=freq[i];}
   int miss=un.size();if(miss<best){best=miss;elite=net;char file[70];snprintf(file,sizeof(file),"best-%d-%d.txt",cap,seed);auto out=fopen(file,"w");for(int r:net)fprintf(out,"%d ",g[r].id);fclose(out);printf("restart %d step %d missed %d\n",restart,step,miss);fflush(stdout);if(!miss)return 0;}
   if(step%31==0){for(int p:un)freq[p]++;if(hfreq>45)for(int &w:freq)w=1+w/2;}
   int pivot=un[rr(miss)];for(int j=0;j<2;j++){int q=un[rr(miss)];if(freq[q]>freq[pivot])pivot=q;}
   for(int p:un)if(freq[p]+2>=hfreq)hard[p/64]|=1ull<<(p%64);
   vector<Bits>unique(cap);array<int,24>bad{};for(int j=0;j<cap;j++){for(int p:g[net[j]].cells)if(cnt[p]==1){unique[j][p/64]|=1ull<<(p%64);bad[j]++;}}
   int gainBest=-99999,newr=-1,removed=-1;auto &opts=cover[pivot];int samples=min<int>(opts.size(),220);int start=rr(opts.size()),stride=1;
   if(samples<(int)opts.size())stride=1+rr(11); 
   for(int i=0;i<samples;i++){int r=opts[(start+i*stride)%opts.size()];if(tabu[r]>=step)continue;
    int gain=0,bonus=0;for(int v=0;v<6;v++){gain+=popcount(g[r].m[v]&uncovered[v]);bonus+=popcount(g[r].m[v]&hard[v]);}
    for(int z=0;z<cap;z++){if(since[z]>step)continue;
     int lost=bad[z];for(int v=0;v<6;v++)lost-=popcount(g[r].m[v]&unique[z][v]);
     int value=16*(gain-lost)+2*bonus+rr(16);if(value>gainBest){gainBest=value;removed=z;newr=r;}
    }
   }
   if(newr<0){removed=rr(cap);newr=opts[rr(opts.size())];}
   tabu[net[removed]]=step+4+rr(18);since[removed]=step+rr(3);put(net[removed],-1);put(newr,1);net[removed]=newr;
   if(step>120&&miss>best+10&&rr(10)==0)break;
  }
 }
}
