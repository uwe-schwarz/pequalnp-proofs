#include <algorithm>
#include <array>
#include <bit>
#include <cstdio>
#include <vector>
using namespace std;using U=unsigned long long;using Bits=array<U,6>;
const int rows[]={1179809,262467,524934,1049868,2585,5170,10340,20680,41360,82720,165440,330880,661760,1323520,549889,1099778,102405,204810,409620,819240,1638480};
vector<pair<int,int>>cells;array<Bits,336>E;int maxs=0;long nodes=0;
bool pop(Bits &b,int &v){for(int i=0;i<6;i++)if(b[i]){v=i*64+countr_zero(b[i]);b[i]&=b[i]-1;return true;}return false;}
void go(Bits P,int k){
 nodes++;if(k>maxs){maxs=k;printf("clique %d nodes %ld\n",k,nodes);fflush(stdout);}
 Bits rest=P;vector<pair<int,int>>order;int v;
 for(int c=1;;c++){Bits cand=rest;bool any=false;
 while(pop(cand,v)){any=true;rest[v/64]^=1ull<<(v%64);order.emplace_back(v,c);for(int i=0;i<6;i++)cand[i]&=~E[v][i];}
 if(!any)break;}
 for(int t=order.size()-1;t>=0;t--){auto[v,c]=order[t];if(k+c<=maxs)return;Bits n;for(int i=0;i<6;i++)n[i]=P[i]&E[v][i];go(n,k+1);P[v/64]^=1ull<<(v%64);}
}
int main(){for(int a=0;a<21;a++)for(int b=0;b<21;b++)if(!(rows[a]>>b&1))cells.emplace_back(a,b);
for(int i=0;i<336;i++)for(int j=0;j<336;j++){auto[a,b]=cells[i];auto[c,d]=cells[j];if((rows[a]>>d&1)||(rows[c]>>b&1))E[i][j/64]|=1ull<<(j%64);}
Bits p;p.fill(~0ull);p[5]=(1ull<<16)-1;go(p,0);printf("exact clique %d nodes %ld\n",maxs,nodes);}
