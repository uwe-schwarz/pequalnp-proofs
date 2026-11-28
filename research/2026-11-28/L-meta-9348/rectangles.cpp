#include <array>
#include <bit>
#include <cstdint>
#include <cstdio>
#include <set>
using namespace std;
int main(){constexpr int n=21,N=1<<21,full=N-1;
int rows[]={1179809,262467,524934,1049868,2585,5170,10340,20680,41360,82720,165440,330880,661760,1323520,549889,1099778,102405,204810,409620,819240,1638480};
static int common[N];common[0]=full;set<int> seen;int tally[22][22]={};
for(int r=1;r<N;r++){
 int c=common[r]=common[r&(r-1)]&~rows[countr_zero((unsigned)r)];
 if(!c||!seen.insert(c).second)continue;int rr=0;for(int i=0;i<n;i++)if(!(rows[i]&c))rr|=1<<i;printf("%d %d\n",rr,c);tally[popcount((unsigned)rr)][popcount((unsigned)c)]++;
}
for(int i=1;i<=21;i++)for(int j=1;j<=21;j++)if(tally[i][j])fprintf(stderr,"%d x %d %d area %d\n",i,j,tally[i][j],i*j);
}
