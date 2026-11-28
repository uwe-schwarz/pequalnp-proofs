#include <array>
#include <algorithm>
#include <bit>
#include <cassert>
#include <cstdio>
#include <cstdlib>
#include <vector>
using namespace std;
using U=unsigned long long;
using Candidates=array<U,3>;
using Board=array<U,6>;
int rows[21];
int x[168],y[168];
Candidates options[336]{};
Board rectangles[168];
vector<int> chosen;
long long nodes;
int count(Board a){int s=0;for(auto w:a)s+=popcount(w);return s;}
void visit(Board left, Candidates available, int budget){
    nodes++;
    int target=count(left);
    if(!target){
        assert(chosen.size()<=14);
        for(int i=0;i<21;i++)for(int j=0;j<21;j++){
            bool c=false;
            for(int v:chosen)c|=bool(x[v]>>i&y[v]>>j&1);
            assert(c==!(rows[i]>>j&1));
        }
        for(int v:chosen)printf("(%d,%d) ",x[v],y[v]);
        puts("");exit(0);
    }
    if(!budget||target>budget*36)return;
    array<int,37> gains{};
    for(int i=0;i<3;i++)for(U q=available[i];q;q&=q-1){
        int v=64*i+countr_zero(q),g=0;
        for(int j=0;j<6;j++)g+=popcount(rectangles[v][j]&left[j]);
        gains[g]++;
    }
    int slots=budget, top=0;
    for(int g=36;slots&&g;g--){int n=min(gains[g],slots);top+=g*n;slots-=n;}
    if(top<target)return;
    int best=999;Candidates candidates{};
    for(int i=0;i<6;i++)for(U q=left[i];q;q&=q-1){
        auto &o=options[64*i+countr_zero(q)];
        Candidates c{};int n=0;
        for(int j=0;j<3;j++){c[j]=o[j]&available[j];n+=popcount(c[j]);}
        if(n<best){if(!n)return;best=n;candidates=c;}
    }
    for(int j=0;j<3;j++)for(U q=candidates[j];q;q&=q-1){
        int v=64*j+countr_zero(q);
        available[j]&=~(q&-q);
        Board next=left;for(int k=0;k<6;k++)next[k]&=~rectangles[v][k];
        chosen.push_back(v);visit(next,available,budget-1);chosen.pop_back();
    }
}
int main(){
    array<int,9> seed;
    for(int i=0;i<3;i++)assert(scanf("%d",&seed[i])==1);
    for(int v=0;v<168;v++)assert(scanf("%d%d",&x[v],&y[v])==2);
    int cell=0;Board all{};
    for(int i=0;i<21;i++){
        rows[i]=((1179809u<<i)|(1179809u>>(21-i)))&2097151;
        for(int j=0;j<21;j++){
            if(rows[i]>>j&1)continue;
            all[cell/64]|=1ull<<(cell%64);
            for(int v=0;v<168;v++)if(x[v]>>i&y[v]>>j&1){
                options[cell][v/64]|=1ull<<(v%64);
                rectangles[v][cell/64]|=1ull<<(cell%64);
            }
            cell++;
        }
    }
    assert(cell==336);
    int n;assert(scanf("%d",&n)==1);
    for(int k=0;k<n;k++){
        for(int i=3;i<9;i++)assert(scanf("%d",&seed[i])==1);
        int fixed=0;for(int i:{0,3,6})fixed|=x[seed[i]]&x[seed[i+1]]&x[seed[i+2]];
        assert(popcount((unsigned)fixed)==3);
        chosen.assign(seed.begin(),seed.end());
        sort(chosen.begin(),chosen.end()); chosen.erase(unique(chosen.begin(),chosen.end()),chosen.end());
        Board left=all;Candidates pool{};
        for(int v:chosen)for(int j=0;j<6;j++)left[j]&=~rectangles[v][j];
        for(int v=0;v<168;v++)if(!(x[v]&fixed))pool[v/64]|=1ull<<(v%64);
        visit(left,pool,14-chosen.size());
    }
    printf("exhausted %d anchor cases, %lld nodes, no cover\n",n,nodes);
}
