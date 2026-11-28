#include <algorithm>
#include <array>
#include <bit>
#include <chrono>
#include <cstdint>
#include <fstream>
#include <iostream>
#include <numeric>
#include <random>
#include <vector>
using namespace std;
using Bits=array<uint64_t,12>;struct G{int a,b,op;};using Graph=array<G,63>;
mt19937 rng;Bits goal{};array<Bits,89> wire{};int seed;
int rnd(int n){return uniform_int_distribution<int>(0,n-1)(rng);}
Bits apply(const Bits&a,const Bits&b,int op){Bits v;for(size_t k=0;k<v.size();k++)v[k]=op?a[k]|b[k]:a[k]&b[k];return v;}
void evaluate(const Graph&g,int skip=-1,int fixed=0){
 for(int i=0;i<63;i++){auto [a,b,o]=g[i];if(i==skip)wire[i+26].fill(fixed?~0ull:0ull);else wire[i+26]=apply(wire[a],wire[b],o);}
}
int diff(const Bits&a,const Bits&b,const Bits&obs,int bound){int r=0;for(size_t k=0;k<a.size();k++){r+=popcount((a[k]^b[k])&obs[k]);if(r>bound)return r;}return r;}
Bits everything(){Bits b;b.fill(~0ull);b[11]=(1ULL<<(756-704))-1;return b;}
Graph fresh(){
 Graph g;int size=0;auto gate=[&](int a,int b,int op){g[size++]={a,b,op};return 25+size;};
 vector<int> ls(13),out; iota(ls.begin(),ls.end(),0);shuffle(ls.begin(),ls.end(),rng);bool dual=rnd(2);int dropped=rnd(13);
 auto join=[&](vector<int>x){while(x.size()>1){int i=rnd(x.size());int a=x[i];x.erase(x.begin()+i);i=rnd(x.size());int b=x[i];x[i]=gate(a,b,1);}return x[0];};
 for(int l:ls){vector<int>x;for(int d:{0,1,3,9})x.push_back(dual?13+(l-d+13)%13:(l+d)%13);if(l==dropped)x.erase(x.begin()+rnd(4));out.push_back(gate(dual?l:13+l,join(x),0));}
 join(out);if(size!=63)abort();return g;
}
void reorder(Graph&g){
 vector<int> rem(62);iota(rem.begin(),rem.end(),0);array<int,89> map;map.fill(-1);for(int j=0;j<26;j++)map[j]=j;Graph h;
 for(int j=0;j<62;j++){int avail=0,t=-1;for(int k=0;k<(int)rem.size();k++){auto e=g[rem[k]];if(map[e.a]>=0&&map[e.b]>=0&&rnd(++avail)==0)t=k;}
  int i=rem[t];auto e=g[i];h[j]={map[e.a],map[e.b],e.op};map[26+i]=26+j;rem.erase(rem.begin()+t);}
 auto e=g[62];h[62]={map[e.a],map[e.b],e.op};g=h;
}
void save(const Graph&g){ofstream f("solved-"+to_string(seed)+".txt");for(auto [a,b,o]:g)f<<a<<" "<<b<<" "<<o<<"\n";}
int main(int argc,char**argv){
 seed=atoi(argv[1]);rng.seed(seed);int secs=atoi(argv[2]);ifstream z("rows.txt");for(int i=0;i<756;i++){int m;z>>m;for(int j=0;j<26;j++)if((m>>j)&1)wire[j][i/64]|=1ull<<(i%64);if(i<52)goal[i/64]|=1ull<<(i%64);}
 auto tm=chrono::steady_clock::now();auto elapsed=[&](){return chrono::duration<double>(chrono::steady_clock::now()-tm).count();};int it=0,restarts=0,neutrals=0,disturb=0;Bits all=everything();
 while(elapsed()<secs){
  Graph g=fresh();reorder(g);int score=1;++restarts;
  for(int pass=0;pass<3200&&elapsed()<secs;pass++,it++){
   if(pass&&pass%63==0)reorder(g);
   evaluate(g);score=diff(wire[88],goal,all,1000);
   if(!score){save(g);cerr<<"FOUND "<<it<<endl;return 0;}
   array<int,89> used{};used[88]=1;for(int i=62;i>=0;i--)if(used[i+26]){used[g[i].a]++;used[g[i].b]++;}
   int q=rnd(63);if(!used[q+26]&&rnd(100)<75)continue;
   Bits cur=wire[26+q];evaluate(g,q,0);Bits lo=wire[88];evaluate(g,q,1);Bits obs;int outer=0;
   for(int k=0;k<12;k++){obs[k]=(lo[k]^wire[88][k])&all[k];outer+=popcount((lo[k]^goal[k])&~obs[k]&all[k]);}
   evaluate(g);bool layered=(rnd(100)<45);vector<int> children;
   if(layered){for(int j:{g[q].a,g[q].b})if(j>=26&&used[j]==1)children.push_back(j-26);for(int j=0;j<q;j++)if(!used[j+26])children.push_back(j);}
   int inner=children.empty()?-1:children[rnd(children.size())];int maxw=(inner<0?q:inner)+26;
   int c=0,oop=0;Bits mask=obs;
   if(inner>=0){do c=rnd(q+26);while(c==inner+26);oop=rnd(2);for(int k=0;k<12;k++){uint64_t forced=oop?wire[c][k]:~wire[c][k];outer+=popcount((oop?~goal[k]:goal[k])&obs[k]&forced);mask[k]&=~forced;}}
   int allowance=min(9,score+(rnd(100)<4?1+rnd(3):0));if(outer>allowance)continue;
   int best=allowance+1,ties=0;G pick{};
   for(int a=0;a<maxw;a++)for(int b=a+1;b<maxw;b++)for(int op=0;op<2;op++){
    const G &old=g[inner<0?q:inner];if(inner<0&&old.op==op&&((old.a==a&&old.b==b)||(old.a==b&&old.b==a)))continue;
    int e=outer;bool changed=false;
    for(int k=0;k<12;k++){auto v=op?(wire[a][k]|wire[b][k]):(wire[a][k]&wire[b][k]);if(inner>=0)v=oop?v|wire[c][k]:v&wire[c][k];if(v!=cur[k])changed=true;e+=popcount((v^goal[k])&mask[k]);if(e>min(allowance,best))break;}
    if(e>allowance||e>best||(!changed&&rnd(200)!=0))continue;
    if(e<best){ties=0;best=e;}if(!rnd(++ties))pick={a,b,op};
   }
   if(!ties)continue;
   if(best==score)neutrals++;else disturb++;
   if(inner<0)g[q]=pick;else{g[inner]=pick;g[q]={26+inner,c,oop};}
   if(!best){evaluate(g);if(!diff(wire[88],goal,all,999)){save(g);cerr<<"FOUND "<<it<<endl;return 0;}}
  }
 }
 cerr<<"steps "<<it<<" restarts "<<restarts<<" neutral "<<neutrals<<" changing "<<disturb<<endl;
}
