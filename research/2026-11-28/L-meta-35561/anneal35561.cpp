#include <algorithm>
#include <array>
#include <bit>
#include <cmath>
#include <cstdio>
#include <cstdlib>
#include <random>
using namespace std;
struct Gate {int a,b,op;};
using Net=array<Gate,14>;
using Table=array<unsigned long long,4>;
Table src[8]{}, target{},boundary{};
mt19937 rng(35561);
int roll(int n){return rng()%n;}
int score(const Net& g){
  Table w[22];copy(src,src+8,w);int err=0;
  for(int i=0;i<14;i++)for(int k=0;k<4;k++){
    auto a=w[g[i].a][k],b=w[g[i].b][k];
    w[i+8][k]=g[i].op==2?~a:g[i].op==1?a&b:a|b;
  }
  for(int k=0;k<4;k++){
    auto e=w[21][k]^target[k];
    err+=popcount(e)+4*popcount(e&boundary[k]);
  }
  return err;
}
int main(int argc, char** argv){
  if(argc>1)rng.seed(atoi(argv[1]));
  int edges[]={9,17,18,33,34,48,65,72,80,96,129,130,132,136,144};
  auto f=[&](int x){for(auto e:edges)if((x&e)==e)return true;return false;};
  for(int x=0;x<256;x++){
    auto bit=1ull<<(x%64);int k=x/64;
    for(int j=0;j<8;j++)if((x>>j)&1)src[j][k]|=bit;
    bool y=f(x),p=true;if(y)target[k]|=bit;
    for(int j=0;j<8;j++)if(bool(x&(1<<j))==y && f(x^(1<<j))==y)p=false;
    if(p)boundary[k]|=bit;
  }
  Gate seed[15];for(auto &g:seed)if(scanf("%d%d%d",&g.a,&g.b,&g.op)!=3)return 1;
  int best=1000;Net closest{};
  for(int n=0;n<3500;n++){
    Net g;int drop=roll(14),rep=roll(2)?seed[drop].a:seed[drop].b;
    auto remap=[&](int a){return a==drop+8?rep:a>drop+8?a-1:a;};
    for(int i=0;i<15;i++)if(i!=drop)g[i-(i>drop)]={remap(seed[i].a),remap(seed[i].b),seed[i].op};
    if(n%3==1)g=closest;
    int neg=argc>2?-1:roll(14);for(auto &t:g)if(t.op==2)t.op=roll(2);
    if(neg>=0)g[neg].op=2;int val=score(g);
    for(int step=0;step<2200;step++){
      Net h=g;int pos=neg;
      for(int m=1+(roll(5)==0);m--;){
        int i=roll(14),s=roll(10);
        if(s==0 && pos>=0){h[pos].op=roll(2);h[i].op=2;pos=i;}
        else if(s==1&&i!=pos)h[i].op^=1;
        else if(s<6||i==pos)h[i].a=roll(8+i);
        else h[i].b=roll(8+i);
      }
      int v=score(h);
      if(v<best){best=v;closest=h; if(auto f=fopen("near14.txt","w")){for(auto t:h)fprintf(f,"%d %d %d\n",t.a,t.b,t.op);fclose(f);}printf("%d score %d\n",n,v);fflush(stdout);}
      if(!v){for(auto t:h)printf("%d %d %d\n",t.a,t.b,t.op);return 0;}
      if(v<=val||roll(100000)<1e5*exp((val-v)/(0.6+2.5*(1-step/2200.)))){g=h;neg=pos;val=v;}
    }
  }
}
