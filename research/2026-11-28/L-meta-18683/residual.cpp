#include <algorithm>
#include <array>
#include <bit>
#include <cstdlib>
#include <cstdio>
#include <set>
#include <vector>
using namespace std;
const int E[16]={513,1025,18,258,36,1028,72,136,272,1040,288,544,192,1088,640,768};
int count(int s){return popcount((unsigned)s);}
struct Atom{int p,z,v;};
int main(int argc,char**argv){
 int maxRows=argc>1?atoi(argv[1]):13, shared=argc>2?atoi(argv[2]):0;
 int lowerEdges=argc>3?atoi(argv[3]):1,upperEdges=argc>4?atoi(argv[4]):7;
 int qualified=0,processed=0,networks=0,matched=0;
 for(int outside=1;outside<2047;outside++){
  vector<int>pos,neg;int neighbors[11]={},support=0;
  for(int e:E)if(!(e&outside)){pos.push_back(e);support|=e;}else{
   for(int v=0;v<11;v++)if((outside&e)&(1<<v))neighbors[v]|=e&~outside;
  }
  int m=pos.size(), budget=m+5-count(outside);
  if(m<lowerEdges||m>upperEdges||budget<count(support)-1)continue;
  bool privateEdge=true;
  for(int v=0;v<11;v++)if((outside>>v&1)&&!neighbors[v])privateEdge=false;
  if(!privateEdge)continue;
  for(int set=support;;set=(set-1)&support){
   int maximal=0;bool independent=true;
   for(int e:pos){if((set&e)==e){independent=false;break;}if(e&set)maximal|=e;}
   if(independent && !(support&~(maximal|set)))neg.push_back(set);
   if(!set)break;
  }
  qualified++;
  if(m+(int)neg.size()>maxRows)continue;
  processed++;
  vector<Atom>atoms;
  auto add=[&](int bits){
   int p=0,z=0;
   for(int j=0;j<m;j++)if(pos[j]&bits)p|=1<<j;
   for(int j=0;j<(int)neg.size();j++)if(!(neg[j]&bits))z|=1<<j;
   if(!p||!z)return;
   for(auto a:atoms)if(!(p&~a.p)&&!(z&~a.z))return;
   atoms.erase(remove_if(atoms.begin(),atoms.end(),[&](auto a){return !(a.p&~p)&&!(a.z&~z);}),atoms.end());
   atoms.push_back({p,z,bits});
  };
  for(int v=0;v<11;v++)if(support>>v&1)add(1<<v);
  for(int v=0;v<11;v++)for(int s=neighbors[v]&support;s;s=(s-1)&neighbors[v]&support)add(s);
  struct Bonus{int a,b,op,p,z;};vector<Bonus>extra={{-1,-1,-1,0,0}};
  if(shared){
   for(int a=0;a<(int)atoms.size();a++)for(int b=0;b<a;b++)for(int op=0;op<2;op++){
    auto x=atoms[a],y=atoms[b];int p=op?(x.p&y.p):(x.p|y.p),z=op?(x.z|y.z):(x.z&y.z);
    if(!p||!z)continue;
    bool dom=false;for(auto t:atoms)if(!(p&~t.p)&&!(z&~t.z))dom=true;
    for(auto t:extra)if(!(p&~t.p)&&!(z&~t.z))dom=true;
    if(dom)continue;
    extra.erase(remove_if(extra.begin()+1,extra.end(),[&](auto t){return !(t.p&~p)&&!(t.z&~z);}),extra.end());
    extra.push_back({a,b,op,p,z});
   }
  }
  int P=1<<m,N=1<<neg.size(),best=100;vector<unsigned char>cost(P*N);vector<int>how(P*N);
  for(auto bonus:extra){
   ++networks;
   if(bonus.a>=0)atoms.push_back({bonus.p,bonus.z,-1});
   fill(cost.begin(),cost.end(),100);fill(how.begin(),how.end(),0);
   for(int i=0;i<(int)atoms.size();i++){auto a=atoms[i];for(int p=a.p;p;p=(p-1)&a.p)for(int z=a.z;z;z=(z-1)&a.z)cost[p*N+z]=1;}
   for(int p=1;p<P;p++)for(int z=1;z<N;z++){
    int idx=p*N+z;if(cost[idx]==1)continue;
    int v=100,split=0;
    int anchor=p&-p;for(int t=(p-1)&p;t>=anchor;t=(t-1)&p)if((t&anchor)&&cost[t*N+z]+cost[(p^t)*N+z]<v){v=cost[t*N+z]+cost[(p^t)*N+z];split=t;if(v==2)break;}
    anchor=z&-z;if(v>2)for(int t=(z-1)&z;t>=anchor;t=(t-1)&z)if((t&anchor)&&cost[p*N+t]+cost[p*N+(z^t)]<v){v=cost[p*N+t]+cost[p*N+(z^t)];split=-t;if(v==2)break;}
    cost[idx]=v;how[idx]=split;
   }
   int gates=cost.back()-1+(bonus.a>=0);
   if(gates<best && gates<=budget){
    printf("RELAXED outside %d edges %d budget %d gates %d bonus",outside,m,budget,gates);
    if(bonus.a>=0)printf(" %d %d %d",bonus.op,atoms[bonus.a].v,atoms[bonus.b].v);else printf(" none");
    auto visit=[&](auto&&self,int p,int z)->void{
     int s=how[p*N+z];
     if(!s){for(auto a:atoms)if(!(p&~a.p)&&!(z&~a.z)){printf(" %d",a.v);return;}abort();}
     printf(" %s",s>0?"OR":"AND");
     if(s>0){self(self,s,z);self(self,p^s,z);}else{self(self,p,-s);self(self,p,z^-s);}
    };
    visit(visit,P-1,N-1);puts("");fflush(stdout);
   }
   best=min(best,gates);
   if(bonus.a>=0)atoms.pop_back();
  }
  if(best<=budget)matched++;
 }
 printf("complete selections %d of %d, formula libraries %d, within relaxed budget %d\n",processed,qualified,networks,matched);
}
