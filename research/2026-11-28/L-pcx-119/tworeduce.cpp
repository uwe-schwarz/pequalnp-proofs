#include <algorithm>
#include <array>
#include <bit>
#include <bitset>
#include <chrono>
#include <deque>
#include <iostream>
#include <map>
#include <set>
#include <unordered_map>
#include <unordered_set>
#include <vector>
using namespace std;
constexpr int N=4096;
using M=bitset<N>;
int par[N],bad[N],single[N],sides[2],split,froot; vector<int> crit[22],forces;
M critical[22],violated[22],F,sideMask[2],raw[N*2];M ALL=~M();
struct B{array<int,12>b{};int rank=0;void add(int x){while(x){int k=bit_width((unsigned)x)-1;if(!b[k]){b[k]=x;rank++;break;}x^=b[k];}}bool orth(int g){for(int x:b)if(par[x&g])return false;return true;}};
struct Flat{M m;int dim;};
deque<Flat> flats;unordered_map<M,int> ids;unordered_set<unsigned long long> visited;
vector<int> pleft,pright;
long long attempts=0,nodes=0,maxnodes=0;int solA=-1,solB=-1;
int indexFL(const M& m,int dim){if(m.none())return -1;auto [it,ins]=ids.emplace(m,flats.size());if(ins)flats.push_back({m,dim});return it->second;}
vector<int> avoid(int id,int other,int x,const M& lower){
 const auto& t=flats[id];if(!t.m[x])return {id};
 if(t.dim==0)return {};
 M req=lower&~flats[other].m;int p=req._Find_first();vector<int> out;
 if(p==N){ // This side is optional for covering F, but may be required by the axiom rules.
  p=-1;
 }
 B bs;if(p>=0)for(int y=req._Find_first();y<N;y=req._Find_next(y))bs.add(p^y);
 if(p>=0){B test=bs;test.add(x^p);if(test.rank==bs.rank)return {};}
 unordered_set<int> done;
 for(int g=1;g<N;g++){
 if(!bs.orth(g)||(p>=0&&!par[(x^p)&g]))continue;
 auto u=t.m&raw[2*g+1-par[x&g]];
 if(u==t.m||u.none())continue;int z=indexFL(u,t.dim-1);if(done.insert(z).second)out.push_back(z);
 }
 sort(out.begin(),out.end(),[&](int i,int j){return (flats[i].m&F).count()>(flats[j].m&F).count();});
 return out;
}
bool dfs(int a,int b){
 if(solA>=0||nodes>=maxnodes)return false;
 if(a>b)swap(a,b);auto key=((unsigned long long)a<<32)|b;if(!visited.insert(key).second)return false;
 nodes++;const M u=flats[a].m|flats[b].m;if((F&~u).any())return false;
 int in=0;M iw,ew[2];for(int k=0;k<22;k++){if((critical[k]&~u).none()){in|=1<<k;iw|=violated[k];}
 else for(int s=0;s<2;s++)if(!(split>>k&1)&&(sides[s]>>k&1))ew[s]|=violated[k];}
 M mustOut=u&~iw,needs=(~u)&((sideMask[0]&~ew[0])|(sideMask[1]&~ew[1]));
 bool admissible=mustOut.none()&&needs.none();
 bool reducible=false;
 if(admissible && flats[a].dim==11 && flats[b].dim==11){
    for(int k=4;k<22;k++)if((u^violated[k]).all()){reducible=true;break;}
 }
 if(admissible&&!reducible){solA=a;solB=b;return true;}
 // Recover all critical classes forced inside a candidate pair. Every point
 // in a constituent's affine hull is also mandatory, not only the given samples.
 M lower=F;int inMin=split;
 for(int it=0;it<25;it++){
   int old=inMin; M available[2];for(int k=0;k<22;k++)if(!(inMin>>k&1)&&!(split>>k&1))
     for(int t=0;t<2;t++)if(sides[t]>>k&1)available[t]|=violated[k];
   lower|=(sideMask[0]&~available[0])|(sideMask[1]&~available[1]);
   for(int k=0;k<22;k++)if(inMin>>k&1)lower|=critical[k];
   if((lower&~u).any())return false;
   M pre=lower;
   for(auto [x,y]:{pair{a,b},pair{b,a}}){
     M req=lower&~flats[y].m;int p=req._Find_first();if(p==N)continue;
     B bs;for(int i=req._Find_first();i<N;i=req._Find_next(i))bs.add(i^p);
     int vec[4096];vec[0]=p;int n=1;
     for(int q:bs.b)if(q){for(int t=0;t<n;t++)vec[t+n]=vec[t]^q;n*=2;}
     for(int i=0;i<n;i++)lower.set(vec[i]);
   }
   if((lower&mustOut).any())return false;
   for(int x=lower._Find_first();x<N;x=lower._Find_next(x)){int cand=in&bad[x];
     if(has_single_bit((unsigned)cand))inMin|=cand;}
   if(inMin==old && pre==lower)break;
 }
 if(admissible){
   for(auto [q,t]:{pair{a,b},pair{b,a}}){
     M req=lower&~flats[t].m;
     int p0=req._Find_first();B bs;if(p0<N)for(int v=req._Find_first();v<N;v=req._Find_next(v))bs.add(v^p0);
     unordered_set<int> got;
     for(int g=1;g<N;g++)if(bs.orth(g))for(int u0=0;u0<2;u0++)if(p0==N||par[g&p0]==u0){
       M sub=flats[q].m&raw[2*g+u0];
       if(sub.none()||sub==flats[q].m)continue;
       int id=indexFL(sub,flats[q].dim-1);
       if(got.insert(id).second&&dfs(id,t))return true;
       if(nodes>=maxnodes)return false;
     }
   }
   return false;
 }
 vector<int> removals;
 if(mustOut.any()){
 M immediate=mustOut&~(flats[a].m&flats[b].m);int x=(immediate.any()?immediate:mustOut)._Find_first();removals.push_back(x);
 }else{
 int best=23,choice=0;
 for(int x=needs._Find_first();x<N;x=needs._Find_next(x)){
 int usable=bad[x]&in&~inMin&~split&sides[par[x&froot]];
 int m=popcount((unsigned)usable);if(m<best){best=m;choice=usable;if(!m)break;}
 }
 if(!choice)return false;
 for(int k=0;k<22;k++)if(choice>>k&1)removals.push_back(crit[k][0]);
 }
 for(int x:removals){if(lower[x])continue;for(int a1:avoid(a,b,x,lower)){for(int b1:avoid(b,a1,x,lower)){
 if(dfs(a1,b1))return true;if(nodes>=maxnodes)return false;}}}
 return false;
}
int main(int argc,char**argv){
 froot=stoi(argv[1]);maxnodes=stoll(argv[2]);
 for(int x=0;x<N;x++){par[x]=popcount((unsigned)x)%2;int k=0;
 for(int i=0;i<4;i++,k++)if(!(x&(7<<(3*i))))bad[x]|=1<<k;
 for(int h=0;h<3;h++)for(int i=0;i<4;i++)for(int j=i+1;j<4;j++,k++)if((x&(1<<(3*i+h)))&&(x&(1<<(3*j+h))))bad[x]|=1<<k;
 for(int i=0;i<22;i++)if(bad[x]>>i&1)violated[i].set(x);
 if(has_single_bit((unsigned)bad[x])){int c=countr_zero((unsigned)bad[x]);crit[c].push_back(x);single[x]=1<<c;critical[c].set(x);}
 }
 for(int g=1;g<N;g++)for(int x=0;x<N;x++)raw[2*g+par[x&g]].set(x);
 for(int k=0;k<22;k++)for(int x:crit[k])sides[par[x&froot]]|=1<<k;
 split=sides[0]&sides[1];for(int x=0;x<N;x++){int s=par[x&froot];sideMask[s].set(x);
 if((single[x]&split)||!(sides[s]&bad[x])){F.set(x);forces.push_back(x);}}
 vector<pair<int,int>> starts;
 for(int g=1;g<N;g++){int piv[2]={-1,-1};B bs[2];for(int x:forces){int s=par[g&x];if(bs[s].rank==11)continue;if(piv[s]<0)piv[s]=x;bs[s].add(x^piv[s]);}
 for(int s=0;s<2;s++)if(bs[s].rank<11)for(int h=g+1;h<N;h++)if(bs[s].orth(h))
 for(int v=0;v<2;v++)if(piv[s]<0||par[piv[s]&h]==v)
 starts.push_back({indexFL(raw[2*g+1-s],11),indexFL(raw[2*h+v],11)});
 }
 cerr<<"starts "<<starts.size()<<endl;
 for(auto [a,b]:starts){attempts++;if(dfs(a,b)||nodes>=maxnodes)break;}
 cout<<"pivot "<<froot<<" starts "<<attempts<<"/"<<starts.size()<<" states "<<nodes<<" flats "<<flats.size()<<" ";
 if(solA>=0){cout<<"admissible dims "<<flats[solA].dim<<","<<flats[solB].dim<<"\n";for(int q:{solA,solB}){auto&u=flats[q].m;int p=u._Find_first();B bs;for(int x=u._Find_first();x<N;x=u._Find_next(x))bs.add(x^p);cout<<"origin "<<p<<" normals";for(int g=1;g<N;g++)if(bs.orth(g))cout<<" "<<g;cout<<"\n";}}
 else cout<<(nodes>=maxnodes?"limit":"excluded")<<"\n";
}
