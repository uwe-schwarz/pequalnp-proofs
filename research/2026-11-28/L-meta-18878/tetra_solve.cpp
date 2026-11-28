#include <algorithm>
#include <bit>
#include <cstdio>
#include <cstdlib>
#include <unordered_map>
#include <unordered_set>
#include <vector>
#include <array>
#include <numeric>
#include <string>
using namespace std;
using W=unsigned long long;using U=unsigned long long;
const vector<int> allLines={0,2,5,6,11,12}, offset={0,1,3,9};
vector<int> orig,labels;vector<W> origTable,atoms,posRows,negRows;int P,N,A;bool byNeg;long nodes=0;
struct Key{W s,p,n;bool operator==(const Key&o)const{return s==o.s&&p==o.p&&n==o.n;}};
struct Hash{size_t operator()(const Key&v)const{return (U(v.s)*12212843+v.p)*843257651+v.n;}};
vector<W> high,low;unordered_set<Key,Hash> lost;vector<vector<W>> differ; // for each positive row, each negative row, atoms high on positive and low on negative.
bool calc(W mask,W pos,W neg){
 if(!mask)return false;if(!neg){for(W z=pos;z;z&=z-1)if(!(mask&high[countr_zero(z)]))return false;return true;}if(!pos){for(W z=neg;z;z&=z-1)if(!(mask&low[countr_zero(z)]))return false;return true;}Key key{mask,pos,neg};if(lost.contains(key))return false;
 nodes++;for(W s=pos;s;s&=s-1)for(W t=neg;t;t&=t-1)if(!(differ[countr_zero(s)][countr_zero(t)]&mask)){lost.insert(key);return false;}
 if(has_single_bit(mask))return true;
 for(int op=0;op<2;op++){
  W alloc=op?neg:pos,all=op?pos:neg;W comp[32];int cs=0;
  for(W x=mask;x;x&=x-1)comp[cs++]=x&-x;
  for(W w=alloc;w;w&=w-1){int q=countr_zero(w);W forced=0;
   for(W h=all;h;h&=h-1){W d=(op?differ[countr_zero(h)][q]:differ[q][countr_zero(h)])&mask;if(has_single_bit(d))forced|=d;}
   if(popcount(forced)<2)continue;W join=0;int cnt=0;for(int k=0;k<cs;k++)if(comp[k]&forced)join|=comp[k];else comp[cnt++]=comp[k];comp[cnt++]=join;cs=cnt;
  }
  if(cs<=1)continue;
  W aa=0;int splits=1<<(cs-1);
  for(int gg=1;gg<splits;gg++){aa^=comp[countr_zero((unsigned)gg)];W bb=mask^aa,ca=0,cb=0;bool bad=false;
   for(W w=alloc;w;w&=w-1){int q=countr_zero(w);bool left=true,right=true;for(W h=all;h;h&=h-1){W d=op?differ[countr_zero(h)][q]:differ[q][countr_zero(h)];left&=bool(d&aa);right&=bool(d&bb);if(!left&&!right)break;}if(!left&&!right){bad=true;break;}if(left)ca|=(1ull<<q);if(right)cb|=(1ull<<q);}
   if(bad)continue;W amb=ca&cb,fa=ca&~amb,fb=cb&~amb;
   for(W z=amb;;z=(z-1)&amb){W lp=fa|z,rp=fb|(amb^z);
    if(op?(calc(aa,pos,lp)&&calc(bb,pos,rp)):(calc(aa,lp,neg)&&calc(bb,rp,neg)))return true;
    if(!z)break;}
  }
 }
 lost.insert(key);return false;
}
bool feasible(const vector<W>& ts){atoms=ts;high.assign(P,0);low.assign(N,0);for(int h=0;h<(int)ts.size();h++){for(int i=0;i<P;i++)if(ts[h]>>i&1)high[i]|=1ull<<h;for(int j=0;j<N;j++)if(!(ts[h]>>(P+j)&1))low[j]|=1ull<<h;}differ.assign(P,vector<W>(N));for(int i=0;i<P;i++)for(int j=0;j<N;j++)for(int h=0;h<(int)ts.size();h++)if((ts[h]>>i&1)&&!(ts[h]>>(P+j)&1))differ[i][j]|=1ull<<h;
 lost.clear();return calc((1ull<<ts.size())-1,(1ull<<P)-1,(1ull<<N)-1);}

long long examined[10]={},follow[10]={};unordered_set<string>memo;

using Vec=vector<W>;
int topMode=0,modBase=1,modPart=0;long long steps=0,limit=100000;
bool halted=false;
bool denseFunction(int m,W h,const Vec&ts){
 int total=P+N;vector<int>perm;for(int z=0;z<total;z++)if(h>>z&1)perm.push_back(z);int pos=perm.size();for(int z=0;z<total;z++)if(!(h>>z&1))perm.push_back(z);
 if(pos==0||pos==total){for(int t=0;t<total;t++){bool ok=false;for(int a=0;a<(int)ts.size();a++)if((m>>a&1)&&bool(ts[a]>>t&1)==bool(pos))ok=true;if(!ok)return false;}return true;}Vec re;for(int k=0;k<(int)ts.size();k++)if(m>>k&1){W t=0;for(int j=0;j<total;j++)if(ts[k]>>perm[j]&1)t|=1ull<<j;re.push_back(t);}
 int pp=P,nn=N;P=pos;N=total-pos;bool v=feasible(re);P=pp;N=nn;return v;
}

vector<array<array<W,256>,8>> canon;
string canonical(const Vec&ts,int e){
 string best;for(const auto&g:canon){Vec cs;for(W v:ts){W z=0;for(int j=0;j<(P+N+7)/8;j++)z|=g[j][(v>>(8*j))&255];cs.push_back(z);}sort(cs.begin(),cs.end());string k((char*)cs.data(),cs.size()*sizeof(W));k+=char(e);if(best.empty()||k<best)best=move(k);}
 return best;
}
void symmetry(const vector<int>&L,const vector<int>&groups,const vector<W>&all){
 int k=L.size(),q=groups.size();vector<int>perm(k);iota(perm.begin(),perm.end(),0);
 do{
  vector<int>mp(q+k),use(q);bool good=true;for(int i=0;i<q;i++){int sig=0;for(int j=0;j<k;j++)if(groups[i]>>j&1)sig|=1<<perm[j];int h=0;while(h<q&&(use[h]||groups[h]!=sig))h++;if(h==q){good=false;break;}mp[i]=h;use[h]=1;}
  if(!good)continue;for(int j=0;j<k;j++)mp[q+j]=q+perm[j];vector<int>test;
  for(auto row:all){int rm=0;for(int j=0;j<q+k;j++)if(row>>j&1)rm|=1<<mp[j];auto it=find(all.begin(),all.end(),rm);if(it==all.end()){good=false;break;}test.push_back(it-all.begin());}
  if(!good)continue;array<array<W,256>,8> trans{};for(int i=0;i<(int)all.size();i++)for(int b=0;b<256;b++)if(b>>(i%8)&1)trans[i/8][b]|=1ull<<test[i];canon.push_back(trans);
 }while(next_permutation(perm.begin(),perm.end()));printf("using %zu row symmetries\n",canon.size());fflush(stdout);
}
bool excess(Vec ts,int e){
 if(halted)return false;if(e==0)return feasible(ts);
 sort(ts.begin(),ts.end());int r=ts.size();string key=canonical(ts,e);if(memo.contains(key))return false;memo.insert(key);
 if(++steps>limit){halted=true;return false;}if(steps%500==0){printf("expanded %lld states; formula nodes %ld\n",steps,nodes);fflush(stdout);}
 if(feasible(ts)){printf("direct formula, %d atoms\n",r);return true;}
 vector<vector<W>>dp(1<<r);for(int j=0;j<r;j++)dp[1<<j]={ts[j]};
 auto table=[&](auto&&self,int m)->const Vec&{if(dp[m].empty()){unordered_set<W>hs;for(int x=(m-1)&m;x;x=(x-1)&m){int y=m^x;if(x>y)continue;for(auto a:self(self,x))for(auto b:self(self,y)){hs.insert(a|b);hs.insert(a&b);}}dp[m]=Vec(hs.begin(),hs.end());}return dp[m];};
 vector<int>delta(P*N);int M=(1<<r)-1;W wanted=(1ull<<P)-1;
 vector<W> needP(M+1),needN(M+1);
 for(int i=0;i<P;i++)for(int j=0;j<N;j++){int d=0;for(int h=0;h<r;h++)if((ts[h]>>i&1)&&!(ts[h]>>(P+j)&1))d|=1<<h;if(!d)return false;delta[i*N+j]=d;needP[d]|=1ull<<i;needN[d]|=1ull<<j;}
 for(int bit=1;bit<=M;bit<<=1)for(int base=0;base<=M;base+=2*bit)for(int m=base;m<base+bit;m++){needP[m+bit]|=needP[m];needN[m+bit]|=needN[m];}
 vector<int> rowAtoms(P+N);for(int z=0;z<P+N;z++)for(int j=0;j<r;j++)if(ts[j]>>z&1)rowAtoms[z]|=1<<j;
 for(int m=1;m<M;m++){
  if(e==topMode&&m%modBase!=modPart)continue;
  bool ok=true;W p=needP[m],n=needN[m],need=p,never=n<<P;for(W x=p;x&&ok;x&=x-1)for(W y=n;y;y&=y-1)if(!(delta[countr_zero(x)*N+countr_zero(y)]&m)){ok=false;break;}
  if(!ok)continue;
  for(int z=0;z<P+N;z++){
   bool forced1=(rowAtoms[z]&m)==m,forced0=(rowAtoms[z]&m)==0;
   for(W h=p;h&&!forced1;h&=h-1)if(!(rowAtoms[countr_zero(h)]&~rowAtoms[z]&m))forced1=true;
   for(W h=n;h&&!forced0;h&=h-1)if(!(rowAtoms[z]&~rowAtoms[P+countr_zero(h)]&m))forced0=true;
   if(forced1)need|=1ull<<z;if(forced0)never|=1ull<<z;
   if(forced1&&forced0){ok=false;break;}
  }
  if(!ok)continue;
  auto extend=[&](W h){examined[e]++;if((h&need)!=need||h&never)return false;follow[e]++;if(h==wanted){printf("target, support %d\n",m);return true;}Vec nx;for(int j=0;j<r;j++)if(!(m>>j&1))nx.push_back(ts[j]);nx.push_back(h);nx.push_back(h);if(excess(nx,e-1)){printf("shared support %d truth %llu of %d atoms, excess %d\n",m,h,r,e);return true;}return false;};
  W vacant=(~(need|never))&(P+N==64?~0ull:((1ull<<(P+N))-1));
  if(popcount((W)m)>5&&popcount(vacant)<=11){for(W z=vacant;;z=(z-1)&vacant){W h=need|z;if(denseFunction(m,h,ts)&&extend(h))return true;if(!z||halted)break;}}
  else {for(W h:table(table,m)){if(extend(h))return true;if(halted)break;}}
  if(halted)return false;
 }
 return false;
}

int main(int ac,char**av){auto f=fopen(av[1],"r");int e,co,sz,p,m,h;W ignored;fscanf(f,"%d%d%d%d%d%d%d%llu%d",&e,&P,&N,&co,&sz,&p,&m,&ignored,&h);Vec ts(sz);for(auto&z:ts)fscanf(f,"%llu",&z);fclose(f);
 f=fopen(av[2],"r");int x;while(fscanf(f,"%d",&x)==1){array<array<W,256>,8> tr{};for(int j=0;j<P+N;j++){if(j)fscanf(f,"%d",&x);for(int b=0;b<256;b++)if(b>>(j%8)&1)tr[j/8][b]|=1ull<<x;}canon.push_back(tr);}fclose(f);
 limit=ac>3?atoll(av[3]):80000;topMode=e;if(ac>5)modPart=atoi(av[4]),modBase=atoi(av[5]);bool yes=excess(ts,e);
 printf("success %d unknown %d; memo states %zu and formula nodes %ld\n",yes,halted,memo.size(),nodes);}
