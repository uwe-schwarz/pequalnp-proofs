#include <algorithm>
#include <bit>
#include <cstdio>
#include <cstdlib>
#include <unordered_map>
#include <unordered_set>
#include <vector>
#include <string>
using namespace std;
using W=unsigned;using U=unsigned long long;
const vector<int> allLines={0,2,5,6,11,12}, offset={0,1,3,9};
vector<int> orig,labels;vector<W> origTable,atoms,posRows,negRows;int P,N,A;bool byNeg;long nodes=0;
struct Key{W s,p,n;bool operator==(const Key&o)const{return s==o.s&&p==o.p&&n==o.n;}};
struct Hash{size_t operator()(const Key&v)const{return (U(v.s)*12212843+v.p)*843257651+v.n;}};
vector<W> high,low;unordered_set<Key,Hash> lost;vector<vector<W>> differ; // for each positive row, each negative row, atoms high on positive and low on negative.
bool calc(W mask,W pos,W neg){
 if(!mask)return false;if(!neg){for(W z=pos;z;z&=z-1)if(!(mask&high[countr_zero(z)]))return false;return true;}if(!pos){for(W z=neg;z;z&=z-1)if(!(mask&low[countr_zero(z)]))return false;return true;}Key key{mask,pos,neg};if(lost.contains(key))return false;
 nodes++;for(W s=pos;s;s&=s-1)for(W t=neg;t;t&=t-1)if(!(differ[countr_zero(s)][countr_zero(t)]&mask)){lost.insert(key);return false;}
 if(has_single_bit(mask))return true;
 for(W aa=(mask-1)&mask;aa;aa=(aa-1)&mask){W bb=mask^aa;if(aa>bb)continue;
  for(int op=0;op<2;op++){W alloc=op?neg:pos,all=op?pos:neg,ca=0,cb=0;bool bad=false;
   for(W w=alloc;w;w&=w-1){int q=countr_zero(w);bool left=true,right=true;for(W h=all;h;h&=h-1){W d=op?differ[countr_zero(h)][q]:differ[q][countr_zero(h)];left&=bool(d&aa);right&=bool(d&bb);if(!left&&!right)break;}if(!left&&!right){bad=true;break;}if(left)ca|=(1u<<q);if(right)cb|=(1u<<q);}
   if(bad)continue;W amb=ca&cb,fa=ca&~amb,fb=cb&~amb;
   for(W z=amb;;z=(z-1)&amb){W lp=fa|z,rp=fb|(amb^z);
    if(op?(calc(aa,pos,lp)&&calc(bb,pos,rp)):(calc(aa,lp,neg)&&calc(bb,rp,neg)))return true;
    if(!z)break;}
  }
 }
 lost.insert(key);return false;
}
bool feasible(const vector<W>& ts){atoms=ts;high.assign(P,0);low.assign(N,0);for(int h=0;h<(int)ts.size();h++){for(int i=0;i<P;i++)if(ts[h]>>i&1)high[i]|=1u<<h;for(int j=0;j<N;j++)if(!(ts[h]>>(P+j)&1))low[j]|=1u<<h;}differ.assign(P,vector<W>(N));for(int i=0;i<P;i++)for(int j=0;j<N;j++)for(int h=0;h<(int)ts.size();h++)if((ts[h]>>i&1)&&!(ts[h]>>(P+j)&1))differ[i][j]|=1u<<h;
 lost.clear();return calc((1u<<ts.size())-1,(1u<<P)-1,(1u<<N)-1);}

long long examined[4]={},follow[4]={};unordered_set<string>memo;
bool excess(vector<W> ts,int e){
 if(e==0)return feasible(ts);
 sort(ts.begin(),ts.end());int r=ts.size();string key((char*)ts.data(),ts.size()*sizeof(W));key+=char(e);if(memo.contains(key))return false;memo.insert(key);
 vector<vector<W>>dp(1<<r);for(int j=0;j<r;j++)dp[1<<j]={ts[j]};
 vector<int>delta(P*N);for(int i=0;i<P;i++)for(int j=0;j<N;j++)for(int h=0;h<r;h++)if((ts[h]>>i&1)&&!(ts[h]>>(P+j)&1))delta[i*N+j]|=1<<h;
 int M=(1<<r)-1;W wanted=(1u<<P)-1;
 for(int m=1;m<=M;m++){
  if(!has_single_bit((W)m)){unordered_set<W>hs;for(int x=(m-1)&m;x;x=(x-1)&m){int y=m^x;if(x>y)continue;for(auto a:dp[x])for(auto b:dp[y]){hs.insert(a|b);hs.insert(a&b);}}
  dp[m]=vector<W>(hs.begin(),hs.end());}
  W need=0,never=0;
  for(int i=0;i<P;i++)for(int j=0;j<N;j++)if(!(delta[i*N+j]&(M^m))){need|=1u<<i;never|=1u<<(P+j);}
  for(W h:dp[m]){examined[e]++;if((h&need)!=need||h&never)continue;follow[e]++;
   if(h==wanted){printf("target on partial support %d at excess %d\n",m,e);return true;}
   vector<W> next;for(int j=0;j<r;j++)if(!(m>>j&1))next.push_back(ts[j]);next.push_back(h);next.push_back(h);
   if(excess(next,e-1)){printf("shared support %d truth %u of %d atoms, excess %d\n",m,h,r,e);return true;}
  }
 }
 return false;
}
int main(int argc,char**argv){int profile=atoi(argv[1]),helper=atoi(argv[2]),mode=atoi(argv[3]);vector<int>L;for(int q=0;q<6;q++)if(profile>>q&1)L.push_back(allLines[q]);
 vector<int>groups;for(int i=0;i<13;i++){if(i==1||i==2){int sig=0;for(int j=0;j<(int)L.size();j++)if(find(offset.begin(),offset.end(),(i-L[j]+13)%13)!=offset.end())sig|=1<<j;if(sig){labels.push_back(i);groups.push_back(sig);}continue;}
  int sig=0;for(int j=0;j<(int)L.size();j++)if(find(offset.begin(),offset.end(),(i-L[j]+13)%13)!=offset.end())sig|=1<<j;
  if(sig){bool found=false;for(int t=0;t<(int)groups.size();t++)if(groups[t]==sig&&labels[t]!=1&&labels[t]!=2)found=true;if(!found){groups.push_back(sig);labels.push_back(i);}}
 }
 int n=groups.size();for(int j=0;j<(int)L.size();j++)for(int i=0;i<n;i++)if(groups[i]>>j&1)posRows.push_back((1<<i)|(1<<(n+j)));
 for(int m=0;m<(1<<L.size());m++){int bits=m<<n,g=0;for(int i=0;i<n;i++)if(!(groups[i]&m))bits|=1<<i;for(int i=0;i<n;i++)if(bits>>i&1)g|=groups[i];if(((1<<L.size())-1)!=(g|m))continue;negRows.push_back(bits);}
 P=posRows.size();N=negRows.size();if(P+N>=32)return 3;auto all=posRows;all.insert(all.end(),negRows.begin(),negRows.end());int raw=n+L.size();
 for(int j=0;j<raw;j++){W t=0;for(int z=0;z<P+N;z++)if(all[z]>>j&1)t|=1u<<z;origTable.push_back(t);}
 if(helper){W h=0;for(int i=0;i<n;i++)if(labels[i]==1||labels[i]==2)h|=origTable[i];origTable.push_back(h);}
 int r=origTable.size();printf("active atoms %d, rows %d + %d\n",r,P,N);fflush(stdout);
 bool yes=excess(origTable,mode);printf("result %d expanded %zu repeated-variable states, tested %lld %lld %lld cases, candidates %lld %lld %lld, formula calls %ld\n",yes,memo.size(),examined[1],examined[2],examined[3],follow[1],follow[2],follow[3],nodes);
}
