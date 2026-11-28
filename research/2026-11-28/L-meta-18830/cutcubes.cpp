#include <algorithm>
#include <array>
#include <bit>
#include <cstdint>
#include <cstdio>
#include <cstdlib>
#include <set>
#include <tuple>
#include <vector>
using namespace std;
using V=vector<int>;using G=array<int,3>;
struct Box{int mask,on,off;};vector<Box>box;vector<array<int,81>>sym;V pick;
int budget=10;long long rawCount=0,packed=0,tested=0,steps=0;
vector<G>ops;
int wt(int m){return popcount((unsigned)m);}
bool prog(V need,int cap){
 ++steps;if((int)need.size()>cap)return false;if(need.empty())return true;
 int s=*max_element(need.begin(),need.end(),[](int a,int b){return wt(a)<wt(b);});
 if(wt(s)-1>cap)return false;V left;for(int a:need)if(a!=s)left.push_back(a);
 bool known[256]={};for(int a:left)known[a]=true;for(int i=0;i<8;i++)known[1<<i]=true;
 vector<G>cand;
 for(int a=(s-1)&s;a;a=(a-1)&s){
  int ca=(s^a);int z=a;
  while(true){int b=ca|z;if(a<b&&b!=s){
    int add=(!known[a])+(!known[b]);if(add+(int)left.size()+1<=cap){
     if(add==0){if(prog(left,cap-1)){ops.push_back({s,a,b});return true;}return false;}
     cand.push_back({add,a,b});
    }
   }
   if(z==0)break;z=(z-1)&a;
  }
 }
 sort(cand.begin(),cand.end());
 for(auto [k,a,b]:cand){V v=left;if(!known[a])v.push_back(a);if(!known[b])v.push_back(b);
  if(prog(v,cap-1)){ops.push_back({s,a,b});return true;}}
 return false;
}
void check(){
 rawCount++;
 for(auto& action:sym){
  V alt;for(int b:pick)alt.push_back(action[b]);sort(alt.begin(),alt.end());if(alt<pick)return;
 }
 packed++;
 int A[4]={},B[4]={};V need;
 for(int i=0;i<8;i++)for(int j=0;j<4;j++){
  auto b=box[pick[i]];if(b.on>>j&1)A[j]|=1<<i;if(b.off>>j&1)B[j]|=1<<i;
 }
 for(int i=0;i<4;i++){if(!A[i]||!B[i])return;if(wt(A[i])>1)need.push_back(A[i]);if(wt(B[i])>1)need.push_back(B[i]);}
 sort(need.begin(),need.end());need.erase(unique(need.begin(),need.end()),need.end());tested++;ops.clear();
 if(prog(need,budget)){printf("FOUND budget %d using %zu preprocessing gates\n",budget,ops.size());
  for(auto [s,a,b]:ops)printf("OP %d %d %d\n",s,a,b);for(int i=0;i<4;i++)printf("CUT %d %d\n",A[i],B[i]);fflush(stdout);exit(0);}
}
void walk(int next,int used,const V& stabilizer){
 int k=pick.size();if(k==8){check();return;}if(wt(65535^used)<8-k)return;
 for(int b=next;b<(int)box.size();b++){if(box[b].mask&used)continue;if(any_of(stabilizer.begin(),stabilizer.end(),[&](int a){return sym[a][b]<b;}))continue;
  V still;for(int a:stabilizer)if(sym[a][b]==b)still.push_back(a);
  pick.push_back(b);walk(b+1,used|box[b].mask,still);pick.pop_back();}
}
int main(int argc,char**argv){
 if(argc>1)budget=atoi(argv[1]);
 for(int code=0;code<81;code++){int on=0,off=0,c=code;for(int i=0;i<4;i++){int v=c%3;c/=3;if(v==0)on|=1<<i;if(v==1)off|=1<<i;}
 int m=0;for(int j=0;j<16;j++)if((j&on)==on && !(j&off))m|=1<<j;box.push_back({m,on,off});}
 sort(box.begin(),box.end(),[](Box a,Box b){return make_pair(-wt(a.mask),a.mask)<make_pair(-wt(b.mask),b.mask);});
 int ix[65536]={};for(int i=0;i<81;i++)ix[box[i].mask]=i;array<int,4>p={0,1,2,3};
 do{for(int flip=0;flip<16;flip++){array<int,81>a;for(int i=0;i<81;i++){int m=0;
  for(int j=0;j<16;j++)if(box[i].mask>>j&1){int c=flip;for(int k=0;k<4;k++)if(j>>k&1)c^=1<<p[k];m|=1<<c;}
  a[i]=ix[m];}sym.push_back(a);}}while(next_permutation(p.begin(),p.end()));
 V st;for(int i=0;i<(int)sym.size();i++)st.push_back(i);walk(0,0,st);
 printf("finished preprocessing budget %d, visits %lld, canonical %lld, all four active %lld, synthesis calls %lld\n",budget,rawCount,packed,tested,steps);
}
