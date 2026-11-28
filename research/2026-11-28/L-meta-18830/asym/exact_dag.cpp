#include <algorithm>
#include <array>
#include <bit>
#include <cstdint>
#include <cstdio>
#include <cstdlib>
#include <string>
#include <unordered_set>
#include <vector>
using namespace std;using U=uint64_t;struct G{int a,b,o;};struct Spec{int id,cap;U P,N;array<int,6>cols;};
array<U,6>raw;array<U,5>up,down;int R;vector<Spec> specs;unordered_set<U>tested;vector<string>shapes[10];
uint64_t roots=0,classes=0;array<G,9>tape;bool solved=false;
U swapvars(U s,int i){int shift=1<<i;return (s&~(up[i]|down[i]))|((s&up[i])<<shift)|((s&down[i])>>shift);}
void orbit(U t){
 roots++;if(tested.count(t))return;classes++;
 struct Word{U t;array<int,6>p;};vector<Word> stack={{t,{0,1,2,3,4,5}}};tested.insert(t);
 for(int j=0;j<(int)stack.size();j++){auto q=stack[j];for(auto &r:specs)if(!(q.t&r.N)&&(q.t&r.P)==r.P){printf("FOUND %d tail %d cols",r.id,R);for(int c:r.cols)printf(" %d",c);puts("");
   array<int,15>mp{};for(int x=0;x<6;x++)mp[x]=q.p[x];for(int x=0;x<R;x++){auto g=tape[x];printf("%d %d %d\n",mp[g.a],mp[g.b],g.o);mp[6+x]=6+x;}fflush(stdout);solved=true;return;}
  for(int i=0;i<5;i++){U u=swapvars(q.t,i);if(tested.insert(u).second){auto p=q.p;for(int &a:p){if(a==i)a=i+1;else if(a==i+1)a=i;}stack.push_back({u,p});}}
 }
}
void enumerate(const string& s,int j,int nv,int ng,int refs,array<int,12> st,int count,array<U,15>& vals){
 if(solved)return;
 if(j==(int)s.size()){if(nv==6&&refs==R-5)orbit(vals[st[0]]);return;}
 if(s[j]=='L'){
  if(nv<6){st[count]=nv;enumerate(s,j+1,nv+1,ng,refs,st,count+1,vals);}
  if(refs<R-5){
   for(int x=0;x<nv;x++){st[count]=x;enumerate(s,j+1,nv,ng,refs+1,st,count+1,vals);}
   for(int x=0;x<ng;x++){st[count]=6+x;enumerate(s,j+1,nv,ng,refs+1,st,count+1,vals);}
  }
  return;
 }
 int a=st[count-2],b=st[count-1];if(a==b)return;st[count-2]=6+ng;
 for(int op=0;op<2;op++){U v=op?(vals[a]&vals[b]):(vals[a]|vals[b]);bool dup=false;
  for(int x=0;x<nv;x++)dup|=v==vals[x];for(int x=0;x<ng;x++)dup|=v==vals[6+x];if(dup)continue;
  vals[6+ng]=v;tape[ng]={a,b,op};enumerate(s,j+1,nv,ng+1,refs,st,count-1,vals);
 }
}
int main(int argc,char**argv){
 R=atoi(argv[1]);int extra=atoi(argv[2]);for(int i=0;i<6;i++)for(int j=0;j<64;j++)if(j>>i&1)raw[i]|=1ull<<j;
 for(int i=0;i<5;i++){up[i]=raw[i]&~raw[i+1];down[i]=~raw[i]&raw[i+1];}
 int id,k,n;while(scanf("%d%d%d",&id,&k,&n)==3){Spec q{id,k+extra,0,0,{}};int l[8]={},r[8]={};for(int j=0;j<n;j++){if(scanf("%d",&q.cols[j])!=1)return 2;for(int i=0;i<8;i++){if(q.cols[j]>>i&1)l[i]|=1<<j;if(q.cols[j]>>(i+8)&1)r[i]|=1<<j;}}
  if(q.cap<R)continue;for(int i=0;i<8;i++)for(int j=0;j<8;j++)(i==j?q.N:q.P)|=1ull<<(l[i]|r[j]);specs.push_back(q);
 }
 shapes[0]={"L"};for(int h=1;h<=R;h++)for(int b=0;b<=(h-1)/2;b++)for(auto &ls:shapes[h-1-b])for(auto &rs:shapes[b])shapes[h].push_back(ls+rs+"G");
 array<U,15>w{};copy(raw.begin(),raw.end(),w.begin());int progress=0;for(auto &s:shapes[R]){enumerate(s,0,0,0,0,{},0,w);fprintf(stderr,"shape %d/%zu roots %llu classes %llu table %zu\n",++progress,shapes[R].size(),(unsigned long long)roots,(unsigned long long)classes,tested.size());if(solved)break;}
 printf("done %d specifications %zu classes %llu labeled %zu hit %d\n",R,specs.size(),(unsigned long long)classes,tested.size(),solved);
}
