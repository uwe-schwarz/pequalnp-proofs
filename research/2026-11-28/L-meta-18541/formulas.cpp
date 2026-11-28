#include <algorithm>
#include <bit>
#include <climits>
#include <cstdint>
#include <cstdio>
#include <cstdlib>
#include <vector>
using namespace std;
struct Atom {int lines,point,p,z;};
int main(int argc,char**argv){
 if(argc<2||argc>4)return 2;
 int np=argc-1;
 vector<int> pts(np), line(13), positive,negative;
 for(int i=0;i<np;i++)pts[i]=atoi(argv[i+1]);
 for(int i=0;i<13;i++)for(int l=1;l<13;l++){int k=(i+13-l)%13;if(k==0||k==1||k==3||k==9)line[i]|=1<<l;}
 for(int i=0;i<np;i++) for(int l=1;l<13;l++)if(line[pts[i]]>>l&1)positive.push_back((1<<(16+i))|(1<<l));
 for(int m=0;m<(1<<np);m++){
  int allow=8190;for(int i=0;i<np;i++)if(m>>i&1)allow &= ~line[pts[i]];
  negative.push_back((m<<16)|allow);
 }
 vector<int> maximal;
 for(int a:negative){bool keep=true;for(int b:negative)if(a!=b&&(a&~b)==0)keep=false;if(keep)maximal.push_back(a);}
 vector<Atom> atoms;
 auto add=[&](int rel,int k){
  int p=0,z=0;
  for(int i=0;i<(int)positive.size();i++)if(positive[i]&rel)p|=1<<i;
  for(int i=0;i<(int)maximal.size();i++)if(!(maximal[i]&rel))z|=1<<i;
  if(!p||!z)return;
  for(auto a:atoms)if((p&~a.p)==0&&(z&~a.z)==0)return;
  atoms.erase(remove_if(atoms.begin(),atoms.end(),[&](Atom a){return (a.p&~p)==0&&(a.z&~z)==0;}),atoms.end());
  atoms.push_back({rel,k,p,z});
 };
 for(int i=0;i<np;i++)add(1<<(16+i),-1);
 for(int l=1;l<13;l++)add(1<<l,-1);
 for(int k=0;k<13;k++)if(find(pts.begin(),pts.end(),k)==pts.end()){
  for(int s=line[k];s;s=(s-1)&line[k])if(popcount((unsigned)s)>=2)add(s,k);
 }
 struct Candidate {int a,b,op,p,z;};
 vector<Candidate> candidates={{-1,-1,-1,0,0}};
 if(getenv("PENCIL_SHARED")){
  for(int i=0;i<(int)atoms.size();i++)for(int j=0;j<i;j++)for(int op=0;op<2;op++){
   int pp=op?(atoms[i].p&atoms[j].p):(atoms[i].p|atoms[j].p);
   int zz=op?(atoms[i].z|atoms[j].z):(atoms[i].z&atoms[j].z);
   if(!pp||!zz)continue;
   bool covered=false;
   for(auto a:atoms)if(!(pp&~a.p)&&!(zz&~a.z))covered=true;
   for(auto c:candidates)if(!(pp&~c.p)&&!(zz&~c.z))covered=true;
   if(covered)continue;
   candidates.erase(remove_if(candidates.begin()+1,candidates.end(),[&](Candidate c){return !(c.p&~pp)&&!(c.z&~zz);}),candidates.end());
   candidates.push_back({i,j,op,pp,zz});
  }
 }
 printf("candidate shared-gate functions %zu\n",candidates.size()-1);fflush(stdout);
 int best=INT_MAX;
 for(auto c:candidates){
 if(c.a>=0)atoms.push_back({0,-2,c.p,c.z});
 int P=1<<positive.size(),Z=1<<maximal.size();
 vector<unsigned char> cost(P*Z,100);
 vector<int> way(P*Z);
 for(auto a:atoms){
  for(int p=a.p;p;p=(p-1)&a.p)for(int z=a.z;z;z=(z-1)&a.z)cost[p*Z+z]=1;
 }
 for(int p=1;p<P;p++)for(int z=1;z<Z;z++){
  auto idx=p*Z+z;
  if(cost[idx]==1)continue;
  int c=100,w=0,low=p&-p;
  for(int a=(p-1)&p;a>=low;a=(a-1)&p){
   if(!(a&low))continue;
   int s=cost[a*Z+z]+cost[(p^a)*Z+z];
   if(s<c)c=s,w=a;
   if(c==2)break;
  }
  if(c>2){low=z&-z;
   for(int b=(z-1)&z;b>=low;b=(b-1)&z){
    if(!(b&low))continue;
    int s=cost[p*Z+b]+cost[p*Z+(z^b)];
    if(s<c)c=s,w=-b;
    if(c==2)break;
   }
  }
  cost[idx]=c;way[idx]=w;
 }
 int total=cost.back()+(c.a>=0);
 if(total>=best){atoms.pop_back();continue;}
 best=total;
 if(c.a>=0)printf("shared atom from (%d,%d) and (%d,%d), operation %s\n",atoms[c.a].point,atoms[c.a].lines,atoms[c.b].point,atoms[c.b].lines,c.op?"AND":"OR");
 printf("points");for(auto p:pts)printf(" %d",p);
 printf(": %zu positive and %zu negative rows, %zu undominated free inputs, best circuit gates %d\n",positive.size(),maximal.size(),atoms.size(),total-1);
 auto trace=[&](auto &&self,int p,int z)->void{
  int w=way[p*Z+z];
  if(!w){for(auto a:atoms)if((p&~a.p)==0&&(z&~a.z)==0){printf("(%d,%d)",a.point,a.lines);return;}abort();}
  printf("(");
  if(w>0){self(self,w,z);printf(" OR ");self(self,p^w,z);}
  else{self(self,p,-w);printf(" AND ");self(self,p,z^-w);}
  printf(")");
 };
 trace(trace,P-1,Z-1);puts("");fflush(stdout);
 if(c.a>=0)atoms.pop_back();
 }
 printf("finished %zu cases; minimum %d gates\n",candidates.size(),best-1);
}
