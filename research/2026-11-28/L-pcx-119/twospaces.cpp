#include <algorithm>
#include <array>
#include <bit>
#include <fstream>
#include <iostream>
#include <map>
#include <set>
#include <tuple>
#include <vector>
using namespace std;
constexpr int N=4096;
int bad[N],par[N],single[N];vector<int> crit[22];
struct Basis{int b[12]{},rank=0;void add(int x){while(x){int k=bit_width((unsigned)x)-1;if(!b[k]){b[k]=x;rank++;break;}x^=b[k];}}bool orth(int f)const{for(int v:b)if(par[v&f])return false;return true;}};
int main(int argc,char**argv){
 for(int x=0;x<N;x++){par[x]=popcount((unsigned)x)%2;int k=0;
 for(int i=0;i<4;i++,k++)if(!(x&(7<<(3*i))))bad[x]|=1<<k;
 for(int h=0;h<3;h++)for(int i=0;i<4;i++)for(int j=i+1;j<4;j++,k++)if((x&(1<<(3*i+h)))&&(x&(1<<(3*j+h))))bad[x]|=1<<k;
 if(has_single_bit((unsigned)bad[x])){int c=countr_zero((unsigned)bad[x]);crit[c].push_back(x);single[x]=1<<c;}
 }
 set<int> seen;
 for(int f=1;f<N;f++)if(!seen.count(f)){
 array<int,4>a{0,1,2,3};int mult=0;do{array<int,3>b{0,1,2};do{int g=0;for(int i=0;i<4;i++)for(int j=0;j<3;j++)if(f>>(3*i+j)&1)g|=1<<(3*a[i]+b[j]);if(seen.insert(g).second)mult++;}while(next_permutation(b.begin(),b.end()));}while(next_permutation(a.begin(),a.end()));
 int sides[2]={};for(int k=0;k<22;k++)for(int x:crit[k])sides[par[x&f]]|=1<<k;
 int split=sides[0]&sides[1];vector<int> fs;for(int x=0;x<N;x++)if((single[x]&split)||!(sides[par[x&f]]&bad[x]))fs.push_back(x);
 int coverings=0,goodHyper=0;vector<array<int,4>> pairs;
 for(int g=1;g<N;g++){int pivot[2]={-1,-1};Basis bs[2];for(int x:fs){int s=par[g&x];if(bs[s].rank>=11)continue;if(pivot[s]<0)pivot[s]=x;bs[s].add(x^pivot[s]);if(bs[0].rank==11&&bs[1].rank==11)break;}
 for(int s=0;s<2;s++)if(bs[s].rank<11){goodHyper++;
 for(int h=g+1;h<N;h++)if(bs[s].orth(h)){if(pivot[s]<0){pairs.push_back({g,1-s,h,0});pairs.push_back({g,1-s,h,1});}else pairs.push_back({g,1-s,h,par[h&pivot[s]]});}
 }}
 int exact=0;for(auto [g,b,h,c]:pairs){int in=0;for(int k=0;k<22;k++){bool ok=true;for(int a:crit[k])if(par[g&a]!=b&&par[h&a]!=c){ok=false;break;}if(ok)in|=1<<k;}
 bool ok=true;for(int a=0;a<N;a++){bool inside=par[a&g]==b||par[a&h]==c;int available=inside?in:sides[par[a&f]]&~split&~in;if(!(bad[a]&available)){ok=false;break;}}
 if(ok){exact++;if(exact<=1)cerr<<"witness hyper "<<f<<" "<<g<<" "<<b<<" "<<h<<" "<<c<<endl;}
 }
 cout<<f<<" "<<mult<<" "<<fs.size()<<" "<<popcount((unsigned)split)<<" "<<pairs.size()<<" "<<exact<<endl;
 }
}
