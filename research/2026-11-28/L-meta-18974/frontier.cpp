#include <algorithm>
#include <cstdint>
#include <cstdio>
#include <iostream>
#include <vector>
using namespace std;

struct Node { int m,op,a,b; };
int main(int argc,char** argv){
 int p,z,n,g; if(!(cin>>p>>z>>n>>g)||p+z>24)return 2;
 int M=1<<(p+z),neg=(M-1)^((1<<p)-1), full=(1<<p)-1;
 vector<vector<int>> levels(g+1);
 vector<Node> nodes;
 vector<int> seen(M,-1);
 vector<char> dominated(M);
 auto add=[&](int k,int m,int op,int a,int b){
  if(seen[m]!=-1)return;
  seen[m]=nodes.size(); nodes.push_back({m,op,a,b});levels[k].push_back(nodes.size()-1);
 };
 for(int i=0;i<n;i++){int x;cin>>x;add(0,x,0,i,-1);}
 for(int k=0;k<=g;k++){
  auto& at=levels[k];
  sort(at.begin(),at.end(),[&](int a,int b){return __builtin_popcount(nodes[a].m^neg)>__builtin_popcount(nodes[b].m^neg);});
  auto it=remove_if(at.begin(),at.end(),[&](int a){
    int v=nodes[a].m^neg;
    if(dominated[v])return true;
    int s=v;while(!dominated[s]){dominated[s]=1;if(!s)break;s=(s-1)&v;}
    // Mark every subset, including ones interleaved with previously reached subsets.
    for(s=v;s;s=(s-1)&v)dominated[s]=1;
    dominated[0]=1;
    return false;
  });
  at.erase(it,at.end());
  cerr<<k<<' '<<at.size()<<' '<<nodes.size()<<endl;
  if(seen[full]>=0){
    vector<bool> done(nodes.size());
    auto dump=[&](auto& self,int j)->void{
     if(done[j])return; done[j]=true;auto t=nodes[j];
     if(t.op){self(self,t.a);self(self,t.b);}
     cout<<j<<' '<<t.op<<' '<<t.a<<' '<<t.b<<'\n';
    };
    dump(dump,seen[full]);return 0;
  }
  if(k==g)break;
  for(int a=0;a<=(k/2);a++){
    int b=k-a;auto& L=levels[a];auto& R=levels[b];
    for(int ia:L)for(int ib:R){
     if(ia==ib||(a==b&&ib<ia))continue;
     int x=nodes[ia].m,y=nodes[ib].m,m=x&y;
     if(!dominated[m^neg])add(k+1,m,1,ia,ib);
     m=x|y;if(!dominated[m^neg])add(k+1,m,2,ia,ib);
    }
  }
 }
}
