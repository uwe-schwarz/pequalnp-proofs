#include <algorithm>
#include <array>
#include <bit>
#include <compare>
#include <cassert>
#include <cstdint>
#include <cstdio>
#include <cstdlib>
#include <limits>
#include <map>
#include <vector>
using namespace std;

using U=uint64_t;

struct Mask{
    array<U,3> a{};
    explicit operator bool()const{return a[0]||a[1]||a[2];}
    auto operator<=>(const Mask&)const=default;
    Mask operator|(Mask v) const {return {{a[0]|v.a[0],a[1]|v.a[1],a[2]|v.a[2]}};}
    Mask operator&(Mask v) const {return {{a[0]&v.a[0],a[1]&v.a[1],a[2]&v.a[2]}};}
    Mask operator^(Mask v) const {return {{a[0]^v.a[0],a[1]^v.a[1],a[2]^v.a[2]}};}
};
Mask slot(int k){Mask x;x.a[k/64]=U(1)<<(k%64);return x;}
int count(Mask x){return popcount(x.a[0])+popcount(x.a[1])+popcount(x.a[2]);}
struct Domain {
    Mask scope{};
    vector<Mask> patterns;
    map<Mask,vector<int>> supported;
};
array<Domain,42> domains;
long long nodes=0,solutions=0;
vector<pair<int,int>> rect;
void visit(Mask yes,Mask no,U todo){
    nodes++;
    if(count(yes)>14)return;
    if(!todo){
        solutions++;
        assert(count(yes)==14);
        for(int i=0;i<21;i++) for(int j=0;j<21;j++){
            bool covered=false;
            for(int k=0;k<(int)rect.size();k++)
                if((yes&slot(k))&&(rect[k].first>>i&1)&&(rect[k].second>>j&1))covered=true;
            assert(covered==!( ((1179809u<<i | (1179809u>>(21-i)))>>j)&1 ));
        }
        for(int k=0;k<(int)rect.size();k++) if(yes&slot(k))printf("(%d,%d) ",rect[k].first,rect[k].second);
        puts("");fflush(stdout);exit(0);
    }
    int best=-1, bestsize=numeric_limits<int>::max();
    for(U q=todo;q;q&=q-1){
        int i=countr_zero(q);
        auto &d=domains[i];
        auto it=d.supported.find(d.scope&yes);
        if(it==d.supported.end())return;
        int n=0;
        for(int k:it->second){
            if(!(d.patterns[k]&no)&&++n>=bestsize)break;
        }
        if(n==0)return;
        if(n<bestsize){bestsize=n;best=i;}
    }
    auto &d=domains[best];
    for(int k:d.supported.at(d.scope&yes)){
        Mask o=d.patterns[k];
        if(!(o&no))visit(yes|o,no|(d.scope^o),todo^(1ull<<best));
    }
}
int main(){
    int size;assert(scanf("%d",&size)==1);
    for(int i=0;i<size;i++){int x,y;assert(scanf("%d%d",&x,&y)==2);rect.emplace_back(x,y);}
    for(auto& d:domains){
        int n; assert(scanf("%d",&n)==1);
        for(int k=0;k<n;k++){
            array<int,4> v;Mask o{};for(int &a:v){assert(scanf("%d",&a)==1);o=o|slot(a);}
            d.scope=d.scope|o; d.patterns.push_back(o);
            for(int sub=0;sub<16;sub++){Mask m{};for(int i=0;i<4;i++)if(sub>>i&1)m=m|slot(v[i]);d.supported[m].push_back(k);}
        }
    }
    visit({},{},(1ull<<42)-1);
    printf("nodes %lld solutions %lld\n",nodes,solutions);
}
