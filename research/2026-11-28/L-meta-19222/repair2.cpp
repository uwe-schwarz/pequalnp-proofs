#define main anneal_main
#include "nested.cpp"
#undef main
// Test variable first gate i against the four possible residual cofactors at a later gate j.
int main(int ac,char**av){ifstream f(av[1]);f>>n>>m>>M;raw.resize(n);for(int i=0;i<m;i++){U mask;int b;f>>mask>>b;valid[i/64]|=1ull<<(i%64);if(b)tgt[i/64]|=1ull<<(i%64);for(int j=0;j<n;j++)if(mask>>j&1)raw[j][i/64]|=1ull<<(i%64);}
 ifstream in(av[2]);Tape t(M-1);int row=0;long long filt=0,matched=0;
 while(in>>t[0].o>>t[0].a>>t[0].b){for(int k=1;k<M-1;k++)in>>t[k].o>>t[k].a>>t[k].b;auto w=run(t);row++;
 for(int i=0;i<M-2;i++){
  vector<V>w0=w,w1=w;w0[n+i]=V{};w1[n+i]=valid;
  for(int k=i+1;k<M-1;k++){auto [o,a,b]=t[k];w0[n+k]=eval(w0[a],w0[b],o);w1[n+k]=eval(w1[a],w1[b],o);}
  for(int j=i+1;j<M-1;j++){
   V oo[2][2]={{force(t,w0,j,V{}),force(t,w0,j,valid)},{force(t,w1,j,V{}),force(t,w1,j,valid)}};
   V forceA{},forceB{};for(int a=0;a<2;a++)for(int h=0;h<4;h++)(a?forceA:forceB)[h]=(oo[a][0][h]&~tgt[h])|(~oo[a][1][h]&tgt[h]);
   bool bad=false;for(int h=0;h<4;h++)if(forceA[h]&forceB[h])bad=true;if(bad)continue;
   for(int a=0;a<n+i;a++)for(int b=a+1;b<n+i;b++)for(int op=0;op<2;op++){
    V v=eval(w[a],w[b],op);bool ok=true;for(int h=0;h<4;h++)if((v[h]&forceA[h])|(~v[h]&forceB[h]))ok=false;if(!ok||v==w[n+i])continue;filt++;
    V zeros{},ones{},care{},positive{},negative{};for(int h=0;h<4;h++){
     zeros[h]=(oo[1][0][h]&v[h])|(oo[0][0][h]&~v[h]);ones[h]=(oo[1][1][h]&v[h])|(oo[0][1][h]&~v[h]);care[h]=ones[h]^zeros[h];
     positive[h]=tgt[h]&care[h];negative[h]=~tgt[h]&care[h];}
    vector<V> pre(n+j);vector<int> ands,ors;
    for(int k=0;k<n+j;k++){bool pa=true,po=true;
     for(int h=0;h<4;h++){pre[k][h]=(w0[k][h]&~v[h])|(w1[k][h]&v[h]);if(positive[h]&~pre[k][h])pa=false;if(negative[h]&pre[k][h])po=false;}
     if(pa)ands.push_back(k);if(po)ors.push_back(k);}
    for(int p=0;p<2;p++){auto&vec=p?ors:ands;for(int ii=0;ii<(int)vec.size();ii++)for(int jj=ii+1;jj<(int)vec.size();jj++){int x=vec[ii],y=vec[jj];V q=eval(pre[x],pre[y],p);bool ver=true;for(int h=0;h<4;h++)if((q[h]&care[h])!=positive[h])ver=false;
     if(ver){auto tx=t;tx[i]={op,a,b};tx[j]={p,x,y};if(err(run(tx).back(),tgt))abort();ofstream o(av[3]);for(auto g:tx)o<<g.o<<" "<<g.a<<" "<<g.b<<"\n";cout<<"SOLVED "<<row<<" "<<i<<" "<<j<<endl;return 0;}
    }}
   }
  }
 }}
 cerr<<"checked "<<row<<" neighborhoods, "<<filt<<" feasible first replacements"<<endl;
}
