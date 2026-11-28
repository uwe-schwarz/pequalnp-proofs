#include <algorithm>
#include <bit>
#include <cstdio>
#include <cstdlib>
#include <random>
#include <set>
#include <vector>
extern "C"{void* ccadical_init();void ccadical_release(void*);void ccadical_add(void*,int);int ccadical_solve(void*);int ccadical_val(void*,int);void ccadical_limit(void*,const char*,int);void ccadical_set_option(void*,const char*,int);}
using namespace std;struct R{int a,b;vector<int> v;};vector<R> rs;int rows[]={1179809,262467,524934,1049868,2585,5170,10340,20680,41360,82720,165440,330880,661760,1323520,549889,1099778,102405,204810,409620,819240,1638480};
int main(int argc,char**argv){int seed=atoi(argv[1]),tries=atoi(argv[2]);mt19937 rng(seed);int ids[21][21],u=0;for(int i=0;i<21;i++)for(int j=0;j<21;j++)ids[i][j]=(rows[i]>>j&1)?-1:u++;
 int a,b;FILE*f=fopen("maximal.txt","r");while(fscanf(f,"%d%d",&a,&b)==2){R q{a,b};for(int i=0;i<21;i++)if(a>>i&1)for(int j=0;j<21;j++)if(b>>j&1)q.v.push_back(ids[i][j]);rs.push_back(q);}fclose(f);
 vector<vector<int>>base;f=fopen("pool.txt","r");while(fscanf(f,"%d",&a)==1){vector<int>s={a};for(int k=1;k<14;k++){if(fscanf(f,"%d",&a)!=1)return 2;s.push_back(a);}base.push_back(s);}fclose(f);int best=3,stats[3]={};
 vector<vector<int>> through(rs.size());for(int i=0;i<(int)base.size();i++)for(int a:base[i])through[a].push_back(i);
 for(int t=0;t<tries;t++){
  auto &p=base[rng()%base.size()];vector<int>overlap(base.size(),0);for(int a:p)for(int i:through[a])overlap[i]++;
  int groups=2+rng()%7;vector<pair<double,int>>rank;
  for(int i=0;i<(int)base.size();i++)if(overlap[i]>0&&overlap[i]<14)rank.emplace_back(overlap[i]*(0.5+int(rng()%300)/100.)+int(rng()%300)/100.,i);
  partial_sort(rank.begin(),rank.begin()+min<int>(groups,rank.size()),rank.end(),greater<>());
  set<int>pool(p.begin(),p.end());for(int i=0;i<min<int>(groups,rank.size());i++)for(int a:base[rank[i].second])pool.insert(a);
  vector<int>cand(pool.begin(),pool.end());shuffle(cand.begin(),cand.end(),rng);int N=cand.size();
  vector<vector<int>>hit(336);for(int i=0;i<(int)cand.size();i++)for(int c:rs[cand[i]].v)hit[c].push_back(i+1);
  vector<int> holes;vector<bool> has(336);for(int r:p)for(int c:rs[r].v)has[c]=true;
  for(int c=0;c<336;c++)if(!has[c])holes.push_back(c);
  int skip=(holes.size()>1&&rng()%3==0)?holes[rng()%holes.size()]:-1;
  bool good=true;for(int c=0;c<336;c++)if(c!=skip&&hit[c].empty())good=false;if(!good)continue;
  auto s=ccadical_init();ccadical_set_option(s,"quiet",1);ccadical_limit(s,"conflicts",1000+int(rng()%3500));
  auto cl=[&](initializer_list<int> q){for(int v:q)ccadical_add(s,v);ccadical_add(s,0);};
  for(int c=0;c<336;c++)if(c!=skip){for(int a:hit[c])ccadical_add(s,a);ccadical_add(s,0);}
  vector<int>prev;for(int i=0;i<(int)cand.size();i++){vector<int>next(min(i+1,14));for(int &v:next)v=++N;
   cl({-i-1,next[0]});for(int j=0;j<(int)prev.size();j++){cl({-prev[j],next[j]});if(j+1<(int)next.size())cl({-i-1,-prev[j],next[j+1]});else cl({-i-1,-prev[j]});}prev=next;}
  int st=ccadical_solve(s);stats[st/10]++;if(st==10){vector<int>found;vector<bool>ok(336);
   for(int i=0;i<(int)cand.size();i++)if(ccadical_val(s,i+1)>0){found.push_back(cand[i]);for(int c:rs[cand[i]].v)ok[c]=true;}
   int miss=count(ok.begin(),ok.end(),false);if(found.size()>14||miss>(skip>=0))abort();
   if(miss<best){best=miss;char file[75];snprintf(file,sizeof(file),miss?"one-cross-%d.txt":"verified14-cross-%d.txt",seed);auto o=fopen(file,"w");for(int v:found)fprintf(o,"%d %d\n",rs[v].a,rs[v].b);fclose(o);printf("trial %d miss %d\n",t,miss);fflush(stdout);}
   if(!miss)return 0;if(found.size()==14&&base.size()<20000){for(int v:found)through[v].push_back(base.size());base.push_back(found);}
  }ccadical_release(s);if(t%1000==0){printf("trial %d unsat %d timeout %d sat %d\n",t,stats[2],stats[0],stats[1]);fflush(stdout);}
 }
}
