// The same count as gaps.cpp by another way, written separately: the movers' chairs are filled around the table, and the
// last course is not searched for. After (n - 3)/2 courses everybody has two people left to meet, so the pairs that are
// left either form one ring or they do not, and the ring either fits or it does not.
//   c++ -O3 -march=native -DN=15 -o cross cross.cpp && ./cross 0 1
#include <cstdio>
#include <cstdlib>
#include <algorithm>
#include <array>
using namespace std;
#ifndef N
#define N 15
#endif
constexpr int n=N,t=n/2;
using Row=array<int,n>;
using Graph=array<unsigned,n>;
long long cnt[t+1],cycles;int id,parts,second;
unsigned bit(int x){return 1u<<x;}
int low(unsigned b){return __builtin_ctz(b);}
void dfs(int depth,const Row&last,Graph ok);
void fit(int depth,Row &next,const Graph&ok,unsigned left,int d,int start){
 if(d>n-2){dfs(depth+1,next,ok);return;}
 int c=(start+d)%n;
 unsigned possible=left&ok[next[(c+n-1)%n]];
 if(d!=0)possible&=ok[next[(c+1)%n]];
 for(;possible;possible&=possible-1){
   int p=low(possible);
   next[c]=p;
   fit(depth,next,ok,left-bit(p),d==0?1:d+2,start);
 }
}
void dfs(int depth,const Row&last,Graph ok){
 if(depth==2 && second++%parts!=id)return;
 cnt[depth]++;
 for(int i=0;i<n;i++) ok[last[i]] &= ~(bit(last[(i+1)%n])|bit(last[(i+n-1)%n]));
 if(depth==t-1){
    Row order{};int prev=0,v=low(ok[0]);
    for(int i=1;i<n;i++){
      if(v==0)return;
      order[i]=v;
      int w=low(ok[v]&~bit(prev));prev=v;v=w;
    }
    cycles++;
    for(int dir:{1,-1})for(int j=0;j<n;j++){
      int same=0;
      for(int c=0;c<n;c++)same+=order[(j+n+dir*c)%n]==last[c];
      if(same==t)cnt[t]++;
    }
    return;
 }
 for(int a=0;a<(depth==1?1:n);a++){
    Row next=last;
    unsigned left=bit(last[a]);
    for(int j=1;j<n;j+=2)left|=bit(last[(a+j)%n]);
    // All movable positions touch a stayer, so old occupants are excluded.
    fit(depth,next,ok,left,0,a);
 }
}
int main(int argc,char**argv){
 id=atoi(argv[1]);parts=atoi(argv[2]);
 Row r;Graph h;
 for(int v=0;v<n;v++){r[v]=v;h[v]=(bit(n)-1)^bit(v);}
 dfs(1,r,h);
 printf("n = %d, part %d of %d, rings left over %lld, dinners by length:",n,id,parts,cycles);
 for(int k=2;k<=t;k++)printf(" %lld",cnt[k]);puts("");
}
