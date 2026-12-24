// Odd tables, (n + 1)/2 people on their feet each time: tries every dinner and counts them by length.
// The people who stay sit on every second chair, but for one gap of two chairs (proof.md, "Seventeen people, and none
// before"). The movers' chairs are filled the hardest first. The first course is fixed, and so is the place of the first gap.
//   c++ -O3 -march=native -DN=15 -o gaps gaps.cpp && ./gaps 0 1      everything; ./gaps I PARTS runs one part of it
// It prints how many dinners have 2, 3, ... courses, up to the longest possible one, (n - 1)/2.
#include <cstdio>
#include <cstdlib>
#include <algorithm>
#include <cstdint>
using namespace std;
#ifndef N
#define N 15
#endif
constexpr int n=N,m=n/2;
using mask=unsigned;
using row=int[n];
struct Engine{
 int shard,parts;
 long long count[m+1]={},serial=0;
 row s[m+1],save[m+1];int best=0;
 mask forbid[n]={};
 static int bit(mask x){return __builtin_ctz(x);}
 static mask flag(int x){return 1u<<x;}
 void flip(int k){
    auto&r=s[k];for(int i=0,j=n-1;i<n;j=i++){
      forbid[r[i]]^=flag(r[j]); forbid[r[j]]^=flag(r[i]);
    }
 }
 struct Fill{
    Engine *e; int k,a;
    mask avail[m+1];
    int pos[m+1];
    void fill(mask todo,mask free){
      if(!todo){
        mask lo=avail[0]&free;
        for(;lo;lo&=lo-1){
          int x=bit(lo),y=bit(free^flag(x));
          if(!(avail[m]&flag(y))||(e->forbid[x]&flag(y)))continue;
          e->s[k][pos[0]]=x;e->s[k][pos[m]]=y;
          e->visit(k+1);
        }
        return;
      }
      int smallest=99,pick=0;
      for(mask t=todo;t;t&=t-1){
         int i=bit(t);int q=__builtin_popcount(avail[i]&free);
         if(!q)return;
         if(q<smallest){pick=i;smallest=q;}
      }
      for(mask v=avail[pick]&free;v;v&=v-1){
        int x=bit(v);
        e->s[k][pos[pick]]=x;
        fill(todo^flag(pick),free^flag(x));
      }
    }
    void start(){
      auto &r=e->s[k-1];auto &b=e->s[k];mask free=0;
      for(int i=0;i<=m;i++){
         int c=(a+2*i)%n;pos[i]=c;free|=flag(r[c]);
         if(i<m)b[(c+1)%n]=r[(c+1)%n];
      }
      for(int i=1;i<m;i++){
        int c=pos[i];
        avail[i]=free&~(e->forbid[r[(c+n-1)%n]]|e->forbid[r[(c+1)%n]]);
        if(!avail[i])return;
      }
      avail[0]=free&~e->forbid[r[(a+1)%n]];
      avail[m]=free&~e->forbid[r[(a+n-2)%n]];
      if(avail[0]&&avail[m])fill((1u<<m)-2,free);
    }
 };
 void visit(int k){
    if(k==2&&serial++%parts!=shard)return;
    count[k]++;
    if(k>best){
      best=k;
      for(int i=0;i<k;i++)copy_n(s[i],n,save[i]);
      if(k>=m-1){printf("witness");for(int i=0;i<k;i++){printf(" ");for(int x:s[i])printf("%x",x);}puts("");fflush(stdout);}
    }
    if(k==m)return;
    flip(k-1);
    for(int a=0;a<(k==1?1:n);a++){Fill f{this,k,a};f.start();}
    flip(k-1);
 }
 void run(int i,int j){
    shard=i;parts=j;
    for(int x=0;x<n;x++)s[0][x]=x;
    visit(1);
    printf("n = %d, part %d of %d, second courses %lld, dinners by length:",n,shard,parts,serial);
    for(int k=2;k<=m;k++)printf(" %lld",count[k]);
    puts("");
 }
};
int main(int argc,char**argv){Engine e;e.run(atoi(argv[1]),atoi(argv[2]));}
