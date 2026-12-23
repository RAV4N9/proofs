// Odd tables, n = 2m + 1 people with m odd: look for a dinner of m courses in which m + 1 people get up each time and every change is the
// same change. The people are {0,1} x {0, ..., m-1} (two colours) and a guest, who is number 2m. In the next course chair c gets the next
// person of the same colour after the one on chair c + 2u. Index j stands for chair 2j mod n; the chairs j = 1, ..., m keep their person,
// so val[j+u] = val[j] - 1 there; neighbouring chairs are j and j + m. Each of the n types of pairs may come only once.
// The place with the fewest possible values is always filled first. Mirror images and turned numbers are looked at only once.
//
// g++ -O2 -w -o search31 search31.cpp
// ./search31 M NODES SEED FROM TO      for u = FROM, ..., TO (all cases: 1 to M); gives up on a case after NODES steps and says "cut"
// ./search31 15 100000000 1 1 15       finds the dinner for 31 people
#include <cstdio>
#include <cstdlib>
#include <vector>
#include <algorithm>
using namespace std;
int m,n,u,z; long long nodes,cap; int val[200]; bool used[200], orb[1000]; vector<vector<int>> ch; vector<char> done_;
int orbit(int a,int b){ if(a>b) swap(a,b); int ea=a/m, eb=b/m, xa=a%m, xb=b%m;
  if(b==2*m) return 3*m+ea; if(ea!=eb) return 2*m+((xb-xa+m)%m);
  int d=((xb-xa)%m+m)%m; if(d>m-d) d=m-d; return ea*m+d; }
int st[4000],sp=0; // orbits set
bool put(int c,int v){ // first element gets v; on failure everything undone
  auto&C=ch[c]; int e=v/m,x=v%m,L=C.size(); if(L>m) return false; int s0=sp,i; bool ok=true;
  for(i=0;i<L;i++) if(used[e*m+((x-i)%m+m)%m]) return false;
  for(i=0;i<L&&ok;i++){ int p=C[i],w=e*m+((x-i)%m+m)%m; val[p]=w; used[w]=true;
    for(int q:{(p+m)%n,(p+m+1)%n}) if(val[q]>=0){int o=orbit(w,val[q]); if(orb[o]){ok=false;break;} orb[o]=true; st[sp++]=o;} }
  if(ok) return true;
  while(sp>s0) orb[st[--sp]]=false; for(int k=0;k<i;k++){used[val[C[k]]]=false;val[C[k]]=-1;} return false; }
void unput(int c,int s0){ while(sp>s0) orb[st[--sp]]=false; for(int p:ch[c]){used[val[p]]=false;val[p]=-1;} }
bool rec(int left){ if(++nodes>cap) return false; if(!left) return true;
  int best=1e9,bc=-1; int bv[200],nb=0,tmp[200];
  for(size_t c=0;c<ch.size();c++) if(!done_[c]){ int k=0; for(int v=0;v<2*m&&k<best;v++) if(!used[v]){int s0=sp; if(put(c,v)){unput(c,s0);tmp[k++]=v;}}
    if(k<best){best=k;bc=c;nb=k;copy(tmp,tmp+k,bv);} if(!best) return false; }
  random_shuffle(bv,bv+nb); done_[bc]=1;
  for(int i=0;i<nb;i++){int s0=sp; put(bc,bv[i]); if(rec(left-1)) return true; unput(bc,s0); if(nodes>cap) break;}
  done_[bc]=0; return false; }
int main(int ac,char**av){ m=atoi(av[1]); cap=atoll(av[2]); srand(atoi(av[3])); int u0=atoi(av[4]),u1=atoi(av[5]); n=2*m+1;
 for(u=u0;u<=u1;u++) for(int zz=m+u+1;2*zz<=m+u+1+n;zz++){ z=zz%n; ch.clear(); sp=0;
  fill(val,val+200,-1); fill(used,used+200,false); fill(orb,orb+1000,false); vector<int> cid(n,-1);
  for(int j=1;j<=n;j++) if(j%n!=z){ if(j>u&&j<=m+u){cid[j%n]=cid[j-u];ch[cid[j%n]].push_back(j%n);} else {cid[j%n]=ch.size();ch.push_back({j%n});} }
  done_.assign(ch.size(),0); val[z]=2*m; nodes=0;
  int a=(z+m)%n,b=(z+m+1)%n; int ca=cid[a],cb=cid[b]; if(ca==cb) {continue;}
  bool r=false; if(put(ca,0)){done_[ca]=1; if(put(cb,m)){done_[cb]=1; r=rec(ch.size()-2);}}
  printf("m=%d n=%d u=%d z=%d %s nodes=%lld",m,n,u,z,r?"FOUND":nodes>cap?"cut":"none",nodes);
  if(r){ printf(" chairs:"); for(int c=0;c<n;c++){ int j=(c%2? (c+n)/2:c/2)%n; printf(" %d",val[j]); } }
  puts(""); fflush(stdout); } }
