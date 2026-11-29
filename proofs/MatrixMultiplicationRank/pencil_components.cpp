#include <algorithm>
#include <array>
#include <cassert>
#include <cctype>
#include <charconv>
#include <cstdint>
#include <fstream>
#include <iostream>
#include <numeric>
#include <set>
#include <string>
#include <vector>
using Vec=std::array<int,9>;
using Fac=std::array<Vec,23>;
using Mask=uint32_t;
constexpr int P=1009;
int inv[P];
int mod(int x){int y=x%P;return y<0?y+P:y;}
Vec canon(Vec x){
 int g=0,s=0;for(int a:x){g=std::gcd(g,a);if(!s&&a)s=a>0?1:-1;}
 assert(g);for(int&z:x)z/=g*s;return x;
}
void read_axis(std::istream&f,Fac&M){
 std::string s;std::getline(f,s);std::vector<int> a;
 const char*t=s.data(),*e=t+s.size();
 while(t<e){while(t<e&&std::isspace(*t))++t;if(t==e)break;int x;auto r=std::from_chars(t,e,x);assert(r.ec==std::errc());t=r.ptr;a.push_back(x);}
 assert(a.size()==207||a.size()==414);
 for(int q=0;q<23;++q){
  int d=1;if(a.size()==414) for(int k=0;k<9;++k)d=std::lcm(d,a[2*(9*q+k)+1]);
  for(int k=0;k<9;++k){int j=9*q+k;M[q][k]=a.size()==207?a[j]:a[2*j]*(d/a[2*j+1]);assert(std::abs(M[q][k])<100000);}
  M[q]=canon(M[q]);
 }
}
struct DSU{std::array<int,23>p;DSU(){std::iota(p.begin(),p.end(),0);}int root(int i){while(p[i]!=i){p[i]=p[p[i]];i=p[i];}return i;}void link(int i,int j){p[root(i)]=root(j);}};
std::set<Mask> pairplanes(const Fac&A){
 std::set<Mask> groups;
 for(int i=0;i<23;++i)for(int j=0;j<i;++j){
  if(A[i]==A[j])continue;
  auto&u=A[i];auto&v=A[j];int h=0;while(!u[h])++h;
  auto delta=[&](int k){return int64_t(u[h])*v[k]-int64_t(u[k])*v[h];};
  int k=0;while(!delta(k))++k;int64_t d=delta(k);Mask g=0;
  for(int s=0;s<23;++s){
   auto&w=A[s];int64_t a=int64_t(w[h])*v[k]-int64_t(w[k])*v[h];
   int64_t b=int64_t(u[h])*w[k]-int64_t(u[k])*w[h];bool yes=true;
   for(int l=0;l<9;++l)if(d*w[l]!=a*u[l]+b*v[l]){yes=false;break;}
   if(yes)g|=Mask(1)<<s;
  }if(__builtin_popcount(g)>=3)groups.insert(g);
 }return groups;
}
struct Basis{Vec v;std::array<int,23>coef;};
int dependencies(const Fac&A, Mask g, DSU*D){
 Basis base[9]{};int r=0;
 for(int t=0;t<23;++t)if(g&(Mask(1)<<t)){
  Vec x=A[t];for(auto&z:x)z=mod(z);
  std::array<int,23>w{};w[t]=1;bool newrow=false;
  for(int j=0;j<9;++j)if(x[j]){
   auto&b=base[j];
   if(!b.v[j]){
    int s=inv[x[j]];for(int l=j;l<9;++l)b.v[l]=mod(s*x[l]);
    for(int l=0;l<=t;++l)b.coef[l]=mod(s*w[l]);++r;newrow=true;break;
   }
   int s=x[j];for(int l=j;l<9;++l)x[l]=mod(x[l]-s*b.v[l]);
   for(int l=0;l<t;++l)w[l]=mod(w[l]-s*b.coef[l]);
  }
  if(!newrow&&D)for(int l=0;l<t;++l)if(w[l])D->link(t,l);
 }return r;
}
int main(int argc,char**argv){
 assert(argc==2);std::ifstream f(argv[1]);inv[1]=1;for(int j=2;j<P;++j)inv[j]=P-(long(P/j)*inv[P%j])%P;
 std::string h;long hist[24]{},flags=0;int n=0;
 while(std::getline(f,h)){
  std::array<Fac,3>M;std::array<std::set<Mask>,3> F;
  for(int m=0;m<3;++m){read_axis(f,M[m]);F[m]=pairplanes(M[m]);}
  for(int c=0;c<3;++c){
   int a=(c+1)%3,b=(c+2)%3;DSU d;
   for(int j=0;j<23;++j)for(int k=0;k<j;++k)if(M[a][j]==M[a][k]||M[b][j]==M[b][k])d.link(j,k);
   for(auto g:F[a])dependencies(M[b],g,&d);for(auto g:F[b])dependencies(M[a],g,&d);
   std::array<Mask,23> comps{};for(int j=0;j<23;++j)comps[d.root(j)]|=Mask(1)<<j;
   for(auto g:comps)if(g){
    int k=__builtin_popcount(g);++hist[k];
    if(k>=2&&dependencies(M[c],g,nullptr)<k){std::cout<<n<<' '<<c;for(int j=0;j<23;++j)if(g&(Mask(1)<<j))std::cout<<' '<<j;std::cout<<'\n';++flags;}
   }
  }++n;
 }
 std::cerr<<"schemes="<<n<<" candidates="<<flags<<" histogram";for(int k=1;k<=23;++k)if(hist[k])std::cerr<<' '<<k<<'='<<hist[k];std::cerr<<'\n';
}
