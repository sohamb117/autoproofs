// Find consecutive smooth blocks by dynamic programming. See check_whole_path.py for verification.
#include <gmp.h>
#include <cstdint>
#include <vector>
#include <cstdio>
#include <cstdlib>
#include <algorithm>
using U=uint64_t;
struct Factor {U inv,lim,p;};
std::vector<Factor> F;
void sieve(int X){
 std::vector<int> mark(X+1);
 for(U i=2;i<=X;i++) if(!mark[i]){
   for(U j=i*i;j<=X;j+=i)mark[j]=1;
   if(i<5)continue;
   U v=i;for(int k=0;k<6;k++)v*=2-i*v;
   F.push_back({v,~U(0)/i,i});
 }
}
inline bool smooth(U v,U X){
 v>>=__builtin_ctzll(v);
 for(auto f:F){
   if(v<=X)return true;
   if(v<f.p*f.p)return false;
   while(v*f.inv<=f.lim)v*=f.inv;
 }
 return v<=X;
}
int main(int argc,char** argv){
 int N=atoi(argv[1]),X=atoi(argv[2]),R=atoi(argv[3]),low=atoi(argv[4]);
 sieve(X);
 std::vector<int> w(N),dp(N+1,N+1),prev(N+1);
 mpz_t x;mpz_init_set_ui(x,7);
 for(int i=0;i<N;i++){
  w[i]=mpz_odd_p(x);mpz_mul_ui(x,x,3);mpz_cdiv_q_2exp(x,x,1);
 }
 mpz_clear(x);
 dp[N]=0;
 for(int i=N-1;i>=R;i--){
  U c=0;
  for(int l=1;l<=39&&i+l<=N;l++){
   c=3*c+(U(1+w[i+l-1])<<(l-1));
   if(l>=low&&dp[i+l]+1<dp[i]&&smooth(c,X)){
     prev[i]=l;dp[i]=1+dp[i+l];
   }
  }
 }
 int r=R;
 for(int i=R;i<=R+60;i++)if(dp[i]<dp[r])r=i;
 fprintf(stderr,"N %d X %d start %d blocks %d mean %.4f\n",N,X,r,dp[r],(N-r)*1./dp[r]);
 if(dp[r]>N)return 1;
 printf("%d %d %d\n",N,X,r);
 for(int i=r;i<N;i+=prev[i]) printf("%d ",prev[i]);
 puts("");
}
