// clang++ -O3 -std=c++17 -I/opt/homebrew/include -L/opt/homebrew/lib check_suffix.cpp -lgmp -o /tmp/suffix
#include <gmp.h>
#include <cstdio>
#include <cstdlib>
#include <cstdint>
#include <cassert>
#include <algorithm>
#include <vector>
using I=int64_t;
mpz_t pw[33];
I n=0,score=0,H=0,worst=0,last=0,miss=0,first_large=0,largest=0;
I recent[65536],klen=0,emin=1,hmin=1,nmin=0;
void step(int bit){
 ++n;

 score+=3*bit-1;
 assert(score>=0);

 if(n==1000000) assert(score==498503);
 if(n%3==1){
   I b=1; while(b<=4096 && b<=n && recent[(n-b)%65536]>score)++b;
   assert(b<=4096 && b<=n);
   while(5*(H+9)*(H+9)*(H+9)+H+1<=n)++H;
   if(b>largest){
      largest=b;
      if(n>3000)printf("record N=%lld B=%lld shortest=%lld allowed=%lld\n",n,score,b,H);
   }
   if(H && b>H){
      if(!first_large&&n>=1000000){first_large=n; printf("first N=%lld B=%lld shortest=%lld allowed=%lld\n",n,score,b,H);}
      ++miss;last=n;worst=std::max(worst,b-H);
   }
 }
 if(n>=1000000 && n%3==1){
   while(4*(klen+1)*(klen+1)<=n)++klen;
   I e=(score-recent[(n-klen)%65536]+klen)/3;
   if(e*hmin<emin*klen){emin=e;hmin=klen;nmin=n;}
   assert(25*e>=9*klen);
 }
 recent[n%65536]=score;
}
void transform(mpz_t x,int k){
 if(k==5){
   uint64_t a=mpz_get_ui(x);
   assert(a< (1ULL<<32));
   for(int i=0;i<32;i++){
      step(a&1);
      a+=(a>>1)+(a&1);
   }
   mpz_set_ui(x,a);
   return;
 }
 unsigned m=1u<<(k-1);
 mpz_t top;mpz_init(top);
 mpz_fdiv_q_2exp(top,x,m);mpz_fdiv_r_2exp(x,x,m);
 transform(x,k-1);
 mpz_addmul(x,top,pw[k-1]);
 mpz_fdiv_q_2exp(top,x,m);mpz_fdiv_r_2exp(x,x,m);
 transform(x,k-1);
 mpz_addmul(x,top,pw[k-1]);
 mpz_clear(top);
}
int main(int argc,char**argv){
 int k=argc>1?atoi(argv[1]):20;
 assert(k>=5&&k<=29);

 for(int i=5;i<k;i++){mpz_init(pw[i]);mpz_ui_pow_ui(pw[i],3,1u<<i);}
 mpz_t x;mpz_init_set_ui(x,7);
 transform(x,k);
 printf("least density %lld/%lld at N=%lld\n",emin,hmin,nmin);
 for(int i=5;i<k;i++)mpz_clear(pw[i]);
 mpz_clear(x);
 printf("N=%lld score=%lld shortest max=%lld misses=%lld first after million=%lld last=%lld worst gap=%lld\n",n,score,largest,miss,first_large,last,worst);
}
