// clang++ -O3 -std=c++17 -I/opt/homebrew/include -L/opt/homebrew/lib check_occupancy.cpp -lgmp -o /tmp/occupancy
#include <gmp.h>
#include <vector>
#include <cstdio>
#include <cstdint>
#include <cassert>
using I=int64_t;
bool prime(I p){
 if(p<=1)return false;
 for(I i=2;i*i<=p;++i)if(p%i==0)return false;
 return true;
}
int main(){
 const I n=1000000;
 I p=580000;while(!prime(p))++p;
 const I inv3=(p%3==1?2*p+1:p+1)/3;
 assert(3*inv3%p==1);
 std::vector<bool> seen(p);
 mpz_t x;mpz_init_set_ui(x,7);
 I scale=1,cnt=0,best=n,index=0;
 for(I i=0;i<=n;i++){
    I a=scale*mpz_fdiv_ui(x,p)%p;
    if(!seen[a]){seen[a]=true;cnt++;}
    I gap=3*(cnt-1)-i;
    assert(gap>=0);
    if(i>=n/2 && gap<best){best=gap;index=i;}
    scale=scale*2*inv3%p;
    mpz_mul_ui(x,x,3);mpz_cdiv_q_2exp(x,x,1);
 }
 mpz_clear(x);
 printf("N %lld prime %lld distinct %lld final bound %lld second-half minimum %lld at %lld\n",n,p,cnt,3*(cnt-1)-n,best,index);
}
