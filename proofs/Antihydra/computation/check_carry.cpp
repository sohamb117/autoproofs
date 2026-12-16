// c++ -O3 -std=c++17 -I/opt/homebrew/include check_carry.cpp -L/opt/homebrew/lib -lgmp -o /tmp/check_carry
#include <gmp.h>
#include <vector>
#include <algorithm>
#include <cassert>
#include <cstdint>
#include <cstdio>
#include <cmath>
using namespace std;
constexpr uint64_t S=1ULL<<48;
// Fold by sign and by the remaining power of two. Null word means average.
uint64_t mass(int n,const unsigned char* word=nullptr){
 vector<uint64_t> A{word?1:S};
 for(int i=0;i<n;i++){
   int rem=n-i-1,D=A.size()-1,mod=1<<min(rem,30);
   assert(D<300000000 && (rem<=30 || (3*D+2)/2<mod/2));
   vector<uint64_t>B(1+min((3*D+2)/2,mod/2));
   for(int j=0;j<=D;j++)if(A[j])
     for(int c=(j%2)-2;c<=2;c+=2){
       int k=abs((3*j+c)/2)%mod;
       auto &dest=B[min(k,mod-k)];
       int den=c==0?1:3*abs(c);
       uint64_t mul=word?(word[i]?(c==0):3-abs(c)):1;
       assert(A[j]<=(UINT64_MAX-6)/3);
       uint64_t val=word?A[j]*mul:(A[j]+den-1)/den;
       assert(UINT64_MAX-dest>=val);
       dest+=val;
     }
   A.swap(B);
 }
 return A[0];
}
int main(){
 uint64_t a=mass(66);
 printf("mean numerator %llu over %llu = %.12f\n",(unsigned long long)a,(unsigned long long)S,double(a)/S);
 assert(100*a<1308*S && a<UINT64_MAX/100);
 constexpr int N=1000000;
 vector<unsigned char>w(N);
 mpz_t x,p,q;
 mpz_inits(x,p,q,NULL);
 mpz_set_ui(x,7);
 int e=0;
 for(int i=0;i<N;i++){
   e+=w[i]=mpz_odd_p(x);
   assert(3*e>=i+1);
   mpz_mul_ui(x,x,3);
   mpz_add_ui(x,x,w[i]);
   mpz_fdiv_q_2exp(x,x,1);
 }
 printf("odd %d\n",e);
 for(int L:{26,27}){
   mpz_set_ui(p,1);
   // Bound 2^256 (P/g^i)^3 from above at every complete block.
   mpz_set_ui(x,1);
   mpz_mul_2exp(x,x,256);
   int last=0;
   for(int i=0;i<N;i+=L){
     int m=min(L,N-i);
     auto b=mass(m,w.data()+i);
     mpz_mul_ui(p,p,b);
     for(int t=0;t<3;t++) mpz_mul_ui(x,x,b);
     mpz_mul_2exp(x,x,3*m);
     int z=count(w.begin()+i,w.begin()+i+m,0);
     mpz_ui_pow_ui(q,3,2*m+3*z);
     mpz_cdiv_q(x,x,q);
     if(mpz_sizeinbase(x,2)>256-3*26)last=i+m;
   }
   printf("last boundary without 26 bits of slack %d\n",last);
   // product Z = p / 3^(N-e). Compare to g^N after cubing.
   mpz_pow_ui(p,p,3);
   mpz_mul_2exp(p,p,3*N);
   mpz_ui_pow_ui(q,3,2*N+3*(N-e));
   long gap=long(mpz_sizeinbase(q,2))-long(mpz_sizeinbase(p,2));
   printf("block %d, cubed gap bits %ld, below %d\n",L,gap,mpz_cmp(p,q)<0);
 }
 mpz_clears(x,p,q,NULL);
}
