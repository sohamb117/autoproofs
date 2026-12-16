// Numerical diagnostic only. c++ -std=c++17 -O3 shells.cpp -o /tmp/ah-shells
#include <cmath>
#include <cstdint>
#include <vector>
#include <cstdio>
#include <algorithm>
#include <cstdlib>
int main(int argc, char** argv){
 const int k=argc>1?atoi(argv[1]):16;
 if(k<4||k>25) return 1;
 const int X=1<<k, first=40*k+((1-40*k%3+3)%3), n=argc>2?std::min(40*k+39,atoi(argv[2])):first, m=first/8;
 if(n<first) return 1;
 // For memory efficiency compute the trajectory modulo 2^(n-i), with
 // little-endian limbs. For each step add floor(d/2) plus the parity.
 std::vector<int> ps(X); std::vector<double> L(X),D(n+1);
 for(int p=2;p<X;++p)if(!ps[p]){
    for(int j=p;j<X;j+=p)ps[j]=1;
    if(p!=2)for(int64_t j=p;j<X;j*=p)L[j]=log(double(p));
 }
 double early=0,late=0;
 std::vector<uint64_t> v((n+63)/64);
 for(int d=3;d<X;d+=2)if(L[d]){
    std::fill(v.begin(),v.end(),0); v[0]=d;
    double weight=L[d];
    for(int j=1;j<=n;++j){
       int odd=v[0]&1, len=(n-j+64)/64;
       double delta=weight*(odd?-1.:1.)/7;
       D[j]+=delta;
       weight+=delta;
       if(j==m) early+=weight;
       uint64_t carry=odd;
       for(int i=0;i<len;i++){
          uint64_t a=v[i], b=(a>>1)|(i+1<len?v[i+1]<<63:0);
          __uint128_t z=__uint128_t(a)+b+carry;
          v[i]=uint64_t(z); carry=z>>64;
       }
    }
    late+=weight;
 }
 double sum=early,mx=0;
 int at=0;
 for(int j=m+1;j<=n;++j){
    sum+=D[j];
    double r=fabs(D[j])/sqrt(double(X))/pow(50./49.,j*.5);
    if(r>mx){mx=r;at=j;}
 }
 printf("N=%d X=%d max_abs_normalized=%.9g j=%d early=%.10g late=%.10g residual=%.4g\n",n,X,mx,at,early,late,sum-late);
 if(argc>2){
    int count=0;
    for(int h=first;h<=n;h+=3){
       for(int j=h/8+1;j<=h;j++){
           if(!(D[j] <= exp(h/128.)*sqrt(double(X))*pow(50./49.,j*.5))) return 2;
       }
       ++count;
    }
    printf("%d candidate horizons passed numerical test\n",count);
 }
 return std::abs(sum-late)>1e-8*early;
}
