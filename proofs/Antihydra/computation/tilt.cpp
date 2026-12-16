// Numerical regression for the old, critical, and stopped critical prime sums.
// All three use the identical trajectory. No logarithm rounding certification.
#include <algorithm>
#include <cmath>
#include <cstdint>
#include <cstdio>
#include <vector>
#include <cstdlib>
using namespace std;
int main(int argc,char**argv){
 const int maxK=argc>1?atoi(argv[1]):22;
 if(maxK<16||maxK>22)return 1;
 int X=1<<maxK, n=min(40*maxK+39,880);
 vector<bool> composite(X);
 vector<double> logp(X);
 for(int p=2;p<X;++p)if(!composite[p]){
    for(int i=p;i<X;i+=p)composite[i]=true;
    if(p!=2)for(int64_t j=p;j<X;j*=p)logp[j]=log(double(p));
 }
 vector<vector<long double>> D(3,vector<long double>(n+1));
 vector<uint64_t> v((n+63)/64);
 const long double G=cbrtl(32.L/27),rates[]={sqrtl(50.L/49),sqrtl(10.L/9),sqrtl(G)};
 int horizons=0;
 for(int k=16;k<=maxK;k++){
   int x=1<<k;
   for(int d=(k==16?3:x/2+1);d<x;d+=2)if(logp[d]){
     fill(v.begin(),v.end(),0); v[0]=d;
     long double w=logp[d],u=w;
     int height=1;
     for(int j=1;j<=n;j++){
       int odd=v[0]&1, len=(n-j+64)/64;
       long double delta=w*(odd?-1:1)/7, du=u*(odd?-1:1)/3;
       D[0][j]+=delta;D[1][j]+=du;
       if(height>0){ D[2][j]+=du; height+=3*odd-1; }
       w+=delta;u+=du;
       uint64_t carry=odd;
       for(int i=0;i<len;i++){
          uint64_t a=v[i],b=(a>>1)|(i+1<len?v[i+1]<<63:0);
          __uint128_t z=__uint128_t(a)+b+carry;
          v[i]=uint64_t(z);carry=z>>64;
       }
     }
   }
   int first=40*k+(1-40*k%3+3)%3, last=min(40*k+39,n);
   printf("k=%d",k);
   for(int m=0;m<3;++m){
     long double peak=0,pos=0;int idx=-1;
     for(int h=first;h<=last;h+=3){
       if(!m)++horizons;
       for(int j=h/8+1;j<=h;j++){
         long double y=D[m][j]/sqrtl(x)/powl(rates[m],j);
         if(fabsl(y)>peak){peak=fabsl(y); idx=j;}
         pos=max(pos,y);
         if(y>expl(h/128.L)) return 2;
       }
     }
     printf(" %.9Lf@%d(+%.9Lf)",peak,idx,pos);
   }
   puts("");fflush(stdout);
 }
 printf("%d horizons per method\n",horizons);
}
