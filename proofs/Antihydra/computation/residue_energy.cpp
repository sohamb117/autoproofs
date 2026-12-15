#include <gmpxx.h>
#include <vector>
#include <iostream>
#include <cassert>
#include <cstdint>
#include <algorithm>
#include <cmath>
using namespace std;
using U=uint64_t;
using W=__uint128_t;
vector<mpz_class> p3;
vector<uint8_t> word;
mpz_class run(mpz_class x,U start,int d){
    U n=1UL<<d;
    assert(x>=0 && mpz_sizeinbase(x.get_mpz_t(),2)<=n);
    if(d<=6){
        W a=x.get_ui();
        for(U i=start;i<start+n;i++){
            int u=a&1;word[i]=u;a=(3*a+u)>>1;
        }
        return (mpz_class(U(a>>64))<<64)+U(a);
    }
    U m=n/2;
    mpz_class lo;
    mpz_fdiv_r_2exp(lo.get_mpz_t(),x.get_mpz_t(),m);
    x>>=m;
    mpz_class t=run(move(lo),start,d-1);
    t+=x*p3[d-1];
    mpz_fdiv_r_2exp(x.get_mpz_t(),t.get_mpz_t(),m);
    t>>=m;
    mpz_class b=run(move(x),start+m,d-1);
    b+=t*p3[d-1];
    return b;
}
mpz_class payload(U start,int d){
    const U n=1UL<<d;
    if(d==5){
        U t=0;
        for(unsigned i=0;i<32;i++)t=t*3+((U)word[start+i]<<i);
        return mpz_class(t);
    }
    auto a=payload(start,d-1);auto b=payload(start+n/2,d-1);
    a*=p3[d-1];a+=b<<(n/2);
    return a;
}

void check(int a,int d){
    const U n=1UL<<d;
    word.resize(n);
    const auto y=run(a-1,0,d);
    const auto v=payload(0,d);
    assert((y<<n)==(a-1)*p3[d]+v);
    U K=0, dip=0, no=0, first=0, bestk=0, bestn=1;
    mpz_class small=a-1;
    for(U j=1;j<=n;++j) {
        int u=word[j-1];
        if(j<=65536){
            assert(u==mpz_odd_p(small.get_mpz_t()));
            small=(3*small+u)>>1;
        }
        K+=u;
        if(!dip && 3*K<j) dip=j;
        if(20*K<7*j && !first) first=j;
        if(!bestk||K*bestn<bestk*j){bestk=K;bestn=j;}
        if(j%3==1&&j>1) {
           U p=(j-1)/3;
           if(8*K < 9*p+8 && !no) no=j;
        }
    }
    if(a==8){
        assert(!dip && !first);
        assert((1UL<<46)<95367431640625UL); // 5^20
        // B_j <= (64/27)^j * 2^(-9j/8), and X_j >= 11*(9/8)^j-1
        mpz_class q=512, t=243; assert(q*q*q*q*q*q*q*q<t*t*t*t*t*t*t*t*512);
        assert(!no);
        mpz_class tl=1,tr=1;
        for(int j=0;j<24;j++){tl*=q;tr*=t;}
        assert(tl*214358881UL<tr*100000000UL*(1UL<<27));
        // first two triple intervals: X=13,14, additional hits=2,5.
        assert(11*64<13*27*4 && 11*64*64<14*27*27*32);
    } else {
        assert(dip==U(a==6?4:a==10?7:10));
        assert(first && no);
        U k=(dip-1)/3;
        assert(3*k+1==dip);
        mpz_class z=5,energy=mpz_class(1)<<(3*dip-2*k);
        mpz_class v5;mpz_ui_pow_ui(v5.get_mpz_t(),5,dip);assert(energy>v5);
    }
    cout<<"a="<<a<<" n="<<n<<" K="<<K<<" bound="<<3*K<<" dip="<<dip<<" energy test="<<first<<" projection test="<<no
        <<" min density "<<bestk<<"/"<<bestn<<" final height bits "<<mpz_sizeinbase(y.get_mpz_t(),2)<<" y mod 10^9+7="<<mpz_fdiv_ui(y.get_mpz_t(),1000000007)<<endl;
}
int main(int argc, char**argv){
    int D=argc>1?atoi(argv[1]):20;
    assert(D>=16&&D<=31);
    p3.resize(D+1);p3[0]=3;
    for(int j=1;j<=D;++j)p3[j]=p3[j-1]*p3[j-1];
    for(auto a:{6,10,30})check(a,6);
    check(8,16);
    check(8,D);
    return 0;
}
