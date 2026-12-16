// Compile with C++17, GMP and unsigned __int128. Use assertions enabled.
// Run with local_smooth.txt on standard input.
#include <gmp.h>
#include <cstdint>
#include <cstdio>
#include <cassert>
#include <vector>
#include <algorithm>
#include <array>
#ifdef NDEBUG
#error This verifier needs assertions
#endif
using U=uint64_t;
using W=__uint128_t;
using I=int64_t;
constexpr int B=5, M=1<<B, cut=26000, m=5000;
constexpr I D=81915000, scale=10000;
struct Prime {U p,inv,lim;};
std::vector<Prime> table;
int residual(W t){
    assert(t);
    while(!(t&1)) t>>=1;
    if(t>>64) return 128-__builtin_clzll(U(t>>64));
    U n=t;
    for(auto p:table){
        if(n<p.p*p.p) break;
        while(n*p.inv<=p.lim) n*=p.inv;
    }
    return n<=cut?0:64-__builtin_clzll(n);
}
int raw(int span){return 2+(1585*span+999)/1000;}
int main(){
    int N,X,R,h;
    assert(scanf("%d%d%d",&N,&X,&R)==3 && N==1000000 && X==cut && R==85051);
    std::vector<int> lengths;
    int sum=R;
    while(scanf("%d",&h)==1){
        assert(h>=15 && h<=39); sum+=h; lengths.push_back(h);
    }
    assert(sum==N && lengths.size()==37407 && lengths.back()==16);
    --lengths.back(); // omit trailing zero
    int q=m+lengths.size();
    assert(q*20<988000 && 53<11*19);
    int prefix=0;
    for(int j=2;j<=m;j++){
        int bits=64-__builtin_clzll(D/j);
        prefix+=bits+1;
        assert(2*bits+1<11*19);
    }
    assert(prefix<=R && R-prefix+26<11*19 && D/(m+1)<(1<<14));
    std::vector<int>w(N);
    mpz_t d,fac,small;
    mpz_inits(d,fac,small,nullptr);
    mpz_set_ui(d,7);
    int k=0;
    for(int i=0;i<N;i++){
        w[i]=mpz_odd_p(d);k+=w[i];assert(3*k>=i+1);
        mpz_mul_ui(d,d,3);mpz_cdiv_q_2exp(d,d,1);
    }
    assert(k==499501 && !w[N-1] && w[N-2] && mpz_divisible_ui_p(d,3));
    mpz_divexact_ui(d,d,3);
    int vbits=mpz_sizeinbase(d,2);
    mpz_fac_ui(fac,q);
    int fbits=mpz_sizeinbase(fac,2);
    std::vector<bool> sieve(X+1);
    mpz_set_ui(small,1);
    for(U i=2;i<=U(X);i++) if(!sieve[i]){
        for(U j=i*i;j<=U(X);j+=i) sieve[j]=true;
        mpz_mul_ui(small,small,i);
        U v=i;
        for(int r=0;r<6;r++)v*=2-i*v;
        if(i>2){assert(i*v==1);table.push_back({i,v,~U(0)/i});}
    }
    int pbits=mpz_sizeinbase(small,2);
    mpz_clears(d,fac,small,nullptr);
    printf("ones %d, q %d, prefix used %d, v bits %d, factorial bits %d, primorial bits %d\n",k,q,prefix,vbits,fbits,pbits);
    U steps[M]={};
    for(int r=0;r<M;r++) for(int i=0;i<B;i++)steps[r]=3*steps[r]+(((r>>i)&1)<<i);
    constexpr int rates[]={11};
    using Row=std::array<I,M+1>;
    Row V[std::size(rates)]={};
    int j=m, end=R;
    for(int len:lengths){
        ++j;
        W a=0,p=1;
        for(int i=0;i<len;i++){a=3*a+(W(1+w[end+i])<<i);p*=3;}
        end+=len;
        if(end==N-1)a+=W(1)<<len;
        I cost[M+1][M+1];
        for(int y=0;y<=M;y++)for(int z=0;z<=M;z++){
            if(y==M)cost[y][z]=raw(len+14);
            else if(z==M)cost[y][z]=raw(len+B);
            else {
                W t=243*a+(W(steps[y])<<len);
                assert(t>p*steps[z]);
                cost[y][z]=residual(t-p*steps[z]);
            }
        }
        for(unsigned t=0;t<std::size(rates);++t){
            Row next{};
            for(int y=0;y<=M;y++){
                Row arow{};
                for(int z=0;z<=M;z++)arow[z]=V[t][z]+scale*cost[y][z];
                std::sort(arow.begin(),arow.end());
                for(int r=0;r<=M;r++)next[y]=std::max(next[y],arow[r]-I(rates[t])*j*r);
            }
            V[t]=next;
        }
    }
    assert(end==N-1 && j==q);
    for(unsigned t=0;t<std::size(rates);++t){
        I overlap=0;
        for(int i=2;i<=m;i++){
            I mx=0;
            for(int b=1;b<=64-__builtin_clzll(D/i);b++)
                mx=std::max(mx,I(15850)*b-I(rates[t])*i*(I(1)<<(b-1)));
            overlap+=mx;
        }
        printf("prefix overlap potential %lld\n",(long long)overlap);
        I dp=(V[t][0]+D*rates[t]+overlap+scale-1)/scale;
        I extra=pbits+raw(R+14)+2*m+dp;
        I margin=N-fbits-(vbits+101*extra+99)/100;
        assert(margin>5000);
        printf("rate %d potential %lld charge %lld margin %lld\n",rates[t],(long long)V[t][0],(long long)dp,(long long)margin);
    }
}
