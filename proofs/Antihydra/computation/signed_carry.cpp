#define main residue_main
#include "residue_energy.cpp"
#undef main
int main(int argc,char**argv){
    const int D=argc>1?atoi(argv[1]):30;
    assert(16<=D&&D<=30);
    const U p=1UL<<D;
    p3.resize(D+1);p3[0]=3;
    for(int j=1;j<=D;++j)p3[j]=p3[j-1]*p3[j-1];
    for(auto a:{6,10,30})check(a,6);
    word.resize(p);
    mpz_class y=7;
    U K=0;
    // Verify all suffix lengths r >= c_p+1 through r = 3p/2
    U c=0,r0=0,k0=0,extra=0,last=0;
    for(int h=0;h<3;h++){
        int d=D-(h==2);
        const U n=1UL<<d;
        mpz_class w=y>>n,q=y-(w<<n);
        mpz_class end=run(move(q),0,d);
        if(w!=0)end+=w*p3[d];
        mpz_class t=payload(0,d);
        assert((end<<n)==y*p3[d]+t);
        y=move(end);
        for(U i=0;i<n;i++){
            K+=word[i];
            last++;
            assert(K*3>=last);
            if(h&&last-p>=r0){
                // scan deficit against the rational slope 49/100
                assert((K-k0)*100>=49*(last-p));
                ++extra;
            }
        }
        if(h==0){
            k0=K;
            c=3*K-p;
            r0=c+1;
            if(D==30)assert(K==536874118&&mpz_fdiv_ui(y.get_mpz_t(),1000000007)==706869031);
        }
        cout<<"n="<<last<<" K="<<K<<" cutoff="<<3*K<<" ybits="<<mpz_sizeinbase(y.get_mpz_t(),2)<<" mod="<<mpz_fdiv_ui(y.get_mpz_t(),1000000007)<<" suffixes="<<extra<<endl;
    }
    assert(extra==p*3/2-c);
}
