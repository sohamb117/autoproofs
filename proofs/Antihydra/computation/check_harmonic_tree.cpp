// c++ -std=c++17 -O3 check_harmonic_tree.cpp -o /tmp/htree
// python3 harmonic_grid.py | /tmp/htree
#include <algorithm>
#include <cassert>
#include <cstdio>
#include <vector>
using I=long long;
using W=__int128;
constexpr I D=4096,R=95,Z=8,T=550000,J=27;
I F[2*D], A[J+1]={1},B[J+1]={1};
// Does the entire interval 2m+[0,R/100] work on pulling it back j steps?
bool good(I m,int j){
    I P[J+1];
    for(int h=1;h<=j;h++){
        I z=(W)m*B[h]%A[h];
        if(z>A[h]/2) z-=A[h];
        P[h]=200*z;
        // Each inverse image lies within .95 of one even integer.
        if(P[h]<-R*A[h]||P[h]>R*(A[h]-B[h])) return false;
    }
    for(I z=0;z<=Z;z++){
        I sum=0;
        for(int h=1;h<=j;h++){
            // Argument modulo 2 is numerator/denominator.
            I num=P[h]*Z+R*z*B[h],den=100*Z*A[h];
            I idx=((W)num*D+den/2+(W)2*D*den)/den;
            sum+=F[idx%(2*D)];
        }
        // Second derivative at most 12.8 in magnitude, grid spacing .95/8.
        if(sum<j*T+2000000/(Z*Z)+1) return false;
    }
    return true;
}
// lo,hi track the common intersection of all qualified children so far,
// relative to 2k and in units 1/(100*3^j). hi=0 means no children yet.
struct Node {I k,lo,hi;};
int main(){
    for(auto &v:F)if(scanf("%lld",&v)!=1||v < -1700000||v>1700000) return 2;
    std::vector<Node>K{{0,0,0}};
    I done=0,tries=0;
    for(int j=1;j<=J;j++){
        I a=A[j]=A[j-1]*3,b=B[j]=B[j-1]*2;
        std::vector<Node> N;
        for(auto u:K)for(I k:{u.k,u.k+b/2}){
            I lo=3*u.lo,hi=3*u.hi;
            I p=(W)a*k%b,base=(W)a*k/b;
            bool split=false;
            // m=base+d. The two bounds on d enforce containment in 2k+[0,.95].
            for(I d=p?1:0; d<=(200*p+R*(a-b))/(200*b);d++){
                ++tries;
                if(!good(base+d,j))continue;
                I l=200*(d*b-p),r=l+R*b;
                assert(0<=l && l<r && r<=R*a);
                if(hi && (l>hi||r<lo)){split=true;break;}
                if(!hi){lo=l;hi=r;}
                else{lo=std::max(lo,l);hi=std::min(hi,r);}
            }
            if(split) done+=B[0]<<(J-j);
            else N.push_back({k,lo,hi});
        }
        K.swap(N);
        printf("%2d  unresolved %zu  represented %lld\n",j,K.size(),done);
        if(K.empty())break;
    }
    printf("checked %lld candidates\n",tries);
    return K.empty()&&done==(1LL<<J)?0:1;
}
