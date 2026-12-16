// c++ -std=c++17 -O3 check_cubic_paths.cpp -o /tmp/check_cubic_paths
// DFS for all candidate lengths through 301. Only the low N-i bits
// of the current integer matter. At i<=194 the full value fits in 126 bits.
// After i=194 unsigned truncation keeps at least N-i bits.
#include <cstdio>
#include <cstdint>
#include <cassert>
using U=__uint128_t;
constexpr int N=301,J=4,K=(N-1)/3;
uint64_t counts[N+1][J+1];
void visit(int i,U d,int branches,int j){
    // shifted d = -y-1, transitions ceil or floor at an odd input
    while(i<N){
        const bool odd=d&1;
        U lo=d+(d>>1);
        ++i;
        if(odd){
            ++branches;
            if(j<J && branches<=K+2*J){
                if(i%3==1 && branches<=(i-1)/3+2*(j+1)) ++counts[i][j+1];
                visit(i,lo,branches,j+1);
            }
            if(branches>K+2*J) return;
        }
        d=lo+odd;
        if(i%3==1 && branches<=(i-1)/3+2*j) ++counts[i][j];
    }
}
int main(){
    visit(1,11,1,0); // initial upward transition required
    for(int n=1;n<=N;n+=3){
        printf("%d",n);
        for(int j=0;j<=J;j++)printf(" %llu",(unsigned long long)counts[n][j]);
        printf("\n");
    }
}
