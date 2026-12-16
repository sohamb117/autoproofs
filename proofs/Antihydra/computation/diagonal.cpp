#include <algorithm>
#include <array>
#include <cassert>
#include <cstdint>
#include <iostream>
#include <vector>
using namespace std;
using U=uint64_t;
constexpr U P=U(1)<<33, mask=4*P-1;
unsigned cls(U c){ return (c%8==1||c%8==3)?0:1; }
// Every odd residue modulo 2^35 is 3^j times 1 or 5.
U indexOf(U c){
    U r=cls(c)?5:1,j=0,p=3;
    for(unsigned i=0;i<33;i++){
        if((r^c)&(U(1)<<(i?i+2:1))){
            r=(r*p)&mask; j+=U(1)<<i;
        }
        p=p*p&mask;
    }
    assert(r==(c&mask));return j;
}
int main(){
    constexpr unsigned len=22;
    array<array<vector<U>,2>,2> idx;
    for(unsigned w=1+(1u<<(len-1));w<(1u<<len);w+=2){
        int k=__builtin_popcount(w);
        if(k!=10 && k!=11)continue;
        U c=0;int s=0;bool ok=true;
        for(unsigned i=0;i<len;i++){
            bool bit=(w>>i)&1;
            c=c*3+(bit?(1u<<i):0);
            s+=bit?2:-1;
            if(s<0)ok=false;
        }
        if(ok)idx[k-10][cls(c)].push_back(indexOf(c));
    }
    for(unsigned k:{10u,11u})for(unsigned b:{0u,1u}){
        auto &v=idx[k-10][b];sort(v.begin(),v.end());
        U gap=P+v.front()-v.back();
        for(unsigned i=1;i<v.size();i++)gap=max(gap,v[i]-v[i-1]);
        cout<<k<<" "<<b<<" "<<v.size()<<" "<<gap<<endl;
    }
}
