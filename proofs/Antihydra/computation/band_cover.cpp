#include <array>
#include <iostream>
#include <vector>
#include <algorithm>
#include <cstdint>
using namespace std;
int main(){
 constexpr uint32_t mod=1u<<25,mask=mod-1,period=mod/4;
 for(unsigned len=15;len<=18;++len){
 vector<uint8_t> flags(mod,0);
 for(unsigned w=1+(1u<<(len-1));w<(1u<<len);w+=2){
    int k=__builtin_popcount(w);
    if(k!=7 && k!=8)continue;
    uint32_t c=0;int s=0;bool ok=true;
    for(unsigned i=0;i<len;i++){
      bool bit=(w>>i)&1;
      c=c*3+(bit?(1u<<i):0);
      s+=bit?2:-1;
      if(s<0)ok=false;
    }
    if(ok)flags[c&mask]|=1u<<(k-7);
 }
 for(int j=0;j<2;j++){
    for(uint32_t seed:{1u,5u}){
      uint32_t x=seed,first=period,last=0,gap=0,count=0;
      for(uint32_t i=0;i<period;i++){
        if(flags[x]&(1u<<j)){if(count++)gap=max(gap,i-last);else first=i;last=i;}
        x=x*3&mask;
      }
      if(x!=seed||!count)return 1;
      gap=max(gap,period-last+first);
      cout<<len<<" "<<7+j<<" "<<seed<<" "<<count<<" "<<gap<<"\n";
    }
 }
 }
}
