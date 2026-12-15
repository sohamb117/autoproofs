// From proofs/Antihydra:
// c++ -std=c++17 -O3 MahlerSeedHarmonic.cpp -lgmpxx -lgmp -o seed-harmonic
// python3 MahlerSeedHarmonic.py | ./seed-harmonic 30 seed-30.bits
// c++ -std=c++17 -O3 MahlerMarginalReplay.cpp -o marginal-replay
// ./marginal-replay 30 seed-30.bits MahlerMarginalTables.lean
#include <algorithm>
#include <array>
#include <cctype>
#include <cstdint>
#include <cstdlib>
#include <fstream>
#include <iostream>
#include <iterator>
#include <sstream>
#include <stdexcept>
#include <string>
#include <vector>

using Int = std::int64_t;
using UInt = std::uint64_t;

std::size_t after(const std::string& s, const std::string& key, std::size_t start=0) {
    auto pos=s.find(key,start);
    if (pos==std::string::npos) throw std::runtime_error("missing source field "+key);
    return pos+key.size();
}

Int scalar(const std::string& s, const std::string& key, int k) {
    const auto field=after(s,"def "+key+" :");
    const auto value=after(s,"| "+std::to_string(k)+" => ",field);
    if (value>=s.find("\n\n",field)) throw std::runtime_error("missing case in "+key);
    return std::stoll(s.substr(value));
}

struct Prices {
    int q;
    Int center, amplitude, boundary;
    std::array<Int,128> price{};
    std::array<Int,1024> potential{};
    std::array<Int,64> difference{};
    Int total=0, imbalance=0, lastGross=0, lastExact=0, lastRobust=0;

    Prices(const std::string& s, int k):q(1<<k),center(scalar(s,"center",k)),
            amplitude(scalar(s,"osc",k)),boundary(0) {
        const auto tag=std::to_string(k);
        const auto a=after(s,"#[",after(s,"private def signed"+tag+" :"));
        std::string list=s.substr(a,s.find(']',a)-a);
        std::replace(list.begin(),list.end(),',',' ');
        std::istringstream values(list);
        Int actualAmplitude=0;
        for (int r=0;r<q/2;++r) {
            Int d;
            if (!(values>>d)) throw std::runtime_error("short amplitude array");
            actualAmplitude=std::max<Int>(actualAmplitude,std::llabs(d));
            price[r]=center+d;
            price[r+q/2]=center-d;
        }
        Int extra;
        if (values>>extra || actualAmplitude!=amplitude) throw std::runtime_error("amplitude mismatch");

        const auto hexStart=after(s,"0x",after(s,"private def packed"+tag+" :"));
        const auto hexEnd=s.find_first_not_of("0123456789abcdefABCDEF",hexStart);
        const std::string hex=s.substr(hexStart,hexEnd-hexStart);
        for (unsigned r=0;r<1024;++r) {
            for (unsigned j=0;j<17;++j) {
                unsigned bit=17*r+j, n=bit/4;
                if (n>=hex.size()) continue;
                const auto c=static_cast<char>(std::tolower(hex[hex.size()-1-n]));
                const auto digit=c<='9'?c-'0':10+c-'a';
                potential[r]|=Int((digit>>(bit%4))&1)<<j;
            }
        }
        const Int high=*std::max_element(potential.begin(),potential.end());
        if (potential[8]!=scalar(s,"seedPotential",k) || high!=scalar(s,"maxPotential",k))
            throw std::runtime_error("potential mismatch");
        boundary=high-potential[8];
    }

    void step(Int n, unsigned h, unsigned next) {
        const int cls=h%q, r=cls%(q/2);
        const Int before=difference[r];
        difference[r]+=cls<q/2?1:-1;
        imbalance+=std::llabs(difference[r])-std::llabs(before);
        total+=price[cls];
        const Int cap=5390*n-22520;
        if (total+boundary>cap) lastGross=n;
        if (total+potential[next]-potential[8]>cap) lastExact=n;
        if (center*n+amplitude*imbalance+boundary>cap) lastRobust=n;
    }
};

int main(int argc, char** argv) {
    if (argc!=4) { std::cerr<<"usage: marginal-replay EXPONENT VERIFIED_TAPE TABLE_SOURCE\n"; return 2; }
    const int exponent=std::stoi(argv[1]);
    if (exponent<5 || exponent>30) throw std::runtime_error("expected exponent 5 through 30");
    const UInt length=UInt{1}<<exponent;
    std::ifstream source(argv[3]);
    if (!source) throw std::runtime_error("cannot read table source");
    const std::string text{std::istreambuf_iterator<char>(source),std::istreambuf_iterator<char>()};
    std::array<Prices,3> tables{Prices(text,5),Prices(text,6),Prices(text,7)};
    std::ifstream file(argv[2],std::ios::binary);
    const UInt bytes=(length+10+7)/8;
    std::vector<unsigned char> tape(bytes+4);
    file.read(reinterpret_cast<char*>(tape.data()),bytes);
    if (file.gcount()!=static_cast<std::streamsize>(bytes)) throw std::runtime_error("truncated tape");

    std::array<unsigned,1024> inverse{};
    std::array<bool,1024> seen{};
    for (unsigned r=0;r<1024;++r) {
        unsigned h=r,word=0;
        for (unsigned j=0;j<10;++j) { word|=(1-h%2)<<j; h+=h/2; }
        if (seen[word]) throw std::runtime_error("duplicate parity word");
        seen[word]=true;
        inverse[word]=r;
    }

    const UInt ends=length-20;
    std::vector<std::uint32_t> histogram(1<<20);
    for (UInt i=0;i<length;++i) {
        auto j=i/8;
        std::uint32_t packed=tape[j] | (std::uint32_t(tape[j+1])<<8)
                    | (std::uint32_t(tape[j+2])<<16) | (std::uint32_t(tape[j+3])<<24);
        const auto word=packed>>(i%8);
        const unsigned h=inverse[word&1023],next=inverse[(word>>1)&1023];
        for (auto& t:tables) t.step(i+1,h,next);
        if (i<ends) ++histogram[word%histogram.size()];
    }
    std::cout<<"rounds q price_sum paired_L1 last_gross last_exact last_robust\n";
    for (const auto& t:tables)
        std::cout<<length<<" "<<t.q<<" "<<t.total<<" "<<t.imbalance<<" "
                 <<t.lastGross<<" "<<t.lastExact<<" "<<t.lastRobust<<"\n";

    // Residues and chronological parity words are in bijection. Squared
    // histogram norms are unchanged under this relabeling.
    std::cout<<"rounds Q sum_squared_visits\n";
    for (int k:{20,14,6}) {
        const std::size_t q=std::size_t{1}<<k;
        for (std::size_t j=q;j<histogram.size();++j) histogram[j%q]+=histogram[j];
        histogram.resize(q);
        UInt mass=0,squares=0;
        for (auto c:histogram) {mass+=c;squares+=UInt(c)*c;}
        if (mass!=ends) throw std::runtime_error("histogram mass mismatch");
        std::cout<<ends<<" "<<q<<" "<<squares<<"\n";
    }
}
