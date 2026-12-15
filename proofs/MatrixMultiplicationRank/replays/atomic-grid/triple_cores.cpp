// Binary 3x3x3 cores for integral sums of three rational simple tensors.
// Compile with C++20. The low nine bits are the first matrix slice.
#include <algorithm>
#include <array>
#include <bit>
#include <cassert>
#include <iostream>
#include <set>
#include <unordered_map>
#include <vector>

using Word = unsigned;
using Slices = std::array<Word,3>;

Word pack(Slices a) { return a[0] | (a[1]<<9) | (a[2]<<18); }
Slices unpack(Word x) { return {x&511U,(x>>9)&511U,x>>18}; }
Word entry(Word t,int i,int j,int k) { return (t>>(9*i+3*j+k))&1; }

Word reduced(Slices a) {
    int row = 0;
    for (int j = 8; j >= 0 && row < 3; --j) {
        int i = row;
        while (i < 3 && !(a[i] & (1U<<j))) ++i;
        if (i == 3) continue;
        std::swap(a[row],a[i]);
        for (int k = 0; k < 3; ++k) if (k != row && (a[k] & (1U<<j))) a[k] ^= a[row];
        ++row;
    }
    return pack(a);
}

Word rotate(Word t,int turns=1) {
    if (!turns) return t;
    Word result = 0;
    for (int i=0;i<3;++i) for (int j=0;j<3;++j) for (int k=0;k<3;++k)
        result |= (turns==1 ? entry(t,k,i,j) : entry(t,j,k,i)) << (9*i+3*j+k);
    return result;
}

unsigned rank(const std::vector<Word> &rows) {
    std::array<Word,9> pivots{};
    unsigned result = 0;
    for (Word x : rows) while (x) {
        Word &p = pivots[std::bit_width(x)-1];
        if (p) x ^= p;
        else { p=x; ++result; break; }
    }
    return result;
}

unsigned koszul_rank(Word t) {
    std::vector<Word> rows;
    for (int i=0;i<3;++i) for (int j=i+1;j<3;++j) for (int r=0;r<3;++r) {
        Word ri=(t>>(9*i+3*r))&7, rj=(t>>(9*j+3*r))&7;
        rows.push_back((ri<<(3*j)) | (rj<<(3*i)));
    }
    return rank(rows);
}

// Store formal ternary cubics in ten bits, one for each unordered index triple.
Word monomial[3][3][3];
std::set<Word> split_cubics() {
    int bit=0;
    for (int i=0;i<3;++i) for (int j=i;j<3;++j) for (int k=j;k<3;++k) {
        std::array<int,3> p{i,j,k};
        do { monomial[p[0]][p[1]][p[2]]=1U<<bit; } while (std::next_permutation(p.begin(),p.end()));
        ++bit;
    }
    std::set<Word> result{0};
    for (Word a=1;a<8;++a) for (Word b=a;b<8;++b) for (Word c=b;c<8;++c) {
        Word polynomial=0;
        for (int i=0;i<3;++i) for (int j=0;j<3;++j) for (int k=0;k<3;++k)
            if ((a>>i&1) && (b>>j&1) && (c>>k&1)) polynomial ^= monomial[i][j][k];
        result.insert(polynomial);
    }
    return result;
}

Word determinant(Word t) {
    Word result=0;
    std::array<int,3> p{0,1,2};
    do {
        for (int i=0;i<3;++i) for (int j=0;j<3;++j) for (int k=0;k<3;++k)
            if (entry(t,i,0,p[0]) && entry(t,j,1,p[1]) && entry(t,k,2,p[2])) result ^= monomial[i][j][k];
    } while (std::next_permutation(p.begin(),p.end()));
    return result;
}

// First-axis basis changes preserve the slice span. On the two remaining axes,
// two adjacent swaps and a single row addition generate GL(3,2).
Word action[6][512];
void prepare_actions() {
    for (Word m=0;m<512;++m) for (int g=0;g<6;++g) for (int i=0;i<3;++i) for (int j=0;j<3;++j) {
        int index = g<3 ? i : j;
        int source = index, operation = g%3;
        Word extra=0;
        if (operation<2) {
            if (index==operation) ++source;
            else if (index==operation+1) --source;
        } else if (index==0) extra = g<3 ? (m>>(3+j))&1 : (m>>(3*i+1))&1;
        int offset = g<3 ? 3*source+j : 3*i+source;
        action[g][m] |= (((m>>offset)&1)^extra)<<(3*i+j);
    }
}

std::vector<Word> representatives;
std::unordered_map<Word,unsigned> orbit;
void insert_orbit(Word seed) {
    if (orbit.contains(seed)) return;
    unsigned id=representatives.size();
    representatives.push_back(seed);
    orbit[seed]=id;
    std::vector<Word> queue{seed};
    for (unsigned i=0;i<queue.size();++i) {
        auto a=unpack(queue[i]);
        for (const auto &g : action) {
            Word next=reduced({g[a[0]],g[a[1]],g[a[2]]});
            if (orbit.emplace(next,id).second) queue.push_back(next);
        }
    }
}

void enumerate_spaces() {
    insert_orbit(0);
    for (int d=1;d<=3;++d) for (Word pivots=1;pivots<512;++pivots) {
        if (std::popcount(pivots)!=d) continue;
        Slices basis{};
        std::vector<std::pair<int,int>> free;
        int row=0;
        for (int j=8;j>=0;--j) if ((pivots>>j)&1) {
            basis[row]=1U<<j;
            for (int k=0;k<j;++k) if (!((pivots>>k)&1)) free.emplace_back(row,k);
            ++row;
        }
        for (Word mask=0;mask<(1U<<free.size());++mask) {
            auto a=basis;
            for (unsigned i=0;i<free.size();++i) if ((mask>>i)&1) a[free[i].first] |= 1U<<free[i].second;
            insert_orbit(pack(a));
        }
    }
}

// Project any one axis along a nonzero vector. The other two output basis rows
// span its annihilator. Follow all such projections to obtain all linear images.
std::set<unsigned> restrictions(unsigned id) {
    std::vector<unsigned> queue{id};
    std::set<unsigned> result{id};
    for (unsigned p=0;p<queue.size();++p) for (int h=0;h<3;++h) {
        auto a=unpack(rotate(representatives[queue[p]],h));
        for (Word kernel=1;kernel<8;++kernel) {
            Slices b{};
            int row=0;
            for (Word x=1;x<8 && row<2;++x) if (std::popcount(x&kernel)%2==0) {
                for (int i=0;i<3;++i) if ((x>>i)&1) b[row]^=a[i];
                ++row;
            }
            Word projected=rotate(pack(b),(3-h)%3);
            unsigned target=orbit.at(reduced(unpack(projected)));
            if (result.insert(target).second) queue.push_back(target);
        }
    }
    return result;
}

int main() {
    prepare_actions();
    enumerate_spaces();
    auto split=split_cubics();
    std::set<unsigned> eligible;
    for (unsigned i=0;i<representatives.size();++i) {
        bool ok=true;
        for (int h=0;h<3;++h) {
            Word t=rotate(representatives[i],h);
            if (koszul_rank(t)>6 || !split.contains(determinant(t))) ok=false;
        }
        if (ok) eligible.insert(i);
    }
    // The proposed six cores must be eligible and must cover the eligible set.
    // Conversely, confirm that each has no proper eligible preimage.
    std::set<Word> models{263252,266324,268354,268386,528480,1056832};
    std::set<unsigned> expected, covered, maximal=eligible;
    for (Word model : models) {
        unsigned id=orbit.at(reduced(unpack(model)));
        expected.insert(id);
        auto down=restrictions(id);
        covered.insert(down.begin(),down.end());
    }
    for (unsigned id : eligible) for (unsigned other : restrictions(id)) if (other!=id) maximal.erase(other);
    assert(split.size()==85 && orbit.size()==831982 && representatives.size()==116 && eligible.size()==41);
    assert(maximal==expected && covered==eligible);
    auto equivalent=[](Word a,Word b){ return orbit.at(reduced(unpack(a)))==orbit.at(reduced(unpack(b))); };
    assert(equivalent(rotate(263252),266324) && equivalent(rotate(263252,2),268354));
    assert(equivalent(rotate(268386),268386));
    Word diagonal=(1U<<0)|(1U<<13)|(1U<<26);
    Word scalar_and_dual=(1U<<0)|(1U<<14)|(1U<<16)|(1U<<22);
    assert(equivalent(diagonal,1056832) && equivalent(scalar_and_dual,528480));
    Word quadratic=0;
    for(int i=0;i<3;i++) for(int j=0;j<3;j++) for(int k=0;k<3;k++)
        if(i+j+k==2) quadratic|=1U<<(9*i+3*j+k);
    Word collinear=(1U<<18)|(1U<<3)|(1U<<1)|(1U<<15)|(1U<<11);
    assert(equivalent(quadratic,268386) && equivalent(collinear,268354));
    std::cout << orbit.size() << " spaces, " << representatives.size() << " orbits, " << eligible.size()
              << " admissible orbits, six maximal cores verified\n";
}
