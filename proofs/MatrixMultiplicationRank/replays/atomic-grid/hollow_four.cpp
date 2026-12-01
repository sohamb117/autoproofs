// Enumerate all four-dimensional cores left by three ordinary binary terms.
// Compile with a C++20 compiler supporting __uint128_t. The argument names the
// output file of distinct 64-bit cores checked by hollow_four_koszul.py.
#include <algorithm>
#include <array>
#include <bit>
#include <cassert>
#include <cstdint>
#include <fstream>
#include <iomanip>
#include <iostream>
#include <set>
#include <unordered_map>
#include <unordered_set>
#include <vector>

using Word = std::uint64_t;
using Wide = __uint128_t;
using Triple = std::array<int,3>;
using Tensor = std::array<Word,6>;
constexpr int hole=63*63;
constexpr Word rhs=Word(1)<<54;
const Tensor target{4479579095,23622678999,43317735,4294983702,264513,33599616};
std::vector<Tensor> generators;
std::array<Word,64> target_slice;
std::array<Word,hole> products;
std::vector<int> one_term[64], partners[64][hole];
std::array<int,4> complements[4096];
std::vector<int> planes;

unsigned parity(Word x) { return std::popcount(x)&1; }
unsigned parity_wide(Wide x) { return parity(Word(x))^parity(Word(x>>64)); }
Word outer(int b,int c) {
    Word m=0;
    for (int i=0;i<6;++i) if ((b>>i)&1) m |= Word(c)<<(6*i);
    return m;
}
Word contract(const Tensor &t,int x) {
    Word result=0;
    for (int i=0;i<6;++i) if ((x>>i)&1) result ^= t[i];
    return result;
}
Wide pencil(Word a,Word b) { return Wide(a) | (Wide(b)<<36); }
Wide restrict_to(const Tensor &t,int u,int v) { return pencil(contract(t,u),contract(t,v)); }

struct Quotient {
    Wide pivots[72]{};
    void insert(Wide x) {
        for (int j=71;j>=0;--j) if ((x>>j)&1) {
            if (pivots[j]) x ^= pivots[j];
            else { pivots[j]=x; return; }
        }
    }
    Wide reduce(Wide x) const {
        for (int j=71;j>=0;--j) if ((x>>j)&1) x ^= pivots[j];
        return x;
    }
};

void initialize() {
    for (int j=0;j<3;++j) for (int i=0;i<6;++i) {
        Triple t{1<<i,1<<j,(7^(1<<j))<<3};
        for (int h=0;h<3;++h) {
            Tensor g{};
            for (int k=0;k<6;++k) if ((t[0]>>k)&1) g[k]=outer(t[1],t[2]);
            generators.push_back(g);
            std::rotate(t.begin(),t.begin()+1,t.end());
        }
    }
    for (int i=0;i<hole;++i) products[i]=outer(i/63+1,i%63+1);
    for (int u=1;u<64;++u) {
        Quotient q;
        for (auto &g : generators) q.insert(contract(g,u));
        target_slice[u]=contract(target,u);
        Word goal=Word(q.reduce(target_slice[u]));
        assert(goal!=0);   // every residual is concise in this physical axis
        std::unordered_map<Word,std::vector<int>> classes;
        std::array<Word,hole> images;
        for (int i=0;i<hole;++i) {
            images[i]=Word(q.reduce(products[i]));
            classes[images[i]].push_back(i);
            if (images[i]==goal) one_term[u].push_back(i);
        }
        for (int i=0;i<hole;++i) {
            auto pos=classes.find(images[i]^goal);
            if (pos!=classes.end()) partners[u][i]=pos->second;
        }
        for (int v=u+1;v<64;++v) if (v<(u^v)) {
            int id=u+64*v;
            planes.push_back(id);
            std::set<int> span{0,u,v,u^v};
            int n=0;
            for (int j=0;j<6;++j) if (!span.contains(1<<j)) {
                complements[id][n++]=j;
                auto old=span;
                for (int x : old) span.insert(x^(1<<j));
            }
            assert(n==4);
        }
    }
    assert(planes.size()==651);
}

Word sorted_key(Triple ids) {
    std::sort(ids.begin(),ids.end());
    return Word(ids[0]) | (Word(ids[1])<<12) | (Word(ids[2])<<24);
}
Triple product_ids(Triple b, Triple c) {
    Triple ids{};
    for (int i=0;i<3;++i) {
        if ((!b[i])!=(!c[i])) return {-1,-1,-1};
        ids[i]=b[i] ? (b[i]-1)*63+c[i]-1 : hole;
    }
    return ids;
}
int mode_key(Triple b) {
    std::sort(b.begin(),b.end());
    return b[0] | (b[1]<<6) | (b[2]<<12);
}
Triple unpack_mode(int x) { return {x&63,(x>>6)&63,(x>>12)&63}; }
bool spans_two(Triple b) {
    int first=0;
    for (int x : b) if (x) { if (first && x!=first) return true; first=x; }
    return false;
}
std::pair<Triple,Triple> factors(Triple ids) {
    Triple b{},c{};
    for (int i=0;i<3;++i) if (ids[i]!=hole) { b[i]=ids[i]/63+1; c[i]=ids[i]%63+1; }
    return {b,c};
}
struct Condition { int plane; Triple labels; };
std::unordered_map<Word,std::vector<Condition>> conditions;
std::unordered_set<Word> possible_edges;
std::array<unsigned,3> pencil_counts{};

void add_edge(Triple ids) {
    auto [b,c]=factors(ids);
    if (spans_two(b) && spans_two(c)) possible_edges.insert(sorted_key(ids));
}

struct Pencil {
    int id;
    Wide goal;
    Wide images[4][hole]{};
    explicit Pencil(int plane) : id(plane) {
        int u=id%64,v=id/64;
        Quotient q;
        for (const auto &g : generators) q.insert(restrict_to(g,u,v));
        goal=q.reduce(restrict_to(target,u,v));
        for (int i=0;i<hole;++i) {
            images[1][i]=q.reduce(pencil(products[i],0));
            images[2][i]=q.reduce(pencil(0,products[i]));
            images[3][i]=images[1][i]^images[2][i];
        }
    }
    void record(int type,Triple ids,Triple labels) const {
        Wide image=0;
        for (int i=0;i<3;++i) if (ids[i]!=hole) image ^= images[labels[i]][ids[i]];
        if (image!=goal) return;
        ++pencil_counts[type];
        Triple order{0,1,2};
        std::stable_sort(order.begin(),order.end(),[&](int i,int j){return ids[i]<ids[j];});
        conditions[sorted_key(ids)].push_back({id,{labels[order[0]],labels[order[1]],labels[order[2]]}});
        if (ids[0]==hole) {
            // The factor that vanishes on the test plane may have any outer
            // product on the other axes, or stand for a zero tensor.
            for (int k=0;k<=hole;++k) { ids[0]=k; add_edge(ids); }
        } else add_edge(ids);
    }
};

void enumerate_pencils() {
    for (int id : planes) {
        int u=id%64,v=id/64;
        Pencil p(id);
        int physical[4]{0,u,v,u^v};
        for (int h=1;h<=3;++h) for (int k=1;k<=3;++k) if (h!=k) {
            int x=1,y=1;
            while (!parity(h&x) || parity(k&x)) ++x;
            while (!parity(k&y) || parity(h&y)) ++y;
            if (h<k) for (int i : one_term[physical[x]]) for (int j : one_term[physical[y]])
                p.record(0,{hole,i,j},{0,h,k});
            for (int l : one_term[physical[y]]) for (int i=0;i<hole;++i)
                for (int j : partners[physical[x]][i]) if (i<j) p.record(1,{i,j,l},{h,h,k});
        }
        for (int i=0;i<hole;++i) for (int l : partners[u][i]) for (int j : partners[v][l])
            if (std::binary_search(partners[u^v][i].begin(),partners[u^v][i].end(),j))
                p.record(2,{i,j,l},{1,2,3});
    }
    assert((pencil_counts==std::array<unsigned,3>{1392,1278168,153356}));
}

std::vector<int> matching_planes(Triple a,Triple b,Triple c) {
    Triple ids=product_ids(b,c);
    std::vector<int> choices;
    for (int absent=-1;absent<3;++absent) {
        auto s=ids;
        if (absent>=0) s[absent]=hole;
        auto pos=conditions.find(sorted_key(s));
        if (pos==conditions.end()) continue;
        Triple order{0,1,2};
        std::stable_sort(order.begin(),order.end(),[&](int i,int j){return s[i]<s[j];});
        std::sort(s.begin(),s.end());
        for (const auto &condition : pos->second) {
            int u=condition.plane%64,v=condition.plane/64;
            Triple actual{},needed=condition.labels;
            for (int i=0;i<3;++i) actual[i]=parity(a[order[i]]&u) | (parity(a[order[i]]&v)<<1);
            // Permutations of identical products preserve the pencil.
            for (int i=0,j;i<3;i=j) {
                j=i+1;
                while (j<3 && s[j]==s[i]) ++j;
                std::sort(actual.begin()+i,actual.begin()+j);
                std::sort(needed.begin()+i,needed.begin()+j);
            }
            if (actual==needed) choices.push_back(condition.plane);
        }
    }
    std::sort(choices.begin(),choices.end());
    choices.erase(std::unique(choices.begin(),choices.end()),choices.end());
    return choices;
}

struct LocalSystem {
    Word rows[54]{};
    Wide masks[54]{};
    void insert(Word row,Wide mask) {
        while (row) {
            int j=std::bit_width(row)-1;
            if (rows[j]) { row ^= rows[j]; mask ^= masks[j]; }
            else { rows[j]=row; masks[j]=mask; return; }
        }
    }
};
LocalSystem systems[3][4096];
void prepare_systems() {
    for (int id : planes) for (int h=0;h<3;++h) {
        Word rows[72]{};
        for (int j=0;j<54;++j) {
            // Left cyclic rotation by h reorders the axes of the generator.
            const auto &g=generators[3*(j/3)+(j%3+h)%3];
            Wide column=restrict_to(g,id%64,id/64);
            for (int k=0;k<72;++k) if ((column>>k)&1) rows[k] |= Word(1)<<j;
        }
        for (int k=0;k<72;++k) systems[h][id].insert(rows[k],Wide(1)<<k);
    }
}

struct CombinedSystem {
    Word rows[54]{};
    bool insert(Word row) {
        while (row & ~rhs) {
            int j=std::bit_width(row & ~rhs)-1;
            if (rows[j]) row ^= rows[j];
            else { rows[j]=row; return true; }
        }
        return row==0;
    }
    bool constrain(int h,int plane,Wide boundary) {
        const auto &s=systems[h][plane];
        for (int j=0;j<54;++j) if (s.rows[j]) {
            Word bit=parity_wide(s.masks[j]&boundary);
            if (!insert(s.rows[j] | (bit<<54))) return false;
        }
        return true;
    }
};

Word restrict_core(const Tensor &t,const Triple &cuts) {
    const auto &a=complements[cuts[0]],&b=complements[cuts[1]],&c=complements[cuts[2]];
    Word result=0;
    for (int i=0;i<4;++i) for (int j=0;j<4;++j) for (int k=0;k<4;++k)
        result |= ((t[a[i]]>>(6*b[j]+c[k]))&1) << (16*i+4*j+k);
    return result;
}

unsigned labelled_planes=0,compatible_cuts=0,solutions=0;
std::set<Word> cores;
void enumerate_solutions(const CombinedSystem &system,const Tensor &base,const Triple &cuts) {
    ++compatible_cuts;
    std::vector<int> free;
    std::array<Word,54> changes;
    for (int j=0;j<54;++j) {
        if (!system.rows[j]) free.push_back(j);
        changes[j]=restrict_core(generators[j],cuts);
    }
    Word packed=restrict_core(base,cuts);
    for (Word mask=0;mask<(Word(1)<<free.size());++mask) {
        ++solutions;
        Word choice=0,n=packed;
        for (unsigned i=0;i<free.size();++i) if ((mask>>i)&1) choice |= Word(1)<<free[i];
        for (int j=0;j<54;++j) {
            if (system.rows[j]) choice |= Word(parity(system.rows[j] & (choice | rhs)))<<j;
            if ((choice>>j)&1) n ^= changes[j];
        }
        cores.insert(n);
    }
}

Wide boundary(int id,Triple a,Triple b,Triple c) {
    int u=id%64,v=id/64;
    Word m=target_slice[u],n=target_slice[v];
    for (int k=0;k<3;++k) {
        Word w=outer(b[k],c[k]);
        if (parity(a[k]&u)) m ^= w;
        if (parity(a[k]&v)) n ^= w;
    }
    return pencil(m,n);
}
void match(Triple a,Triple b,Triple c) {
    auto first=matching_planes(a,b,c);
    if (first.empty()) return;
    auto second=matching_planes(b,c,a);
    if (second.empty()) return;
    auto third=matching_planes(c,a,b);
    if (third.empty()) return;
    ++labelled_planes;
    Tensor base=target;
    for (int k=0;k<3;++k) for (int j=0;j<6;++j) if ((a[k]>>j)&1) base[j] ^= outer(b[k],c[k]);
    for (int u : first) {
        CombinedSystem combined;
        bool consistent=combined.constrain(0,u,boundary(u,a,b,c));
        assert(consistent);
        for (int v : second) {
            auto pair=combined;
            if (!pair.constrain(1,v,boundary(v,b,c,a))) continue;
            for (int w : third) {
                auto all=pair;
                if (all.constrain(2,w,boundary(w,c,a,b))) enumerate_solutions(all,base,{u,v,w});
            }
        }
    }
}

Triple edge_items(Word e) { return {int(e&4095),int((e>>12)&4095),int((e>>24)&4095)}; }
bool edge_exists(Triple a,Triple b) {
    auto ids=product_ids(a,b);
    return ids[0]>=0 && possible_edges.contains(sorted_key(ids));
}
void match_axes() {
    // Nodes forget the order of the three factors on one axis. Edges retain
    // simultaneous term order; recover it when inspecting each directed cycle.
    std::vector<int> vertex(1<<18,-1),keys;
    for (Word e : possible_edges) {
        auto [b,c]=factors(edge_items(e));
        for (int key : {mode_key(b),mode_key(c)}) if (vertex[key]<0) {
            vertex[key]=keys.size(); keys.push_back(key);
        }
    }
    unsigned words=(keys.size()+63)/64;
    std::vector<std::vector<Word>> out(keys.size(),std::vector<Word>(words)),in=out;
    unsigned edges=0;
    for (Word e : possible_edges) {
        auto [b,c]=factors(edge_items(e));
        int u=vertex[mode_key(b)],v=vertex[mode_key(c)];
        if (!(out[u][v/64] & (Word(1)<<(v%64)))) ++edges;
        out[u][v/64] |= Word(1)<<(v%64);
        in[v][u/64] |= Word(1)<<(u%64);
    }
    unsigned cycles=0,labelled=0;
    for (unsigned i=0;i<keys.size();++i) for (unsigned block=0;block<words;++block) {
        for (Word next=out[i][block];next;next&=next-1) {
            unsigned j=64*block+std::countr_zero(next);
            for (unsigned n=0;n<words;++n) for (Word ends=out[j][n]&in[i][n];ends;ends&=ends-1) {
                unsigned k=64*n+std::countr_zero(ends);
                ++cycles;
                auto a=unpack_mode(keys[i]),b=unpack_mode(keys[j]),c=unpack_mode(keys[k]);
                do {
                    if (!edge_exists(a,b)) continue;
                    do {
                        if (edge_exists(b,c) && edge_exists(c,a)) { ++labelled; match(a,b,c); }
                    } while (std::next_permutation(c.begin(),c.end()));
                } while (std::next_permutation(b.begin(),b.end()));
            }
        }
    }
    assert(possible_edges.size()==6141668 && edges==5395786 && cycles==24807285 && labelled==12643359);
}

int main(int argc,char **argv) {
    if (argc!=2) { std::cerr << "Usage: hollow-four distinct-cores.txt\n"; return 2; }
    initialize();
    enumerate_pencils();
    prepare_systems();
    match_axes();
    assert(labelled_planes==322500 && compatible_cuts==139266 && solutions==165186);
    std::ofstream file(argv[1]);
    for (Word x : cores) file << std::hex << std::setw(16) << std::setfill('0') << x << '\n';
    file.close();
    if (!file) return 2;
    std::cout << labelled_planes << " labelled triples, " << compatible_cuts << " compatible plane choices, "
              << solutions << " coefficient assignments, " << cores.size() << " distinct cores\n";
}
