// Exact binary search for a seven-term hollow residual. Build with C++20.
#include <algorithm>
#include <array>
#include <bit>
#include <cassert>
#include <cstdint>
#include <iostream>
#include <map>
#include <set>
#include <vector>

using Row = unsigned;                   // seven term coordinates
using Basis = std::array<Row, 3>;
using Space = std::array<Row, 8>;        // sorted elements
using Domains = std::array<std::vector<Row>, 9>;
using Edges = std::vector<std::vector<int>>;

unsigned parity(Row u) { return std::popcount(u) % 2; }
Row sum(const Basis &b) { return b[0] ^ b[1] ^ b[2]; }

unsigned rank(const std::vector<Row> &rows) {
    std::array<Row, 7> pivots{};
    unsigned r = 0;
    for (Row x : rows) {
        while (x) {
            Row &p = pivots[std::bit_width(x) - 1];
            if (p) x ^= p;
            else { p = x; ++r; break; }
        }
    }
    return r;
}

Row combination(const Basis &b, unsigned mask) {
    Row result = 0;
    for (int k = 0; k < 3; ++k) if ((mask >> k) & 1) result ^= b[k];
    return result;
}

Space span(const Basis &b) {
    Space s;
    for (unsigned i = 0; i < 8; ++i) s[i] = combination(b, i);
    std::sort(s.begin(), s.end());
    return s;
}

struct Code {
    Basis base;
    std::vector<Row> high;
    std::vector<Basis> bases, duals;
    explicit Code(Basis b) : base(b) {
        auto s = span(b);
        for (Row x : s) if (std::popcount(x) >= 5) high.push_back(x);
        for (Row u : s) for (Row v : s) for (Row w : s) {
            Basis q{u, v, w};
            if (std::popcount(sum(q)) < 5 || rank({u,v,w}) != 3) continue;
            bases.push_back(q);
            // duals[k] describes the kth dual functional of q in the fixed base.
            Basis dual{};
            for (int j = 0; j < 3; ++j) {
                unsigned mask = 0;
                while (combination(q, mask) != base[j]) ++mask;
                for (int k = 0; k < 3; ++k) dual[k] |= ((mask >> k) & 1) << j;
            }
            duals.push_back(dual);
        }
    }
};

std::map<Space, int> index_of;
std::vector<Code> codes;

void enumerate_codes() {
    for (Row a = 1; a < 128; ++a) for (Row b = a+1; b < 128; ++b)
        for (Row c = b+1; c < 128; ++c) {
            if ((a ^ b) == c) continue;
            Basis q{a,b,c};
            auto s = span(q);
            if (!index_of.contains(s)) {
                index_of[s] = codes.size();
                codes.emplace_back(q);
            }
        }
}

std::vector<int> representatives() {
    std::vector<int> reps;
    std::set<int> marked;
    for (int i = 0; i < static_cast<int>(codes.size()); ++i) {
        if (codes[i].high.empty() || marked.contains(i)) continue;
        reps.push_back(i);
        std::array<int,7> perm{0,1,2,3,4,5,6};
        do {
            Basis q{};
            for (int l = 0; l < 3; ++l) for (int j = 0; j < 7; ++j)
                if ((codes[i].base[l] >> j) & 1) q[l] |= 1U << perm[j];
            marked.insert(index_of.at(span(q)));
        } while (std::next_permutation(perm.begin(),perm.end()));
    }
    return reps;
}

bool injective(const Code &u, const Code &v) {
    for (Row x : u.high) if (rank({x & v.base[0], x & v.base[1], x & v.base[2]}) == 3) return true;
    return false;
}

std::set<int> orthogonal_codes(const Code &u, const Code &v) {
    std::vector<Row> products;
    for (Row a : u.base) for (Row b : v.base) products.push_back(a & b);
    if (rank(products) > 4) return {};
    std::vector<Row> orth;
    for (Row x = 1; x < 128; ++x) {
        if (std::none_of(products.begin(), products.end(), [x](Row p){ return parity(x & p); })) orth.push_back(x);
    }
    std::set<int> result;
    for (Row a : orth) for (Row b : orth) for (Row c : orth)
        if (a < b && b < c && (a ^ b) != c) result.insert(index_of.at(span({a,b,c})));
    return result;
}

// All rows p with <u_k v_j,p>=0 and <x v_j,p>=delta_jk.
std::vector<Row> candidates(const Basis &u, const Basis &v, int k) {
    std::vector<Row> result;
    for (Row p = 0; p < 128; ++p) {
        bool allowed = true;
        for (int j = 0; j < 3; ++j)
            if (parity(p & u[k] & v[j]) || parity(p & sum(u) & v[j]) != (j == k)) allowed = false;
        if (allowed) result.push_back(p);
    }
    return result;
}

// Evaluate the candidate-existence test for every ordered pair of bases.
// Cache the attainable functionals on v in its fixed base.
Edges edges(const Code &u, const Code &v) {
    Edges result(u.bases.size());
    std::map<std::pair<Row,Row>,unsigned> cache;
    for (int i = 0; i < static_cast<int>(u.bases.size()); ++i) {
        auto &q = u.bases[i];
        Row x = sum(q);
        Basis allowed{};
        for (int k = 0; k < 3; ++k) {
            auto key = std::make_pair(q[k], x);
            if (!cache.contains(key)) {
                unsigned mask = 0;
                for (Row p = 0; p < 128; ++p) {
                    unsigned dual = 0;
                    bool ok = true;
                    for (int j = 0; j < 3; ++j) {
                        if (parity(p & q[k] & v.base[j])) ok = false;
                        dual |= parity(p & x & v.base[j]) << j;
                    }
                    if (ok) mask |= 1U << dual;
                }
                cache[key] = mask;
            }
            allowed[k] = cache.at(key);
        }
        for (int j = 0; j < static_cast<int>(v.bases.size()); ++j) {
            bool ok = true;
            for (int k = 0; k < 3; ++k) if (!((allowed[k] >> v.duals[j][k]) & 1)) ok = false;
            if (ok) result[i].push_back(j);
        }
    }
    return result;
}

struct Completion {
    std::array<Basis,3> q, p{};
    std::uint64_t nodes = 0;

    bool pair_ok(int i, Row a, int j, Row b) const {
        int left = i/3, right = j/3;
        if (left == right) return true;
        if (right != (left+1)%3) { std::swap(left,right); std::swap(i,j); }
        const auto &prev = q[(left+2)%3];
        return parity(a & b & prev[j%3]) == 0 && parity(a & b & sum(prev)) == 1;
    }

    bool search(unsigned chosen, const Domains &domains) {
        ++nodes;
        if (chosen == 511) return true;
        int i = -1;
        for (int j = 0; j < 9; ++j)
            if (!((chosen >> j)&1) && (i < 0 || domains[j].size() < domains[i].size())) i = j;
        int h = i/3, g = (h+1)%3, t = (h+2)%3;
        unsigned next = chosen | (1U << i);
        for (Row a : domains[i]) {
            p[h][i%3] = a;
            bool ok = true;
            for (int j = 0; j < 3; ++j) for (int k = 0; k < 3; ++k)
                if (((chosen >> (3*g+j))&1) && ((chosen >> (3*t+k))&1)
                    && !parity(a & p[g][j] & p[t][k])) ok = false;
            if (!ok) continue;
            Domains remaining;
            for (int j = 0; j < 9; ++j) if (!((next >> j)&1)) {
                for (Row b : domains[j]) if (pair_ok(i,a,j,b)) remaining[j].push_back(b);
                if (remaining[j].empty()) { ok = false; break; }
            }
            if (ok && search(next, remaining)) return true;
        }
        return false;
    }

    bool solve() {
        Domains domains;
        for (int h = 0; h < 3; ++h) for (int k = 0; k < 3; ++k)
            domains[3*h+k] = candidates(q[(h+1)%3],q[(h+2)%3],k);
        return search(0,domains);
    }
};

int main() {
    enumerate_codes();
    auto reps = representatives();
    unsigned triples = 0, ordered = 0;
    std::uint64_t nodes = 0;
    for (int i : reps) {
        const auto &u = codes[i];
        for (const auto &v : codes) {
            if (v.high.empty() || !injective(u,v)) continue;
            for (int k : orthogonal_codes(u,v)) {
                const auto &w = codes[k];
                if (!injective(v,w) || !injective(w,u)) continue;
                ++triples;
                auto uv = edges(u,v), vw = edges(v,w), wu = edges(w,u);
                for (int a = 0; a < static_cast<int>(uv.size()); ++a)
                    for (int b : uv[a]) for (int c : vw[b]) {
                        if (!std::binary_search(wu[c].begin(),wu[c].end(),a)) continue;
                        ++ordered;
                        Completion trial{{u.bases[a],v.bases[b],w.bases[c]}};
                        if (trial.solve()) { std::cerr << "Found a completion\n"; return 1; }
                        nodes += trial.nodes;
                    }
            }
        }
    }
    std::cout << codes.size() << " subspaces, " << reps.size() << " representatives, " << triples
              << " subspace triples, " << ordered << " ordered bases, " << nodes << " search nodes, no completion\n";
    assert(codes.size() == 11811 && reps.size() == 33 && triples == 1015 && ordered == 13728 && nodes == 270470);
}
