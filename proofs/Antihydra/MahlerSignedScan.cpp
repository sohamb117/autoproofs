// c++ -O3 -std=c++17 MahlerSignedScan.cpp -o signed-scan
// Generate the parity tape with MahlerSeedHarmonic.cpp and its original table:
// python3 MahlerSeedHarmonic.py | ./seed-harmonic 30 balanced.bits
// python3 MahlerSignedGrid.py > signed-grid
// ./signed-scan EXPONENT VERIFIED_LITTLE_ENDIAN_TAPE [--checkpoint-frontier] < signed-grid
#include <algorithm>
#include <array>
#include <cstdint>
#include <fstream>
#include <iostream>
#include <stdexcept>
#include <string>
#include <vector>

using Int = std::int64_t;
constexpr Int unit = 100000000;
constexpr std::uint32_t scale = 1u << 30;
constexpr std::uint32_t cells = 8192;
constexpr std::uint32_t step = scale/cells;
constexpr std::size_t block = 1u << 15;

struct Interval { std::uint32_t lo, hi; };
struct Values { Int harmonic = 0, signedMode = 0; };
struct Bounds { Values lo, hi; };
using Grid = std::array<Values, cells+1>;

unsigned digit(const std::vector<std::uint8_t>& tape, std::size_t i) {
    return (tape[i/8] >> (i%8)) & 1;
}

Interval previous(Interval next, unsigned e) {
    // Numerators including ceiling bias fit in uint32_t (at most 3*2^30+2).
    return {(e*scale+2*next.lo)/3, (e*scale+2*next.hi+2)/3};
}

Int interp(Int left, Int right, Int offset) {
    // Truncation towards zero introduces < 1 unit absolute error.
    return left + (right-left)*offset/step;
}

Bounds evaluate(const Grid& grid, Interval f, unsigned e) {
    const auto j = std::min(f.lo/step, cells-1);
    const Int offset = f.lo-j*step;
    Int g = interp(grid[j].harmonic, grid[j+1].harmonic, offset);
    if (e) g = -g;
    Int s = interp(grid[j].signedMode, grid[j+1].signedMode, offset);
    // Both second derivatives are bounded by 25. Linear interpolation error
    // is at most 25/(8*cells^2), or < 5 units. Nodal and integer rounding
    // cost < 1 unit each. Derivatives are bounded by 8 and 4, respectively.
    const Int width = f.hi-f.lo;
    const Int gErr = 7+(8*unit*width+scale-1)/scale;
    const Int sErr = 7+(4*unit*width+scale-1)/scale;
    return {{g-gErr,s-sErr},{g+gErr,s+sErr}};
}

struct Cap {
    bool signedMode;
    Int slope, intercept;
    std::size_t lastCertain = 0, lastPossible = 0;
};

// The interval at each block end allows a forward prefix scan using bounded
// working storage. The final phase f_(N+10) is entirely unknown in [0,1].
void scan(std::size_t n, const std::vector<std::uint8_t>& tape, const Grid& grid,
          bool checkpointFrontier) {
    std::vector<std::size_t> checkpoints;
    if (checkpointFrontier) {
        for (std::size_t factor=1; 7*factor<=n; factor*=2) {
            for (std::size_t mantissa : {7,10,16,20,25}) {
                if (mantissa*factor<=n) checkpoints.push_back(mantissa*factor);
            }
        }
        std::sort(checkpoints.begin(),checkpoints.end());
        checkpoints.erase(std::unique(checkpoints.begin(),checkpoints.end()),checkpoints.end());
    }
    checkpoints.push_back(n+1);
    std::size_t nextCheckpoint=0;
    std::size_t switches=0;
    const std::size_t blocks = (n+block-1)/block;
    std::vector<Interval> ends(blocks);
    Interval f{0,scale};
    for (std::size_t i = n+10; i-- > n;) f = previous(f,digit(tape,i));
    for (std::size_t b = blocks; b-- > 0;) {
        ends[b] = f;
        for (std::size_t i = std::min(n,(b+1)*block); i-- > b*block;)
            f = previous(f,digit(tape,i));
    }
    std::vector<Bounds> terms(block);
    Bounds totals{};
    // Slopes and intercepts here are in units of 10^(-8).
    std::array<Cap,8> caps{{
        {false,53900000,-225200000},{false,47500000,0},{false,46000000,0},
        {false,45000000,0},{false,44800000,0},{true,-9500000,-230000000},
        {true,-10000000,0},{true,-11000000,0}
    }};
    for (std::size_t b=0; b<blocks; ++b) {
        const std::size_t begin=b*block, end=std::min(n,begin+block);
        f = ends[b];
        for (std::size_t i=end; i-- > begin;) {
            const unsigned e = digit(tape,i);
            f = previous(f,e);
            terms[i-begin] = evaluate(grid,f,e);
        }
        for (std::size_t i=begin; i<end; ++i) {
            const auto& v = terms[i-begin];
            totals.lo.harmonic += v.lo.harmonic;
            totals.hi.harmonic += v.hi.harmonic;
            totals.lo.signedMode += v.lo.signedMode;
            totals.hi.signedMode += v.hi.signedMode;
            if (checkpointFrontier) switches += digit(tape,i)!=digit(tape,i+1);
            if (i+1==checkpoints[nextCheckpoint]) {
                std::cout << "checkpoint " << i+1 << ' ' << totals.lo.harmonic << ' '
                          << totals.hi.harmonic << ' ' << switches << '\n';
                ++nextCheckpoint;
            }
            for (auto& cap : caps) {
                const Int target = cap.slope*static_cast<Int>(i+1)+cap.intercept;
                const Int lo = cap.signedMode ? totals.lo.signedMode : totals.lo.harmonic;
                const Int hi = cap.signedMode ? totals.hi.signedMode : totals.hi.harmonic;
                if (lo>target) cap.lastCertain = i+1;
                if (hi>target) cap.lastPossible = i+1;
            }
        }
    }
    std::cout << "rounds " << n << "\nunit " << unit
              << "\nharmonic " << totals.lo.harmonic << ' ' << totals.hi.harmonic
              << "\nsigned " << totals.lo.signedMode << ' ' << totals.hi.signedMode << '\n';
    for (const auto& cap : caps)
        std::cout << (cap.signedMode?"signed":"harmonic") << " last above "
                  << cap.slope << "*n+(" << cap.intercept << ") "
                  << cap.lastCertain << ' ' << cap.lastPossible << '\n';
}

int main(int argc, char** argv) {
    if (argc!=3 && argc!=4) return 2;
    const bool checkpointFrontier=argc==4;
    if (checkpointFrontier && std::string(argv[3])!="--checkpoint-frontier") return 2;
    const auto exponent = std::stoul(argv[1]);
    // Even the crude harmonic bound of 2.3 per term fits int64_t up to 2^34.
    if (exponent<3 || exponent>34) return 2;
    const std::size_t n = std::size_t{1} << exponent;
    std::vector<std::uint8_t> tape(n/8+2);
    std::ifstream in(argv[2],std::ios::binary);
    if (!in.read(reinterpret_cast<char*>(tape.data()),tape.size()) ||
        in.peek()!=std::ifstream::traits_type::eof() || (tape.back() & 252))
        throw std::runtime_error("expected N+10 parity bits and six zero padding bits");
    Grid grid;
    for (auto& point : grid)
        if (!(std::cin>>point.harmonic>>point.signedMode) ||
            point.harmonic < -2*unit || point.harmonic > 2*unit ||
            point.signedMode < -unit || point.signedMode > unit)
            throw std::runtime_error("invalid certified interpolation grid");
    scan(n,tape,grid,checkpointFrontier);
}
