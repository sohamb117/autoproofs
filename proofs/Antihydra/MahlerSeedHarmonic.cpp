#include <gmpxx.h>
#include <algorithm>
#include <array>
#include <cstdint>
#include <cstdlib>
#include <fstream>
#include <iostream>
#include <stdexcept>
#include <string>
#include <vector>

// Compile with c++ -O3 MahlerSeedHarmonic.cpp -lgmpxx -lgmp.
// Supply the upper-bound table from MahlerSeedHarmonic.py on standard input.
// An optional second argument writes the verified N+10 little-endian parity bits.
struct Summary {
  std::array<int, 2048> upper{};
  std::array<unsigned, 256> last{}, digits{};
  std::vector<mpz_class> powers;
  std::vector<std::uint8_t> bitstream;
  std::array<unsigned, 256> weighted_byte{};
  const std::uint64_t limit;
  std::uint64_t bits = 0, count = 0, evens = 0, last_bad = 0;
  std::array<std::uint64_t, 4> last_above{};
  static constexpr std::array<int, 4> caps{4800, 4900, 5000, 5100};
  std::int64_t total = 0, min_credit = 0;
  unsigned word = 0;

  explicit Summary(unsigned exponent) : limit(std::uint64_t{1} << exponent) {
    for (auto &value : upper) {
      if (!(std::cin >> value) || value < -20000 || value > 20000)
        throw std::runtime_error("invalid harmonic table");
    }
    for (unsigned r = 0; r < 256; ++r) {
      unsigned x = r;
      for (unsigned j = 0; j < 8; ++j) {
        digits[r] |= (1-(x&1)) << j;
        x += x/2;
      }
      last[r] = x;
    }
    for (unsigned word = 0; word < 256; ++word) {
      for (unsigned k = 0; k < 8; ++k)
        weighted_byte[word] = 3*weighted_byte[word] + (((~word >> k) & 1) << k);
    }
    bitstream.reserve(limit/8+2);
    powers.reserve(exponent-2);
    powers.emplace_back(6561);
    for (unsigned j = 3; j+1 < exponent; ++j) powers.emplace_back(powers.back()*powers.back());
  }

  void add_bit(unsigned digit) {
    word = (word >> 1) | (digit << 10);
    ++bits;
    if (bits < 11 || count == limit) return;
    ++count;
    evens += word & 1;
    total += upper[word];
    auto n = static_cast<std::int64_t>(count);
    min_credit = std::min(min_credit, 3*static_cast<std::int64_t>(evens)-n);
    if (total > 5390*n - 22520) last_bad = count;
    for (unsigned j = 0; j < caps.size(); ++j)
      if (total > caps[j]*n) last_above[j] = count;
  }

  // Return T^(2^exponent)(x) and emit all its parity digits. Reducing
  // the input before recursion keeps intermediates local to their blocks.
  mpz_class walk(unsigned exponent, const mpz_class &x) {
    if (exponent == 3) {
      unsigned r = x.get_ui() & 255;
      bitstream.push_back(static_cast<std::uint8_t>(digits[r]));
      for (unsigned j = 0; j < 8; ++j) add_bit((digits[r] >> j) & 1);
      return (x >> 8)*powers[0]+last[r];
    }
    const auto length = std::uint64_t{1} << exponent;
    mpz_class high = x >> length;
    mpz_class low;
    mpz_fdiv_r_2exp(low.get_mpz_t(),x.get_mpz_t(),length);
    auto middle = walk(exponent-1,low);
    auto end = walk(exponent-1,middle);
    if (high != 0) end += high*powers.at(exponent-3);
    return end;
  }

  // Compute the signed arithmetic identity from the emitted bits alone.
  // The returned numerator is the sum of p_i*2^i*3^(length-1-i), p_i=1-e_i.
  mpz_class numerator(std::size_t first_byte, unsigned exponent) const {
    if (exponent == 3) return weighted_byte[bitstream[first_byte]];
    const auto half = std::uint64_t{1} << (exponent-1);
    mpz_class low = numerator(first_byte, exponent-1);
    mpz_class high = numerator(first_byte+half/8, exponent-1);
    return powers[exponent-4]*low + (high << half);
  }

  void verify(unsigned exponent, const mpz_class &endpoint) const {
    mpz_class power = exponent == 3 ? powers[0] : mpz_class(powers.back()*powers.back());
    mpz_class check = (endpoint << limit) + numerator(0, exponent);
    if (check != 8*power) throw std::runtime_error("full integer seed identity failed");

    std::uint64_t tally = 0, last = 0;
    std::int64_t sum = 0, floor = 0;
    std::array<std::uint64_t, caps.size()> above{};
    for (std::uint64_t i = 0; i < limit; ++i) {
      const auto j = i/8;
      unsigned packed = bitstream[j] | (unsigned(bitstream[j+1]) << 8)
                                     | (unsigned(bitstream[j+2]) << 16);
      unsigned w = (packed >> (i%8)) & 2047;
      tally += w & 1;
      sum += upper[w];
      auto n = static_cast<std::int64_t>(i+1);
      floor = std::min(floor, 3*static_cast<std::int64_t>(tally)-n);
      if (sum > 5390*n-22520) last = i+1;
      for (unsigned k = 0; k < caps.size(); ++k)
        if (sum > caps[k]*n) above[k] = i+1;
    }
    if (sum != total || tally != evens || floor != min_credit ||
        last != last_bad || above != last_above)
      throw std::runtime_error("independent word tally failed");
  }

  void run(unsigned exponent, const std::string& tape_path) {
    auto x = walk(exponent,mpz_class{8});
    const mpz_class endpoint = x;
    unsigned lookahead = 0;
    for (unsigned j = 0; j < 10; ++j) {
      auto digit = 1-mpz_odd_p(x.get_mpz_t());
      lookahead |= digit << j;
      add_bit(digit);
      x += x >> 1;
    }
    bitstream.push_back(static_cast<std::uint8_t>(lookahead & 255));
    bitstream.push_back(static_cast<std::uint8_t>(lookahead >> 8));
    verify(exponent,endpoint);
    if (count != limit) throw std::runtime_error("incomplete prefix");
    if (!tape_path.empty()) {
      std::ofstream file(tape_path, std::ios::binary);
      file.write(reinterpret_cast<const char*>(bitstream.data()), bitstream.size());
      file.close();
      if (!file) throw std::runtime_error("writing verified parity tape failed");
    }
    std::cout << "rounds " << count << "\nevens " << evens
              << "\nminimum credit " << min_credit << "\nupper numerator " << total
              << "\nlast above 0.539 N - 2.252 " << last_bad << '\n';
    for (unsigned j = 0; j < caps.size(); ++j)
      std::cout << "last above " << caps[j] << "/10000 N " << last_above[j] << '\n';
  }
};

int main(int argc, char **argv) {
  if (argc != 2 && argc != 3) return 2;
  auto value = std::stoul(argv[1]);
  if (value < 3 || value > 36) return 2;
  Summary summary(static_cast<unsigned>(value));
  summary.run(static_cast<unsigned>(value), argc == 3 ? argv[2] : "");
}
