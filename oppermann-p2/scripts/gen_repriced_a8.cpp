// Emit the hybrid A8 peak and slab witnesses. Lean checks their arithmetic.
#include "prime_mass_coeff.hpp"
#include "scored_sieve_design.hpp"
#include <array>
#include <filesystem>
#include <fstream>
#include <iostream>
#include <string>

namespace {
constexpr I den = 3813500ULL * bins;
constexpr Design design{2500, 8900, den, den*11/20, den*31/250, den*14/29, 263, 102};
constexpr int levels = 28252;
constexpr int last = 6369;

Coeff packet(int v, const PrimeGroups& primes, bool finite_psi) {
  const int first = finite_psi ? 143 : 101;
  if (v < first || v > 248) return prime_mass_grid::marked_coeff(v, primes);
  const I k = v - 1;
  constexpr std::array<I,8> sqrt_fraction{1000,1090,1189,1296,1414,1542,1681,1834};
  const I e = finite_psi
    ? ceilq(W(91)*k*S, W(2000) << (k/8))
    : ceilq(W(63)*k*1000*S, (W(4000)*sqrt_fraction[k%8]) << (k/8));
  const I debit = ceilq(S, 2*k*k) + e;
  const I lower = S/k > debit ? S/k-debit : 0;
  const I upper = ceilq(S,k) - S/(2*k*k) + ceilq(S,3*k*k*k) + e;
  return prime_mass_grid::from_mass_bounds(v, lower, upper);
}

void word(std::ostream& out, I n) {
  for (int i=0; i<8; ++i) out.put(static_cast<char>((n >> (8*i)) & 255));
}

I slab(int lo, int hi, const RosserState& state, const std::vector<Mark>& marks,
       std::ostream& words) {
  const auto bound = [&](int side, I l, I r) {
    const I first = I(lo-1)*l/design.U, end = I(hi)*r/design.U;
    require(first<=end && end<state[side].size());
    return *std::max_element(state[side].begin()+first, state[side].begin()+end+1);
  };
  const I base = bound(0,design.G,design.G);
  word(words,base);
  require(base<S);
  I loss = 0;
  for (const auto& mark : marks) {
    const I upper = bound(1, mark.left, mark.right);
    word(words,upper);
    add(loss,mul(mark.mass,checked(W(S)+upper)));
  }
  const I gain = W(S-base)*112/125;
  require(gain>loss);
  return gain-loss;
}
}

int main(int argc, char** argv) {
  const bool finite_psi = argc < 2 || std::string(argv[argc-1]) != "--no-finite-psi";
  if (!finite_psi) --argc;
  if (argc < 5 || argc > 7) {
    std::cerr << "usage: gen_repriced_a8 slab-input peaks output-maxima output-net [checkpoints [additional-scores]] [--no-finite-psi]\n";
    return 2;
  }
  std::ifstream source(argv[1]);
  std::ofstream peaks(argv[2]), maxima(argv[3],std::ios::binary), net(argv[4]);
  if (!source || !peaks || !maxima || !net) return 3;
  std::vector<std::array<int,3>> rows;
  for (int index,lo,hi; source >> index >> lo >> hi;) rows.push_back({index,lo,hi});
  std::array<bool,last+1> save{};
  if (argc>=6) {
    std::filesystem::create_directories(argv[5]);
    for (int v=256; v<=last; v+=256) save[v] = true;
    if (!finite_psi) save[1440] = true;
  }
  if (argc==7) {
    std::ifstream additional(argv[6]);
    if (!additional) return 6;
    for (int v; additional >> v;) {
      if (v<1 || v>last) return 6;
      save[v] = true;
    }
    if (!additional.eof()) return 6;
  }
  const auto primes = small_primes();
  const auto marks = design_marks(design);
  RosserState state{std::vector<I>(levels),std::vector<I>(levels)},next=state;
  size_t at = 0;
  for (int v=1; v<=last; ++v) {
    const I peak = std::max({S,*std::max_element(state[0].begin(),state[0].end()),
                              *std::max_element(state[1].begin(),state[1].end())});
    peaks << v << ' ' << peak << '\n';
    add_score_coefficients(v,packet(v,primes,finite_psi),state,next);
    if (save[v]) {
      std::ofstream snapshot(std::filesystem::path(argv[5])/(std::to_string(v)+".bin"),
        std::ios::binary);
      for (const auto& side : state)
        for (I x : side) word(snapshot, x);
      if (!snapshot) return 5;
    }
    while (at<rows.size() && rows[at][2]==v) {
      const auto [index,lo,hi] = rows[at++];
      const I target = slab(lo,hi,state,marks,maxima);
      require(W(605)*S < W(100000)*target);
      net << index << ' ' << lo << ' ' << hi << ' ' << target << '\n';
    }
  }
  return at==rows.size() && peaks && maxima && net ? 0 : 4;
}
