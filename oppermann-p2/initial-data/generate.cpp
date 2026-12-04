// Adapted from the Legendre P2 prime-window generator under Apache-2.0.
// Run from initial-data after compiling with a C++17 compiler and GMP.
// Lean verifies the generated numerical witnesses independently.
#include <algorithm>
#include <cmath>
#include <cstdint>
#include <fstream>
#include <gmpxx.h>
#include <limits>
#include <stdexcept>
#include <string>
#include <vector>

using Nat = uint64_t;
struct Chunk {
  Nat start, count;
  mpz_class digits;
};

static mpz_class product(const std::vector<mpz_class> &values, size_t i, size_t j) {
  if (i == j) return 1;
  if (i+1 == j) return values[i];
  const auto mid = i+(j-i)/2;
  return product(values, i, mid) * product(values, mid, j);
}

static void window(std::string name, Nat lo, Nat hi, Nat gap, Nat cutoff) {
  if (lo >= hi || gap < 2 || hi > std::numeric_limits<Nat>::max() - gap)
    throw std::runtime_error("invalid half-open window or gap");
  const Nat top = hi+gap;
  Nat root = static_cast<Nat>(std::sqrt(top));
  while (root + 1 <= top / (root + 1)) ++root;
  while (root > top / root) --root;
  unsigned k = 0;
  while ((Nat(1)<<k)<root) ++k;
  if (cutoff > (Nat(1) << 24))
    throw std::runtime_error("the checked prime bitmap ends at 2^24");
  if (cutoff != 0 && cutoff <= root)
    throw std::runtime_error("the primorial must contain every prime up to the square root");
  const Nat sieveLimit = cutoff == 0 ? root : cutoff - 1;
  std::vector<bool> composites(top-lo+1), base(sieveLimit+1);
  std::vector<mpz_class> smallPrimes;
  if (lo == 0) composites[0] = true;
  if (lo <= 1) composites[1-lo] = true;
  for (Nat p=2; p<=sieveLimit; ++p) if (!base[p]) {
    for (Nat x=p*p; x<=sieveLimit; x+=p) base[x]=true;
    if (cutoff != 0) smallPrimes.emplace_back(static_cast<unsigned long>(p));
    if (p > root) continue;
    const Nat remainder = lo % p;
    const Nat offset = remainder == 0 ? 0 : p - remainder;
    if (offset <= top - lo) {
      for (Nat x=std::max(p*p, lo+offset); x<=top;) {
        composites[x-lo]=true;
        if (p > top - x) break;
        x += p;
      }
    }
  }
  std::vector<Chunk> chunks;
  std::vector<mpz_class> products;
  Nat x=lo;
  while (x < hi) {
    std::vector<Nat> gaps;
    const auto start = x;
    mpz_class blockProduct=1, packed=0;
    while (x < hi && gaps.size() < 80) {
      Nat p=x+gap;
      while (p>x && composites[p-lo]) --p;
      if (p==x) throw std::runtime_error("gap exceeded");
      gaps.push_back(p-x-1);
      x=p;
      blockProduct*=mpz_class(static_cast<unsigned long>(p));
    }
    for (auto it=gaps.rbegin(); it!=gaps.rend(); ++it)
      packed = packed*static_cast<unsigned long>(gap)+static_cast<unsigned long>(*it);
    chunks.push_back({start,gaps.size(),std::move(packed)});
    products.emplace_back(std::move(blockProduct));
  }
  const auto anchors=product(products,0,products.size());
  mpz_class divisorProduct, inv;
  if (cutoff == 0)
    mpz_fac_ui(divisorProduct.get_mpz_t(),Nat(1)<<k);
  else
    divisorProduct = product(smallPrimes,0,smallPrimes.size());
  if (!mpz_invert(inv.get_mpz_t(), divisorProduct.get_mpz_t(), anchors.get_mpz_t()))
    throw std::runtime_error("a candidate shares a small factor");
  std::ofstream out(name+".cert");
  out<<std::hex<<inv<<"\n"<<std::dec;
  for (auto &c:chunks) out<<c.start<<" "<<c.count<<" "<<std::hex<<c.digits<<std::dec<<"\n";
  if (!out) throw std::runtime_error("could not write certificate");
}

int main(int argc, char **argv) {
  Nat cutoff = 0;
  if (argc == 7) {
    const std::string option = argv[5];
    const Nat parameter = std::stoull(argv[6]);
    if (option == "--primorial" && parameter <= 24)
      cutoff = parameter == 0 ? 0 : Nat(1) << parameter;
    else if (option == "--primorial-cutoff")
      cutoff = parameter;
    else
      throw std::runtime_error("invalid primorial exponent or option");
  } else if (argc != 5) {
    throw std::runtime_error("expected name, lower, upper, gap, and optionally a primorial bound");
  }
  window(argv[1], std::stoull(argv[2]), std::stoull(argv[3]), std::stoull(argv[4]), cutoff);
}
