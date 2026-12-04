// Run from initial-data after compiling with a C++17 compiler and GMP.
// Input validation is repeated from the final numeric witnesses in Lean.
#include <algorithm>
#include <cmath>
#include <cstdint>
#include <fstream>
#include <gmpxx.h>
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

static void window(std::string name, Nat lo, Nat hi, Nat gap) {
  const Nat top = hi+gap;
  Nat root = static_cast<Nat>(std::sqrt(top));
  while ((root+1)*(root+1) <= top) ++root;
  unsigned k = 0;
  while ((Nat(1)<<k)<root) ++k;
  std::vector<bool> composites(top-lo+1), base(root+1);
  for (Nat p=2; p<=root; ++p) if (!base[p]) {
    for (Nat x=p*p; x<=root; x+=p) base[x]=true;
    for (Nat x=std::max(p*p, (lo+p-1)/p*p); x<=top; x+=p) composites[x-lo]=true;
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
  mpz_class fact, inv;
  mpz_fac_ui(fact.get_mpz_t(),Nat(1)<<k);
  if (!mpz_invert(inv.get_mpz_t(), fact.get_mpz_t(), anchors.get_mpz_t()))
    throw std::runtime_error("a candidate shares a small factor");
  std::ofstream out(name+".cert");
  out<<std::hex<<inv<<"\n"<<std::dec;
  for (auto &c:chunks) out<<c.start<<" "<<c.count<<" "<<std::hex<<c.digits<<std::dec<<"\n";
  if (!out) throw std::runtime_error("could not write certificate");
}

int main(int argc,char** argv) {
  if (argc!=2) throw std::runtime_error("supply global, band13-398, or band number 0 through 13");
  std::string arg=argv[1];
  if (arg=="global") {window(arg,1000000,67108864,256);return 0;}
  if (arg=="band13-398") {window(arg,1258291200000,1258358312444,398);return 0;}
  const unsigned j=std::stoul(arg);
  if (j>=14) throw std::runtime_error("invalid band number");
  const Nat n=Nat(300000)<<j, a=512*n;
  const Nat b=a+Nat(256)*512*512*n/(n-256*512)+1;
  window("band"+arg,a,b,512);
}
