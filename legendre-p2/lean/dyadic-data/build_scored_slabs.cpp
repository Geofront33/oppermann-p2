// Generate proposals for the unclipped full-prime Rosser model of the second volume.
#include "../../scored_sieve_design.hpp"
#include "../../prime_mass_coeff.hpp"
#include <fstream>
#include <iostream>
#include <filesystem>

namespace {
constexpr I den = 3813500ULL * bins;
constexpr Design design{2500, 8900, den, den*11/20, den*31/250, den*14/29, 263, 102};

// Use the one upper endpoint sieve for all real cutoffs in the slab.
I lower_bound(int first, int last, const RosserState& state, const std::vector<Mark>& marks, std::vector<I>& maxima) {
  auto bound = [&](int side, I l, I r) {
    const auto begin = (first-1)*l/design.U;
    const auto end = last*r/design.U;
    require(begin<=end && end<state[side].size());
    return *std::max_element(state[side].begin()+begin, state[side].begin()+end+1);
  };
  const I base = bound(0, design.G, design.G);
  maxima.clear();
  maxima.push_back(base);
  if (base>=S) return 0;
  const I gain = W(S-base)*(375-design.bNumerator)/125;
  I loss = 0;
  for (const auto& m: marks) {
    const auto upper=bound(1,m.left,m.right);
    maxima.push_back(upper);
    add(loss,mul(m.mass,checked(W(S)+upper)));
  }
  return gain>loss ? gain-loss : 0;
}
}

int main(int argc, char** argv) {
  if (argc!=3 && argc!=5) return 2;
  if (argc==5) std::filesystem::create_directories(argv[3]);
  std::ofstream peaks(argv[1]), slabs(argv[2]);
  if (!peaks || !slabs) return 2;
  const auto groups=small_primes();
  const auto marks=design_marks(design);
  const int first=W(design.U)*design.startL*100000000/(W(den)*17328680);
  const int stop=ceilq(W(design.U)*design.endL*100000000,W(den)*17328679);
  const int width=stop*design.G/design.U+3;
  RosserState state{std::vector<I>(width),std::vector<I>(width)},next=state;
  std::ofstream caps;
  if (argc==5) caps.open(argv[4],std::ios::binary);
  std::vector<I> last_values,values;
  auto save=[&](int begin,int end,I margin) {
    slabs<<begin<<' '<<end<<' '<<margin<<'\n';
    if (argc==5) {
      require(last_values.size()==marks.size()+1);
      for (auto v:last_values)
        for (int i=0;i<8;++i) caps.put(static_cast<char>((v>>(8*i))&255));
      require(bool(caps));
    }
  };
  int begin=first;
  I previous=0;
  for (int v=1;v<=stop;++v) {
    const I peak=std::max({S,*std::max_element(state[0].begin(),state[0].end()),
                              *std::max_element(state[1].begin(),state[1].end())});
    peaks<<v<<' '<<peak<<'\n';
    add_score_coefficients(v,prime_mass_grid::marked_coeff(v,groups),state,next);
    if (argc==5 && (v==56 || v%256==0)) {
      const auto file=std::filesystem::path(argv[3])/(std::to_string(v)+".bin");
      std::ofstream out(file,std::ios::binary);
      for (const auto& side:state)
        for (I word:side)
          for (int i=0;i<8;++i) out.put(static_cast<char>((word>>(8*i))&255));
      if (!out) return 1;
    }
    if (v<first) continue;
    const I candidate=lower_bound(begin,v,state,marks,values);
    if (W(candidate)*100000<=630*S) {
      require(begin<v && W(previous)*100000>630*S);
      save(begin,v-1,previous);
      begin=v;
      previous=lower_bound(begin,v,state,marks,values);
      require(W(previous)*100000>630*S);
    } else previous=candidate;
    last_values.swap(values);
  }
  save(begin,stop,previous);
  std::cout<<"scores "<<first<<" through "<<stop<<", "<<width<<" levels\n";
}
