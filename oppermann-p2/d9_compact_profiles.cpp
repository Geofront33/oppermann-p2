#include "arithmetic/marked.hpp"
#include <iostream>
#include <sstream>

static Coeff integrated(int v, const PrimeGroups& primes) {
  if (v<101 || v>248) return marked_coeff(v, primes);
  const I k = v-1;
  constexpr std::array<I,8> root{1000,1090,1189,1296,1414,1542,1681,1834};
  const I err = v<=112 ? ceilq(S,20000) : ceilq(W(63)*k*1000*S, W(4000)*root[k%8]*(I(1)<<(k/8)));
  const I low = S/k - ceilq(S,2*k*k) - err;
  const I high = ceilq(S,k) - S/(2*k*k) + ceilq(S,3*k*k*k) + err;
  return prime_mass_grid::from_mass_bounds(v,low,high);
}

static std::vector<int> read_order(std::string input, int width) {
  std::vector<int> orders;
  std::replace(input.begin(),input.end(),':',' ');
  std::replace(input.begin(),input.end(),',',' ');
  std::istringstream converted(input);
  int len, tag;
  while(converted>>len>>tag) orders.insert(orders.end(),len,tag-1);
  require(int(orders.size())==width);
  return orders;
}

int main(int argc, char** argv) {
  require(argc==6);
  int requested=std::stoi(argv[1]);
  std::ifstream file(argv[2]);
  const int start=std::stoi(argv[3]);
  const int stride=std::stoi(argv[4]);
  const int sign=std::stoi(argv[5]);
  require(1<=start && start<=requested && (stride==1 || stride==8) && (sign==0 || sign==1));
  std::string tag,left,right;
  int width,first,last;
  file>>tag>>width>>first>>last;
  require(tag=="orders" && first==1 && requested<=last);
  RosserState zeros{std::vector<I>(width),std::vector<I>(width)};
  RosserState err=zeros, tmp=zeros;
  std::array<RosserState,15> profile;
  Grid grid_values;
  for(int k=1;k<=15;++k) {
    profile[k-1]=zeros;
    for(int j=0;j<=4*k;++j) for(int b=0;b<2;++b)
      profile[k-1][b][j]=4*k-j>=4 ? 2*unit : grid_values.upper(grid*k-32*j);
  }
  const auto primes=small_primes();
  for(int v=first;v<=requested;++v) {
    int score;
    file>>score>>left>>right;
    require(score==v);
    const Coeff c = integrated(v,primes);
    if(c.ell[1]==0) continue;
    const std::array<std::vector<int>,2> order{read_order(left,width),read_order(right,width)};
    for(int b=0;b<2;++b) for(int j=0;j<width;++j) {
      const int p=order[b][j];
      require(p<18 && p*v<=j);
      I total=0;
      for(int t=0;t<=p;++t) add(total,mul(c.ell[t],err[b^(t%2)][j-t*v]));
      tmp[b][j]=p<0?S:mul(total+c.fail[p+1],c.rho);
    }
    err.swap(tmp);
    for(auto& lane:profile) {
      for(int b=0;b<2;++b) for(int j=0;j<width;++j) {
        I total=0;
        for(int t=0;t<=order[b][j];++t) add(total,mul(c.ell[t],lane[b^(t%2)][j-t*v]));
        tmp[b][j]=total;
      }
      lane.swap(tmp);
    }
    if(v<start || (v-start)%4) continue;
    for(int j=0;j<width;j+=stride) {
      std::cout<<v<<'\t'<<j<<'\t'<<ceilq(err[sign][j],32);
      for(auto& lane:profile) std::cout<<'\t'<<lane[sign][j];
      std::cout<<'\n';
    }
  }
}
