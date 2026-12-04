// Reproduce the softened Greaves first row with the proven period-six seed.
#include "../../extended_sieve_groups.hpp"
#include <iostream>
#include <fstream>
#include <string>
#include <stdexcept>

namespace {
using namespace extended_sieve;
constexpr int stride=4, analytic_begin=2816;
constexpr int stored(int s) {return (s+stride-1)/stride;}

std::vector<Factor> exact_groups(const Grid &grid, int Z, int top, std::vector<i64>& fees) {
  constexpr int limit=1<<22;
  std::vector<bool> prime(limit,true);
  for(int p=2;p*p<limit;++p) if(prime[p])
    for(int i=p*p;i<limit;i+=p) prime[i]=false;
  std::vector<std::vector<int>> bins(analytic_begin+1);
  std::vector<i128> fee_sums(analytic_begin);
  std::vector<int> counts(analytic_begin);
  int score=0;
  for(int p=5;p<limit;++p) if(prime[p]) {
    while(!grid.score_ok(p,score)) ++score;
    const int k=score-1;
    if(i128(p)*Q<i128(grid.hi[k%A])*(i64(1)<<(k/A))) throw std::logic_error("cell");
    ++counts[k];fee_sums[k]+=((i128(1)<<70)+p-1)/p;
    const int width=score<=Z?4:32;
    bins[(score+width-1)/width*width].push_back(p);
  }
  for(int k=Z;k<analytic_begin;++k) fees[k]=counts[k]+ceildiv(fee_sums[k],i64(1)<<27);
  std::vector<Factor> out;
  for(int s=1;s<=analytic_begin;++s) if(!bins[s].empty()) {
    const int count=bins[s].size(), degree=std::min(count,top/s);
    Factor f{s,count,std::vector<i64>(degree+1),std::vector<i64>(degree+1)};
    f.hi[0]=f.lo[0]=Q;
    constexpr i128 ref=i128(1)<<70;
    constexpr i64 scale=i64(1)<<27;
    i128 mass=0;
    for(int p:bins[s]) mass+=(ref+p-1)/p;
    const i64 lower=(mass-count)/scale,upper=ceildiv(mass,scale);
    const int from=s-(s<=Z?4:32);
    const i64 least=i64(i128(grid.lo[from%A])*(i64(1)<<(from/A))/Q);
    const i64 greatest=ceildiv(i128(grid.hi[s%A])*(i64(1)<<(s/A)),Q);
    for(int j=1;j<=degree;++j) {
      const i64 left=std::max<i64>(0,lower-ceildiv(i128(Q)*(j-1),least));
      const i64 right=std::max<i64>(0,upper-i64(i128(Q)*(j-1)/greatest));
      f.lo[j]=i64(i128(f.lo[j-1])*left/(i128(Q)*j));
      f.hi[j]=ceildiv(i128(f.hi[j-1])*right,Q*j);
    }
    out.push_back(std::move(f));
  }
  return out;
}

Factor soft(Factor f,int num,int den) {
  i64 l=Q,u=Q;
  for(size_t j=1;j<f.lo.size();++j) {
    l=i64(i128(l)*num/den);
    u=ceildiv(i128(u)*num,den);
    f.lo[j]=i64(i128(f.lo[j])*l/Q);
    f.hi[j]=ceildiv(i128(f.hi[j])*u,Q);
  }
  return f;
}

void step(Factor f,std::vector<i64>& pos,std::vector<i64>& neg) {
  if(f.score%stride) throw std::logic_error("unaligned");
  f.score/=stride;
  apply_group(f,pos,neg);
}
}

int main(int argc,char** argv) {
  int start=15744,stop=15808,bits=20,milli=502,next=1;
  const bool earlier=argc>=3 && std::string(argv[1])=="--earlier";
  if(earlier) {
    start=std::stoi(argv[2]);
    if(start<14464 || start>15744 || (start-14464)%64)
      throw std::invalid_argument("expected an earlier aligned width-64 interval");
    stop=start+64;next=3;
  } else if(argc>=6 && std::string(argv[1])=="--row") {
    start=std::stoi(argv[2]);stop=std::stoi(argv[3]);
    bits=std::stoi(argv[4]);milli=std::stoi(argv[5]);next=6;
  }
  const bool save=argc==next+2 && std::string(argv[next])=="--fees";
  if(argc!=next && !save) return 2;
  if(start<4096 || stop<=start || stop-start>128 || bits<4 || bits>22 || milli<334 || milli>550)
    throw std::invalid_argument("row parameters outside the supported range");
  const int Z=A*bits, J=2*stop, Y=(milli*J+500)/1000, V=J-2*Y, T=J-Y, lambda=Y-V;
  const int h=start+A-1, top=h+4*A;
  if(Y>top || Z>=T/2 || Y<=T-Z || V>Z)
    throw std::invalid_argument("incompatible row endpoints or mark parameters");
  Grid grid;
  std::vector<i64> fees(analytic_begin);
  auto groups=exact_groups(grid,Z,top,fees);
  for(int l=analytic_begin;l<T/2;l+=analytic_steps)
    groups.push_back(analytic_group(l,l+analytic_steps,top));
  std::vector<i64> pos(top/stride+1),neg(pos.size());
  for(int s=0;s<=top/stride;++s) {
    i64 x=grid.upper(stride*s-h);
    pos[s]=std::min(ceildiv(i128(Q)*Q+12*i128(x)*x,3*Q),std::max(2*x,Q/2));
    neg[s]=std::min<i64>(0,ceildiv(-i128(Q)*Q+16*i128(x)*x,3*Q));
  }
  size_t first=0;
  while(first<groups.size() && groups[first].score<=Z) step(groups[first++],pos,neg);
  const i64 base=-neg[0];
  std::vector<i64> cost(Y-Z);
  for(int k=Z;k<Y;++k) cost[k-Z]=ceildiv(i128(Y-k)*std::max<i64>(0,pos[stored(k+1)]),Y);
  for(int l=Z;l<Y;l+=32) {
    const int r=std::min(l+32,Y);
    // Earlier rows reuse the rates of the translated packet in the 15744 master.
    const int far=earlier?l+32+(15744-start):r;
    const int paidT=earlier?15745:T, paidY=earlier?15871:Y;
    const int cutoff=std::min(l,paidT-far), den=paidY-far;
    if(cutoff<=Z || den<=0) continue;
    std::vector<i64> pp(pos.begin()+stored(l),pos.end()),nn(neg.begin()+stored(l),neg.end());
    for(size_t j=first;j<groups.size() && groups[j].score<=cutoff;++j) {
      const int num=std::clamp(paidT-far-groups[j].score,0,den);
      step(soft(groups[j],num,den),pp,nn);
    }
    for(int k=l;k<r;++k)
      cost[k-Z]=std::min(cost[k-Z],ceildiv(i128(Y-k)*std::max<i64>(0,pp[stored(k+1)-stored(l)]),Y));
  }
  if(save) {
    std::ofstream out(argv[next+1],std::ios::binary);
    for(i64 x:cost) for(int byte=0;byte<6;++byte) out.put(char((x>>(8*byte))&255));
    if(!out) throw std::runtime_error("could not write fees");
  }
  const i64 marks=mark_sum(cost,Z,Y,fees);
  const int saving=h/A-(J+3*A-1)/(3*A);
  const i64 squares=ceildiv(i128(2)*Q,(1<<bits)-1)+ceildiv(i128(4)*Q,i64(1)<<std::min(50,saving));
  const i64 base_debit=-ceildiv(-i128(lambda)*base,Y),square_debit=ceildiv(i128(lambda)*squares,Y);
  std::cout<<"span "<<start<<" "<<stop<<" base "<<base<<" base_debit "<<base_debit
    <<" marks "<<marks<<" square_debit "<<square_debit<<" net "<<base_debit-marks-square_debit<<'\n';
  return base_debit-marks-square_debit>0?0:1;
}
