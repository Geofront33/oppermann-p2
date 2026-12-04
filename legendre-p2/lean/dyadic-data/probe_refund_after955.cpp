#include <algorithm>
#include <boost/multiprecision/cpp_int.hpp>
#include <cstdint>
#include <fstream>
#include <iostream>
#include <stdexcept>
#include <vector>

using U = std::uint64_t;
using Wide = unsigned __int128;
using Big = boost::multiprecision::uint256_t;
constexpr U scale = U(1)<<43, width = 8633, master = 4292, cutoff = 386, top = 580;
constexpr U norm = 36*36*36*36;

U ceilDiv(Wide a,U b) { return U((a+b-1)/b); }
U mass(U v) {
    U x=v-1, l=69*x/400;
    return scale/x-ceilDiv(scale,2*x*x)-ceilDiv(Wide(650)*scale,l*l*l*l*l);
}

int main(int argc,char** argv) try {
    if(argc!=3 && argc!=5) throw std::runtime_error("usage: probe_refund_after955 LANES BASE_TAIL_ROWS [STRIDE_P STRIDE_Q]");
    U dp=argc==5 ? std::stoul(argv[3]) : 1;
    U dq=argc==5 ? std::stoul(argv[4]) : 2;
    if(!dp || !dq) throw std::runtime_error("positive mesh strides required");
    std::ifstream input(argv[1],std::ios::binary), rows(argv[2]);
    std::vector<U> lanes((top-cutoff+1)*width);
    input.read(reinterpret_cast<char*>(lanes.data()),std::streamsize(8*lanes.size()));
    if(!input || input.peek()!=EOF || !rows) throw std::runtime_error("missing or invalid input");
    std::vector<U> cumulative(2300);
    for(U i=213;i<cumulative.size();++i) cumulative[i]=cumulative[i-1]+mass(i);
    U h,y,base,tail;
    while(rows>>h>>y>>base>>tail) {
        U offset=2*(master-4*h), cap=(width-1-offset)/4, end=4*(h+1);
        if(end<y+cap) throw std::runtime_error("inactive cells not handled");
        U firstFee=0, slope=0, boxes=0, lastPositive=0;
        for(U p=cutoff; p<545;) {
            U v=std::min(U(545),p+dp);
            for(U q=p,t=v; t<=cap-v;) {
                U low=lanes[(v-cutoff)*width+offset+4*(v+t)];
                if(low<scale) {
                    bool diagonal=t==v;
                    U m=cumulative[v]-cumulative[p], s=diagonal ? m-1 : cumulative[t]-cumulative[q];
                    Big numerator=Big(m)*s*(scale-low)*cutoff*norm;
                    Big denominator=Big(scale)*scale*v*(norm+65)*y*(diagonal ? 2 : 1);
                    U first=(numerator*(end-y-v-t)/denominator).convert_to<U>();
                    if(first) {
                        firstFee+=first;
                        slope+=(numerator/denominator).convert_to<U>();
                        ++boxes;
                        lastPositive=v;
                    }
                }
                if(t==cap-v) break;
                q=t;
                t=std::min(cap-v,t+dq);
            }
            p=v;
        }
        U direct=ceilDiv(6*ceilDiv(Wide(scale)*124*cutoff,400),scale);
        U available=U(Wide(base)*(Wide(scale)*(3*y-end)/y)/scale)+firstFee-tail-direct-1;
        std::cout<<h<<' '<<y<<' '<<base<<' '<<tail<<' '<<firstFee<<' '<<slope<<' '
                 <<boxes<<' '<<lastPositive<<' '<<available<<'\n';
    }
} catch (const std::exception& e) { std::cerr<<e.what()<<'\n';return 1; }
