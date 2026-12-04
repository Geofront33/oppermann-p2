// Rebuild the extended row endpoints and their ordered-rectangle witnesses.
// Run from the Lean directory. The checked files are read independently by Lean.
#include <algorithm>
#include <array>
#include <bit>
#include <boost/multiprecision/cpp_int.hpp>
#include <cstdint>
#include <filesystem>
#include <fstream>
#include <iostream>
#include <stdexcept>
#include <vector>

namespace fs = std::filesystem;
using U = std::uint64_t;
using I = std::int64_t;
using Wide = unsigned __int128;
using Big = boost::multiprecision::uint256_t;
constexpr U scale = U{1} << 43, width = 7689, first = 212, last = 386;
constexpr U normalizer = 36 * 36 * 36 * 36;

U ceiling(Wide a, U b) { return U((a + b - 1) / b); }

U lowerMass(U v) {
    if (v <= first) return 0;
    U x = v - 1, logFloor = 69 * x / 400;
    return scale / x - ceiling(scale, 2*x*x)
        - ceiling(Wide(650)*scale, logFloor*logFloor*logFloor*logFloor*logFloor);
}

U readLE(std::istream& input, unsigned bytes) {
    U x = 0;
    for (unsigned i = 0; i < bytes; ++i) {
        int c = input.get();
        if (c == EOF) throw std::runtime_error("truncated little-endian integer");
        x |= U(c) << (8*i);
    }
    return x;
}

void writeLE(std::ostream& out, U x, unsigned bytes) {
    for (unsigned i = 0; i < bytes; ++i) out.put(static_cast<char>(x >> (8*i)));
}

struct Row {
    U a, b, z, y, baseMass, tail, front, oldRefund, paper;
    U offset() const { return 2*(3820-a); }
    U cap() const { return (width - offset() - 1) / 4; }
    I baseline(U end) const {
        U charge = ceiling(6*ceiling(Wide(scale)*124*z, 400), scale);
        U weight = U(Wide(scale)*(3*y-end)/y);
        return I(Wide(baseMass)*weight/scale) - I(front+tail+charge);
    }
};

std::vector<Row> readRows(const fs::path& data) {
    std::ifstream window(data/"window3820.rows"), front(data/"front-totals.rows");
    std::ifstream paper(data/".."/".."/"weighted_support.rows");
    std::ifstream original(data/"refund-rectangles.bin", std::ios::binary);
    if (!window || !front || !paper || !original) throw std::runtime_error("cannot read row inputs");
    std::vector<Row> rows;
    Row r{};
    while (window >> r.a >> r.b >> r.z >> r.y >> r.baseMass >> r.tail) {
        U a, b, ignored;
        I signedMargin;
        front >> a;
        for (unsigned i=0; i<6; ++i) front >> ignored;
        front >> r.front >> signedMargin;
        if (!front || a!=r.a) throw std::runtime_error("front row mismatch");
        paper >> a >> b >> r.paper;
        if (!paper || a!=r.a || b!=r.b) throw std::runtime_error("printed row mismatch");
        U count = readLE(original,2);
        r.oldRefund = readLE(original,8);
        original.seekg(std::streamoff(8*count), std::ios::cur);
        rows.push_back(r);
    }
    if (rows.size()!=540 || original.peek()!=EOF) throw std::runtime_error("incomplete row ledger");
    return rows;
}

struct Strip {
    Big initial, slope, denominator;
    U count;
};

struct Reach {
    U fixed, variable;
};

Reach frontier(const Row& r, const std::vector<U>& lanes, std::ostream& out) {
    std::vector<Strip> strips;
    for (U v=r.z+1; v<=last; ++v) {
        Wide initial=0, slope=0;
        U count=0;
        for (U t=v; t+v<=r.cap(); ++t) {
            U digit=lanes[(v-first)*width+r.offset()+4*(v+t)];
            if (digit>=scale) continue;
            if (v+t>r.b-r.y) throw std::runtime_error("positive-part threshold inside scan");
            Wide value=Wide(t==v ? lowerMass(t)-1 : 2*lowerMass(t))*(scale-digit);
            initial+=value*(r.b-r.y-v-t);
            slope+=value;
            ++count;
        }
        if (count) {
            Big factor=Big(lowerMass(v))*r.z*normalizer;
            strips.push_back({Big(initial)*factor,Big(slope)*factor,
                Big(2)*scale*scale*v*(normalizer+65)*r.y,count});
        }
    }
    // For count positive summands, their sum of floors is within count-1
    // below the floor of their sum. Equal maximal endpoints certify the scan's
    // numerical resolution without picking a floating-point tolerance.
    auto refund=[&](U end) {
        U low=0, high=0;
        for (const auto& s : strips) {
            U top=((s.initial+s.slope*(end-r.b))/s.denominator).convert_to<U>();
            high+=top;
            low+=top>=s.count ? top-(s.count-1) : 0;
        }
        return std::pair{low,high};
    };
    auto fixed=refund(r.b);
    std::array<U,4> reach{r.b-1,r.b-1,r.b-1,r.b-1};
    for (U end=r.b; end<=std::min(3*r.y-1,2*r.y+r.z); ++end) {
        auto moved=refund(end);
        U gains[]{fixed.first,fixed.second,moved.first,moved.second};
        for (unsigned i=0; i<4; ++i) {
            if (r.baseline(end)+I(gains[i])>0) reach[i]=end;
        }
    }
    if (reach[0]!=reach[1] || reach[2]!=reach[3] || reach[2]<r.b)
        throw std::runtime_error("inconclusive endpoint bound at "+std::to_string(r.a));
    out << r.a << ' ' << r.b;
    for (auto value : reach) out << ' ' << value;
    out << ' ' << fixed.first << ' ' << refund(reach[2]).first << ' ' << r.baseline(reach[2]) << '\n';
    return {reach[0],reach[2]};
}

// At the leftmost still-uncovered score, select the eligible interval with
// farthest right endpoint. This greedy rule minimizes the number of intervals.
std::vector<std::size_t> cover(const std::vector<Row>& rows, const std::vector<Reach>& ends, bool moved) {
    U current=2096;
    std::vector<std::size_t> selected;
    while (current<3824) {
        U best=current;
        std::size_t pick=rows.size();
        for (std::size_t i=0; i<rows.size() && rows[i].a<=current; ++i) {
            U end=moved ? ends[i].variable : ends[i].fixed;
            if (end>best) { best=end; pick=i; }
        }
        if (pick==rows.size()) throw std::runtime_error("gap in anchor cover");
        selected.push_back(pick);
        current=best;
    }
    return selected;
}

struct Rectangle {
    U p0,p1,q0,q1,fee;
    auto key() const { return std::array{p0,p1,q0,q1}; }
    U encode() const { return p0|(p1<<11)|(q0<<22)|(q1<<33); }
};

using Masses=std::array<U,2501>;

std::vector<Rectangle> witnesses(const Row& r, U end, U goal, const std::vector<U>& lanes,
                                 const Masses& cumulative) {
    constexpr std::pair<U,U> grids[]={{32,128},{16,64},{8,32},{4,16},{2,8},{1,4},{1,2},{1,1}};
    for (auto [dp,dq] : grids) {
        std::vector<Rectangle> boxes;
        for (U p=r.z; p<last;) {
            U v=std::min(last,p+dp);
            for (U q=p,t=v; t<=r.cap()-v;) {
                bool diagonal=q==p;
                U firstMass=cumulative[v]-cumulative[p];
                U secondMass=diagonal ? firstMass-1 : cumulative[t]-cumulative[q];
                U digit=lanes[(v-first)*width+r.offset()+4*(v+t)];
                if (digit<scale && end>r.y+v+t) {
                    Big top=Big(firstMass)*secondMass*(scale-digit)*r.z*normalizer*(end-r.y-v-t);
                    Big bottom=Big(scale)*scale*v*(normalizer+65)*r.y*(diagonal ? 2 : 1);
                    U fee=(top/bottom).convert_to<U>();
                    if (fee) boxes.push_back({p,v,q,t,fee});
                }
                if (t==r.cap()-v) break;
                q=t;
                t=std::min(r.cap()-v,t+dq);
            }
            p=v;
        }
        std::sort(boxes.begin(),boxes.end(),[](const auto& x,const auto& y) {
            return x.fee!=y.fee ? x.fee>y.fee : x.key()<y.key();
        });
        U total=0;
        std::size_t n=0;
        while (n<boxes.size() && total<goal) total+=boxes[n++].fee;
        if (total>=goal) {
            boxes.resize(n);
            std::sort(boxes.begin(),boxes.end(),[](const auto& x,const auto& y){ return x.key()<y.key(); });
            return boxes;
        }
    }
    throw std::runtime_error("insufficient refund at "+std::to_string(r.a));
}

int main(int argc, char** argv) try {
    if (argc!=4) throw std::runtime_error("usage: build_refund_anchors LANES DYADIC_DATA OUTPUT_DIRECTORY");
    std::ifstream raw(argv[1],std::ios::binary);
    if (!raw || std::endian::native!=std::endian::little) throw std::runtime_error("little-endian lane file required");
    std::vector<U> lanes((last-first+1)*width);
    raw.read(reinterpret_cast<char*>(lanes.data()),std::streamsize(8*lanes.size()));
    if (!raw || raw.peek()!=EOF) throw std::runtime_error("invalid lane file size");

    auto rows=readRows(argv[2]);
    fs::path dest(argv[3]);
    fs::create_directories(dest);
    std::ofstream report(dest/"refund-anchor-frontiers.rows"), ledger(dest/"refund-anchors.rows");
    std::ofstream blob(dest/"refund-anchors.bin",std::ios::binary);
    if (!report || !ledger || !blob) throw std::runtime_error("cannot create outputs");

    std::vector<Reach> ends;
    for (const auto& row : rows) ends.push_back(frontier(row,lanes,report));
    auto selected=cover(rows,ends,true);
    Masses masses{};
    for (U i=1; i<masses.size(); ++i) masses[i]=masses[i-1]+lowerMass(i);
    U reused=0, totalBoxes=0;
    for (std::size_t i=0; i<selected.size(); ++i) {
        auto k=selected[i];
        const auto& r=rows[k];
        U end=i+1<selected.size() ? rows[selected[i+1]].a : ends[k].variable;
        I base=r.baseline(end);
        U goal=base>=1 ? 0 : U(1-base);
        bool reuse=r.oldRefund>=goal;
        U gain=reuse ? r.oldRefund : 0;
        std::vector<Rectangle> boxes;
        if (reuse) ++reused;
        else {
            boxes=witnesses(r,end,goal,lanes,masses);
            for (const auto& box : boxes) gain+=box.fee;
        }
        if (boxes.size()>=65536) throw std::runtime_error("rectangle count exceeds file format");
        ledger << r.a << ' ' << r.b << ' ' << end << ' ' << ends[k].variable << ' ' << reuse << ' '
               << gain << ' ' << boxes.size() << ' ' << base+I(gain) << ' ' << r.paper << '\n';
        writeLE(blob,boxes.size(),2);
        writeLE(blob,gain,8);
        for (const auto& box : boxes) writeLE(blob,box.encode(),8);
        totalBoxes+=boxes.size();
    }
    if (!report || !ledger || !blob) throw std::runtime_error("failed to write outputs");
    std::cout << "Fixed intervals " << cover(rows,ends,false).size() << ", reweighted intervals " << selected.size()
              << ", reused refunds " << reused << ", new rectangles " << totalBoxes << '\n';
    return 0;
} catch (const std::exception& e) {
    std::cerr << e.what() << '\n';
    return 1;
}
