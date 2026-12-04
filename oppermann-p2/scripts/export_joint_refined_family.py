#!/usr/bin/env python3
"""Propose consecutive half-window rows with archived joint master parameters."""

import argparse
from math import isqrt
import os
from pathlib import Path
import shutil
import subprocess
import sys

from generate_joint_first_clamped import replace_once


ROOT = Path(__file__).resolve().parents[1]
DEFAULT_ARCHIVE = ROOT.parent / "legendre-p2-journal" / "numerical-verification.tar.gz"
# Weight offset D, rough bits, maximum row width, master score limit, maximum label.
REGIMES = {
    "earlier": (-672, 16, 128, 25728, 6656),
    "implicit": (-752, 15, 64, 30128, 7000),
    "fine": (-748, 14, 64, 30128, 7000),
}


def write_bank(target, bits):
    cap = 1 << 22
    start = 128*bits
    sieve = bytearray(b"\1")*cap
    sieve[:2] = b"\0\0"
    for p in range(2,isqrt(cap)+1):
        if sieve[p]:
            sieve[p*p::p] = b"\0"*((cap-1-p*p)//p+1)
    denominator = 1 << 70
    masses, counts = [0]*(2816-start), [0]*(2816-start)
    for p in range(1 << bits,cap):
        if sieve[p]:
            slot = (p**128).bit_length()-1-start
            masses[slot] += (denominator+p-1)//p
            counts[slot] += 1
    with target.open("w") as f:
        for k,(n,m) in enumerate(zip(counts,masses),start=start):
            print(k,n,m >> 64,m % (1 << 64),file=f)


def instrument(source,widest=False,quartets=False,level_cap=6656):
    source = replace_once(source,"grid.upper(s - h + A)","grid.upper(s - h)")
    source = replace_once(source,"const int phys = E - e, Y = high + D / 2;",
                          "const int phys = E - e + A, Y = high + D / 2;")
    source = replace_once(source,"for (int oi = 0; oi < (int)offsets.size(); oi++) {",
                          "for (int oi = 0; oi < 1; oi++) {")
    source = replace_once(source,"std::min({k, x, (2 * high - Y) / 2})",
                          "std::min({k, x, (2 * high - Y) / 2, " + str(level_cap) + "})")
    old = """  auto score = [&](int e, int high) {
    int Y = high + D / 2;
    std::vector<i64> f(Y - Z);
    for (int k = Z; k < Y; k++) {
      const auto [best, bestCode] = choose(e, high, k);
      f[k - Z] = ceildiv(std::max<i64>(0, best), Y);
    }
    return evaluate_row(e, high, f, bank, D, E, Z);
  };"""
    new = r"""  std::array<i128,2816> mass{};
  std::array<i64,2816> amounts{};
  std::ifstream metadata("refined-low-bank.txt");
  int scoreSlot;
  unsigned long long massHi, massLo;
  while (metadata >> scoreSlot) {
    metadata >> amounts[scoreSlot] >> massHi >> massLo;
    mass[scoreSlot]=(i128(massHi)<<64)+massLo;
  }
  std::ofstream rows("rows.csv");
  auto score = [&](int e, int high, bool emit=true) {
    int Y = high + D / 2, J = 2*high;
    std::vector<i64> f(Y - Z), raw(Y - Z);
    std::vector<int> stage(Y - Z);
    for (int k = Z; k < Y; k++) {
      const auto [best, bestCode] = choose(e, high, k);
      f[k - Z] = ceildiv(std::max<i64>(0, best), Y);
      raw[k-Z] = best;
      stage[k-Z] = bestCode;
    }
    i64 small=0, highFee=0, maxTail=0;
    for (int k=Z; k<2816; ++k)
      small += amounts[k] + ((mass[k]*f[k-Z])>>70);
    for (int k=Y-1; k>=2816; --k) {
      maxTail=std::max(maxTail,f[k-Z]);
      highFee+=ceildiv(maxTail,k);
    }
    const i64 correction=ceildiv(400000*i128(maxTail),1518LL*1518*1518);
    const i64 mark=small+highFee+correction;
    const i64 rough=-baseNeg[E-e+A];
    const i64 gross=i128(rough)*(3*Y-J)/Y;
    const int exponent=std::clamp((e-1)/128-(J+383)/384,0,50);
    const i64 square=ceildiv(2*i128(Q)*(Z+D+2*A),5*(i64(1)<<(Z/A))*Y)+
      ceildiv(4*Q,i64(1)<<exponent);
    const i64 net=gross-mark-square;
    if (!emit)
      return net;
    if (net<=0) {
      std::cerr << "nonpositive " << e << ',' << high << ',' << net << ',' << gross
                << ',' << mark << ',' << square << ',' << small << ',' << highFee << std::endl;
      return net;
    }
    const int maxStage=*std::max_element(stage.begin(),stage.end());
    rows << e << ',' << high << ',' << rough << ',' << net << ',' << maxStage << std::endl;
    std::ofstream witnesses(std::to_string(e)+".csv");
    for (int k=Z; k<Y; ++k) {
      const int x=4*((k+E-e+A+4)/4);
      witnesses << k << ',' << stage[k-Z] << ",0," << x << ',' << raw[k-Z] << ',' << f[k-Z] << '\n';
    }
    return net;
  };"""
    source = replace_once(source,old,new)
    if quartets:
        source = replace_once(source,"      const auto [best, bestCode] = choose(e, high, k);",
                              "      const int anchor=k-k%4;\n"
                              "      const auto [best, bestCode] = choose(e, high, anchor);")
        source = replace_once(source,"      raw[k-Z] = best;",
                              "      const int lane=(k+E-e+A+4)/4;\n"
                              "      raw[k-Z] = best-i64(k-anchor)*hp[bestCode][lane];")
    if widest:
        source = replace_once(source,"  int ceiling = maxWidth;",r"""  while (e < target) {
    const int largest=std::min(maxWidth,target-e)/4;
    int chosen=largest;
    if (score(e,e+4*largest,false)<=0) {
      int small=0, large=largest;
      while (small+1<large) {
        const int trial=(small+large)/2;
        if (score(e,e+4*trial,false)>0)
          small=trial;
        else
          large=trial;
      }
      chosen=small;
    }
    if (!chosen) {
      score(e,e+4);
      std::cerr << "failed " << e << ' ' << score(e,e+4,false) << std::endl;
      return 1;
    }
    const int next=e+4*chosen;
    if (score(e,next)<=0)
      throw std::logic_error("the emitted row must have positive margin");
    e=next;
  }
  return 0;
  int ceiling = maxWidth;""")
    return source


def capture_anchors(source, last_stage, stride=16, filename="joint-anchors.bin"):
    source = replace_once(source, "  cutList.push_back(Z);", r'''  std::ofstream anchors("ANCHOR_FILE", std::ios::binary);
  auto save = [&](int stage) {
    if (stage > LAST_STAGE || stage % STAGE_STRIDE != 0)
      return;
    auto word = [&](i64 value) {
      const std::uint64_t bits = static_cast<std::uint64_t>(value);
      for (int i = 0; i < 8; ++i)
        anchors.put(static_cast<char>((bits >> (8*i)) & 255));
    };
    for (int column = 0; column < 6; ++column)
      for (int s = 0; s <= S; s += laneSize) {
        if (p[s] < 0 || n[s] > 0)
          throw std::logic_error("hard anchor does not have unsigned lanes");
        const std::array<i64,6> values{p[s],-n[s],P[0][s],N[0][s],P[1][s],N[1][s]};
        word(values[column]);
      }
    if (!anchors)
      throw std::logic_error("unable to write the joint anchor");
  };
  save(0);
  cutList.push_back(Z);'''.replace("LAST_STAGE",str(last_stage)).replace("STAGE_STRIDE",str(stride))
        .replace("ANCHOR_FILE",filename))
    source = replace_once(source, "      for (int s = smin; s <= S; ++s) {", r'''      std::fill(PP[m].begin(), PP[m].begin() + std::min(smin,S+1), 0);
      std::fill(NN[m].begin(), NN[m].begin() + std::min(smin,S+1), 0);
      for (int s = smin; s <= S; ++s) {''')
    return replace_once(source, "    N.swap(NN);", "    N.swap(NN);\n    save(cutList.size()-1);")


def main():
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("output", type=Path)
    input_source = parser.add_mutually_exclusive_group()
    input_source.add_argument("--trace-dir", type=Path)
    input_source.add_argument("--archive", type=Path, default=DEFAULT_ARCHIVE)
    parser.add_argument("--low", type=int, required=True)
    parser.add_argument("--high", type=int, required=True)
    parser.add_argument("--regime", choices=REGIMES, default="earlier")
    parser.add_argument("--level-cap", type=int, help="maximum eligible group label")
    states = parser.add_mutually_exclusive_group()
    states.add_argument("--anchors-through", type=int, help="emit six packed columns at each 16-stage boundary")
    states.add_argument("--states-through", type=int, help="emit the six packed columns of every stage")
    parser.add_argument("--widest", action="store_true", help="search more widths before choosing each row")
    parser.add_argument("--quartets", action="store_true",help="share the first charge in each four-score group")
    args = parser.parse_args()
    offset, bits, max_width, master_limit, default_cap = REGIMES[args.regime]
    level_cap = default_cap if args.level_cap is None else args.level_cap
    if not 4096 <= args.low < args.high <= master_limit or args.low % 4 or args.high % 4:
        parser.error("expected aligned scores within the selected master geometry")
    if not 128*bits <= level_cap <= 11012:
        parser.error("group label cap is outside the supported cut range")
    if args.anchors_through is not None and (args.regime == "earlier" or args.anchors_through < 0
                                             or args.anchors_through % 16):
        parser.error("expected a nonnegative aligned stage in an implicit regime")
    if args.states_through is not None and (args.regime == "earlier" or args.states_through < 0):
        parser.error("expected a nonnegative stage in an implicit regime")
    work = args.output.resolve()
    work.mkdir(parents=True)
    compiler = os.environ.get("CXX","c++")
    flags = ["-std=c++20","-O3","-fsanitize=signed-integer-overflow",
             "-fno-sanitize-recover=signed-integer-overflow"]
    finite = work / "numerical-verification" / "finite"
    source = finite / "shared.cpp"
    if args.trace_dir is not None:
        shutil.copytree(args.trace_dir / "numerical-verification" / "finite",finite)
        shutil.copy2(args.trace_dir / "wheel2310.bin",work)
    else:
        subprocess.run(["tar","-xf",str(args.archive.resolve()),"-C",str(work),
                        "numerical-verification/finite"],check=True)
        with (ROOT / "joint-half.patch").open("rb") as patch:
            subprocess.run(["patch","-s","-F","0","shared.cpp"],cwd=finite,stdin=patch,check=True)
        wheel_builder = work / "wheel_corners"
        subprocess.run([compiler,*flags,str(finite / "wheel_corners.cpp"),"-o",str(wheel_builder)],check=True)
        wheel = work / "wheel2310.bin"
        subprocess.run([str(wheel_builder),"2310",str(wheel)],check=True)
        subprocess.run([sys.executable,str(finite / "geometry.py"),str(wheel)],check=True)
    enriched = instrument(source.read_text(),args.widest,args.quartets,level_cap)
    if args.anchors_through is not None:
        enriched = capture_anchors(enriched,args.anchors_through)
    if args.states_through is not None:
        enriched = capture_anchors(enriched,args.states_through,stride=1,filename="joint-states.bin")
    source.write_text(enriched)
    write_bank(work / "refined-low-bank.txt",bits)
    program = work / "refined-rows"
    subprocess.run([compiler,*flags,str(source),"-o",str(program)],
                   cwd=work,check=True)
    subprocess.run([str(program),"--"+args.regime,str(args.low),str(args.high),str(offset),
                    str(bits),str(max_width)],
                   cwd=work,check=True)
    if args.anchors_through is not None:
        expected = (args.anchors_through//16+1)*6*7660*8
        if (work / "joint-anchors.bin").stat().st_size != expected:
            raise ValueError("the selected regime did not reach the requested anchor")
    if args.states_through is not None:
        expected = (args.states_through+1)*6*7660*8
        if (work / "joint-states.bin").stat().st_size != expected:
            raise ValueError("the selected regime did not reach the requested stage")


if __name__ == "__main__":
    main()
