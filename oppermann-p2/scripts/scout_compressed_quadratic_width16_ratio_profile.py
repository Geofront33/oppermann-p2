#!/usr/bin/env python3
"""Measure strictly winning proportional children in selected native width-16 offers."""

import argparse
from pathlib import Path
import os
import subprocess
from tempfile import TemporaryDirectory

from check_compressed_quadratic_choices import instrument, substitute


PROFILE = r"""
    int eligible = 0, wins = 0, keys = 0, runs = 0, addresses = 0, addressRuns = 0;
    int firstRatio = S+1, lastRatio = -1;
    i128 largestLoss = 0;
    std::array<std::vector<bool>, 7> chosen;
    for (auto &cells : chosen)
      cells.resize(S+1);
    if (stage > 0) {
      for (int m=0;m<channels;++m) {
        for (int s=(m+1)*v;s<=S;++s) {
          for (bool up : {true,false}) {
            const int code = (offerChoices[s]>>(4*(2*m+!up)))&15;
            if (code<3 || code>7)
              continue;
            for (int j=1;j<=code-2;++j) {
              if (up==bool(j%2) || m+j<channels)
                continue;
              const int k=s+j*v, a=Y+1-k-(channels-1)*D;
              if (a<=0)
                continue;
              ++eligible;
              const int target=Y+1-k-(m+j)*D;
              const i128 shifted=i128(positive[1][k])+signedProduct(target-a,oldP[k],oldN[k]);
              const i128 full=i128(previousWeight)*baseP[k]+signedProduct(target-previousWeight,oldP[k],oldN[k]);
              const i128 raw=ceilProportion(i128(target)*positive[1][k],a);
              const i128 loss=std::min(shifted,full)-raw;
              if (loss<=0)
                continue;
              ++wins;
              chosen[m+j][k]=true;
              largestLoss=std::max(largestLoss,loss);
              firstRatio=std::min(firstRatio,k);
              lastRatio=std::max(lastRatio,k);
            }
          }
        }
      }
    }
    bool previousAddress=false;
    for (int s=0;s<=S;++s) {
      bool used=false;
      for (int m=2;m<=6;++m) {
        if (!chosen[m][s])
          continue;
        ++keys;
        runs+=s==0 || !chosen[m][s-1];
        used=true;
      }
      addresses+=used;
      addressRuns+=used && !previousAddress;
      previousAddress=used;
    }
    std::cout << stage+1 << '\t' << v << '\t' << eligible << '\t' << wins << '\t'
              << keys << '\t' << runs << '\t' << addresses << '\t' << addressRuns << '\t'
              << firstRatio << '\t' << lastRatio << '\t' << decimal(largestLoss) << '\n';
"""


def wide_ratio_source(text):
    helper = """i128 ceilProportion(i128 x, i64 d) {
  return x < 0 ? x / d : (x + d - 1) / d;
}

"""
    text = substitute(text, "i64 word(i128 value)", helper + "i64 word(i128 value)")
    text = substitute(text, "ceildiv(i128(target) * positive.back()[s], a)",
                      "ceilProportion(i128(target) * positive.back()[s], a)")
    chord = "ceildiv(i128(previousWeight - target) * positive.back()[s]"
    if chord in text:
        text = substitute(text, chord, chord.replace("ceildiv(", "ceilProportion("))
    return text


def run(source, headers, hard_bank, output):
    decimal = """std::string decimal(i128 nonnegative) {
  std::string digits;
  do {
    digits.push_back(char('0'+nonnegative%10));
    nonnegative/=10;
  } while (nonnegative!=0);
  std::reverse(digits.begin(),digits.end());
  return digits;
}

"""
    text = instrument(wide_ratio_source(source.read_text()), 0)
    text = substitute(text, "struct Row {", decimal + "struct Row {")
    text = substitute(text, "    positive.swap(nextPositive);",
                      PROFILE + "    positive.swap(nextPositive);")
    text = substitute(text, '    throw std::logic_error("incorrect final stage");',
                      '    throw std::logic_error("incorrect final stage");\n  std::exit(0);')
    with TemporaryDirectory(prefix="oppermann-ratio-profile-") as tmp:
        work = Path(tmp)
        translation = work / "terminal.cpp"
        translation.write_text(text)
        executable = work / "terminal"
        subprocess.run([os.environ.get("CXX","c++"), "-std=c++20", "-O3", "-I", headers,
                        "-fsanitize=signed-integer-overflow", "-fno-sanitize-recover=signed-integer-overflow",
                        translation, "-o", executable], check=True)
        (work / "lean-hard.bin").symlink_to(hard_bank.resolve())
        report = subprocess.check_output([executable], cwd=work, text=True)
    rows = [line for line in report.splitlines() if line.count("\t") == 10]
    values = [tuple(map(int,line.split("\t"))) for line in rows]
    if len(values)!=412 or any(row[0]!=i for i,row in enumerate(values,1)):
        raise ValueError("incomplete or misaligned native profile")
    output.parent.mkdir(parents=True,exist_ok=True)
    fields = ("stage", "score", "eligible", "wins", "keys", "runs", "addresses", "address_runs",
              "first_address", "last_address", "max_raw_loss")
    output.write_text("\t".join(fields)+"\n"+"\n".join(rows)+"\n")
    live = [row for row in values if row[3]]
    print(f"{len(live)}/{len(values)} stages have winning proportional children")
    print(f"{sum(r[3] for r in values)} strict wins in {sum(r[2] for r in values)} eligible terms")
    print(f"{sum(r[4] for r in values)} distinct stage/channel/address keys in {sum(r[5] for r in values)} runs")
    print(f"{sum(r[6] for r in values)} distinct stage/address pairs in {sum(r[7] for r in values)} runs")
    print(f"maximum stage key count {max((r[4],r[0],r[1]) for r in values)}")
    print(f"maximum raw loss {max((r[10],r[0],r[1]) for r in values)}")


def main():
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("source", type=Path)
    parser.add_argument("headers", type=Path)
    parser.add_argument("hard_bank", type=Path)
    parser.add_argument("output", type=Path)
    args = parser.parse_args()
    run(args.source,args.headers,args.hard_bank,args.output)


if __name__ == "__main__":
    main()
