#!/usr/bin/env python3
"""Measure propagation of right-address fill losses on stages 2209–2212."""

import argparse
import json
import os
from pathlib import Path
import struct
import subprocess
import tempfile

from scout_quadratic_phase_merge import prepare, substitute
from scout_quadratic_rebate800_endpoints import ARCHIVE, heads, tails


def run(source, bank, archive, profiles):
    raw = json.loads((archive / 'endpoint-closure-addresses.json').read_text())
    watched = range(2209, 2213)
    protect = {}
    needed = set()
    for j in reversed(watched):
        level, group, _, _, _ = raw[j]
        needed |= {s for demands in tails(archive, level, 0).values() for s in demands}
        protect[j-1] = {s+d*level for s in needed for d in range(max(2, group)+1) if s+d*level<34048}
        needed = protect[j-1].copy()

    head_levels = [k for k, in struct.iter_unpack('<H',(archive / 'head-levels.bin').read_bytes())]
    envelopes = (archive / 'head-envelopes.bin').read_bytes()

    code = prepare(source, [2, 3], 31296)
    code = substitute(code,'int lastSlack = 7440, strideSlack = 128;',
                      'int lastSlack = 7440, strideSlack = 128;\nint rebasing = 1; bool preserveTail = false;')
    code = substitute(code,'  ++stage;',r'''  ++stage;
        if (2209<=stage && stage<=2212) {
          std::cout.write(reinterpret_cast<const char*>(avoidPositive.data()),(S+1)*sizeof(i64));
          std::cout.write(reinterpret_cast<const char*>(positive[0].data()),(S+1)*sizeof(i64));
          if (stage==2212) std::exit(0);
        }
        if (rebasing>1 && 2208<=stage && stage<2212) {
          std::vector<bool> keep(S+1,false);
          if (preserveTail) {
            std::ifstream addresses("protect-"+std::to_string(stage)+".txt");
            for (int s; addresses>>s;) keep.at(s)=true;
          }
          for (int s=0;s<=S;++s) {
            if (keep[s]) continue;
            const int t = std::min(S, ((s+rebasing-1)/rebasing)*rebasing), move=t-s;
            if (!move) continue;
            avoidPositive[s]=avoidPositive[t];
            avoidNegative[s]=avoidNegative[t];
            for (int m=0;m<channels;++m) {
              positive[m][s]=word(i128(positive[m][t])+i128(move)*avoidPositive[t]);
              negative[m][s]=word(i128(negative[m][t])+i128(move)*avoidNegative[t]);
            }
          }
        }''')
    code = substitute(code,'  allRows = std::stoi(argv[1]) != 0;',
                      '  if (const char* step=std::getenv("OPP_FILL_STRIDE")) rebasing=std::stoi(step);\n  preserveTail=std::getenv("OPP_FILL_PRESERVE")!=nullptr;\n  allRows = std::stoi(argv[1]) != 0;')

    with tempfile.TemporaryDirectory(prefix='opp-anchor-fill-') as d:
        work = Path(d)
        (work/'terminal.cpp').write_text(code)
        header = (source.parent/'terminal_sieve.hpp').read_text()
        (work/'terminal_sieve.hpp').write_text(substitute(header,'constexpr int D = -944;','constexpr int D = -800;'))
        (work/'lean-hard.bin').symlink_to(bank)
        for j, addresses in protect.items():
            (work/f'protect-{j}.txt').write_text(' '.join(map(str,sorted(addresses))))
        subprocess.run(['c++','-std=c++20','-O3','-fsanitize=signed-integer-overflow','-fno-sanitize-recover=signed-integer-overflow',
                        '-I',str(source.parent),work/'terminal.cpp','-o',work/'terminal'],check=True)
        for stride, preserve in profiles:
            env = dict(os.environ,OPP_FILL_STRIDE=str(stride))
            if preserve:
                env['OPP_FILL_PRESERVE'] = '1'
            else:
                env.pop('OPP_FILL_PRESERVE', None)
            proc=subprocess.run([work/'terminal','0','7440','128','0','1600','1','2816','4','3200','4','6400','8'],
                                cwd=work,env=env,stdout=subprocess.PIPE,check=True)
            if len(proc.stdout) != len(watched) * 2 * 34048 * 8:
                raise ValueError('incomplete native price output')
            print('lattice', stride, 'protected tail', preserve, flush=True)
            for i,j in enumerate(watched):
                begin = i*2*34048*8
                hp = struct.unpack_from('<34048q',proc.stdout,begin)
                mark = struct.unpack_from('<34048q',proc.stdout,begin+34048*8)
                level, _, _, _, _ = raw[j]
                head,_=heads(level,head_levels,envelopes)
                tail=tails(archive,level,0)
                tail_bad=0
                tail_max=0
                for demands in tail.values():
                    for s, qs in demands.items():
                        for width, cap in qs:
                            loss=mark[s]+width*hp[s]-cap
                            tail_bad+=loss>0
                            tail_max=max(tail_max,loss)
                head_bad=0
                head_max=0
                for width, demands in head.items():
                    for s,cap in demands.items():
                        if mark[s] + width * hp[s] <= cap:
                            continue
                        excess=min(mark[t]+(width+t-s)*hp[t]-cap for t in range(s,min(s+512,34047)+1))
                        head_bad+=excess>0
                        head_max=max(head_max,excess)
                print(j,'head failures',head_bad,'max',head_max,'tail failures',tail_bad,'max',tail_max,flush=True)

def main():
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("source", type=Path, help="terminal.cpp before the compressed head patch")
    parser.add_argument("hard_bank", type=Path)
    parser.add_argument("--archive", type=Path, default=ARCHIVE)
    parser.add_argument("--baseline", action="store_true", help="only verify the exact replay")
    args = parser.parse_args()
    profiles = [(1, False)]
    if not args.baseline:
        profiles += [(2, False), (4, False), (2, True), (4, True), (8, True)]
    run(args.source.resolve(), args.hard_bank.resolve(), args.archive.resolve(), profiles)


if __name__ == "__main__":
    main()
