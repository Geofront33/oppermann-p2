#!/usr/bin/env python3
"""Extract and compare real head and tail read caps over several rebate-800 stages."""

import argparse
from collections import defaultdict
import gzip
import os
from pathlib import Path
from struct import iter_unpack, pack, unpack_from
import subprocess
from tempfile import TemporaryDirectory
from time import perf_counter

from check_compressed_quadratic_choices import substitute
from gen_joint_implicit_centered import centered_term
from scout_quadratic_phase_merge import prepare


SLOTS = 34048
HEAD = 6593


def unified_tail_loss(archive, fees):
    wide = list(iter_unpack('<QI', (archive/'tail-4.bin').read_bytes()))
    unit = list(iter_unpack('<QI', (archive/'tail-1.bin').read_bytes()))
    results = []
    for row in [416,543]:
        trim = 31169 + row-416-400
        start = 543-row
        last_head = unpack_from('<Q', fees, 8*((row+1)*HEAD-1))[0]
        def fee(raw): return (raw+trim-1)//trim
        old = [last_head]+[fee(raw) for raw,_ in unit[start:]]+[0]
        new = [last_head]+[fee(wide[j-131][0] if j>=131 else unit[j][0]) for j in range(start,len(unit))]+[0]
        cost = lambda entries: sum(centered_term(k, a, b) for k,(a,b) in enumerate(zip(entries,entries[1:]),8192))
        results.append((31168+row-416,cost(new)-cost(old)))
    return results


def requests(archive, fees, lo_stage, hi_stage):
    heads = [word for word, in iter_unpack('<H',(archive/'head-levels.bin').read_bytes())]
    reads = {stage:defaultdict(dict) for stage in range(lo_stage,hi_stage+1)}
    counts = {stage:[0,0] for stage in reads}
    def store(stage, address, span, cap, head):
        row = reads[stage][address]
        row[span] = min(row.get(span,cap),cap)
        counts[stage][0 if head else 1] += 1
    for stage in reads:
        level = 6401+8*(stage-2112)
        for column, value in enumerate(heads):
            if value!=level:
                continue
            score = 1600+column
            for row in range(544):
                lo = 29504+4*row if row<416 else 31168+row-416
                width = 4 if row<416 else 1
                fee = unpack_from('<Q',fees,8*(row*HEAD+column))[0]
                store(stage,33536-lo+score+1,width,fee*(lo+width-400),True)
    for width, first in [(1,10435),(4,10566)]:
        tail = iter_unpack('<QI',(archive/f'tail-{width}.bin').read_bytes())
        for base,(cap,code) in enumerate(tail,first):
            level, offset = code>>10, code&1023
            stage = 2112+(level-6401)//8
            if stage in reads:
                store(stage,base+offset,width+offset,cap,False)
    return reads,counts


def capture(source, bank, work, first, stop, complete=False):
    code = prepare(source,[2,3],31296)
    extra = '''
      observed.write(reinterpret_cast<const char*>(avoidNegative.data()),(S+1)*sizeof(i64));
      observed.write(reinterpret_cast<const char*>(negative[0].data()),(S+1)*sizeof(i64));
      for (int m=1;m<channels;++m) {
        observed.write(reinterpret_cast<const char*>(positive[m].data()),(S+1)*sizeof(i64));
        observed.write(reinterpret_cast<const char*>(negative[m].data()),(S+1)*sizeof(i64));
      }''' if complete else ''
    code = substitute(code,'    ++stage;',f'''    ++stage;
    if ({first}<=stage && stage<={stop}) {{
      std::ofstream observed("snapshot-"+std::to_string(stage)+".bin",std::ios::binary);
      observed.write(reinterpret_cast<const char*>(avoidPositive.data()),(S+1)*sizeof(i64));
      observed.write(reinterpret_cast<const char*>(positive[0].data()),(S+1)*sizeof(i64));{extra}
      observed.close();
      if (!observed) throw std::runtime_error("incomplete production snapshot");
      if (stage=={stop}) std::exit(0);
    }}''')
    path = work/'terminal.cpp'
    path.write_text(code)
    header = (source.parent/'terminal_sieve.hpp').read_text()
    (work/'terminal_sieve.hpp').write_text(substitute(header,'constexpr int D = -944;','constexpr int D = -800;'))
    (work/'lean-hard.bin').symlink_to(bank.resolve())
    subprocess.run([os.environ.get('CXX','c++'),'-std=c++20','-O3','-I',str(source.parent.resolve()),
                    '-fsanitize=signed-integer-overflow','-fno-sanitize-recover=signed-integer-overflow',
                    path,'-o',work/'terminal'],check=True)
    start = perf_counter()
    subprocess.run([work/'terminal','0','7440','128','0','1600','1','2816','4','3200','4','6400','8'],cwd=work,check=True)
    print(f'Native materialization through stage {stop}: {perf_counter()-start:.2f}s',flush=True)


def extract(output, work, reads, counts):
    from hashlib import sha256
    output.mkdir(parents=True,exist_ok=True)
    for stage, addresses in reads.items():
        data = (work/f'snapshot-{stage}.bin').read_bytes()
        if len(data)!=SLOTS*16:
            raise ValueError('wrong production stage length')
        table = bytearray()
        caps = bytearray()
        minimum = None
        for addr, requested in sorted(addresses.items()):
            hard = unpack_from('<q',data,8*addr)[0]
            mark = unpack_from('<q',data,8*(SLOTS+addr))[0]
            constraints = [(span,requested[span]) for span in sorted(requested)]
            debit = min(cap-(span-1)*hard for span,cap in constraints)
            margin = debit-(mark+hard)
            if margin<0:
                raise ValueError(f'stage {stage} addr {addr} missed its shared read cap by {-margin}')
            minimum = margin if minimum is None else min(minimum,margin)
            table.extend(pack('<Hqqq',addr,hard,mark,debit))
            for span, cap in constraints:
                caps.extend(pack('<HBQ',addr,span,cap))
        (output/f'stage-{stage}-words.bin').write_bytes(table)
        (output/f'stage-{stage}-caps.bin').write_bytes(caps)
        print(stage,'head reads',counts[stage][0],'tail span reads',counts[stage][1],
              'absolute slots',len(addresses),'separate caps',len(caps)//11,'minimum',minimum,
              'snapshot SHA',sha256(data).hexdigest(),flush=True)


def main():
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument('source',type=Path)
    parser.add_argument('bank',type=Path)
    parser.add_argument('archive',type=Path)
    parser.add_argument('output',type=Path)
    parser.add_argument('--stages',nargs=2,type=int,default=(2209,2212))
    args = parser.parse_args()
    if not 2113 <= args.stages[0] <= args.stages[1] <= 2336 or args.stages[1]-args.stages[0]>=16:
        parser.error('request at most sixteen production stages of the width-eight phase')
    fees = gzip.decompress((args.archive/'head-fees.bin.gz').read_bytes())
    print('extra centered debit using width-four tail caps for unit rows:',unified_tail_loss(args.archive,fees),flush=True)
    reads,counts = requests(args.archive,fees,*args.stages)
    with TemporaryDirectory(prefix='oppermann-rebate800-read-snapshots-') as temp:
        work = Path(temp)
        capture(args.source,args.bank,work,*args.stages)
        extract(args.output,work,reads,counts)


if __name__ == '__main__':
    main()
