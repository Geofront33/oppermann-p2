#!/usr/bin/env python3
"""Capture a range of ordinary cubic affine states and their minimizing recipes."""

import argparse
import json
import os
from pathlib import Path
import subprocess
from tempfile import TemporaryDirectory

from scout_quadratic_affine_paths import CUBIC_PROFILE, NATIVE_INPUTS, profile, rebate800_header, score_windows, substitute
from scout_quadratic_rebate800_branch_runs import instrument
from scout_quadratic_row_path import ARCHIVED_PROFILE


def capture(first, last, destination, ordinary_groups=False):
    source = NATIVE_INPUTS/'terminal.cpp'
    cpp = score_windows(instrument(source,True),14928)
    cpp = substitute(cpp, '      upperCounts.report(v,m,true);\n      lowerCounts.report(v,m,false);',
                     f'''      if ({first} <= stage+1 && stage+1 <= {last}) {{
        upperCounts.report(v,m,true);
        lowerCounts.report(v,m,false);
      }}''')
    cpp = substitute(cpp, '    ++stage;', f'''    ++stage;
    if ({first} <= stage && stage <= {last}) {{
      std::ofstream output("state"+std::to_string(stage)+"-native.bin",std::ios::binary);
      const auto write = [&](i64 x) {{
        output.write(reinterpret_cast<const char*>(&x),sizeof(x));
      }};
      for (int s = 0; s <= S; ++s) {{
        write(avoidPositive[s]);
        write(avoidNegative[s]);
        for (int m = 0; m < 4; ++m) {{
          write(positive[m][s]);
          write(negative[m][s]);
        }}
      }}
      output.close();
      if (!output) throw std::logic_error("could not record ordinary checkpoint");
      std::cerr << "checkpoint " << stage << ' ' << v << '\\n';
      if (stage == {last}) std::exit(0);
    }}''')
    with TemporaryDirectory(prefix='oppermann-affine-stages-') as directory:
        work = Path(directory)
        native, executable = work/'terminal.cpp',work/'terminal'
        native.write_text(cpp)
        (work/'terminal_sieve.hpp').write_text(rebate800_header(source,not ordinary_groups))
        (work/'lean-hard.bin').symlink_to(NATIVE_INPUTS/'lean-hard.bin')
        subprocess.run([os.environ.get('CXX','c++'),'-std=c++20','-O3','-fsanitize=signed-integer-overflow',
                        '-fno-sanitize-recover=signed-integer-overflow','-I',source.parent,native,'-o',executable],
                       check=True)
        schedule = [*profile(ARCHIVED_PROFILE if ordinary_groups else CUBIC_PROFILE),(8192,8),(9680,32)]
        args = [str(value) for pair in schedule for value in pair]
        result = subprocess.run([executable,'0','7440','128','0',*args],cwd=work,text=True,capture_output=True)
        if result.returncode != 0:
            raise RuntimeError(result.stderr)
        diagnostics = result.stderr.splitlines()
        checkpoints = [tuple(map(int,line.split()[1:])) for line in diagnostics if line.startswith('checkpoint ')]
        if [stage for stage,_ in checkpoints] != list(range(first,last+1)):
            raise ValueError('incomplete checkpoints')
        plans = []
        for line in diagnostics:
            if not line.startswith('route '):
                continue
            v,m,up,*routes = map(int,line.split()[1:])
            runs = list(zip(routes[::2],routes[1::2],strict=True))
            stops = [(m+1)*v,*(stop for stop,_ in runs)]
            if stops[0] <= 34047 and (stops[-1] != 34048 or any(a >= b for a,b in zip(stops,stops[1:]))):
                raise ValueError(f'noncontiguous recipe at {(v,m,up)}')
            plans.append((v,m,up,runs))
        if len(plans) != 8*len(checkpoints):
            raise ValueError('incomplete recipes')
        destination.mkdir(parents=True,exist_ok=True)
        for stage,_ in checkpoints:
            name = f'state{stage}-native.bin'
            data = (work/name).read_bytes()
            if len(data) != 80*34048:
                raise ValueError(f'incomplete checkpoint {stage}')
            (destination/name).write_bytes(data)
        (destination/'branch-plan.json').write_text(json.dumps(dict(checkpoints=checkpoints,plans=plans))+'\n')
    print(checkpoints)


if __name__ == '__main__':
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument('first',type=int)
    parser.add_argument('last',type=int)
    parser.add_argument('output',type=Path)
    parser.add_argument('--ordinary-groups',action='store_true',help='retain the original 2336-stage prefix')
    args = parser.parse_args()
    count = 2686 if args.ordinary_groups else 2302
    if not 1 <= args.first <= args.last <= count:
        parser.error(f'stage range must be within 1–{count}')
    capture(args.first,args.last,args.output,args.ordinary_groups)
