"""Materialize a contiguous variable-cutoff D9 batch and optionally replay it in Lean."""

import argparse
import json
import re
from pathlib import Path
import shutil
import subprocess
import sys
import time

from generate_d9_variable_cell import MODULES, NAMESPACE, generate, write


PROJECT = Path(__file__).resolve().parent
SOURCES = Path(*MODULES.split('.'))
BUILD = Path('.lake/build/lib/lean')


def batch_rows(proposals, first, until):
    rows = []
    a = first
    while a < until:
        proposal = proposals/str(a)
        meta = json.loads((proposal/'summary.json').read_text())
        upper = meta['J']
        if meta['a'] != a or not a < upper <= until or meta['margin'] <= 0:
            raise ValueError(f'invalid batch row starting at {a}')
        if rows and rows[-1][1]['upper']+1 != meta['lower']:
            raise ValueError(f'nonadjacent integer endpoints at {a}')
        rows.append((proposal,meta))
        a = upper
    return rows


def band_source(rows):
    first, last = rows[0][1], rows[-1][1]
    name = f"Height{first['a']}Through{last['J']}"
    namespace = f'{NAMESPACE}.{name}'
    text = f"""namespace {namespace}

open LegendreP2.DyadicPrimeMass (Theta4)
open ExplicitPrimeEstimates (ThetaRoot)
open AdaptiveD9SharpMass (StrongTheta)

set_option exponentiation.threshold 10000

theorem holdsAt_height (theta : Theta4) (root : ThetaRoot) (strong : StrongTheta) {{n : ℕ}}
    (lo : 2^{first['a']} ≤ (n^2+2*n)^4) (hi : (n^2+2*n)^4 < 2^{last['J']}) : HoldsAt n := by
"""
    lower = 'lo'
    for _, row in rows[:-1]:
        a,j = row['a'],row['J']
        text += f"""  by_cases top{a} : (n^2+2*n)^4 < 2^{j}
  · exact Cell{a}.verified theta root strong {lower} top{a}
  have lo{j} : 2^{j} ≤ (n^2+2*n)^4 := le_of_not_gt top{a}
"""
        lower = f'lo{j}'
    text += f"""  exact Cell{last['a']}.verified theta root strong {lower} hi

def lower : ℕ := Cell{first['a']}.lower
def upper : ℕ := Cell{last['a']}.upper

open AdaptiveD9HeightBand (height)

private theorem endpoints :
    height (lower-1) < 2^{first['a']} ∧ 2^{first['a']} ≤ height lower ∧
    height upper < 2^{last['J']} ∧ 2^{last['J']} ≤ height (upper+1) := by decide +kernel

theorem height_iff (n : ℕ) :
    (2^{first['a']} ≤ (n^2+2*n)^4 ∧ (n^2+2*n)^4 < 2^{last['J']}) ↔ lower ≤ n ∧ n ≤ upper :=
  AdaptiveD9HeightBand.height_iff endpoints n

#print axioms holdsAt_height

end {namespace}
"""
    return name, text


def materialize(rows, pair_stride):
    sources = PROJECT/SOURCES
    sources.mkdir(parents=True,exist_ok=True)
    names = []
    for proposal,meta in rows:
        a = meta['a']
        rel = Path('data')/'variable-d9'/str(a)
        dest = PROJECT/rel
        dest.mkdir(parents=True,exist_ok=True)
        for filename in ('markers.tsv','pairs.tsv'):
            candidate = (proposal/filename).read_bytes()
            path = dest/filename
            if path.is_file() and path.read_bytes() != candidate:
                raise ValueError(f'existing proposal differs at {path}')
            if not path.is_file():
                path.write_bytes(candidate)
        generate(proposal,sources,rel.as_posix(),8,pair_stride)
        cell = f'Cell{a}'
        names += [cell+'Data',cell+'Markers']
        for kind,count in (('Choice',meta['analytic_pairs']),('Credit',meta['pairs'])):
            names.extend(f'{cell}{kind}{i}' for i in range(0,count,pair_stride))
        names.append(cell)
    name,text = band_source(rows)
    write(sources,name,[f"{MODULES}.Cell{meta['a']}" for _,meta in rows] +
          ['OppermannP2.Analytic.AdaptiveD9HeightBand'],text)
    names.append(name)
    return names


def replay(names, lake):
    sibling = PROJECT.parent/'legendre-p2'/'lean'/BUILD
    command = 'export LEAN_PATH="$1:$LEAN_PATH"; shift; exec lean -j1 -M10000 "$@"'
    for name in names:
        source = SOURCES/f'{name}.lean'
        output = BUILD/SOURCES/f'{name}.olean'
        if (PROJECT/output).is_file() and (PROJECT/output).stat().st_mtime > (PROJECT/source).stat().st_mtime:
            continue
        (PROJECT/output).parent.mkdir(parents=True,exist_ok=True)
        print(f'Checking {name}',flush=True)
        args = [lake,'env','sh','-c',command,'lean',str(sibling),'-o',str(output),str(source)]
        deadline = time.monotonic()+300
        while True:
            result = subprocess.run(args,cwd=PROJECT,stdout=subprocess.PIPE,stderr=subprocess.STDOUT,text=True)
            print(result.stdout,end='',flush=True)
            if result.returncode == 0:
                break
            missing = re.search(r"object file '([^']+)' of module .* does not exist",result.stdout)
            if missing is None or time.monotonic() >= deadline:
                raise subprocess.CalledProcessError(result.returncode,args)
            path = Path(missing[1])
            print(f'Waiting for rebuilt import {path.name}',file=sys.stderr,flush=True)
            while not path.is_file() and time.monotonic() < deadline:
                time.sleep(2)


if __name__ == '__main__':
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument('proposals',type=Path)
    parser.add_argument('--first',type=int,required=True)
    parser.add_argument('--until',type=int,required=True,help='Exclusive upper height')
    parser.add_argument('--pair-stride',type=int,default=96)
    parser.add_argument('--lean',action='store_true')
    parser.add_argument('--lake',default=shutil.which('lake') or str(Path.home()/'.elan/bin/lake'))
    args = parser.parse_args()
    if args.first >= args.until or args.pair_stride < 1:
        parser.error('a nonempty height band and positive pair stride are required')
    names = materialize(batch_rows(args.proposals,args.first,args.until),args.pair_stride)
    if args.lean:
        replay(names,args.lake)
