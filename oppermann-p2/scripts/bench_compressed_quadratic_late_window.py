#!/usr/bin/env python3
"""Generate a conditional Lean replay benchmark from native recorded checkpoints."""

import argparse
from itertools import groupby
from pathlib import Path
from struct import pack

from gen_compressed_quadratic_local_windows import TERMINAL_STOP, local_routes
from gen_compressed_quadratic_unit_batch import program
from scout_compressed_quadratic_stage_routes import route_inputs, unpack_checkpoint


def compact(path, rows, first, size, score):
    def word(column,value,address):
        if column >= 2 and address < (column//2)*score:
            return 0
        return (-value if column == 1 else value) % 2**64

    adjusted = [tuple(word(c,value,address) for c,value in enumerate(rows[address]))
                for address in range(first,first+size)]
    path.write_bytes(b''.join(pack(f'<{size}Q',*column) for column in zip(*adjusted)))


def routes_at(previous, latest, bank, first, stop):
    _, saved, choices, level, score, size, hits, coefficients, evaluate = route_inputs(bank,previous,latest)
    routes = []
    for m in range(4):
        for up in (True,False):
            slot = 2+2*m+(not up)
            start = max(first,(m+1)*score)
            selected = []
            for s in range(start,stop):
                code = (choices[s]>>(4*(slot-2)))%16
                value = saved[s][slot]
                if evaluate(s,m,up,code,False) != value:
                    raise ValueError(f'native offer mismatch at score {score}, channel {m}, address {s}')
                corner = code > 7 or evaluate(s,m,up,code,True) != value
                selected.append(('corner',code,value,s) if corner else ('column',code))
            pieces = []
            for choice, entries in groupby(selected):
                end = start+sum(1 for _ in entries)
                pieces.append((start,end,choice))
                start = end
            routes.append(dict(channel=m,upper=up,pieces=pieces))
    return dict(previous_level=level,score=score,size=size,occupancy=hits,coefficients=coefficients), routes


def benchmark(native, hard_bank, output, stage, last, first, size):
    if not 0 <= first < first+size <= TERMINAL_STOP or not 0 < stage < last <= 3360:
        raise ValueError('invalid stage or address interval')
    indices = list(range(stage,last+1))
    groups = {i:tuple(map(int,(native/str(i)/'group.txt').read_text().splitlines()[0].split()))
              for i in indices}
    lengths = {last:size}
    for i in reversed(indices[1:]):
        score,group_size,_ = groups[i]
        lengths[i-1] = min(TERMINAL_STOP-first,lengths[i]+max(2,group_size)*score)
    output.mkdir(parents=True,exist_ok=True)
    lean = output/'lean'
    lean.mkdir(exist_ok=True)
    compact(output/'anchor.bin',unpack_checkpoint(native/str(stage)/'checkpoint.bin'),first,lengths[stage],groups[stage][0])
    compact(output/'endpoint.bin',unpack_checkpoint(native/str(last)/'checkpoint.bin'),first,size,groups[last][0])
    lines = [
        'import OppermannP2.HalfTerminalQuadraticPackedUnitWindowPlan',
        'import OppermannP2.HalfTerminalQuadraticPackedUnitSpread', '',
        'namespace OppermannP2.HalfTerminalQuadratic.PackedUnitReplay.LateWindowBenchmark', '',
        'open LegendreP2 LegendreP2.FiniteSieve PackedUnitTileConstruct PackedUnitCompactWords',
        'open PackedUnitSuffixSound (readSuffix)',
        'open CompressedSchedule (level priorAt markedAt weight)', '',
        'set_option Elab.async false', 'set_option maxHeartbeats 0',
        'set_option maxRecDepth 55000', 'set_option exponentiation.threshold 30000000',
        'noncomputable section', '',
    ]
    plans = []
    for i in indices[1:]:
        meta,routes = routes_at(native/str(i-1),native/str(i),hard_bank,first,first+lengths[i])
        meta.update(nominal=i-1,previous_index=i-1)
        route_count = sum(len(route['pieces']) for route in routes)
        corners = sum(piece[2][0]=='corner' for route in routes for piece in route['pieces'])
        print(i,meta['score'],lengths[i],route_count,corners)
        routes = local_routes(routes,first,first+lengths[i],meta['score'])
        lines.extend(program(meta,routes,canonical=True)[:-3])
        plans.append(f'⟨{i-1},routes{meta["score"]}⟩')
    lines.append(f'private def plan : List PlannedStage := [{",".join(plans)}]')
    for name, count in (('anchor',lengths[stage]),('endpoint',size)):
        columns = []
        for c in range(10):
            column = f'{name}{c}'
            lines.append(f'private def {column} := PackedUnitSpread.expand {str(c>=2).lower()} {count}')
            lines.append(f'  (unitCompactWindowColumn% "{name}.bin" {count} {c})')
            columns.append(column)
        pairs = ','.join(f'⟨{l},{r}⟩' for l,r in zip(columns[::2],columns[1::2]))
        lines.append(f'def {name} : PackedStage := ⟨{pairs}⟩')
    lines.extend([
        f'theorem checked : runWindows {first} {size} anchor (programs {stage} plan)=some endpoint :=',
        '  checkPackedUnit% "native late-window candidates" (some endpoint)', '',
        f'private theorem valid : planned {stage} plan := by',
        '  exact ⟨'+''.join('by decide,by decide,by decide +kernel,by decide,rfl,' for _ in indices[1:])+'trivial⟩', '',
        'theorem conditional_sound {n A lo hi : ℕ} {old : TerminalWords}',
        f'    (prior : old.Sound Grid.Q n A lo (level {stage}) false (priorAt 0) (markedAt {stage}) weight)',
        f'    (anchorMatches : old.SameWindow (readSuffix {first} anchor) {first} {first+lengths[stage]})',
        '    (large : 2^60 ≤ n) (fits : lo ≤ 33536) (band : InFiniteScore lo hi n)',
        '    (scope : hi ≤ 31552) (side : A=n^2 ∨ A=n*(n+1)) :',
        f'    ∃ state : TerminalWords,state.Sound Grid.Q n A lo (level {last}) false (priorAt 0) (markedAt {last}) weight ∧',
        f'      state.SameWindow (readSuffix {first} endpoint) {first} {first+size} :=',
        '  runWindows_sound (by decide) (by decide) valid checked prior anchorMatches large fits band scope side', '',
        '#print axioms conditional_sound', '', 'end',
        'end OppermannP2.HalfTerminalQuadratic.PackedUnitReplay.LateWindowBenchmark', '',
    ])
    (lean/'LateWindow.lean').write_text('\n'.join(lines))
    print('window lengths',*(lengths[i] for i in indices))


if __name__ == '__main__':
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument('native',type=Path)
    parser.add_argument('hard_bank',type=Path)
    parser.add_argument('output',type=Path)
    parser.add_argument('--stages',nargs=2,type=int,required=True)
    parser.add_argument('--window',nargs=2,type=int,required=True)
    args = parser.parse_args()
    benchmark(args.native,args.hard_bank,args.output,*args.stages,*args.window)
