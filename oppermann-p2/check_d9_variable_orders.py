"""Rebuild the variable-cutoff D9 Rosser order proposals."""

import argparse
from itertools import groupby
import os
from pathlib import Path
import subprocess
from tempfile import TemporaryDirectory

from check_dyadic_band import ARCHIVE, build_programs


PROJECT = Path(__file__).resolve().parent


def encode_lane(lane, score, direction):
    runs = []
    start = 0
    for letter, group in groupby(lane):
        tag = int(letter, 32)
        length = sum(1 for _ in group)
        if tag and not (tag <= 18 and (tag-1)*score <= start and tag % 2 == direction):
            raise ValueError(f'illegal order at score {score}, level {start}')
        runs.append(f'{length}:{tag}')
        start += length
    return ','.join(runs)


def orders(program, penalty, width, cutoff):
    output = subprocess.check_output([program, '--orders', str(penalty), str(width), str(cutoff)], text=True)
    header, *rows = output.splitlines()
    if header != f'orders\t{penalty}\t{width}\t{cutoff}' or len(rows) != cutoff:
        raise ValueError(f'unexpected order table for penalty {penalty}')
    result = []
    for score, row in enumerate(rows, 1):
        number, lower, upper = row.split('\t')
        if int(number) != score or len(lower) != width or len(upper) != width:
            raise ValueError(f'wrong order row dimensions at score {score}')
        result.append(f'{score}\t{encode_lane(lower, score, 0)}\t{encode_lane(upper, score, 1)}')
    return result


def write_bank(output, name, width, first, rows):
    path = output/f'{name}.tsv'
    path.write_text('\n'.join((f'orders\t{width}\t{first}\t{first+len(rows)-1}', *rows))+'\n')


def replay(output, marker_tail=None):
    output.mkdir(parents=True, exist_ok=True)
    with TemporaryDirectory(prefix='oppermann-d9-variable-orders-') as directory:
        work = Path(directory)
        source = build_programs(work, ARCHIVE, ())
        program = work/'dyadic_profile_pairs'
        subprocess.run([os.environ.get('CXX', 'c++'), '-O3', '-std=c++20',
                        '-fsanitize=signed-integer-overflow', '-fno-sanitize-recover=signed-integer-overflow',
                        '-I', source, PROJECT/'dyadic_profile_pairs.cpp', '-o', program], check=True)
        marker_rows = orders(program, 22, 1001, marker_tail or 215)
        write_bank(output, 'd9-variable-marker-orders', 1001, 1, marker_rows[:215])
        if marker_tail is not None:
            write_bank(output, f'd9-marker-orders-216-{marker_tail}', 1001, 216, marker_rows[215:])
        legacy = (PROJECT/'data'/'first-d9-analytic-orders.tsv').read_text().splitlines()[1:]
        for penalty in (0, 16):
            proposed = orders(program, penalty, 625, 280)
            expected = [line for line in legacy if line.startswith(f'{penalty}\t')]
            if [f'{penalty}\t{row}' for row in proposed[:248]] != expected:
                raise ValueError(f'legacy order prefix changed for penalty {penalty}')
            write_bank(output, f'd9-variable-pair-orders-{penalty}', 625, 249, proposed[248:])


def marker_lane(output, name, width, coefficient, kind, seed):
    words = ', '.join(f'row{z}' for z in range(190, 216))
    alternatives = ['    · exact replay_checked']
    for z in range(191, 216):
        alternatives.append(f'''    · exact advance_join {width} (mask {width}) {coefficient} {kind}
        0 190 {z-190} {seed} row190 row{z} replay_checked through{z}''')
    cases = '\n'.join(alternatives)
    text = f'''import OppermannP2.Analytic.VariableD9MarkerBanks.Basic

namespace OppermannP2.VariableD9MarkerBanks.{name}

open AdaptiveD9VariableOrders.Marker (mask)
open AdaptivePackedAdvance (advance_join)
open HalfTable.Packed (Rows)

set_option Elab.async false
set_option maxHeartbeats 0
set_option maxRecDepth 60000
set_option exponentiation.threshold 10000000

checkAdaptivePacked% {width}, 190, 8, (mask {width}), {coefficient}, {kind}, {seed}
checkD9Tail% {width}, 190, 215, 1, (mask {width}), {coefficient}, {kind}, row190

noncomputable def words (z : ℕ) : Rows := (#[{words}])[z-190]?.getD (0,0)

noncomputable def lane : Lane {width} {coefficient} {kind} {seed} where
  words := words
  checked := by
    intro z lo hi
    interval_cases z
{cases}

end OppermannP2.VariableD9MarkerBanks.{name}
'''
    (output/f'{name}.lean').write_text(text)


def marker_lanes(output):
    output.mkdir(parents=True, exist_ok=True)
    marker_lane(output, 'Error', 1001, 'errorCoefficients', 'errorKind', 'errorSeed')
    for slack in range(1, 16):
        marker_lane(output, f'Ordinary{slack:02}', 1001, 'ordinaryCoefficients', 'profileKind', f'(ordinarySeed {slack})')
    for width, slack in ((1001, 2), (509, 3)):
        marker_lane(output, f'Strong{slack:02}', width, 'strongCoefficients', 'profileKind', f'(strongSeed {width} {slack})')
    modules = ['Column', 'Error', *(f'Ordinary{k:02}' for k in range(1, 16)), 'Strong02', 'Strong03']
    imports = ''.join(f'import OppermannP2.Analytic.VariableD9MarkerBanks.{name}\n' for name in modules)
    alternatives = ''.join(f'    | ⟨{k-1},_⟩ => Ordinary{k:02}.lane\n' for k in range(1, 16))
    (output/'All.lean').write_text(f'''{imports}
namespace OppermannP2.VariableD9MarkerBanks

noncomputable def banks : Banks where
  error := Error.lane
  ordinary := fun k => match k with
{alternatives}    | ⟨k+15,fit⟩ => False.elim (by omega)
  fullTwo := Strong02.lane
  fullThree := Strong03.lane

end OppermannP2.VariableD9MarkerBanks
''')


def pair_lane(output, name, penalty, source, kind, seed, starter):
    words = ', '.join(f'row{z}' for z in range(252, 281, 4))
    alternatives = []
    for z in range(252, 281, 4):
        alternatives.append(f'''    · exact advance_join 625 (mask {penalty}) coefficient {kind}
        0 248 {z-248} {seed} {source}.row248 row{z} prefix_checked through{z}''')
    cases = '\n'.join(alternatives)
    text = f'''import OppermannP2.Analytic.WideD9PairBanks.Basic

namespace OppermannP2.WideD9PairBanks.{name}

open AdaptiveD9VariableOrders.Pair (mask)
open AdaptiveD9WidePairReplay (coefficient errorKind)
open AdaptivePackedAdvance (advance advance_join)
open HalfTable.Packed (Rows)

set_option Elab.async false
set_option maxHeartbeats 0
set_option maxRecDepth 60000
set_option exponentiation.threshold 10000000

private theorem prefix_checked : advance 625 (mask {penalty}) coefficient {kind} 0 248 {seed} =
    some {source}.row248 := {starter} {source}.through248

checkD9Tail% 625, 248, 280, 4, (mask {penalty}), coefficient, {kind}, {source}.row248

noncomputable def words (p : ℕ) : Rows := (#[{words}])[p-62]?.getD (0,0)

noncomputable def lane : Lane {penalty} {kind} {seed} where
  words := words
  checked := by
    intro p lo hi
    interval_cases p
{cases}

end OppermannP2.WideD9PairBanks.{name}
'''
    (output/f'{name}.lean').write_text(text)


def pair_lanes(output):
    output.mkdir(parents=True, exist_ok=True)
    for mode, penalty in (('Plain', 'false'), ('Penalty', 'true')):
        pair_lane(output, f'{mode}Error', penalty, f'AdaptivePairError{mode}', 'errorKind', 'errorSeed', 'error_prefix')
        for slack in range(1, 16):
            if slack == 1:
                field = 'Penalized' if mode == 'Penalty' else 'Plain'
                source = f'AdaptivePairProfilesPilot.{field}'
            else:
                source = f'AdaptivePairProfiles{mode}.Slack{slack:02}'
            pair_lane(output, f'{mode}Ordinary{slack:02}', penalty, source, 'profileKind',
                      f'(ordinarySeed {slack})', 'prefix_check (fun _ _ => rfl)')
    imports = ''.join(f'import OppermannP2.Analytic.WideD9PairBanks.{mode}{name}\n'
                      for mode in ('Plain', 'Penalty')
                      for name in ('Error', *(f'Ordinary{k:02}' for k in range(1, 16))))
    alternatives = ''.join(f'  | {penalty}, ⟨{k-1},_⟩ => {mode}Ordinary{k:02}.lane\n'
                           for mode, penalty in (('Plain', 'false'), ('Penalty', 'true'))
                           for k in range(1, 16))
    (output/'All.lean').write_text(f'''import OppermannP2.Analytic.WideD9PairBanks.Box
{imports}
namespace OppermannP2.WideD9PairBanks

open AdaptiveD9WidePairReplay (errorKind)

noncomputable def errorLane (penalty : Bool) : Lane penalty errorKind errorSeed :=
  match penalty with
  | false => PlainError.lane
  | true => PenaltyError.lane

noncomputable def ordinaryLane (penalty : Bool) (k : Fin 15) :
    Lane penalty profileKind (ordinarySeed (k.val+1)) :=
  match penalty,k with
{alternatives}  | _, ⟨k+15,fit⟩ => False.elim (by omega)

noncomputable def banks : Banks := ⟨errorLane,ordinaryLane⟩

end OppermannP2.WideD9PairBanks
''')


if __name__ == '__main__':
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument('output', type=Path)
    parser.add_argument('--lean-output', type=Path)
    parser.add_argument('--pair-lean-output', type=Path)
    parser.add_argument('--marker-tail', type=int, choices=range(216,253),
                        help='Save only the additional marker order rows after score 215 in a separate table.')
    args = parser.parse_args()
    replay(args.output, args.marker_tail)
    if args.lean_output is not None:
        marker_lanes(args.lean_output)
    if args.pair_lean_output is not None:
        pair_lanes(args.pair_lean_output)
