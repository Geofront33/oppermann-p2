#!/usr/bin/env python3
"""Write consecutive late stock receipts from native stages and selected head addresses."""

import argparse
from collections import defaultdict
import json
from pathlib import Path
from struct import Struct

from gen_quadratic_rebate800_ordinary_stage import PHYSICAL, WIDTH, endpoint_tape


PROJECT = Path(__file__).resolve().parents[1]
DATA = PROJECT / 'data/handoff-2026-12-03/quadratic/bridge-to-d9/rebate800-phase/ordinary-two/stock-late-batches'
LEAN = PROJECT / 'OppermannP2/FiniteTerminalStock'
WORD = Struct('<10q')
QUOTE = Struct('<HHqq')


def head_addresses(path):
    data = path.read_bytes()
    rows, first, stop = Struct('<IHH').unpack_from(data)
    position, addresses = 8, defaultdict(dict)
    for _ in range(rows):
        lo, _ = Struct('<HH').unpack_from(data, position)
        position += 4
        for score in range(first, stop):
            stage, offset, hard, mark = QUOTE.unpack_from(data, position)
            position += QUOTE.size
            address = 33537-lo+score+offset
            prior = addresses[stage].setdefault(address, (hard,mark))
            if (hard,mark) != prior:
                raise ValueError(f'inconsistent request at stage {stage}, address {address}')
    if position != len(data):
        raise ValueError('unexpected trailing head witnesses')
    return addresses


def head_bytes(entries, state=None):
    if not entries:
        return 0, b''
    start, stop = min(entries), max(entries)+1
    for address, (hard,mark) in entries.items():
        if not 0 <= address < PHYSICAL:
            raise ValueError(f'read outside the physical state at {address}')
        if state is not None:
            actual = WORD.unpack_from(state, address*WORD.size)
            if (hard,mark)!=(actual[0],actual[2]):
                raise ValueError(f'head witness does not match the native state at {address}')

    def lane(address, column):
        if address not in entries:
            return 0
        hard, mark = entries[address]
        return ((1<<160)-1, hard, mark+(1<<72))[column]

    packed = b''.join(lane(address,column).to_bytes(20,'little')
                      for column in range(3) for address in range(start,stop))
    return start,packed


def lean_stage(stage, level, recipes, state, projected):
    constant = {0: '.fallback', 1: '.truncation 0', 6: '.neighbor'}
    for degree in range(1,6):
        constant[degree+6] = f'.truncation {degree}'
    lines = [f'private def runs{stage} : ℕ → Bool → List Piece']
    for m, up, spans in recipes:
        if projected and (m > 2 or (m == 2 and not up)):
            continue
        current, pieces = (m+1)*level, []
        for stop, code in spans:
            if not current < stop <= PHYSICAL:
                raise ValueError(f'invalid stage {stage} span [{current},{stop})')
            if code==4:
                for s in range(current,stop):
                    word = WORD.unpack_from(state, s*WORD.size)[2+2*m+(not up)]
                    pieces.append(f'⟨{s+1},.quadratic ({word})⟩')
            else:
                if code in range(7,12) and m+code-6 >= 4:
                    raise ValueError(f'stage {stage} uses an omitted lane')
                pieces.append(f'⟨{stop},{constant[code]}⟩')
            current = stop
        if current < PHYSICAL:
            raise ValueError(f'uncovered physical addresses in stage {stage}')
        lines.append(f'  | {m}, {str(bool(up)).lower()} => [{", ".join(pieces)}]')
    return '\n'.join([*lines,'  | _, _ => []'])


def initial_anchor(affine):
    if affine:
        return ('OppermannP2.HalfTerminalQuadraticStockArchivedSeam',
                'archivedSeamWords', 'archived_seam_state')
    return ('OppermannP2.HalfTerminalQuadraticStockLateMarkedAnchor',
            'LateFirstStep.previous', 'stock_anchor')


def batch(first, last, predecessor, levels, recipes, addresses, native, bundled, affine, projected, short):
    kind = 'ProjectedShort' if short else 'Projected' if projected else 'Chord' if affine else 'Batch'
    name = f'Late{kind}{first}To{last}'
    directory = DATA / f'{first}-to-{last}'
    directory.mkdir(parents=True,exist_ok=True)
    relative = directory.relative_to(PROJECT).as_posix()
    code, head_lines, request_count = [], [], 0
    for stage in range(first+1,last+1):
        state = (native/f'state{stage}-native.bin').read_bytes()
        if len(state)!=PHYSICAL*WORD.size:
            raise ValueError(f'invalid native stage {stage}')
        code.append(lean_stage(stage,levels[stage],recipes[levels[stage]],state,projected))
        if not affine:
            start, head = head_bytes(addresses[stage],state)
            if head:
                path = f'head{stage}.bin'
                (directory/path).write_bytes(head)
                head_lines.append(f'  | {stage} => lateStockHead% "{relative}/{path}" {start} {len(head)//60}')
        request_count += len(addresses[stage])
    endpoint = endpoint_tape(levels[last],state)
    assert len(endpoint)==80*WIDTH
    endpoint_file = directory/'endpoint.bin'
    if not endpoint_file.is_file() or endpoint_file.read_bytes() != endpoint:
        endpoint_file.write_bytes(endpoint)
    anchor_import, anchor_words, anchor_proof = initial_anchor(affine)
    start_import = f'OppermannP2.FiniteTerminalStock.{predecessor}' if predecessor else anchor_import
    input_name = f'{predecessor}.endpoint' if predecessor else anchor_words
    starting_proof = (f'({predecessor}.verified large fits band scope side).1' if predecessor else
                      f'{anchor_proof} large fits band scope side')
    names = ', '.join(f'runs{stage}' for stage in range(first+1,last+1))
    expected = ('' if affine else 'def expected : ℕ → LateHeadReads\n' +
                '\n'.join(head_lines) + '\n  | _ => ⟨0,0,0,0⟩\n\n')
    if short:
        observe = 'lateShortObservation'
    elif affine:
        observe = 'lateProjectedObservation' if projected else 'lateChordObservation'
    else:
        observe = '(fun j words => (expected j).accepts words)'
    observation = f'{observe} j words' if affine else '(expected j).accepts words'
    support = 'LateProjectedReplay' if projected else 'LatePackedArchive'
    loader = 'lateProjectedEndpoint%' if projected else 'lateStockEndpoint%'
    scan = 'scanProjectedLateReads' if projected else 'scanLateReads'
    check = '(by decide +kernel)' if projected else f'(fun j lo _ => continuation_late ((by decide : seam≤{first}).trans lo))'
    endpoint_state = f'plan.ProjectedState n A lo {last} endpoint' if projected else f'plan.State n A lo {last} endpoint.read'
    interior_state = 'plan.ProjectedState n A lo j words' if projected else 'plan.State n A lo j words.read'
    if projected and not predecessor:
        starting_proof = f'plan.projectedState_of_full ({starting_proof})'
    audits = '' if projected else '\n#print axioms receipt\n#print axioms verified\n'
    recipe_body = '\n\n'.join(code)
    module = f'''import {start_import}
import OppermannP2.HalfTerminalQuadratic{support}

namespace OppermannP2.HalfTerminalQuadratic.StockContinuation.{name}

open OrdinaryPackedRuns

set_option Elab.async false
set_option maxRecDepth 65000
set_option maxHeartbeats 0
set_option exponentiation.threshold 10000000

noncomputable section

{recipe_body}

private def recipes : List (ℕ → Bool → List Piece) := [{names}]

{expected}def endpoint : PackedState := {loader} "{relative}/endpoint.bin"

theorem receipt : plan.{scan} {observe} {first}
    {input_name} recipes=some endpoint := lateStockEq% "{name}"

theorem verified {{n A lo hi : ℕ}} (large : 2^60≤n) (fits : lo≤33536)
    (band : InFiniteScore lo hi n) (scope : hi≤31296) (side : A=n^2 ∨ A=n*(n+1)) :
    {endpoint_state} ∧
      ∀ j, {first}<j → j≤{last} → ∃ words : PackedState,
        {interior_state} ∧ {observation}=true :=
  plan.{scan}_sound receipt {check}
    (by decide) (by decide) large fits band scope side ({starting_proof})
{audits}
end
end OppermannP2.HalfTerminalQuadratic.StockContinuation.{name}
'''
    if not bundled:
        (LEAN/f'{name}.lean').write_text(module)
    print(f'{name}: {request_count} physical observations')
    return name, module


def bundle(chunks, last, affine, projected, short):
    expected = f'{chunks[-1][1]}.expected j'
    for stop,name,_ in reversed(chunks[:-1]):
        expected = f'if j ≤ {stop} then {name}.expected j\n  else {expected}'
    cases, skipped, previous = [], [], 2336
    for stop,name,_ in chunks[:-1]:
        test = f'through{stop}'
        conditions = ','.join([*skipped,f'if_pos {test}'])
        bound = 'begun' if previous==2336 else '(by omega)'
        proved = f'({name}.verified large fits band scope side).2 j {bound} {test}'
        cases.append(f'  by_cases {test} : j ≤ {stop}')
        cases.extend([f'  · exact {proved}'] if affine else
                     [f'  · simpa only [expected,{conditions}] using', f'      {proved}'])
        skipped.append(f'if_neg {test}')
        previous = stop
    conditions = ','.join(['expected',*skipped])
    final = chunks[-1][1]
    proved = f'({final}.verified large fits band scope side).2 j (by omega) within'
    cases.extend([f'  exact {proved}'] if affine else [f'  simpa only [{conditions}] using', f'    {proved}'])
    expected_source = '' if affine else f'def expected (j : ℕ) : LateHeadReads :=\n  {expected}\n\n'
    observe = 'lateProjectedObservation' if projected else 'lateChordObservation'
    observation = f'{observe} j words' if affine else '(expected j).accepts words'
    if short:
        observe = 'lateShortObservation'
        observation = 'ExtendedCover.Stock64.observeHead j words.headWords'
    prefix = 'late_chord_short_' if short else 'late_projected_' if projected else 'late_chord_' if affine else ''
    name = f'{prefix}covered'
    endpoint = f'{prefix}endpoint_sound'
    endpoint_state = (f'plan.ProjectedState n A lo {last} {final}.endpoint' if projected else
                      f'plan.State n A lo {last} {final}.endpoint.read')
    interior_state = 'plan.ProjectedState n A lo j words' if projected else 'plan.State n A lo j words.read'
    combined = f'''namespace OppermannP2.HalfTerminalQuadratic.StockContinuation

open OrdinaryPackedRuns

noncomputable section

{expected_source}theorem {name} {{n A lo hi j : ℕ}} (large : 2^60≤n) (fits : lo≤33536)
    (band : InFiniteScore lo hi n) (scope : hi≤31296) (side : A=n^2 ∨ A=n*(n+1))
    (begun : 2336 < j) (within : j ≤ {last}) :
    ∃ words : PackedState, {interior_state} ∧ {observation}=true := by
{chr(10).join(cases)}

theorem {endpoint} {{n A lo hi : ℕ}} (large : 2^60≤n) (fits : lo≤33536)
    (band : InFiniteScore lo hi n) (scope : hi≤31296) (side : A=n^2 ∨ A=n*(n+1)) :
    {endpoint_state} :=
  ({final}.verified large fits band scope side).1

#print axioms {name}
#print axioms {endpoint}

end
end OppermannP2.HalfTerminalQuadratic.StockContinuation
'''
    support = 'LateProjectedReplay' if projected else 'LatePackedArchive'
    imports = (f'import {initial_anchor(affine)[0]}\n'
               f'import OppermannP2.HalfTerminalQuadratic{support}\n')
    if affine:
        imports += 'import OppermannP2.HalfTerminalQuadraticStock64ChordObservation\n'
        observer = 'observeHead j words.headWords' if short else 'if j < 2400 then observeHead j words.headWords else true'
        imports += f'''
namespace OppermannP2.HalfTerminalQuadratic.StockContinuation

open OrdinaryPackedRuns (PackedState)
open ExtendedCover.Stock64 (observeHead)

noncomputable def {observe} (j : ℕ) (words : PackedState) : Bool :=
  {observer}

end OppermannP2.HalfTerminalQuadratic.StockContinuation
'''
    bodies = '\n'.join(module.split('\n\n',1)[1] for _,_,module in chunks)
    stem = 'LateProjectedThrough' if projected and not short else 'LateChordThrough' if affine else 'LateContinuationThrough'
    (LEAN/f'{stem}{last}.lean').write_text(imports+'\n'+bodies+'\n'+combined)


def main():
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument('native',type=Path)
    parser.add_argument('witnesses',type=Path)
    parser.add_argument('--through',type=int,default=2400)
    parser.add_argument('--batch',type=int,default=8)
    parser.add_argument('--first-batch',type=int,default=None)
    parser.add_argument('--bundle',action='store_true')
    parser.add_argument('--affine',action='store_true',help='check shared affine panels in the bundled replay')
    parser.add_argument('--projected',action='store_true',help='replay only the marked columns used by the affine panels')
    args = parser.parse_args()
    if not 2336 < args.through <= 2400 or args.batch < 1 or (args.first_batch is not None and args.first_batch < 1):
        parser.error('invalid stock continuation window')
    affine = args.affine or args.projected
    short = args.projected and args.through == 2372
    if affine and not args.bundle:
        parser.error('--affine and --projected require --bundle')
    bank = json.loads((args.native/'branch-plan.json').read_text())
    levels, recipes = dict(bank['checkpoints']), defaultdict(list)
    for level,m,up,spans in bank['plans']:
        recipes[level].append((m,up,spans))
    addresses = head_addresses(args.witnesses)
    LEAN.mkdir(exist_ok=True)
    predecessor, chunks = None, []
    first = 2336
    while first < args.through:
        width = (args.first_batch or args.batch) if predecessor is None else args.batch
        last = min(first+width,args.through)
        predecessor, module = batch(first,last,predecessor,levels,recipes,addresses,args.native,args.bundle,affine,args.projected,short)
        chunks.append((last,predecessor,module))
        first = last
    if args.bundle:
        bundle(chunks,args.through,affine,args.projected,short)


if __name__ == '__main__':
    main()
