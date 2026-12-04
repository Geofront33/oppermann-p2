#!/usr/bin/env python3
"""Attach new absolute heads to unchanged canonical stock blocks."""

import argparse
from pathlib import Path
import re

from gen_quadratic_stock_late_batches import DATA, LEAN, PROJECT, head_addresses, head_bytes


def canonical_blocks():
    directory = PROJECT/'OppermannP2'
    verified = (directory/'FiniteTerminalHead/VerifiedPrefix.lean').read_text()
    modules = re.findall(r'\.append (Rebate800OrdinaryScan(?:PackedHead)?Batch\d+To\d+)\.certified', verified)
    starts = {}
    for module in modules:
        source = (directory/f'HalfTerminalQuadratic{module}.lean').read_text()
        for name, low, high in re.findall(
                r'^namespace [\w.]+\.(Rebate800OrdinaryScan(?:PackedHead)?Reads(\d+)To(\d+))$', source, re.M):
            a,b = int(low),int(high)
            if 1920 <= a < b <= 2336:
                if a in starts or b-a not in (1,2):
                    raise ValueError(f'invalid canonical block {name}')
                starts[a] = (b,name)
    return starts


def head_evidence(make, first, last, prior, endpoint):
    read = f'''private theorem endAccepted{last} : (expected {last}).accepts {endpoint}=true :=
  lateStockEq% "Archived head endpoint {last}"
'''
    if last-first == 1:
        return read + f'''\nprivate theorem block{first} : OldHeadBlock {first} {last} {prior} {endpoint} expected :=
  OldHeadBlock.one {make}.block (by decide) endAccepted{last}
'''
    prefix = read
    for stage in (first+1,last):
        source = f'{make}.Stage{stage}'
        prefix += f'''\nprivate def recipe{stage} : FullQuadraticPlan :=
  ⟨⟨⟨{source}.overrides,{source}.pieces⟩,{source}.quadraticRuns⟩,{source}.fullRuns⟩
'''
    return prefix + f'''\nprivate theorem midAccepted{first+1} :
    (archivedHeadStep {first} {prior} recipe{first+1}).any (expected {first+1}).acceptsPair=true :=
  lateStockEq% "Archived head projection {first+1}"

private theorem block{first} : OldHeadBlock {first} {last} {prior} {endpoint} expected :=
  OldHeadBlock.two {make}.block (by decide)
    (show scanReadsFullQuadratic {make}.reads {first} {prior} [recipe{first+1},recipe{last}]=some {endpoint}
      from {make}.checked) midAccepted{first+1} endAccepted{last}
'''


def generate(data, through):
    name = f'OldHeadThrough{through}'
    directory = DATA/f'old-through-{through}'
    directory.mkdir(parents=True, exist_ok=True)
    head_rows, observations = [], 0
    for j in range(1921,through+1):
        start, packed = head_bytes(data[j])
        if packed:
            path = directory/f'head{j}.bin'
            path.write_bytes(packed)
            head_rows.append(f'  | {j} => lateStockHead% "{path.relative_to(PROJECT)}" {start} {len(packed)//60}')
            observations += len(data[j])
    blocks = canonical_blocks()
    proofs, chunks = [], []
    first, previous = 1920, 'OldMiddle1920Pilot.archive1920'
    while first < through:
        if first not in blocks:
            raise ValueError(f'no archive block starts at {first}')
        last, canonical = blocks[first]
        if last > through:
            raise ValueError(f'choose an archived endpoint, next available is {last}')
        output = canonical+'.packed'
        proofs.append(head_evidence(canonical,first,last,previous,output))
        chunks.append(f'block{first}')
        first, previous = last, output

    chain = '\n'.join([f'    {chunks[0]}',*[f'      |>.append {b}' for b in chunks[1:]]])
    code = f'''import OppermannP2.FiniteTerminalStock.OldMiddle1920Anchor
import OppermannP2.HalfTerminalQuadraticStockOldHeadBlock

/-! Generated from the canonical stock block chain and the requested head addresses. -/

namespace OppermannP2.HalfTerminalQuadratic.StockContinuation.{name}

open OrdinaryPackedRuns

set_option Elab.async false
set_option maxRecDepth 65000
set_option maxHeartbeats 0
set_option exponentiation.threshold 10000000

noncomputable section

def expected : ℕ → LateHeadReads
  | 1920 => OldMiddle1920Pilot.expected1920
{chr(10).join(head_rows)}
  | _ => ⟨0,0,0,0⟩

{chr(10).join(proofs)}

private theorem chain : OldHeadBlock 1920 {through} OldMiddle1920Pilot.archive1920 {previous} expected :=
{chain}

theorem covered {{n A lo hi j : ℕ}} (large : 2^60≤n) (fits : lo≤33536)
    (band : InFiniteScore lo hi n) (scope : hi≤31296) (side : A=n^2 ∨ A=n*(n+1))
    (first : 1920≤j) (last : j≤{through}) :
    ∃ words : PackedState, plan.State n A lo j words.read ∧ (expected j).accepts words=true := by
  by_cases same : j=1920
  · subst j
    exact ⟨OldMiddle1920Pilot.archive1920,OldMiddle1920Pilot.verified1920 large fits band scope side⟩
  · exact (chain OldMiddle1920Pilot.physicalArchive1920).1 large fits band scope side j (by omega) last

#print axioms covered

end
end OppermannP2.HalfTerminalQuadratic.StockContinuation.{name}
'''
    (LEAN/f'{name}.lean').write_text(code)
    print(f'{name}: {observations} observations in {len(chunks)} archived blocks, in addition to stage 1920')


def main():
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument('witnesses',type=Path)
    parser.add_argument('--through',type=int,default=1952)
    args = parser.parse_args()
    if not 1920<args.through<=2336:
        parser.error('old head endpoint must lie in (1920,2336]')
    generate(head_addresses(args.witnesses),args.through)


if __name__ == '__main__':
    main()
