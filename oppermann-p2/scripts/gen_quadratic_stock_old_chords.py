#!/usr/bin/env python3
"""Check shared affine head bounds against pre-existing stock receipts."""

import argparse

from gen_quadratic_stock_late_batches import LEAN
from gen_quadratic_stock_old_heads import canonical_blocks


def chord_block(canonical, first, last, prior, lazy):
    endpoint = f'{canonical}.packed'
    output = f'''private theorem final{last} : observeHead {last} {endpoint}.headWords=true :=
  lateStockEq% "Archived affine endpoint {last}"
'''
    if last == first+1:
        return output + f'''
private theorem block{first} : OldProjectedBlock {first} {last} {prior} {endpoint} observeHead :=
  OldProjectedBlock.one {canonical}.block (by decide) final{last}
'''
    for slot in (first+1, last):
        stage = f'{canonical}.Stage{slot}'
        output += f'''
private def recipe{slot} : FullQuadraticPlan :=
  ⟨⟨⟨{stage}.overrides,{stage}.pieces⟩,{stage}.quadraticRuns⟩,{stage}.fullRuns⟩
'''
    projection = 'archivedHeadStepLazy' if lazy else 'archivedHeadStep'
    two = 'twoLazy' if lazy else 'two'
    return output + f'''
private theorem middle{first+1} :
    ({projection} {first} {prior} recipe{first+1}).any (observeHead {first+1})=true :=
  lateStockEq% "Archived affine projection {first+1}"

private theorem block{first} : OldProjectedBlock {first} {last} {prior} {endpoint} observeHead :=
  OldProjectedBlock.{two} {canonical}.block (by decide)
    (show scanReadsFullQuadratic {canonical}.reads {first} {prior}
      [recipe{first+1},recipe{last}]=some {endpoint} from {canonical}.checked)
    middle{first+1} final{last}
'''


def generate(through, lazy):
    name = f'OldChord{"Lazy" if lazy else ""}Through{through}'
    archived = canonical_blocks()
    first, previous = 1920, 'physicalWords1920'
    proofs, blocks = [], []
    while first < through:
        if first not in archived:
            raise ValueError(f'no archive block starts at {first}')
        last, canonical = archived[first]
        if last > through:
            raise ValueError(f'choose an archived endpoint, next available is {last}')
        proofs.append(chord_block(canonical, first, last, previous, lazy))
        blocks.append(f'block{first}')
        first, previous = last, f'{canonical}.packed'
    chain = '\n'.join([f'    {blocks[0]}', *[f'      |>.append {block}' for block in blocks[1:]]])
    projection_import = 'import OppermannP2.HalfTerminalQuadraticStockLazyHeadProjection\n' if lazy else ''
    code = f'''import OppermannP2.FiniteTerminalStock.PhysicalAnchor1920
import OppermannP2.HalfTerminalQuadraticLatePackedArchive
import OppermannP2.HalfTerminalQuadraticStock64ChordObservation
{projection_import}
/-! Validate shared affine windows using the archived physical states. -/

namespace OppermannP2.HalfTerminalQuadratic.StockContinuation.{name}

open OrdinaryPackedRuns
open ExtendedCover.Stock64 (observeHead)

set_option Elab.async false
set_option maxRecDepth 65000
set_option maxHeartbeats 0
set_option exponentiation.threshold 10000000

noncomputable section

private theorem initial : observeHead 1920 physicalWords1920.headWords=true :=
  lateStockEq% "Archived affine endpoint 1920"

{''.join(proofs)}
private theorem chain : OldProjectedBlock 1920 {through} physicalWords1920 {previous} observeHead :=
{chain}

theorem covered {{n A lo hi j : ℕ}} (large : 2^60≤n) (fits : lo≤33536)
    (band : InFiniteScore lo hi n) (scope : hi≤31296) (side : A=n^2 ∨ A=n*(n+1))
    (first : 1920≤j) (last : j≤{through}) :
    ∃ words : PackedState, plan.State n A lo j words.read ∧ observeHead j words.headWords=true := by
  by_cases same : j=1920
  · subst j
    exact ⟨physicalWords1920,(state_iff_stock (by decide)).mpr
      (physicalAnchor1920 large fits band scope side),initial⟩
  · exact (chain physicalAnchor1920).1 large fits band scope side j (by omega) last

#print axioms covered

end
end OppermannP2.HalfTerminalQuadratic.StockContinuation.{name}
'''
    (LEAN/f'{name}.lean').write_text(code)
    print(f'{name}: {through-1919} stages, {len(blocks)} archived blocks')


if __name__ == '__main__':
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument('--through', type=int, default=1952)
    parser.add_argument('--lazy', action='store_true', help='evaluate only the high words read by the head expression')
    args = parser.parse_args()
    if not 1920 < args.through <= 2336:
        parser.error('old chord endpoint must lie in (1920,2336]')
    generate(args.through, args.lazy)
