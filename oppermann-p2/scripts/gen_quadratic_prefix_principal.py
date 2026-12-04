#!/usr/bin/env python3
"""Build page totals for the Lean scan of the stock prefix coefficient runs."""

from itertools import islice
from pathlib import Path
from struct import iter_unpack
from subprocess import check_output

from check_quadratic_prefix_affine_budget import BANK_SCALE, FIRST, SIZE, SCALE, STOCK, ORDINARY
from gen_quadratic_rebate800_wide_head import columns


COUNT = 3745
LOW_COUNT = 1216
WIDTH = 128
PAGES_PER_MODULE = 6
LANE = 32
BIAS = 2**80
NAME = 'prefix-principal-pages.bin'
MODULE = Path(__file__).resolve().parents[1]/'OppermannP2/HalfTerminalQuadraticStock64PrefixPrincipalTotals.lean'
PAGES = MODULE.with_name('HalfTerminalQuadraticStock64PrefixPrincipalPages.lean')


def principal_slot(k):
    if k < 2816:
        return k - FIRST
    if k < 3200:
        if (k - 2816) % 4:
            return None
        return 1216 + (k - 2816) // 4
    return 1312 + k - 3200


def pages():
    base = STOCK/'head-affine192'
    rows = [tuple(map(int, line.split())) for line in (base/'prefix-seam.tsv').read_text().splitlines()]
    k_to_index = check_output(['zstd', '-qd', '-c', STOCK/'prefix-indices.bin.zst'])
    indices = [i for i, in iter_unpack('<H', k_to_index)]
    weights = [int.from_bytes(m, 'little') for m, in iter_unpack(
        '16s', (ORDINARY.parent.parent/'head-chords/bank-masses.bin').read_bytes())]
    if len(rows) != 99 or len(indices) != 99*SIZE or len(weights) < 1312:
        raise ValueError('bad stock prefix inputs')

    result = bytearray()
    total_w, events = 0, 0
    a, b = [0]*99, [0]*99
    for k, points in islice(columns((ORDINARY/'affine-head-bands.bin').read_bytes()), SIZE):
        j = principal_slot(k)
        if j is None:
            continue
        if j < 1312:
            weight = weights[j]*(SCALE//BANK_SCALE)
        else:
            den = 6*k**3
            weight = (SCALE*(6*k*k-3*k+2)+den-1)//den
        total_w += weight
        last = None
        for i, row in enumerate(rows):
            address, hard, mark = points[indices[i*SIZE+k-FIRST]]
            constant = mark+(address-33137-k)*hard
            if hard*(row[1]-400)+constant < 0:
                raise ValueError(f'negative physical quote at row {i}, score {k}')
            if abs(hard) >= BIAS or abs(constant) >= BIAS:
                raise ValueError('coefficient bias exceeds its range')
            pair = hard, constant
            if pair != last:
                last = pair
                events += 1
            a[i] += (hard+BIAS)*weight
            b[i] += (constant+BIAS)*weight
        if (j+1) % WIDTH == 0 or j+1 == COUNT:
            for word in a+b:
                result.extend(word.to_bytes(LANE, 'little'))
            a, b = [0]*99, [0]*99

    assert j+1 == COUNT
    destination = base/NAME
    if not destination.is_file() or destination.read_bytes() != result:
        destination.write_bytes(result)
    print(f'{COUNT} weighted scores, {events} coefficient runs, {len(result)} bytes, W={total_w}')
    return total_w


def emit_lean(weight):
    chunks = []
    for index, first in enumerate(range(0, COUNT, WIDTH)):
        count = min(WIDTH, COUNT-first)
        name = f'page{index}'
        low_count = max(0, min(count, LOW_COUNT-first))
        if low_count:
            signs = f'''private theorem positive{index} :
    (List.range' {first} {low_count}).all (fun j => prefixPositive (principalScore j)) = true :=
  lateStockEq% "Prefix low numerator signs {first}"

'''
            low_proof = f'low_positive_of_page (first:={first}) (count:={count}) positive{index}'
        else:
            signs = ''
            low_proof = 'by intro j lower _ small; omega'
        chunks.append((name, first, count, f'''private theorem hard{index} :
    fastScanPrincipal true {first} {count} = (principalPageWords[{index}]!).1 :=
  lateStockEq% "Prefix principal H {first}"

private theorem intercept{index} :
    fastScanPrincipal false {first} {count} = (principalPageWords[{index}]!).2 :=
  lateStockEq% "Prefix principal B {first}"

{signs}private def {name} : PrincipalBlock {first} {count} where
  hard := (principalPageWords[{index}]!).1
  intercept := (principalPageWords[{index}]!).2
  hard_checked := (fastScanPrincipal_eq _ _ _).symm.trans hard{index}
  intercept_checked := (fastScanPrincipal_eq _ _ _).symm.trans intercept{index}
  low_positive := {low_proof}
'''))
    names = []
    imports = []
    for index in range(0, len(chunks), PAGES_PER_MODULE):
        collection = chunks[index:index+PAGES_PER_MODULE]
        first = collection[0][1]
        count = sum(page[2] for page in collection)
        name = f'principalPages{index//PAGES_PER_MODULE}'
        names.append(name)
        file = PAGES.with_stem(f'{PAGES.stem}{index//PAGES_PER_MODULE}')
        imports.append(f'import OppermannP2.{file.stem}')
        closure = '\n'.join([f'  {collection[0][0]}', *[f'    |>.append {page[0]}' for page in collection[1:]]])
        file.write_text(f'''import OppermannP2.HalfTerminalQuadraticStock64PrefixPrincipalBlock
import OppermannP2.HalfTerminalQuadraticStock64PrefixPrincipalFastScan

/-! Generated page receipts for all weighted scores in the shared stock prefix. -/

namespace OppermannP2.HalfTerminalQuadratic.ExtendedCover.Stock64

open OrdinaryPackedRuns

set_option Elab.async false
set_option maxRecDepth 65000
set_option maxHeartbeats 0
set_option exponentiation.threshold 10000000

{chr(10).join(page[3] for page in collection)}
def {name} : PrincipalBlock {first} {count} :=
{closure}

end OppermannP2.HalfTerminalQuadratic.ExtendedCover.Stock64
''')

    closure = '\n'.join([f'  {names[0]}', *[f'    |>.append {name}' for name in names[1:]]])
    PAGES.write_text(f'''{chr(10).join(imports)}

/-! Combine the checked score pages into the stock prefix principal certificate. -/

namespace OppermannP2.HalfTerminalQuadratic.ExtendedCover.Stock64

open OrdinaryPackedRuns

set_option Elab.async false
set_option maxRecDepth 65000
set_option maxHeartbeats 0

def principalBlocks : PrincipalBlock 0 prefixPrincipalCount :=
{closure}

theorem sharedPrincipalWeightSum_eq : prefixPrincipalWeightSum = {weight} := by
  rw [prefixPrincipalWeightSum_eq_replay]
  exact lateStockEq% "Prefix common principal weight"

#print axioms sharedPrincipalWeightSum_eq

end OppermannP2.HalfTerminalQuadratic.ExtendedCover.Stock64
''')
    MODULE.write_text(f'''import OppermannP2.HalfTerminalQuadraticStock64PrefixPrincipalPages
import OppermannP2.HalfTerminalQuadraticStock64PrefixPrincipalDigits
import OppermannP2.HalfTerminalQuadraticStock64PrefixDecreaseVerified

/-! Read the signed A and B totals certified by the shared prefix scan. -/

namespace OppermannP2.HalfTerminalQuadratic.ExtendedCover.Stock64

open OrdinaryPackedRuns
open LegendreP2.Joint.PrimeSegments (scoreAt)

set_option Elab.async false
set_option maxRecDepth 65000
set_option maxHeartbeats 700000

private theorem noCarry : 2^81*prefixPrincipalWeightSum<PackedPrincipal.radix := by
  rw [sharedPrincipalWeightSum_eq]
  decide

def sharedPrincipalA (i : Fin 99) : ℤ :=
  (PackedPrincipal.digit principalBlocks.hard i.val:ℤ)-(principalBias:ℤ)*{weight}

def sharedPrincipalB (i : Fin 99) : ℤ :=
  (PackedPrincipal.digit principalBlocks.intercept i.val:ℤ)-(principalBias:ℤ)*{weight}

theorem sharedPrincipalA_eq (i : Fin 99) : sharedPrincipalA i = prefixPrincipalA i principalChoice := by
  let value (weight : ℕ) := (PackedPrincipal.digit principalBlocks.hard i.val:ℤ)-(principalBias:ℤ)*weight
  exact (congrArg value sharedPrincipalWeightSum_eq.symm).trans
    (principalDigit_eq (hard:=true) (packed:=principalBlocks.hard) principalBlocks.hard_checked noCarry i)

theorem sharedPrincipalB_eq (i : Fin 99) : sharedPrincipalB i = prefixPrincipalB i principalChoice := by
  let value (weight : ℕ) := (PackedPrincipal.digit principalBlocks.intercept i.val:ℤ)-(principalBias:ℤ)*weight
  exact (congrArg value sharedPrincipalWeightSum_eq.symm).trans
    (principalDigit_eq (hard:=false) (packed:=principalBlocks.intercept) principalBlocks.intercept_checked noCarry i)

private theorem last_sign : prefixPositive 5632 = true :=
  lateStockEq% "Prefix last numerator signs"

/-- Above the low contribution, the final score minimizes the raw numerator
for each row by the adjacent comparisons already used for its price bounds. -/
theorem prefixNumerator_nonneg_above_low (i : Fin 99) {{k : ℕ}} (first : 2816 ≤ k) (last : k ≤ 5632) :
    0 ≤ prefixNumerator (prefixPoint i k) k ((rowAt i).hi-400) := by
  let numerator (s : ℕ) := prefixNumerator (prefixPoint i s) s ((rowAt i).hi-400)
  have adjacent (s : ℕ) (lower : 2816 ≤ s) (upper : s < 5632) : numerator (s+1) ≤ numerator s := by
    by_cases early : s < 3200
    · exact prefixNumerator_quartet_adjacent i lower early
    · exact prefixNumerator_adjacent i (Nat.le_of_not_gt early) upper
  have later (d : ℕ) (inside : k+d ≤ 5632) : numerator (k+d) ≤ numerator k := by
    induction d with
    | zero => exact le_rfl
    | succ d ih =>
      have one := adjacent (k+d) (by omega) (by omega)
      exact one.trans (ih (by omega))
  have last_le := later (5632-k) (by omega)
  rw [Nat.add_sub_of_le last] at last_le
  exact (prefixNumerator_nonneg_of_check i last_sign).trans last_le

theorem principalNumerator_nonneg (i : Fin 99) (j : ℕ) (used : j < prefixPrincipalCount) :
    0 ≤ prefixNumerator (prefixPoint i (prefixPrincipalScore principalChoice j))
      (prefixPrincipalScore principalChoice j) ((rowAt i).hi-400) := by
  by_cases low : j < 1216
  · exact prefixNumerator_nonneg_of_check i (principalBlocks.low_positive j (Nat.zero_le _) used low)
  · have first : 2816 ≤ prefixPrincipalScore principalChoice j := by
      unfold prefixPrincipalScore
      rw [ite_eq_right low]
      split
      · unfold scoreAt
        omega
      · omega
    have last := (prefixPrincipalScore_bounds principalChoice_valid used).2
    exact prefixNumerator_nonneg_above_low i first (by omega)

#print axioms sharedPrincipalA_eq
#print axioms sharedPrincipalB_eq
#print axioms principalNumerator_nonneg

end OppermannP2.HalfTerminalQuadratic.ExtendedCover.Stock64
''')


if __name__ == '__main__':
    emit_lean(pages())
