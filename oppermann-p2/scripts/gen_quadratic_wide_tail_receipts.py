#!/usr/bin/env python3
"""Generate four-moment and variation receipts for the wide-16 tail."""

from struct import iter_unpack

from gen_quadratic_compressed_tail_certificate import CUT, PROJECT, TAPE_BASE, TAPE_LENGTH, literal, panel_source, receipt
from gen_quadratic_absolute_head_receipt import DATA


SHIFT = 1660
VARIATION_CUT = 1664


def series(tape, base, end):
    remaining = receipt(tape,SHIFT,end,base)
    values = [remaining]
    for start in range(SHIFT-4,-1,-4):
        inserted = receipt(tape,start,start+4,base)
        remaining = tuple(a+b for a,b in zip(inserted,remaining,strict=True))
        values.append(remaining)
    return reversed(values)


def source(raw, budgets):
    variation = [abs(after-price) for price,after in zip(raw,raw[1:])] + [0]
    fields = (('principal',TAPE_BASE,'raw',raw,CUT),
              ('variationEarly',TAPE_BASE+1,'rawChange',variation,VARIATION_CUT),
              ('variationLate',TAPE_BASE+1+SHIFT,'rawChange',variation,VARIATION_CUT))
    yield '''import OppermannP2.HalfTerminalQuadraticWidePriceData

/-! Each row exposes four fresh terms. The three remaining suffixes are common. -/

namespace OppermannP2.HalfTerminalQuadratic.CompressedTail.WidePriceData

set_option Elab.async false
set_option maxRecDepth 55000
set_option maxHeartbeats 0
set_option exponentiation.threshold 1500000

def rawChange (j : ℕ) : ℕ := absoluteDifference (raw j) (raw (j+1))

structure RowMoments where
  principal : SharedMoments
  variationEarly : SharedMoments
  variationLate : SharedMoments
  budget : ℕ

def rowMoments : List RowMoments := ['''
    rows = zip(*(series(tape,base,cut) for _,base,_,tape,cut in fields),budgets,strict=True)
    for i,(principal,early,late,budget) in enumerate(rows):
        comma = ',' if i<415 else ''
        yield f'  ⟨{literal(principal)},{literal(early)},{literal(late)},{budget}⟩{comma}'
    yield ''']

theorem rowMoments_length : rowMoments.length=416 := by decide +kernel

def rowMoment (i : Fin 416) : RowMoments :=
  rowMoments[i.val]'(by simpa only [rowMoments_length] using i.isLt)

private theorem checked_row {field : RowMoments → SharedMoments} {base cut : ℕ} {tape : ℕ → ℕ}
    (checked : SharedMoments.checkSuffixes base cut 4 tape 0 (rowMoments.map field)=true) (i : Fin 416) :
    SharedMoments.sumFromAt base tape (i.val*4) (cut-i.val*4)=field (rowMoment i) := by
  have fits : i.val < rowMoments.length := by simpa only [rowMoments_length] using i.isLt
  have found : (rowMoments.map field)[i.val]?=some (field (rowMoment i)) := by
    simp only [List.getElem?_map,List.getElem?_eq_getElem fits,Option.map_some,rowMoment]
  simpa only [Nat.zero_add] using SharedMoments.checkSuffixes_sound checked found
'''
    for name,base,tape,words,cut in fields:
        yield (f'private theorem {name}Series : SharedMoments.checkSuffixes {base} {cut} 4 {tape} 0 '
               f'(rowMoments.map RowMoments.{name})=true := by decide +kernel\n')
        yield (f'theorem {name}At (i : Fin 416) : SharedMoments.sumFromAt {base} {tape} (i.val*4) '
               f'({cut}-i.val*4)=(rowMoment i).{name} :=\n  checked_row {name}Series i\n')
        yield from panel_source(words,name+'Fixed',cut,TAPE_LENGTH,base,tape,public=True)
        yield f'#print axioms {name}At\n#print axioms {name}FixedChecked\n'
    yield 'end OppermannP2.HalfTerminalQuadratic.CompressedTail.WidePriceData\n'


def main():
    archive = PROJECT/DATA.parent/'two-channel-wide16'
    raw = [word for word, in iter_unpack('<Q',(archive/'shared-compressed-tail.bin').read_bytes())]+[0]
    budgets = [tuple(map(int,line.split())) for line in (archive/'panel-budget-absolute.tsv').read_text().splitlines()]
    if len(raw)!=TAPE_LENGTH+1 or [r[0] for r in budgets]!=list(range(29504,31168,4)):
        raise ValueError('incorrect width-16 tail or row count')
    dest = PROJECT/'OppermannP2/HalfTerminalQuadraticWideTailReceipts.lean'
    dest.write_text('\n'.join(source(raw,[r[-2] for r in reversed(budgets)])))


if __name__ == '__main__':
    main()
