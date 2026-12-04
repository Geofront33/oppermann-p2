#!/usr/bin/env python3
"""Share head-debit certificates across the 128 width-one seam rows."""

import argparse
import json
from pathlib import Path
from struct import pack, unpack_from

from gen_joint_implicit_centered import centered_term, rounded_up
from gen_quadratic_head_chord_receipt import checks


ROOT = Path(__file__).resolve().parents[1]
BRIDGE = Path('data/handoff-2026-12-03/quadratic/bridge-to-d9')
DATA = BRIDGE / 'width1-seam489'
SEAM = 'HalfTerminalQuadraticUnitSeam489'
NS = 'OppermannP2.HalfTerminalQuadratic.UnitSeam489.HeadEnvelope'
SIZE = 6593
SCALE = 2**70
LOW_COUNT = 1216
CUTS = (0,51,82,101,112,119,123,125,126,127,128)


def write(path, content):
    path.parent.mkdir(parents=True,exist_ok=True)
    if not path.exists() or path.read_bytes() != content:
        path.write_bytes(content)


def load(fees_path, tail_path):
    fees = fees_path.read_bytes() if fees_path is not None else None
    tail = tail_path.read_bytes()
    ledger = [list(map(int,line.split())) for line in (ROOT/DATA/'shared-ledger.tsv').read_text().splitlines()]
    raw_masses = (ROOT/BRIDGE/'head-chords/bank-masses.bin').read_bytes()
    masses = [int.from_bytes(raw_masses[k:k+16],'little') for k in range(0,len(raw_masses),16)]
    if len(ledger)!=128 or len(masses)!=1312:
        raise ValueError('incorrect seam-row or reciprocal-mass count')
    head_words, first_tail, caps, budgets = [], [], [], []
    start = 0
    for i, (_, end, gross, square, _, _, _, carried, _) in enumerate(ledger):
        trim = end - 472
        if fees is not None:
            head_words.append(unpack_from(f'<{SIZE}Q',fees,start))
        first_tail.append(rounded_up(unpack_from('<Q',tail,8*(127-i))[0],trim))
        budget = gross-square-1861343
        budgets.append(budget)
        caps.append(budget-carried)
        start += 8*(trim-1600)
    if fees is not None and start != len(fees):
        raise ValueError('incorrect layout of the native fee rows')
    return masses, head_words, first_tail, caps, budgets


def read_tapes(path):
    words = path.read_bytes()
    size = SIZE*8
    if len(words) != size*(len(CUTS)-1):
        raise ValueError('incorrect layout of the packed head envelopes')
    return [unpack_from(f'<{SIZE}Q',words,i) for i in range(0,len(words),size)]


def charges(quote, masses):
    early = [rounded_up(q*m,SCALE) for q,m in zip(quote[:LOW_COUNT],masses[:LOW_COUNT],strict=True)]
    middle = [rounded_up(max(quote[k:k+4])*m,SCALE)
              for k,m in zip(range(LOW_COUNT,1600,4),masses[LOW_COUNT:],strict=True)]
    late = [centered_term(k,quote[k-1600],quote[k-1599]) for k in range(3200,8192)]
    return early,middle,late


def data_source(costs, last, budgets):
    header = f'''import OppermannP2.{SEAM}HeadReplay
import OppermannP2.HalfTerminalQuadraticSharedMomentVerified
import OppermannP2.HalfTerminalFiveReceiptArithmetic

namespace {NS}

open Lean Elab Term Finset LegendreP2.Elementary
open CompressedTail (costWindow joinCost middleCharge centeredCharge headPrefix headPrefix_of_replay)
open private treeExpr from OppermannP2.HalfTerminalQuadraticSharedMomentVerified
open private checkReceiptEquality from OppermannP2.HalfTerminalFiveReceiptArithmetic

set_option Elab.async false
set_option maxRecDepth 65000
set_option maxHeartbeats 0
set_option exponentiation.threshold 1500000

elab "unitHeadEnvelope%" : term => do
  let some directory := (System.FilePath.mk (← getFileName)).parent
    | throwError "missing head envelope source directory"
  let bytes ← IO.FS.readBinFile (directory / ".." / "{DATA}/head-envelopes.bin")
  unless bytes.size={8*SIZE*len(costs)} do throwError "incorrect head envelope tape length"
  return treeExpr bytes 0 {SIZE}

elab "unitHeadEnvelopeCost%" amount:num : term <= expected => do
  let start ← IO.monoNanosNow
  let proof ← checkReceiptEquality expected (mkNatLit amount.getNat)
  let stop ← IO.monoNanosNow
  logInfo m!"Head cost block {{(stop-start)/1000}} microseconds"
  return proof

private def headWords : WordTree := unitHeadEnvelope%

def tape (t k : ℕ) : ℕ :=
  let pos := {SIZE}*t+(k-1600)
  (headWords.lookup (pos/10) >>> (64*(pos%10))) % 2^64

def prefixWord (t : ℕ) : ℕ := (#[{','.join(map(str,costs))}] : Array ℕ)[t]!
def seamWord (t : ℕ) : ℕ := (#[{','.join(map(str,last))}] : Array ℕ)[t]!
def budgetWord (i : Fin 128) : ℕ := (#[{','.join(map(str,budgets))}] : Array ℕ)[i.val]!

def tapeIndex (i : Fin 128) : ℕ :=
  ((#[{','.join(map(str,CUTS[1:]))}] : Array ℕ).findIdx? (fun stop => i.val<stop)).getD 9

def heads (i : Fin 128) : ℕ → ℕ := tape (tapeIndex i)

theorem tapeIndex_fits : ∀ i : Fin 128, tapeIndex i<{len(costs)} := by decide +kernel

theorem seam_exact : ∀ t : Fin {len(costs)}, tape t.val 8192=seamWord t.val := by decide +kernel

theorem budget_words : ∀ i : Fin 128,
    prefixWord (tapeIndex i)+centeredFee 8192 (seamWord (tapeIndex i)) (firstTailFee i)+tailDebit i≤budgetWord i := by
  decide +kernel

#print axioms budget_words

end {NS}
'''
    return header


def receipt_source(index, chunks):
    lines = [f'import OppermannP2.{SEAM}HeadEnvelopeData','',f'namespace {NS}','',
             'open CompressedTail (costWindow joinCost middleCharge centeredCharge headPrefix headPrefix_of_replay)',
             'set_option Elab.async false','set_option maxHeartbeats 0','set_option maxRecDepth 60000','']
    low = sum(chunks[0])
    lines.extend([f'private theorem low{index} : lowWordFromBank (tape {index})={low} :=',
                  f'  unitHeadEnvelopeCost% {low}', ''])
    for name, fn, values, stride in zip(('middle','late'),('middleCharge','centeredCharge'),
                                       chunks[1:],(96,256),strict=True):
        name = name+str(index)
        lines.extend(line.replace('headCostCheck%', 'unitHeadEnvelopeCost%')
                     for line in checks(name,f'{fn} (tape {index})',values,stride))
    lines.extend([
        f'theorem prefix{index} : headPrefix (tape {index})=prefixWord {index} := by',
        f'  exact headPrefix_of_replay low{index} middle{index} late{index}', '',
        f'#print axioms prefix{index}', '',f'end {NS}','',
    ])
    return '\n'.join(lines)


def budget_source(count, last_debit):
    lines = [f'import OppermannP2.{SEAM}HeadEnvelopeParts.Tape{i}' for i in range(count)]
    cases = ' ∨ '.join(f't={i}' for i in range(count))
    lines.extend(['',f'namespace {NS}', '', 'open CompressedTail (headPrefix)', '',
                  'set_option Elab.async false', 'set_option maxRecDepth 50000',
                  'set_option maxHeartbeats 0', '', 'attribute [local irreducible] headPrefix tape', '',
                  f'private theorem prefix_exact (t : ℕ) (fit : t<{count}) : headPrefix (tape t)=prefixWord t := by',
                  f'  have possible : {cases} := by omega',
                  f'  rcases possible with {" | ".join(["rfl"] * count)}',
                  *[f'  · exact prefix{i}' for i in range(count)],'',
                  'theorem budget_eq_debit : ∀ i : Fin 128, budgetWord i=debitWord i := by decide +kernel','',
                  'theorem head_budget (i : Fin 128) : headDebit i (heads i)+tailDebit i≤debitWord i := by',
                  '  rw [headDebit_eq_prefix,heads,prefix_exact _ (tapeIndex_fits i)]',
                  f'  have seam := seam_exact (⟨tapeIndex i,tapeIndex_fits i⟩ : Fin {count})',
                  '  change tape (tapeIndex i) 8192=seamWord (tapeIndex i) at seam',
                  '  rw [seam,←budget_eq_debit i]', '  exact budget_words i','',
                  f'theorem last_exact : headDebit 127 (heads 127)={last_debit} := by',
                  f'  have lastIndex : tapeIndex 127={count-1} := by decide +kernel',
                  f'  have seam : tape {count-1} 8192=seamWord {count-1} := seam_exact ⟨{count-1},by decide⟩',
                  f'  rw [headDebit_eq_prefix,heads,lastIndex,prefix{count-1},seam]',
                  '  decide +kernel','',
                  '#print axioms head_budget','#print axioms last_exact','',f'end {NS}',''])
    return '\n'.join(lines)


def generate(fees, tail):
    masses, rows, first_tail, caps, budgets = load(fees,tail)
    groups = list(zip(CUTS,CUTS[1:]))
    if fees is None:
        tables = read_tapes(ROOT/DATA/'head-envelopes.bin')
    else:
        tables = [tuple(map(max,zip(*rows[first:stop],strict=True))) for first,stop in groups]
    sums, last, report = [], [], []
    for index,((first,stop),tape) in enumerate(zip(groups,tables,strict=True)):
        blocks = charges(tape,masses)
        total = sum(map(sum,blocks))
        slack = min(caps[i]-total-centered_term(8192,tape[-1],first_tail[i]) for i in range(first,stop))
        if slack<0:
            raise ValueError(f'head envelope exceeds the debit cap on rows {first}–{stop-1}')
        sums.append(total)
        last.append(tape[-1])
        report.append(dict(first=first,stop=stop,head_prefix=total,last_fee=tape[-1],minimum_slack=slack))
        write(ROOT/'OppermannP2'/f'{SEAM}HeadEnvelopeParts/Tape{index}.lean',receipt_source(index,blocks).encode())
    write(ROOT/DATA/'head-envelopes.bin',b''.join(pack(f'<{SIZE}Q',*tape) for tape in tables))
    write(ROOT/DATA/'head-envelopes.json',(json.dumps(report,indent=2)+'\n').encode())
    write(ROOT/'OppermannP2'/f'{SEAM}HeadEnvelopeData.lean',data_source(sums,last,budgets).encode())
    write(ROOT/'OppermannP2'/f'{SEAM}HeadEnvelope.lean',
          budget_source(len(tables),sums[-1]+centered_term(8192,last[-1],first_tail[-1])).encode())


if __name__ == '__main__':
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument('fees',type=Path,nargs='?')
    parser.add_argument('tail',type=Path,nargs='?')
    parser.add_argument('--packed',action='store_true',help='reuse the archived shared fee tapes')
    args = parser.parse_args()
    if args.packed:
        if args.fees is not None or args.tail is not None:
            parser.error('--packed takes no file arguments')
        generate(None,ROOT/DATA/'shared-compressed-tail.bin')
    else:
        if args.fees is None or args.tail is None:
            parser.error('provide both the native fees and tail tapes, or use --packed')
        generate(args.fees,args.tail)
