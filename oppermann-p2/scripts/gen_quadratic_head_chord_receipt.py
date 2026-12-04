#!/usr/bin/env python3
"""Generate the five shared head costs from the compact quote and mass tapes."""

import argparse
from pathlib import Path
from struct import iter_unpack

from check_quadratic_head_chords import CENTERED, LOW, MIDDLE, SCALE, SEAM, SIZE
from gen_joint_implicit_centered import centered_term, rounded_up


ROOT = Path(__file__).resolve().parents[1]
DATA = Path('data/handoff-2026-12-03/quadratic/bridge-to-d9/head-chords')
DEST = Path('OppermannP2/HalfTerminalQuadraticHeadChordTables.lean')


HEADER = '''import OppermannP2.HalfTerminalQuadraticHeadCostReplay
import OppermannP2.HalfTerminalQuadraticSharedMomentVerified
import OppermannP2.HalfTerminalFiveReceiptArithmetic

/-! Integer receipts for the three endpoint tapes and the two chord corrections. -/

namespace OppermannP2.HalfTerminalQuadratic.CompressedTail.HeadChordData

open Lean Elab Term
open private treeExpr from OppermannP2.HalfTerminalQuadraticSharedMomentVerified
open private checkReceiptEquality from OppermannP2.HalfTerminalFiveReceiptArithmetic

set_option Elab.async false
set_option maxRecDepth 50000
set_option maxHeartbeats 0
set_option exponentiation.threshold 1500000

private def dataPath : TermElabM System.FilePath := do
  let some sourceDir := (System.FilePath.mk (← getFileName)).parent
    | throwError "missing head chord source directory"
  return sourceDir / ".." / "@DATA@"

elab "headChordTable%" : term => do
  let bytes ← IO.FS.readBinFile ((← dataPath) / "head-chords.bin")
  unless bytes.size=8*32965 do throwError "incorrect head chord tape length"
  return treeExpr (bytes ++ ByteArray.mk (Array.replicate 40 0)) 0 3297

private def packedTapes : WordTree := headChordTable%

def tape (t k : ℕ) : ℕ :=
  let position := 6593*t+(k-1600)
  (packedTapes.lookup (position/10) >>> (64*(position%10))) % 2^64

elab "headCostCheck%" amount:num : term <= expected => do
  let start ← IO.monoNanosNow
  let proof ← checkReceiptEquality expected (mkNatLit amount.getNat)
  let stop ← IO.monoNanosNow
  logInfo m!"Head cost block {(stop-start)/1000} microseconds"
  return proof
'''


def join(items):
    if len(items) == 1:
        return items[0]
    cut = len(items)//2
    return f'(joinCost rfl {join(items[:cut])} {join(items[cut:])})'


def checks(name, charge, values, stride):
    proofs = []
    for start in range(0, len(values), stride):
        stop = min(start+stride, len(values))
        proof = f'{name}Block{len(proofs)}'
        total = sum(values[start:stop])
        proofs.append(proof)
        yield f'private theorem {proof} : costWindow ({charge}) {start} {stop-start}={total} :=\n  headCostCheck% {total}\n'
    yield f'private theorem {name} : costWindow ({charge}) 0 {len(values)}={sum(values)} :=\n  {join(proofs)}\n'


def receipt(tape, masses, index):
    cutoff = MIDDLE-LOW
    low = [rounded_up(tape[j]*masses[j], SCALE) for j in range(cutoff)]
    middle = [rounded_up(max(tape[j:j+4])*mass, SCALE) for j, mass in
              zip(range(cutoff, CENTERED-LOW, 4), masses[cutoff:], strict=True)]
    high = [centered_term(k, tape[k-LOW], tape[k+1-LOW]) for k in range(CENTERED, SEAM)]
    yield (f'private theorem low{index} : lowWordFromBank (tape {index})={sum(low)} :=\n'
           f'  headCostCheck% {sum(low)}\n')
    yield from checks(f'middle{index}', f'middleCharge (tape {index})', middle, 96)
    yield from checks(f'high{index}', f'centeredCharge (tape {index})', high, 256)
    cost = sum(low)+sum(middle)+sum(high)
    yield (f'theorem cost{index} : headPrefix (tape {index})={cost} :=\n'
           f'  headPrefix_of_replay low{index} middle{index} high{index}\n')
    yield f'#print axioms cost{index}\n'


def main():
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument('--output', type=Path, default=ROOT/DEST)
    args = parser.parse_args()
    bank = (ROOT/DATA/'bank-masses.bin').read_bytes()
    tapes = [word for word, in iter_unpack('<Q', (ROOT/DATA/'head-chords.bin').read_bytes())]
    if len(bank) != 16*1312 or len(tapes) != 5*SIZE:
        raise ValueError('invalid head mass or quote tape length')
    masses = [int.from_bytes(bank[j:j+16], 'little') for j in range(0, len(bank), 16)]
    contents = [HEADER.replace('@DATA@', str(DATA))]
    for i in range(5):
        contents.extend(receipt(tapes[i*SIZE:(i+1)*SIZE], masses, i))
    contents.append('end OppermannP2.HalfTerminalQuadratic.CompressedTail.HeadChordData\n')
    args.output.write_text('\n'.join(contents))


if __name__ == '__main__':
    main()
