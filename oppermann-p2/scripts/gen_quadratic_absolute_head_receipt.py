#!/usr/bin/env python3
"""Generate kernel receipts for the two wide-16 head endpoints and their correction."""

from struct import iter_unpack

from check_quadratic_head_chords import CENTERED, LOW, MIDDLE, SCALE, SEAM, SIZE
from check_quadratic_uncentered_shared import bin_charge, old_endpoint
from gen_joint_implicit_centered import rounded_up
from gen_quadratic_head_chord_receipt import DATA, HEADER, ROOT, checks


def receipt(tape, masses, index):
    cutoff = MIDDLE-LOW
    low = sum(rounded_up(tape[j]*masses[j],SCALE) for j in range(cutoff))
    middle = [rounded_up(max(tape[j:j+4])*mass,SCALE) for j,mass in
              zip(range(cutoff,CENTERED-LOW,4),masses[cutoff:],strict=True)]
    high = [bin_charge(k,tape[k-LOW],tape[k+1-LOW]) for k in range(CENTERED,SEAM)]
    anchor = old_endpoint(tape[CENTERED-LOW],CENTERED)
    yield f'private theorem low{index} : lowWordFromBank (tape {index})={low} :=\n  headCostCheck% {low}\n'
    yield from checks(f'middle{index}',f'middleCharge (tape {index})',middle,96)
    yield from checks(f'high{index}',f'absoluteCharge (tape {index})',high,256)
    yield (f'private theorem anchor{index} : up (tape {index} 3200*endpointNumerator) (endpointDenominator 3200)={anchor} :=\n'
           f'  headCostCheck% {anchor}\n')
    yield (f'theorem cost{index} : absolutePrefix (tape {index})={low+sum(middle)+anchor+sum(high)} :=\n'
           f'  absolutePrefix_of_replay low{index} middle{index} anchor{index} high{index}\n')
    yield f'#print axioms cost{index}\n'


def main():
    source = DATA.parent/'two-channel-wide16'
    bank = (ROOT/DATA/'bank-masses.bin').read_bytes()
    tapes = [word for word, in iter_unpack('<Q',(ROOT/source/'head-chord.bin').read_bytes())]
    if len(bank) != 16*1312 or len(tapes) != 3*SIZE:
        raise ValueError('incorrect mass or fee tape length')
    masses = [int.from_bytes(bank[j:j+16],'little') for j in range(0,len(bank),16)]
    header = (HEADER.replace('@DATA@',str(source))
              .replace('HalfTerminalQuadraticHeadCostReplay','HalfTerminalQuadraticAbsoluteHead',1)
              .replace('three endpoint tapes and the two chord corrections','two endpoint tapes and one chord correction')
              .replace('HeadChordData','AbsoluteHeadData').replace('headChordTable%','absoluteHeadTable%')
              .replace('head-chords.bin','head-chord.bin').replace('32965','19779')
              .replace('3297','1978').replace('replicate 40','replicate 8')
              .replace('open Lean Elab Term','open Lean Elab Term\nopen LegendreP2.Elementary (up)'))
    parts = [header]
    for i in range(3):
        parts.extend(receipt(tapes[i*SIZE:(i+1)*SIZE],masses,i))
    parts.append('end OppermannP2.HalfTerminalQuadratic.CompressedTail.AbsoluteHeadData\n')
    module = ROOT/'OppermannP2/HalfTerminalQuadraticAbsoluteHeadTables.lean'
    module.write_text('\n'.join(parts).replace('headCostCheck%','absoluteHeadCostCheck%'))


if __name__ == '__main__':
    main()
