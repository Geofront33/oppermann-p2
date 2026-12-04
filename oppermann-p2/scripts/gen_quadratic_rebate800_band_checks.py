#!/usr/bin/env python3
"""Write bounded-size kernel checks and the single head-band cover theorem."""

from pathlib import Path

ROOT = Path(__file__).resolve().parent.parent / 'OppermannP2/FiniteTerminalHead'
NAMESPACE = 'OppermannP2.HalfTerminalQuadratic.Rebate800RightEndpoints'
START, STOP, GUARD = 1600, 8193, 25000
MODULE_SIZE, CHECK_SIZE = 512, 32


def group(first, stop):
    namespace = f'HeadBandTape{first}'
    lines = ['import OppermannP2.HalfTerminalQuadraticRebate800BandTape', '',
             f'namespace {NAMESPACE}.{namespace}', '', 'set_option Elab.async false',
             'set_option maxRecDepth 60000', 'set_option maxHeartbeats 0', '']
    starts = list(range(first, stop, CHECK_SIZE))
    for index, begin in enumerate(starts):
        count = min(stop-begin, CHECK_SIZE)
        lines += [f'private def words{index} : List BandColumn := ordinaryHeadBands% {begin}, {count}',
                  f'private theorem covers{index} : checkBandSlice {GUARD} {begin} words{index} = true :=',
                  '  by decide +kernel', '']
    for index in reversed(range(len(starts))):
        if index > 0:
            lines += [f'private def suffix{index} : List BandColumn := words{index} ++ '
                      + ('[]' if index+1 == len(starts) else f'suffix{index+1}')]
            lines += [f'private theorem verified{index} : checkBandSlice {GUARD} {starts[index]} suffix{index} = true :=',
                      f'  checkBandSlice_append covers{index} '
                      + ('rfl' if index+1 == len(starts) else f'verified{index+1}'), '']
    lines += ['def columns : List BandColumn := words0 ++ suffix1',
              f'theorem covers : checkBandSlice {GUARD} {first} columns = true :=',
              '  checkBandSlice_append covers0 verified1', '',
              f'theorem length_eq : columns.length = {stop-first} := by decide +kernel', '',
              '#print axioms covers', '', f'end {NAMESPACE}.{namespace}', '']
    (ROOT / f'{namespace}.lean').write_text('\n'.join(lines))
    return namespace


def all_groups(groups):
    lines = [*(f'import OppermannP2.FiniteTerminalHead.{name}' for name in groups), '',
             f'namespace {NAMESPACE}.OrdinaryHeadGeometry', '', 'set_option Elab.async false',
             'set_option maxRecDepth 60000', 'set_option maxHeartbeats 0', '']
    for index, name in reversed(list(enumerate(groups))):
        start = START + index*MODULE_SIZE
        right = index+1 < len(groups)
        if index != 0:
            lines += [f'private def suffix{index} : List BandColumn := {name}.columns'
                      + (f' ++ suffix{index+1}' if right else ''),
                      f'private theorem verified{index} : checkBandSlice {GUARD} {start} suffix{index} = true := ',
                      f'  checkBandSlice_append {name}.covers'
                      if right else f'  {name}.covers']
            if right:
                lines[-1] = f'  checkBandSlice_append {name}.covers (by rw [{name}.length_eq]; exact verified{index+1})'
            lines.append('')
    lines += [f'def columns : List BandColumn := {groups[0]}.columns ++ suffix1', '',
              f'theorem covers : checkBandSlice {GUARD} {START} columns = true :=',
              f'  checkBandSlice_append {groups[0]}.covers (by rw [{groups[0]}.length_eq]; exact verified1)',
              '', f'theorem length_eq : columns.length = {STOP-START} := by decide +kernel', '',
              '#print axioms covers', '', f'end {NAMESPACE}.OrdinaryHeadGeometry', '']
    (ROOT / 'OrdinaryHeadGeometry.lean').write_text('\n'.join(lines))


def main():
    ROOT.mkdir(parents=True, exist_ok=True)
    all_groups([group(first, min(first+MODULE_SIZE, STOP)) for first in range(START, STOP, MODULE_SIZE)])


if __name__ == '__main__':
    main()
