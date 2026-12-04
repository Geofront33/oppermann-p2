#!/usr/bin/env python3
"""Adapt the archived, kernel-checked scans to arbitrary finite-bridge rows."""

import argparse
from dataclasses import dataclass
from pathlib import Path
import re


PROJECT = Path(__file__).resolve().parents[1]
SOURCE = PROJECT / 'OppermannP2'
NAMESPACE = 'OppermannP2.HalfTerminalQuadratic'
WIDE = f'{NAMESPACE}.Rebate800WideRows'
ORIGINAL = 'HalfTerminalQuadraticRebate800OrdinaryScan'
BINDERS = {
    'scanReads': 'reuse_scan',
    'scanReadsMixed': 'reuse_mixed_scan',
    'scanReadsQuadratic': 'reuse_quadratic_scan',
    'scanReadsFullQuadratic': 'reuse_full_quadratic_scan',
}


@dataclass(frozen=True)
class Receipt:
    source: str
    name: str
    start: int
    stop: int
    prior: str
    binder: str
    packed_tape: tuple[int, int] | None

    @property
    def output(self):
        return f'{self.name}.packed'


def archived_modules():
    text = (SOURCE / 'FiniteTerminalHead/VerifiedPrefix.lean').read_text()
    through38 = ['Reads6To10', 'Batch10To22', 'Batch22To38']
    return [*(ORIGINAL + suffix for suffix in through38),
            *re.findall(rf'^import OppermannP2\.({ORIGINAL}\w+)$', text, re.MULTILINE)]


def receipts(module):
    text = (SOURCE / f'{module}.lean').read_text()
    namespace = re.compile(
        rf'^namespace {re.escape(NAMESPACE)}\.(Rebate800OrdinaryScan(?:PackedHead)?Reads(\d+)To(\d+))$',
        re.MULTILINE,
    )
    for match in namespace.finditer(text):
        name, start, stop = match[1], int(match[2]), int(match[3])
        block = text[match.end():text.index(f'\nend {NAMESPACE}.{name}', match.end())]
        proof = re.search(r'^theorem checked : (scanReads\w*) reads (\d+) (\S+) plans\s*=\s*some endpoint',
                          block, re.MULTILINE)
        if not proof or int(proof[2]) != start:
            raise ValueError(f'unknown archived receipt format in {module}.{name}')
        packed_head = 'PackedHead' in name
        binder = 'reuse_packed_head_scan' if packed_head else BINDERS[proof[1]]
        tape = None
        if packed_head:
            info = re.search(r'headAt (\d+) \(ordinaryHeadBands% (\d+),(\d+)\)', block)
            if not info or info[1] != info[2]:
                raise ValueError(f'unknown archived head tape in {module}.{name}')
            tape = (int(info[1]), int(info[3]))
        yield Receipt(module, name, start, stop, proof[3], binder, tape)


def render_batch(batch):
    first, last = batch[0], batch[-1]
    module = f'Batch{first.start}To{last.stop}'
    imports = dict.fromkeys(receipt.source for receipt in batch)
    definitions = 'routing_checked headAt' if any(r.packed_tape for r in batch) else 'routing_checked'
    lines = [
        'import OppermannP2.HalfTerminalQuadraticRebate800WideStages',
        *(f'import OppermannP2.{source}' for source in imports),
        '', f'namespace {WIDE}.{module}',
        f'open Rebate800StageReads ({definitions})',
        'set_option Elab.async false', 'set_option maxRecDepth 55000', 'set_option maxHeartbeats 3000000',
    ]
    for r in batch:
        lines += [
            '',
            f'private theorem replay{r.start} : WideCertifiedBlock 25000 {r.start} {r.stop}',
            f'    {r.prior} {r.output} := by',
        ]
        if r.packed_tape:
            start, length = r.packed_tape
            lines += [
                f'  apply {r.binder} (columns := headAt {start} (ordinaryHeadBands% {start}, {length}))',
                f'    {r.name}.checked',
                '  · intro slot low high',
                f'    have stop : slot ≤ {r.stop} := high',
                '    interval_cases slot <;> decide +kernel',
            ]
        else:
            lines.append(f'  apply {r.binder} {r.name}.checked')
        lines += [
            '  · exact headSliceFor_of_check (by decide +kernel) (by decide +kernel) (by decide +kernel)',
            '  · exact routing_checked',
        ]
    joined = f'replay{first.start}' + ''.join(f' |>.append replay{r.start}' for r in batch[1:])
    lines += ['', f'theorem replay : WideCertifiedBlock 25000 {first.start} {last.stop}',
              f'    {first.prior} {last.output} :=', f'  {joined}', '', f'end {WIDE}.{module}', '']
    return module, '\n'.join(lines)


def render_assembly(batches):
    first, last = batches[0][0], batches[-1][-1]
    modules = [f'Batch{batch[0].start}To{batch[-1].stop}' for batch in batches]
    joined = f'{modules[0]}.replay' + ''.join(f'\n    |>.append {module}.replay' for module in modules[1:])
    lines = ['import OppermannP2.HalfTerminalQuadraticRebate800WideStageSeed',
             *(f'import OppermannP2.FiniteTerminalWide.{module}' for module in modules), '',
             f'namespace {WIDE}', 'set_option Elab.async false', 'set_option maxRecDepth 55000', '',
             f'private theorem reused : WideCertifiedBlock 25000 {first.start} {last.stop}',
             f'    {first.prior} {last.output} :=', f'  {joined}', '',
             f'theorem wideStages_verified : WideCoveredStages 25000 0 {last.stop+1} :=',
             '  first_seven_wide.append (reused wide_anchor6).1', '',
             '#print axioms wideStages_verified', '', f'end {WIDE}', '']
    return '\n'.join(lines)


def render_tail_batch(batch):
    first, last = batch[0], batch[-1]
    module = f'Batch{first.start}To{last.stop}'
    imports = dict.fromkeys(receipt.source for receipt in batch)
    binders = {
        'reuse_full_quadratic_scan': 'reuse_tail_full_quadratic_scan',
        'reuse_packed_head_scan': 'reuse_tail_packed_head_scan',
    }
    terms = [f'({binders[r.binder]} {r.name}.checked routing_checked)' for r in batch]
    lines = [
        'import OppermannP2.HalfTerminalQuadraticStock64TailStages',
        *(f'import OppermannP2.{source}' for source in imports),
        '', f'namespace {WIDE}.Stock64TailStages.{module}',
        'open Rebate800StageReads (routing_checked)',
        'set_option Elab.async false', 'set_option maxRecDepth 55000',
        '', f'theorem replay : TailCertifiedBlock 25000 {first.start} {last.stop}',
        f'    {first.prior} {last.output} :=',
        f'  {terms[0]}', *(f'    |>.append {term}' for term in terms[1:]),
        '', f'end {WIDE}.Stock64TailStages.{module}', '',
    ]
    return module, '\n'.join(lines)


def main():
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument('--output', type=Path, default=SOURCE / 'FiniteTerminalWide')
    parser.add_argument('--through', type=int, default=2336)
    parser.add_argument('--archives-per-batch', type=int, default=4,
                        help='check several archived modules in one Lean invocation')
    parser.add_argument('--tail-from', type=int,
                        help='generate tail-only projections from a batch boundary')
    arguments = parser.parse_args()
    count = arguments.archives_per_batch
    if count < 1:
        parser.error('--archives-per-batch must be positive')
    archives = [[r for r in receipts(module) if r.stop <= arguments.through] for module in archived_modules()]
    archives = [archive for archive in archives if archive]
    batches = [[r for archive in archives[first:first+count] for r in archive]
               for first in range(0, len(archives), count)]
    trajectory = [r for batch in batches for r in batch]
    end = 6
    for r in trajectory:
        if r.start != end:
            raise ValueError(f'archived scans are not consecutive at stages {end} and {r.start}')
        end = r.stop
    if end != arguments.through:
        raise ValueError(f'archive ends at stage {end}, expected {arguments.through}')
    if arguments.tail_from is not None:
        if arguments.output == SOURCE / 'FiniteTerminalWide':
            parser.error('--tail-from needs a separate --output directory')
        if arguments.tail_from not in {batch[0].start for batch in batches}:
            parser.error('--tail-from must start at a batch boundary')
        batches = [batch for batch in batches if arguments.tail_from <= batch[0].start]
        arguments.output.mkdir(parents=True, exist_ok=True)
        for batch in batches:
            filename, body = render_tail_batch(batch)
            (arguments.output / f'{filename}.lean').write_text(body)
        print(f'{sum(map(len, batches))} tail receipts in {len(batches)} batches through stage {end}')
        return
    arguments.output.mkdir(parents=True, exist_ok=True)
    for batch in batches:
        filename, body = render_batch(batch)
        (arguments.output / f'{filename}.lean').write_text(body)
    (arguments.output / 'VerifiedStages.lean').write_text(render_assembly(batches))
    print(f'{len(trajectory)} archived scan receipts in {len(batches)} batches through stage {end}')


if __name__ == '__main__':
    main()
