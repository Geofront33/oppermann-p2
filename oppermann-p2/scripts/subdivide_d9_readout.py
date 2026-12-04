#!/usr/bin/env python3
"""Split a generated D9 readout while preserving the public theorem."""

import argparse
from pathlib import Path
import re


CHECK = re.compile(r'theorem ([a-z]+_\d+) : ∀ i : Fin (\d+), (\w+) \((\d+)\+i.val\) := by\n  decide \+kernel')
IMPORT = 'import OppermannP2.FiniteIntervalReceipts\n'


def subdivide(path, limit, separate_files=False):
    source = path.read_text()
    found = CHECK.search(source)
    if found is None:
        start_at = source.find('\nprivate theorem ')
        end_at = source.find('\n\nend\n',start_at)
        assembled = re.search(r'theorem ([a-z]+_\d+) : ∀ i : Fin (\d+), (\w+) \((\d+)\+i.val\)', source)
        if start_at < 0 or end_at < 0 or assembled is None:
            raise ValueError(f'no generated readout in {path}')
        name, word_count, condition, first = assembled.groups()
        original = (f'theorem {name} : ∀ i : Fin {word_count}, {condition} ({first}+i.val) := by\n'
                    '  decide +kernel')
        source = source[:start_at]+'\n'+original+source[end_at:]
        found = CHECK.search(source)
    name, word_count, condition, first = found.groups()
    count, start = int(word_count), int(first)
    if not 0 < limit < count:
        raise ValueError('select a piece size strictly between zero and the original size')
    sizes = [(r,min(limit,count-r)) for r in range(0,count,limit)]
    proofs, modules = [], []
    for offset,size in sizes:
        proof = (f'theorem {name}_part{offset} : ∀ i : Fin {size}, {condition} ({start+offset}+i.val) := by\n'
                 '  decide +kernel')
        if separate_files:
            part = path.with_name(f'{path.stem}Part{offset}.lean')
            part.write_text(CHECK.sub(lambda _: proof, source, count=1))
            modules.append(part)
        else:
            proofs.append('private '+proof)
    lengths = '['+', '.join(str(size) for _,size in sizes)+']'
    parts = ''.join(f'.cons {name}_part{offset} (' for offset,_ in sizes)
    parts += f'.nil {start+count}'+')'*len(sizes)
    proofs.append(f'''theorem {name} : ∀ i : Fin {count}, {condition} ({start}+i.val) := by
  have ranges : OppermannP2.FiniteIntervalReceipts.Ranges {condition} {start} {lengths} :=
    {parts}
  intro i
  exact ranges.atIndex (Nat.le_add_right _ _) (by simpa using Nat.add_lt_add_left i.isLt {start})''')
    updated = CHECK.sub(lambda _: '\n\n'.join(proofs), source, count=1)
    if modules:
        declared = re.search(r'^import (.+)\.ReadoutDecisions$',updated,re.M)
        if declared is None:
            raise ValueError(f'no generated readout dependency in {path}')
        namespace = declared.group(1)
        updated = ''.join(f'import {namespace}.{part.stem}\n' for part in modules)+updated
    path.write_text(updated if IMPORT in source else IMPORT+updated)
    return modules


if __name__ == '__main__':
    cli = argparse.ArgumentParser(description=__doc__)
    cli.add_argument('receipt', type=Path)
    cli.add_argument('--limit', type=int, required=True)
    cli.add_argument('--separate-files', action='store_true')
    args = cli.parse_args()
    try:
        subdivide(args.receipt, args.limit, args.separate_files)
    except ValueError as error:
        cli.error(str(error))
