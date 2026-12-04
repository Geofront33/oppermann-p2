#!/usr/bin/env python3
"""Group compact-band proof leaves without changing individual decisions."""

import argparse
import json
from pathlib import Path
import re


PROJECT = Path(__file__).resolve().parents[1]
LEAF = re.compile(r'(MarkReadout|PairReadout|Mark|Choice)(\d+)')


def group_source(directory, leaves):
    header, footer = None, None
    declarations = []
    for leaf in leaves:
        content = (directory / f'{leaf}.lean').read_text()
        preamble, marker, rest = content.partition('\ntheorem ')
        declaration, close, end = rest.partition('\nend\n')
        if not marker or not close or not declaration.rstrip().endswith('decide +kernel'):
            raise ValueError(f'{leaf} does not contain a generated kernel decision')
        if header is None:
            header, footer = preamble, end
        elif (header, footer) != (preamble, end):
            raise ValueError(f'{leaf} has a different proof scope')
        declarations.append(f'theorem {declaration.rstrip()}')
    return header + '\n' + '\n\n'.join(declarations) + '\n\nend\n' + footer


def group_imports(source, module, size, keep):
    lines = source.read_text().splitlines(keepends=True)
    leaves = {}
    for line in lines:
        prefix = f'import {module}.'
        if not line.startswith(prefix):
            continue
        leaf = line[len(prefix):].strip()
        match = LEAF.fullmatch(leaf)
        if match:
            kind, index = match.groups()
            if int(index) > keep.get(kind, -1):
                leaves.setdefault(kind, []).append(leaf)

    replacements = {}
    groups = {}
    for candidates in leaves.values():
        for first in range(0, len(candidates), size):
            batch = candidates[first:first + size]
            if len(batch) < 2:
                continue
            name = f'ReplayGroup{batch[0]}'
            groups[name] = group_source(source.parent, batch)
            replacements.update({f'import {module}.{leaf}\n': '' for leaf in batch})
            replacements[f'import {module}.{batch[0]}\n'] = f'import {module}.{name}\n'
    return groups, ''.join(replacements.get(line, line) for line in lines)


def write_changed(path, text):
    if not path.exists() or path.read_text() != text:
        path.write_text(text)


def main():
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument('band', type=Path)
    parser.add_argument('--size', type=int, default=4)
    parser.add_argument('--target', choices=('CheckedShapes', 'Verified'), action='append',
                        help='group imports of only this module, repeat to group both')
    parser.add_argument('--keep', metavar='LEAF', action='append', default=[],
                        help='retain separate imports of this kind through the given index, e.g. Mark152')
    args = parser.parse_args()
    if args.size < 2:
        parser.error('--size must be at least two')
    keep = {}
    for leaf in args.keep:
        match = LEAF.fullmatch(leaf)
        if not match:
            parser.error(f'invalid leaf name {leaf}')
        kind, index = match.groups()
        keep[kind] = max(int(index), keep.get(kind, -1))

    summary = json.loads((args.band / 'summary.json').read_text())
    stem = f"AdaptiveD9CompactBand{summary['anchor']}Through{summary['upper']}"
    module = f'OppermannP2.Analytic.{stem}'
    directory = PROJECT.joinpath(*module.split('.'))
    for name in args.target or ('CheckedShapes', 'Verified'):
        source = directory / f'{name}.lean'
        groups, content = group_imports(source, module, args.size, keep)
        for group, body in groups.items():
            write_changed(directory / f'{group}.lean', body)
        write_changed(source, content)
        print(f'{name}: {len(groups)} new proof groups')


if __name__ == '__main__':
    main()
