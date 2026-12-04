#!/usr/bin/env python3
"""Replay the high D9 harmonic ledger with four sums per Lean process."""

import csv
import os
import subprocess
import tempfile
from pathlib import Path


PROJECT = Path(__file__).resolve().parent
PREFIX = Path('OppermannP2/Analytic')
GENERATED = Path('HighMarkedChecks')
NAMESPACE = 'OppermannP2.HighMarkedHarmonic'
READOUT = 'HighMarkedHarmonicReadout'
TOTAL = 'Aggregated'


def load_rows():
    with (PROJECT / 'data/high-3555-harmonic.tsv').open(newline='') as stream:
        rows = [tuple(map(int, row)) for row in list(csv.reader(stream, delimiter='\t'))[1:]]
    endpoint = 359
    for start, count, _ in rows:
        if start != endpoint or not 0 < count <= 32:
            raise ValueError(f'invalid harmonic row at {start}')
        endpoint += count
    if endpoint != 1745:
        raise ValueError(f'incomplete harmonic ledger through {endpoint}')
    return rows


def join_rows(rows, declarations):
    if len(rows) == 1:
        index, (start, count, value) = rows[0]
        return start, count, value, f'checkedChunk{index}'
    left, right = rows[:len(rows) // 2], rows[len(rows) // 2:]
    start, a, lo, first = join_rows(left, declarations)
    _, b, hi, second = join_rows(right, declarations)
    name = f'joinAt{start}Count{a+b}'
    declarations.append(f'private theorem {name} : rowSum {start} {a+b} = {lo+hi} :=\n'
                        f'  rowSum_append_eq {start} {a} {b} {lo} {hi} {lo+hi} {first} {second} rfl\n')
    return start, a + b, lo + hi, name


def main():
    rows = load_rows()
    work = Path(tempfile.mkdtemp(prefix='oppermann-high-mark-'))
    lib = work / 'oleans'
    (lib / GENERATED).mkdir(parents=True)
    (work / GENERATED).mkdir(parents=True)
    local = PROJECT / '.lake/build/lib/lean'
    paths = [str(lib), str(PROJECT.parent / 'legendre-p2/lean/.lake/build/lib/lean'),
             str(local), os.environ.get('LEAN_PATH', '')]
    env = dict(os.environ, LEAN_NUM_THREADS='1', LEAN_PATH=os.pathsep.join(filter(None, paths)))
    print(f'Harmonic replay directory: {work}', flush=True)

    def build(module, source, root, out):
        log_file = work / f'{module}.log'
        with log_file.open('w') as log:
            result = subprocess.run(['lean', '-j1', '-M8192', f'--root={root}',
                                     '-o', out, source], cwd=PROJECT, env=env,
                                    stdout=log, stderr=subprocess.STDOUT, check=False)
        if result.returncode != 0:
            raise SystemExit(f'Lean failed for {module}. See {log_file}.')

    def generate(module, imports, body):
        source = work / GENERATED / f'{module}.lean'
        source.write_text('\n'.join(f'import {dep}' for dep in imports)
                          + f'\n\nnamespace {NAMESPACE}\n\n'
                          + 'set_option maxRecDepth 60000\nset_option maxHeartbeats 0\n\n'
                          + body + f'\nend {NAMESPACE}\n')
        build(module, source, work, lib / GENERATED / f'{module}.olean')

    build(READOUT, PROJECT / PREFIX / f'{READOUT}.lean', PROJECT, local / PREFIX / f'{READOUT}.olean')
    modules = []
    for first in range(0, len(rows), 4):
        chunk = f'Chunk{first // 4:02}'
        body = []
        for i, (start, count, value) in enumerate(rows[first:first + 4], start=first):
            body.append(f'theorem checkedChunk{i} : rowSum {start} {count} = {value} := by decide +kernel\n')
        generate(chunk, [f'OppermannP2.Analytic.{READOUT}'], '\n'.join(body))
        modules.append(f'{GENERATED}.{chunk}')
        last_start, last_count, _ = rows[min(first + 3, len(rows) - 1)]
        print(f'Checked through prime bit {last_start + last_count - 1}', flush=True)

    declarations = ['attribute [local irreducible] rowSum mainWord\n']
    start, count, value, proof = join_rows(list(enumerate(rows)), declarations)
    if (start, count, value) != (359, 1386, 8438079651925):
        raise ValueError(f'unexpected harmonic ledger {start, count, value}')
    declarations.append(f'theorem checkedTotal : (Finset.Ico 359 1745).sum mainWord = {value} :=\n'
                        f'  (rowSum_eq 359 1386).symm.trans {proof}\n\n#print axioms checkedTotal\n')
    generate(TOTAL, modules, '\n'.join(declarations))
    print((work / f'{TOTAL}.log').read_text().rstrip(), flush=True)


if __name__ == '__main__':
    main()
