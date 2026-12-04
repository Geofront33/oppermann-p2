#!/usr/bin/env python3
"""Build the generated compact-band proof in dependency order."""

import argparse
import json
import os
from pathlib import Path
import re
import subprocess
from subdivide_d9_readout import subdivide


PROJECT = Path(__file__).resolve().parents[1]
IMPORT = re.compile(r'^(?:public )?import\s+([A-Za-z0-9_.]+)', re.MULTILINE)


def replay(band, through, memory, recover_memory=False, module_name=None, reuse_shapes=False):
    summary = json.loads((band/'summary.json').read_text())
    stem = module_name if module_name is not None else f"AdaptiveD9CompactBand{summary['anchor']}Through{summary['upper']}"
    band_module = f'OppermannP2.Analytic.{stem}'
    panels = [f'OppermannP2.Analytic.AdaptiveD9CompactD3.Shared{height}.' for height in summary['panel_heights']]
    generated = (band_module+'.', *panels)
    output = PROJECT/'.lake/build/lib/lean'
    env = os.environ.copy()
    search = [Path(p) for p in env.get('LEAN_PATH', '').split(os.pathsep) if p]
    if output not in search:
        search.append(output)
    env['LEAN_PATH'] = os.pathsep.join(str(p) for p in search)
    env['LEAN_NUM_THREADS'] = '1'
    visited = {}
    shapes = (f'{band_module}.Data', f'{band_module}.CheckedShapes')
    if reuse_shapes and any(not (output/Path(*module.split('.')).with_suffix('.olean')).is_file() for module in shapes):
        raise ValueError('The checked-shape checkpoint must already be built')

    def check(source, target):
        command = ['lean', '-j1', f'-M{memory}', '-o', str(target), str(source)]
        if not recover_memory:
            subprocess.run(command, cwd=PROJECT, env=env, check=True)
            return True
        result = subprocess.run(command, cwd=PROJECT, env=env, text=True,
                                stdout=subprocess.PIPE, stderr=subprocess.STDOUT)
        print(result.stdout, end='', flush=True)
        if result.returncode == 0:
            return True
        if 'excessive memory consumption' in result.stdout or 'maximum memory' in result.stdout:
            return False
        result.check_returncode()

    def recover(source):
        stem = source.stem
        if re.fullmatch(r'Mark\d+',stem):
            text = source.read_text()
            fast = list(re.finditer(r'^(?:private )?theorem fastMark_(\d+) : .*?^  exact fastMark_sound \(fastMark_\1 i\)$',
                                    text,re.MULTILINE|re.DOTALL))
            if len(fast)>1:
                imports = []
                private_moves = []
                for piece in fast:
                    name = f'{stem}Part{piece[1]}'
                    leaf = source.with_name(f'{name}.lean')
                    leaf.write_text(text[:fast[0].start()]+piece[0]+text[fast[-1].end():])
                    module = f'{band_module}.{name}'
                    build(module)
                    imports.append(f'import {module}\n')
                    if piece[0].startswith('private '):
                        private_moves.append((piece[1], module))
                if private_moves:
                    shapes_source = source.with_name('CheckedShapes.lean')
                    if shapes_source.is_file():
                        original = shapes_source.read_text()
                        updated = original
                        for index, module in private_moves:
                            command = f'open private fastMark_{index} from '
                            updated = updated.replace(f'{command}{band_module}.{stem}\n', f'{command}{module}\n')
                        if original != updated:
                            shapes_source.write_text(updated)
                source.write_text(''.join(imports))
                return True
            check = re.search(r'theorem (mark_\d+) : ∀ i : Fin (\d+), MarkCondition \((\d+)\+i.val\) := by\n  decide \+kernel',text)
            if check is not None and text.count('theorem mark_')==1 and int(check[2])>1:
                label,start,total = check[1],int(check[3]),int(check[2])
                size = total//2
                names = [f'{stem}Before',f'{stem}After']
                parts = [(start,size),(start+size,total-size)]
                for name,(first,count) in zip(names,parts,strict=True):
                    proof = (f'theorem {label}{name} : ∀ i : Fin {count}, MarkCondition ({first}+i.val) := by\n'
                             '  decide +kernel')
                    path = source.with_name(f'{name}.lean')
                    path.write_text(text[:check.start()]+proof+text[check.end():])
                    build(f'{band_module}.{name}')
                imports = ''.join(f'import {band_module}.{name}\n' for name in names)
                proof = f'''theorem {label} : ∀ i : Fin {total}, MarkCondition ({start}+i.val) := by
  intro i
  have room := i.isLt
  by_cases before : i.val<{size}
  · exact {label}{names[0]} ⟨i.val,before⟩
  · have coordinate : {start}+i.val={start+size}+(i.val-{size}) := by omega
    rw [coordinate]
    exact {label}{names[1]} ⟨i.val-{size},by omega⟩'''
                source.write_text(imports+text[:check.start()]+proof+text[check.end():])
                return True
        if stem.startswith('ReplayGroup'):
            choices = {
                'markreadout': 'MarkReadout', 'pairreadout': 'PairReadout',
                'mark': 'Mark', 'choice': 'Choice',
            }
            leaves = re.findall(r'^theorem (markreadout|pairreadout|mark|choice)_(\d+)\b',
                                source.read_text(), re.MULTILINE)
            if not leaves:
                return False
            imports = [f'{band_module}.{choices[tag]}{index}' for tag,index in leaves]
            for leaf in imports:
                build(leaf)
            source.write_text(''.join(f'import {leaf}\n' for leaf in imports))
            return True
        if re.fullmatch(r'(MarkReadout|PairReadout)\d+',stem):
            size = re.search(r'^theorem \w+ : ∀ i : Fin (\d+),',source.read_text(),re.MULTILINE)
            if size is None or int(size[1]) < 2:
                return False
            for part in subdivide(source, max(1,int(size[1])//4), separate_files=True):
                build(f'{band_module}.{part.stem}')
            return True
        return False

    def build(module):
        if module in visited:
            return visited[module]
        base = Path(*module.split('.'))
        source = PROJECT/base.with_suffix('.lean')
        target = output/base.with_suffix('.olean')
        existing = next((directory/base.with_suffix('.olean') for directory in search
                         if (directory/base.with_suffix('.olean')).is_file()), None)
        if not source.is_file() or existing is not None and not module.startswith(generated):
            visited[module] = existing
            return existing
        if reuse_shapes and module in shapes:
            if existing is None or existing.stat().st_mtime_ns < source.stat().st_mtime_ns:
                raise ValueError(f'The checked-shape checkpoint does not match the current source for {module}')
            visited[module] = existing
            return existing
        dependencies = [build(dep) for dep in IMPORT.findall(source.read_text())]
        last_change = max([source.stat().st_mtime_ns] +
                          [dep.stat().st_mtime_ns for dep in dependencies if dep is not None])
        if existing is not None and existing.stat().st_mtime_ns >= last_change:
            visited[module] = existing
            return existing
        target.parent.mkdir(parents=True, exist_ok=True)
        print(f'Checking {module}', flush=True)
        if not check(source, target):
            if not recover(source) or not check(source,target):
                raise ValueError(f'Lean exceeded its memory limit while building {module}')
        visited[module] = target
        return target

    final = f'{band_module}.{through}'
    if not (PROJECT/Path(*final.split('.')).with_suffix('.lean')).is_file():
        raise ValueError(f'generate {final} before replaying it')
    return build(final)


def main():
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument('band', type=Path)
    parser.add_argument('--through', default='Verified', help='build this last module in the band')
    parser.add_argument('--module-name', help='override the top-level generated band module name')
    parser.add_argument('--memory', type=int, default=9600, help='Lean interpreter memory limit in MiB')
    parser.add_argument('--recover-memory', action='store_true',
                        help='Split proof groups or individual receipts when Lean exceeds the memory limit.')
    parser.add_argument('--reuse-shapes', action='store_true',
                        help='Resume after Data and CheckedShapes have passed against compatible imports.')
    args = parser.parse_args()
    if (not re.fullmatch(r'[A-Za-z0-9_]+(?:\.[A-Za-z0-9_]+)*', args.through) or args.memory <= 0 or
            args.module_name is not None and not re.fullmatch(r'[A-Za-z0-9_]+',args.module_name)):
        parser.error('use a Lean module suffix and a positive memory limit')
    try:
        result = replay(args.band.resolve(), args.through, args.memory, args.recover_memory,
                        args.module_name, args.reuse_shapes)
    except (OSError, ValueError) as error:
        parser.error(str(error))
    print(result)


if __name__ == '__main__':
    main()
