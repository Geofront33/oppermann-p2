#!/usr/bin/env python3
"""Generate a Lean join of consecutive marked replay batches."""

import argparse
from pathlib import Path
import re

ROOT = Path(__file__).resolve().parent.parent
PATTERN = re.compile(r'HalfTerminalQuadratic(Rebate800OrdinaryScan(?:PackedHead)?(?:Batch|Reads)(\d+)To(\d+))\.olean')


def chain(compiled, bound, sources=ROOT/'OppermannP2', prefer_packed_head=False):
    edges = []
    for path in compiled.glob('HalfTerminalQuadraticRebate800OrdinaryScan*To*.olean'):
        match = PATTERN.fullmatch(path.name)
        if match is None:
            continue
        name, first, last = match.group(1), int(match.group(2)), int(match.group(3))
        source = sources / (path.stem + '.lean')
        if first < last <= bound and source.is_file():
            independent = 'theorem certified : Rebate800StageReads.CertifiedBlock' in source.read_text()
            edges.append((first, last, name, independent))
    reached = {(38, False): ()}

    def path_cost(path):
        packed_span = sum(last-first for first,last,name,_ in path if 'PackedHead' in name)
        return len(path), -packed_span if prefer_packed_head else packed_span

    for first, last, name, independent in sorted(edges):
        for prior in (False, True) if independent else (False,):
            if (first, prior) not in reached:
                continue
            key = (last, independent)
            candidate = reached[(first, prior)] + ((first, last, name, independent),)
            if key not in reached or path_cost(candidate) < path_cost(reached[key]):
                reached[key] = candidate
    end, independent = min(reached, key=lambda key: (-key[0], path_cost(reached[key])))
    return end, reached[(end, independent)]


def render(last, modules):
    lines = ['import OppermannP2.FiniteTerminalHead.FirstThirtyNineCoverage',
             *(f'import OppermannP2.HalfTerminalQuadratic{name}' for _, _, name, _ in modules), '',
             'namespace OppermannP2.HalfTerminalQuadratic.Rebate800StageReads', '',
             f'abbrev verifiedStage := {last}', '']
    previous = 'first_thirty_nine'
    latest_state = 'Rebate800OrdinaryScanBatch22To38.state'
    conditional = None
    for index, (first, stop, name, independent) in enumerate(modules, 1):
        if independent:
            if conditional is None:
                start = first
                anchor = f'Rebate800OrdinaryBoundary{first}.packed'
                lines.extend([f'private theorem knownAnchor : AnchorSound {first} {anchor} :=',
                              f'  {latest_state}', ''])
                applied = f'{name}.certified'
            else:
                applied = f'{conditional}.append {name}.certified'
            conditional = f'block{index}'
            lines.extend([f'private theorem {conditional} : CertifiedBlock 25000 {start} {stop}',
                          f'    Rebate800OrdinaryBoundary{start}.packed Rebate800OrdinaryBoundary{stop}.packed :=',
                          f'  {applied}', ''])
        else:
            lines.extend([f'private theorem prefix{index} : CoveredStages 25000 0 {stop+1} :=',
                          f'  {previous}.append {name}.covered', ''])
            previous = f'prefix{index}'
            latest_state = f'{name}.state'
    rest = f'.append ({conditional} knownAnchor).1' if conditional else ''
    lines.extend(['theorem verified_prefix : CoveredStages 25000 0 (verifiedStage+1) :=',
                  f'  {previous}{rest}', '', '#print axioms verified_prefix', '',
                  'end OppermannP2.HalfTerminalQuadratic.Rebate800StageReads', ''])
    return '\n'.join(lines)


def main():
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument('--through', type=int, default=2336)
    parser.add_argument('--compiled', type=Path, default=ROOT/'.lake/build/lib/lean/OppermannP2')
    parser.add_argument('--sources', type=Path, default=ROOT/'OppermannP2')
    parser.add_argument('--prefer-packed-head', action='store_true',
                        help='prefer more stages with packed head checks among shortest complete joins')
    parser.add_argument('--output', type=Path, default=ROOT/'OppermannP2/FiniteTerminalHead/VerifiedPrefix.lean')
    args = parser.parse_args()
    if args.through < 38:
        parser.error('the generated prefix starts with the verified stage 38 checkpoint')
    last, names = chain(args.compiled, args.through, args.sources, args.prefer_packed_head)
    args.output.write_text(render(last, names))
    print(f'Stages 0–{last} from {len(names)} additional verified source modules')


if __name__ == '__main__':
    main()
