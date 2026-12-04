#!/usr/bin/env python3
"""Extract or replay the sparse address closure of the actual stage-3204 sample."""

import argparse
from itertools import groupby
import json
from pathlib import Path
from struct import iter_unpack, unpack_from

from scout_compressed_quadratic_stage_routes import group, unpack_checkpoint


ROOT = Path(__file__).resolve().parents[1]
DATA = ROOT / 'data/handoff-2026-12-03/quadratic/bridge-to-d9/late-window-3204'
FIRST, LAST = 3200, 3204
ADDRESS, COUNT, STOP = 13267, 12, 34048


def extract(native):
    groups = {i: group(native / str(i)) for i in range(FIRST, LAST + 1)}
    addresses = {LAST: set(range(ADDRESS, ADDRESS + COUNT))}
    for i in range(LAST, FIRST, -1):
        score, size, *_ = groups[i]
        addresses[i-1] = {s+j*score for s in addresses[i] for j in range(max(2, size)+1)
                          if s+j*score < STOP}

    frames = []
    for i in range(FIRST, LAST+1):
        folder = native / str(i)
        words = unpack_checkpoint(folder / 'checkpoint.bin')
        codes = [x for x, in iter_unpack('<I', (folder / 'offer-choices.bin').read_bytes())]
        score, *_ = groups[i]
        windows = []
        sorted_addresses = sorted(addresses[i])
        for _, run in groupby(enumerate(sorted_addresses), key=lambda item: item[1]-item[0]):
            selected = [address for _, address in run]
            rows = [[value if column < 2 or s >= (column//2)*score else 0
                     for column, value in enumerate(words[s])] for s in selected]
            windows.append(dict(first=selected[0], rows=rows, choices=[codes[s] for s in selected]))
        frames.append(dict(stage=i, score=score, windows=windows))
    return frames


def verify_endpoints(frames):
    for frame, filename, count in ((frames[0], 'anchor.bin', STOP-ADDRESS),
                                   (frames[-1], 'endpoint.bin', COUNT)):
        tape = (DATA / filename).read_bytes()
        for window in frame['windows']:
            for index, row in enumerate(window['rows']):
                lane = window['first'] + index - ADDRESS
                for column, value in enumerate(row):
                    expected = unpack_from('<Q', tape, 8*(column*count+lane))[0]
                    if column == 1:
                        value = -value
                    if value % 2**64 != expected:
                        raise ValueError(f'archived {filename} mismatch at address {lane+ADDRESS}, column {column}')


def array(values):
    return '#[' + ','.join(str(value) for value in values) + ']'


def lean_source(frames):
    lines = ['import OppermannP2.HalfTerminalQuadraticSparseReplay',
             'import OppermannP2.HalfTerminalQuadraticHardPagesData', '',
             'namespace OppermannP2.HalfTerminalQuadratic.PackedUnitReplay.LateSparse3204', '',
             'open LegendreP2 LegendreP2.FiniteSieve SparseReplay',
             'open CompressedSchedule (group count level priorAt markedAt weight priorAt_zero)', '',
             'set_option Elab.async false', 'set_option maxHeartbeats 0',
             'set_option maxRecDepth 50000', 'set_option exponentiation.threshold 30000000',
             'noncomputable section', '',
             'private structure Window where', '  first : ℕ', '  words : Array (Array ℤ)',
             '  choices : Array ℕ', '',
             'private def addresses (windows : List Window) : List ℕ :=',
             '  windows.flatMap fun w => List.range\' w.first w.words.size', '',
             'private def findWindow (windows : List Window) (s : ℕ) : Option Window :=',
             '  windows.find? fun w => decide ((w.first ≤ s) ∧ (s < w.first + w.words.size))', '',
             'private def words (windows : List Window) : TerminalWords :=',
             '  let lane (s k : ℕ) : ℤ := (findWindow windows s).elim 0 (fun w => (w.words[s-w.first]!)[k]!)',
             '  ⟨⟨fun s => lane s 0,fun s => lane s 1⟩,',
             '    fun m s up => lane s (2+2*m+(if up then 0 else 1))⟩', '',
             'private def choice (windows : List Window) (s : ℕ) : ℕ :=',
             '  (findWindow windows s).elim 0 (fun w => w.choices[s-w.first]!)', '',
             'private noncomputable def base : Table := HardReplay.cachedPages.table', '']
    for frame in frames:
        stage = frame['stage']
        lines.append(f'private def w{stage} : List Window := [')
        for window in frame['windows']:
            lines.append(f'  ⟨{window["first"]},#[')
            lines.extend('    '+array(row)+',' for row in window['rows'])
            lines.append('  ],'+array(window['choices'])+'⟩,')
        lines.extend([']', f'def addresses{stage} : List ℕ := addresses w{stage}',
                      f'def saved{stage} : TerminalWords := words w{stage}', ''])
        if stage>FIRST:
            lines.extend([
                f'private theorem closure{stage} : checkClosure addresses{stage-1} addresses{stage} (group {stage-1})=true :=',
                f'  checkPackedUnit% "sparse dependency closure {stage}" true',
                f'private theorem replay{stage} : checkStage saved{stage-1} saved{stage} base {stage-1} {stage-1}',
                f'    addresses{stage} (choice w{stage})=true :=',
                f'  checkPackedUnit% "sparse physical arithmetic {stage}" true', '',
            ])
    lines.extend([
        f'theorem conditional_sound {{n A lo hi : ℕ}} {{old : TerminalWords}}',
        f'    (prior : old.Sound Grid.Q n A lo (level {FIRST}) false (priorAt 0) (markedAt {FIRST}) weight)',
        f'    (anchorMatches : old.SameOn saved{FIRST} (fun s => s∈addresses{FIRST}))',
        '    (large : 2^60≤n) (fits : lo≤33536) (band : InFiniteScore lo hi n)',
        '    (scope : hi≤31552) (side : A=n^2 ∨ A=n*(n+1)) :',
        f'    ∃ state : TerminalWords,state.Sound Grid.Q n A lo (level {LAST}) false (priorAt 0) (markedAt {LAST}) weight ∧',
        f'      state.SameOn saved{LAST} (fun s => s∈addresses{LAST}) := by',
        '  have baseBound {d s} (cell : TerminalCell lo (priorAt 0) d s) :',
        '      HalfJoint.hardMass Grid.Q n A d (priorAt 0) ≤ base.pos s := by',
        '    rw [priorAt_zero] at cell ⊢',
        '    exact (HardReplay.cached_hard (A:=A) HardReplay.pages_checked large fits band cell).1',
    ])
    for i in range(FIRST+1,LAST+1):
        prev_prior, prev_agreement = ('prior','anchorMatches') if i == FIRST+1 else (f'sound{i-1}',f'same{i-1}')
        prefix = 'exact' if i == LAST else f'obtain ⟨_,sound{i},same{i}⟩ :='
        lines.extend([
            f'  {prefix} stage_sound (previous:={i-1}) (j:={i-1}) (by decide) (by decide) (by decide +kernel)',
            f'    le_rfl rfl {prev_prior} {prev_agreement} closure{i} replay{i} large fits band scope side (fun cell => baseBound cell)',
        ])
    lines.extend(['', 'theorem terminal_addresses : addresses3204=List.range\' 13267 12 := by decide +kernel', '',
                  '#print axioms conditional_sound', '', 'end', '',
                  'end OppermannP2.HalfTerminalQuadratic.PackedUnitReplay.LateSparse3204', ''])
    return '\n'.join(lines)


def main():
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument('--native', type=Path, help='full checkpoint directory for stages 3200 through 3204')
    args = parser.parse_args()
    archive = DATA / 'sparse-addresses.json'
    frames = extract(args.native) if args.native else json.loads(archive.read_text())
    verify_endpoints(frames)
    if args.native:
        archive.write_text(json.dumps(frames, separators=(',', ':'))+'\n')
    (DATA / 'lean/LateSparse.lean').write_text(lean_source(frames))
    for frame in frames:
        print(frame['stage'], [(w['first'], len(w['rows'])) for w in frame['windows']])


if __name__ == '__main__':
    main()
