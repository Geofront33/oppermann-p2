#!/usr/bin/env python3
"""Generate a sparse physical replay test for the four late rebate-800 stages."""

import argparse
from itertools import groupby
import json
from pathlib import Path
from struct import iter_unpack, unpack_from


ROOT = Path(__file__).resolve().parents[1]
ARCHIVE = ROOT/'data/handoff-2026-12-03/quadratic/bridge-to-d9/rebate800-phase'
FIRST, LAST, STOP = 2208, 2212, 34048


def level(i):
    return 6401+8*(i-2112)


def extract(snapshots):
    addresses = {stage:set() for stage in range(FIRST,LAST+1)}
    for width,start in [(1,10435),(4,10566)]:
        for s,(_,code) in enumerate(iter_unpack('<QI',(ARCHIVE/f'tail-{width}.bin').read_bytes()),start):
            for stage in range(FIRST+1,LAST+1):
                if code>>10==level(stage):
                    addresses[stage].add(s+(code&1023))
    for stage in range(LAST,FIRST,-1):
        score = level(stage)
        size = (STOP-1)//score+1
        addresses[stage-1].update(s+j*score for s in addresses[stage] for j in range(max(2,size)+1) if s+j*score<STOP)
    frames = []
    for stage,slots in addresses.items():
        data = (snapshots/f'snapshot-{stage}.bin').read_bytes()
        if len(data)!=10*STOP*8:
            raise ValueError(f'expected ten complete columns at {stage}')
        shape = []
        for _,sub in groupby(enumerate(sorted(slots)),key=lambda item:item[1]-item[0]):
            window = [x for _,x in sub]
            rows = [[unpack_from('<q',data,8*(STOP*c+s))[0] if i<2 or s>=(i//2)*level(stage) else 0
                     for i,c in enumerate([0,2,1,3,4,5,6,7,8,9])] for s in window]
            shape.append(dict(start=window[0],rows=rows))
        frames.append(dict(stage=stage,windows=shape))
    return frames


def lean_source(frames):
    lines = ['import OppermannP2.HalfTerminalQuadraticRebate800SparseReplay',
             'import OppermannP2.HalfTerminalQuadraticPackedUnitFile',
             'import OppermannP2.HalfTerminalQuadraticHardPagesData','',
             'namespace OppermannP2.HalfTerminalQuadratic.Rebate800TailPhase','',
             'open LegendreP2 LegendreP2.FiniteSieve Rebate800SparseReplay',
             'open Rebate800Schedule (group count level priorAt markedAt weight priorAt_zero)', '',
             'set_option Elab.async false', 'set_option maxHeartbeats 0', 'set_option maxRecDepth 60000',
             'set_option exponentiation.threshold 30000000', 'noncomputable section','',
             'private structure Window where','  first : ℕ','  words : Array (Array ℤ)','',
             'private def addresses (windows : List Window) : List ℕ :=',
             '  windows.flatMap fun w => List.range\' w.first w.words.size','',
             'private def words (windows : List Window) : TerminalWords :=',
             '  let lane (s k : ℕ) : ℤ :=',
             '    (windows.find? (fun w => decide (w.first ≤ s ∧ s < w.first+w.words.size))).elim 0',
             '      (fun w => (w.words[s-w.first]!)[k]!)',
             '  ⟨⟨fun s => lane s 0,fun s => lane s 1⟩,fun m s up => lane s (2+2*m+(if up then 0 else 1))⟩','',
             'private noncomputable def base : Table := HardReplay.cachedPages.table','']
    for frame in frames:
        stage = frame['stage']
        lines.append(f'private def w{stage} : List Window := [')
        for window in frame['windows']:
            lines.append(f'  ⟨{window["start"]},#[')
            lines.extend('    #['+','.join(str(x) for x in row)+'],' for row in window['rows'])
            lines.append('  ]⟩,')
        lines.extend([']',f'def slots{stage} : List ℕ := addresses w{stage}',
                      f'def saved{stage} : TerminalWords := words w{stage}',''])
        if stage>FIRST:
            prior = frames[stage-FIRST-1]
            mask = sum(1 << (window['start']+i) for window in prior['windows'] for i in range(len(window['rows'])))
            lines.extend([f'private def sourceMask{stage} : ℕ := {hex(mask)}',
                          f'private theorem sourceMask{stage}_eq : sourceMask{stage}=slotMask slots{stage-1} :=',
                          f'  checkPackedUnit% "rebate-800 source address mask {stage}" (slotMask slots{stage-1})',
                          f'private theorem masked{stage} : checkMaskedClosure sourceMask{stage} slots{stage} (group {stage-1})=true :=',
                          f'  checkPackedUnit% "rebate-800 actual tail dependency {stage}" true',
                          f'private theorem closure{stage} : SparseReplay.checkClosure slots{stage-1} slots{stage} (group {stage-1})=true :=',
                          f'  closure_of_masked sourceMask{stage}_eq masked{stage}',''])
            size = sum(len(window['rows']) for window in frame['windows'])
            offsets = list(range(0,size,96))
            for offset in offsets:
                lines.extend([f'private theorem check{stage}_{offset} :',
                              f'    checkStage saved{stage-1} saved{stage} base {stage-1} {stage-1} ((slots{stage}.drop {offset}).take 96)=true :=',
                              f'  checkPackedUnit% "rebate-800 tail transition {stage}, offset {offset}" true'])
            parts = ','.join(f'(slots{stage}.drop {offset}).take 96' for offset in offsets)
            checks = ','.join(f'check{stage}_{offset}' for offset in offsets)
            lines.extend([f'private def parts{stage} : List (List ℕ) := [{parts}]',
                          f'private theorem shape{stage} : parts{stage}.flatten=slots{stage} :=',
                          f'  checkPackedUnit% "rebate-800 partition {stage}" slots{stage}',
                          f'private theorem numeric{stage} : checkStage saved{stage-1} saved{stage} base {stage-1} {stage-1} slots{stage}=true := by',
                          f'  have each : (parts{stage}.all fun part => checkStage saved{stage-1} saved{stage} base {stage-1} {stage-1} part)=true := by',
                          f'    simp only [parts{stage},List.all_cons,List.all_nil,{checks},Bool.true_and]',
                          f'  rw [←shape{stage}, checkStage, List.all_flatten]',
                          '  exact each',''])
    lines.extend([
        'def Completed (n A lo stage : ℕ) (stored : TerminalWords) (slots : List ℕ) : Prop :=',
        '  ∃ state : TerminalWords, Rebate.Sound 400 Grid.Q n A lo (level stage) false (priorAt 0) (markedAt stage) weight state ∧',
        '    state.SameOn stored (fun s => s∈slots)','',
        'theorem conditional_tail_stages {n A lo hi : ℕ} {old : TerminalWords}',
        '    (prior : Rebate.Sound 400 Grid.Q n A lo (level 2208) false (priorAt 0) (markedAt 2208) weight old)',
        '    (anchor : old.SameOn saved2208 (fun s => s∈slots2208))',
        '    (large : 2^60≤n) (fits : lo≤33536) (band : InFiniteScore lo hi n)',
        '    (scope : hi≤31296) (side : A=n^2 ∨ A=n*(n+1)) :',
        '    Completed n A lo 2209 saved2209 slots2209 ∧ Completed n A lo 2210 saved2210 slots2210 ∧',
        '      Completed n A lo 2211 saved2211 slots2211 ∧ Completed n A lo 2212 saved2212 slots2212 := by',
        '  have baseBound {d s} (cell : TerminalCell lo (priorAt 0) d s) :',
        '      HalfJoint.hardMass Grid.Q n A d (priorAt 0) ≤ base.pos s := by',
        '    rw [priorAt_zero] at cell ⊢',
        '    exact (HardReplay.cached_hard (A:=A) HardReplay.pages_checked large fits band cell).1',
    ])
    for stage in range(FIRST+1,LAST+1):
        before,agree = ('prior','anchor') if stage==FIRST+1 else (f'sound{stage-1}',f'same{stage-1}')
        lines.extend([f'  obtain ⟨state{stage},sound{stage},same{stage}⟩ := stage_sound (previous:={stage-1}) (j:={stage-1})',
                      f'    (by decide) (by decide +kernel) (by decide) le_rfl rfl {before} {agree} closure{stage} numeric{stage}',
                      '    band scope side (fun cell => baseBound cell)'])
    lines.extend(['  exact ⟨⟨state2209,sound2209,same2209⟩,⟨state2210,sound2210,same2210⟩,',
                  '    ⟨state2211,sound2211,same2211⟩,⟨state2212,sound2212,same2212⟩⟩','',
                  '#print axioms conditional_tail_stages','','end','',
                  'end OppermannP2.HalfTerminalQuadratic.Rebate800TailPhase',''])
    return '\n'.join(lines)


def main():
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument('--snapshots',type=Path)
    args = parser.parse_args()
    packed = ARCHIVE/'sparse-tail-phase.json'
    frames = extract(args.snapshots) if args.snapshots else json.loads(packed.read_text())
    if args.snapshots:
        packed.write_text(json.dumps(frames,separators=(',', ':'))+'\n')
    (ROOT/'OppermannP2/HalfTerminalQuadraticRebate800TailPhase.lean').write_text(lean_source(frames))
    for frame in frames:
        print(frame['stage'], sum(len(w['rows']) for w in frame['windows']),len(frame['windows']))


if __name__ == '__main__':
    main()
