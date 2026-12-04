#!/usr/bin/env python3
"""Export one ordinary-hard/r=2 marked stage and its shared recipe runs."""

import argparse
from collections import defaultdict
from hashlib import sha256
import json
import os
from pathlib import Path
import re
from struct import iter_unpack, pack, unpack_from
import subprocess
import sys
from tempfile import NamedTemporaryFile, TemporaryDirectory

from check_quadratic_rebate800_ordinary_two import simplified_source
from gen_quadratic_rebate800_first_lower import WIDTH, PHYSICAL, linear
from scout_quadratic_phase_merge import substitute


def capture(source, bank, work, first, last):
    capture_code = r'''    ++stage;
    if (@FIRST@ <= stage && stage <= @LAST@) {
      auto &output = std::cout;
      output << "stage " << stage << " score " << v << '\n';
      const auto signedWord = [&output](i64 value) {
        auto bits = static_cast<unsigned long long>(value);
        for (int byte = 0; byte < 8; ++byte) output.put(static_cast<char>((bits >> (8*byte)) & 255));
      };
      for (int s = 0; s <= S; ++s) {
        signedWord(avoidPositive[s]);
        signedWord(avoidNegative[s]);
        for (int m = 0; m < 4; ++m) {
          signedWord(positive[m][s]);
          signedWord(negative[m][s]);
        }
      }
      output.flush();
      if (!output) throw std::runtime_error("could not write ordinary-hard checkpoint");
      if (stage == @LAST@) std::exit(0);
    }'''
    code = simplified_source(source)
    capture_code = capture_code.replace('@FIRST@',str(first)).replace('@LAST@',str(last))
    (work/'terminal.cpp').write_text(substitute(code,'    ++stage;',capture_code))
    header = (source.parent/'terminal_sieve.hpp').read_text()
    (work/'terminal_sieve.hpp').write_text(substitute(header,'constexpr int D = -944;','constexpr int D = -800;'))
    (work/'lean-hard.bin').symlink_to(bank.resolve())
    worker = work/'terminal'
    subprocess.run([os.environ.get('CXX','c++'),'-std=c++20','-O3','-fsanitize=signed-integer-overflow',
                    '-fno-sanitize-recover=signed-integer-overflow','-I',source.parent,work/'terminal.cpp','-o',worker],
                   check=True)
    args = [worker,'0','7440','128','0','1600','1','2816','4','3200','4','6400','8']
    with subprocess.Popen(args,cwd=work,stdout=subprocess.PIPE) as process:
        try:
            for stage in range(first,last+1):
                line = process.stdout.readline()
                fields = line.split()
                if len(fields)!=4 or fields[:3]!=[b'stage',str(stage).encode(),b'score']:
                    raise ValueError(f'unexpected capture report {line!r}')
                state = process.stdout.read(80*PHYSICAL)
                if len(state)!=80*PHYSICAL:
                    raise ValueError(f'truncated capture at stage {stage}')
                yield stage,int(fields[3]),state
            if process.stdout.read(1) or process.wait()!=0:
                raise ValueError('unexpected trailing output or failed native replay')
        finally:
            if process.poll() is None:
                process.kill()


def seed_columns(bank):
    hard = bank.read_bytes()
    pos = unpack_from(f'<{PHYSICAL}q',hard)
    neg = unpack_from(f'<{PHYSICAL}q',hard,8*PHYSICAL)
    return [[linear((1 if up else -1)*(33137-s+800*m),pos[s],-neg[s])
             if s<PHYSICAL else 0 for s in range(WIDTH)] for m in range(8) for up in (True,False)]


def word_match(name, pairs):
    lines = [f'def {name} : ℕ → Bool → ℕ']
    for m,up,number in pairs:
        sign = 'true' if up else 'false'
        lines.append(f'  | {m}, {sign} => ordinary800Word% {number}')
    return '\n'.join([*lines,'  | _, _ => 0'])


def child_columns(plans, level, previous, previous_level, bank, max_channel, full_runs=None):
    old = list(iter_unpack('<10q',previous))
    base, = iter_unpack(f'<{PHYSICAL}q',bank.read_bytes()[:8*PHYSICAL])
    used = defaultdict(set)
    for _,m,up,plan in plans:
        start = (m+1)*level
        for stop,code in plan:
            if 7<=code<=11:
                for j in range(1,code-5):
                    if m+j>=4:
                        used[m+j,bool(up^(j%2))].update(range(start+j*level,stop+j*level))
            start = stop
    columns,patches = [],[]
    for m in range(4,max_channel+1):
        for up in (True,False):
            drift = 800*(m-3)
            column = [(row[8+(not up)] if s>=4*previous_level else 0)
                      +linear(drift if up else -drift,row[0],row[1]) for s,row in enumerate(old)]
            corrections,full_spans = [],[]
            if up:
                for s in sorted(used[m,up]):
                    a = 35537-s
                    target = a+drift
                    weight = previous_level-800
                    value = old[s][8]
                    full = weight*base[s]
                    full_value = full+linear(target-weight,old[s][0],old[s][1])
                    possibilities = [column[s],full_value]
                    if a>0:
                        possibilities.append(-(-target*value//a))
                    if a<target<weight:
                        possibilities.append(-(-((weight-target)*value+(target-a)*full)//(weight-a)))
                    chosen = min(possibilities)
                    if chosen<column[s]:
                        column[s] = chosen
                        if full_runs is not None and chosen==full_value:
                            if full_spans and full_spans[-1][1]==s:
                                full_spans[-1] = full_spans[-1][0],s+1
                            else:
                                full_spans.append((s,s+1))
                        else:
                            corrections.append((s,chosen))
            if full_spans:
                full_runs[m] = full_spans
            patches.append((m,up,corrections))
            columns.append(column+[0]*(WIDTH-PHYSICAL))
    if any(m>max_channel for m,_ in used):
        raise ValueError('a selected recipe reaches the reserved coordinate register')
    return columns,patches


def export(stage, level, state, bank, folder, plans, previous=None, keep_words=True, compact_endpoint=False,
           extended_children=False, quadratic_runs=False, full_child_runs=False):
    rows = list(iter_unpack('<10q',state))
    if len(rows)!=PHYSICAL:
        raise ValueError('incomplete checkpoint')
    if [(m,bool(up)) for _,m,up,_ in plans]!=[(m,up) for m in range(4) for up in (True,False)]:
        raise ValueError('the stage does not have eight recipe columns')
    columns = seed_columns(bank) if stage==1 else []
    seed = word_match('seedWords',[(m,up,2*m+(not up)) for m in range(8) for up in (True,False)]) if stage==1 else ''
    overrides = ''
    full_text = ''
    if previous is not None:
        prior_level,prior_state = previous
        max_channel = 8 if extended_children else 7
        full_runs = {} if full_child_runs else None
        columns,patches = child_columns(plans,level,prior_state,prior_level,bank,max_channel,full_runs)
        seed = word_match('highWords',[(m,up,2*(m-4)+(not up)) for m in range(4,max_channel+1) for up in (True,False)])
        overrides = 'def overrides : ℕ → Bool → List (ℕ × ℤ)\n'
        for m,up,corrections in patches:
            if corrections:
                entries = ', '.join(f'({s},{value})' for s,value in corrections)
                overrides += f'  | {m}, {str(up).lower()} => [{entries}]\n'
        overrides += '  | _, _ => []\n'
        if full_runs is not None:
            lines = ['def fullRuns : ℕ → List (ℕ × ℕ)']
            for m,spans in full_runs.items():
                entries = ', '.join(f'({first},{stop})' for first,stop in spans)
                lines.append(f'  | {m} => [{entries}]')
            full_text = '\n'.join([*lines,'  | _ => []',''])
            print(f'stage {stage}: {sum(len(spans) for spans in full_runs.values())} full-weight high runs')
        print(f'stage {stage}: {sum(len(entries) for _,_,entries in patches)} distinct corrected high child reads')
    stored,recipes = [],['def pieces : ℕ → Bool → List Piece']
    quadratic = ['def quadraticRuns : ℕ → Bool → List (ℕ × ℕ)'] if quadratic_runs else []
    for _,m,up,plan in plans:
        sign = 'true' if up else 'false'
        start = (m+1)*level
        column = [row[2+2*m+(not up)] if start<=s<PHYSICAL else 0 for s,row in enumerate(rows)]
        column += [0]*(WIDTH-PHYSICAL)
        stored.append((m,bool(up),len(columns)))
        columns.append(column)
        expressions,quadratic_spans = [],[]
        for stop,code in plan:
            if not start<stop<=PHYSICAL:
                raise ValueError(f'invalid recipe span {(m,up,start,stop)}')
            if code==4 and quadratic_runs and level>=3205:
                quadratic_spans.append(f'({start},{stop})')
                expressions.append(f'⟨{stop},.fallback⟩')
            elif code==4:
                expressions.extend(f'⟨{address+1},.quadratic ({column[address]})⟩' for address in range(start,stop))
            else:
                if code==0: recipe = '.fallback'
                elif code==6: recipe = '.neighbor'
                elif code==1: recipe = '.truncation 0'
                elif 7<=code<=11: recipe = f'.truncation {code-6}'
                else: raise ValueError(f'unsupported ordinary recipe {code}')
                expressions.append(f'⟨{stop},{recipe}⟩')
            start = stop
        if start!=PHYSICAL:
            raise ValueError('final recipe does not reach the last physical address')
        recipes.append(f'  | {m}, {sign} => [{", ".join(expressions)}]')
        if quadratic_spans:
            quadratic.append(f'  | {m}, {sign} => [{", ".join(quadratic_spans)}]')
    recipes.append('  | _, _ => []')
    if quadratic:
        quadratic.append('  | _, _ => []')
    pieces = '\n'.join([*recipes,'',*quadratic]) if quadratic else '\n'.join(recipes)
    if stage>1:
        for j in (0,1):
            columns.append([((-1)**j)*row[j] for row in rows]+[0]*(WIDTH-PHYSICAL))
    tape = b''.join(pack(f'<{WIDTH}q',*column) for column in (columns[-10:] if compact_endpoint else columns))
    if keep_words:
        if compact_endpoint:
            write_endpoint(stage,tape,folder)
        else:
            (folder/f'stage{stage}-marks.bin').write_bytes(tape)
    template = f'''import OppermannP2.HalfTerminalQuadraticOrdinaryPackedData

namespace OppermannP2.HalfTerminalQuadratic.Rebate800OrdinaryStage{stage}Data

open OrdinaryPackedRuns (Piece)
open LegendreP2.FiniteSieve.Packed (Pair)
open LegendreP2.Joint.Packed (biasWord)

set_option Elab.async false

local macro "ordinary800Word%" column:num : term =>
  `(ordinaryRebateColumn% {stage} {len(columns)} $column)

{seed}

{overrides}

{full_text}

{word_match('savedWords',stored)}

{pieces}

{f'def hardWords : Pair := ⟨ordinary800Word% {len(columns)-2} - biasWord 34176,ordinary800Word% {len(columns)-1} - biasWord 34176⟩' if stage>1 else ''}

end OppermannP2.HalfTerminalQuadratic.Rebate800OrdinaryStage{stage}Data
'''
    print(f'stage {stage}, score {level}, eight marked columns, SHA-256 {sha256(tape).hexdigest()}')
    return template, f'{overrides}\n{full_text}\n{pieces}', tape


def proof_source(stage):
    prior = stage-1
    first_anchor = '⟨PackedUnitTruncation.MarkZero1601.hard,Rebate800OrdinaryStage1Data.savedWords⟩'
    previous = first_anchor if stage==2 else f'Rebate800OrdinaryStage{prior}.packed'
    proved = 'Rebate800OrdinaryStage1.first_state' if stage==2 else f'Rebate800OrdinaryStage{prior}.state'
    high_checks = '\n'.join(f'  · checkHigh {m} {str(up).lower()}' for m in range(4,8) for up in (False,True))
    columns_checks = '\n'.join(f'  · checkMarks {m} {str(up).lower()}' for m in range(4) for up in (False,True))
    return f'''import OppermannP2.HalfTerminalQuadraticOrdinaryPackedContinuation
import OppermannP2.HalfTerminalQuadraticRebate800OrdinaryStage{prior}
import OppermannP2.HalfTerminalQuadraticRebate800OrdinaryStage{stage}Data

namespace OppermannP2.HalfTerminalQuadratic.Rebate800OrdinaryStage{stage}

open LegendreP2 LegendreP2.FiniteSieve
open OrdinaryPackedRuns
open Rebate800OrdinaryStage{stage}Data

set_option Elab.async false
set_option maxRecDepth 65000
set_option maxHeartbeats 0
set_option exponentiation.threshold 10000000

noncomputable section

private def previous : PackedState := {previous}
def packed : PackedState := ⟨hardWords,savedWords⟩

private theorem hardCheck : Simd.stage HardReplay.ops terminalHigh (Rebate800Schedule.group {prior})
    previous.hardWords=some packed.hardWords :=
  checkRebate800Lower% "ordinary hard transition" (some packed.hardWords)

local macro "checkHigh " m:num up:term : tactic =>
  `(tactic| exact ⟨by decide +kernel, checkRebate800Lower% "ordinary high child" (some (highWords $m $up))⟩)

private theorem highCheck : HighChecked {prior} previous highWords overrides := by
  intro m lower upper up
  interval_cases m <;> cases up
{high_checks}

private def input := prepare hardCheck highCheck

local macro "checkMarks " m:num up:term : tactic =>
  `(tactic| exact ⟨by decide +kernel, checkRebate800Lower% "ordinary marks" (some (savedWords $m $up))⟩)

private theorem columns : ∀ m < 4,∀ up, checkColumn (input.withNeighbor (packed.marks (m-1) up))
    m up (pieces m up) (packed.marks m up) := by
  intro m small up
  interval_cases m <;> cases up
{columns_checks}

theorem state {{n A lo hi : ℕ}} (large : 2^60 ≤ n) (fits : lo ≤ 33536) (band : InFiniteScore lo hi n)
    (scope : hi ≤ 31296) (side : A=n^2 ∨ A=n*(n+1)) : Rebate800Schedule.State n A lo {stage} packed.read :=
  state_of_receipt hardCheck highCheck columns (by decide) (by decide) (by decide +kernel) (by decide +kernel)
    large fits band scope side ({proved} large fits band scope side)

#print axioms state

end
end OppermannP2.HalfTerminalQuadratic.Rebate800OrdinaryStage{stage}
'''


def scan_namespace(first, last, with_reads, packed_head=False):
    mode = 'PackedHead' if packed_head else ''
    return f'Rebate800OrdinaryScan{mode}{"Reads" if with_reads else ""}{first-1}To{last}'


def scan_batch_namespace(first, last, packed_head=False):
    mode = 'PackedHead' if packed_head else ''
    return f'Rebate800OrdinaryScan{mode}Batch{first-1}To{last}'


def head_slot(score):
    if score <= 2816:
        return score - 1600
    if score <= 3204:
        return 1216 + (min(score, 3200) - 2816) // 4
    if score <= 6401:
        return 1312 + (score - 3201) // 4
    return min(2336, 2112 + (score - 6401) // 8)


def packed_head_checks(plans):
    caps = []
    for stage, level, _ in plans:
        first = max(1600, level)
        scores = [score for score in range(first, min(first + 8, 8193)) if head_slot(score) == stage]
        if scores:
            caps.append(f'  | {stage} => ordinaryPackedHeadCaps% {scores[0]},{scores[-1]-scores[0]+1}')
    return '''
private def stageCaps : ℕ → Rebate800StageReads.PackedHeadCaps
''' + '\n'.join([*caps, '  | _ => ⟨0,0,0,0⟩']) + '''

def reads : ℕ → PackedState → Bool :=
  Rebate800StageReads.checkPackedHead 25000 stageCaps Rebate800StageReads.tailAt

'''


def boundary_names(stage):
    return f'FiniteTerminalHead.OrdinaryBoundary{stage}',f'Rebate800OrdinaryBoundary{stage}'


def endpoint_definition(stage):
    result = ','.join(f'⟨endWord% {k},endWord% {k+1}⟩' for k in range(0,8,2))
    return f'''local macro "endWord%" column:num : term => `(ordinaryRebateEndpoint% {stage} $column)

private def endMarks : FourPairs := ⟨{result}⟩
def packed : PackedState := ⟨⟨endWord% 8 - biasWord 34176,endWord% 9 - biasWord 34176⟩,endMarks.word⟩
'''


def boundary_source(stage):
    _,namespace = boundary_names(stage)
    return f'''import OppermannP2.HalfTerminalQuadraticOrdinaryPackedScan

namespace OppermannP2.HalfTerminalQuadratic.{namespace}

open LegendreP2.Joint.Packed (biasWord)
open OrdinaryPackedRuns

set_option Elab.async false

noncomputable section

{endpoint_definition(stage)}
end
end OppermannP2.HalfTerminalQuadratic.{namespace}
'''


def endpoint_tape(level,state):
    rows = list(iter_unpack('<10q',state))
    marks = [[row[2+sign] if s>=(sign//2+1)*level else 0 for s,row in enumerate(rows)]
             for sign in range(8)]
    hard = [[((-1)**sign)*row[sign] for row in rows] for sign in range(2)]
    return b''.join(pack(f'<{WIDTH}q',*column,*([0]*(WIDTH-PHYSICAL))) for column in (*marks,*hard))


def scan_source(first, last, plans, anchor_module, anchor_namespace, reads_modules=(), reads_term=None,
                full_stage_reads=False, independent=False, end_boundary=None, extended_children=False,
                quadratic_runs=False, full_child_runs=False, packed_head=False):
    namespace = scan_namespace(first,last,reads_term,packed_head)
    sources = '\n'.join(f'namespace Stage{stage}\n\n{code}\n\nend Stage{stage}\n' for stage,_,code in plans)
    if full_child_runs:
        plan_type = 'FullQuadraticPlan'
        values = ', '.join(f'⟨⟨⟨Stage{stage}.overrides,Stage{stage}.pieces⟩,Stage{stage}.quadraticRuns⟩,Stage{stage}.fullRuns⟩'
                           for stage,_,_ in plans)
    elif quadratic_runs:
        plan_type = 'QuadraticPlan'
        values = ', '.join(f'⟨⟨Stage{stage}.overrides,Stage{stage}.pieces⟩,Stage{stage}.quadraticRuns⟩'
                           for stage,_,_ in plans)
    else:
        plan_type = 'Plan'
        values = ', '.join(f'⟨Stage{stage}.overrides,Stage{stage}.pieces⟩' for stage,_,_ in plans)
    endpoint = endpoint_definition(last)
    if end_boundary is not None:
        boundary_module,boundary_namespace = boundary_names(end_boundary)
        reads_modules = [*dict.fromkeys([*reads_modules,boundary_module])]
        endpoint = f'def packed := {boundary_namespace}.packed\n'
    read_import = ''.join(f'import OppermannP2.{module}\n' for module in reads_modules)
    receipt = 'ordinaryStateReceipt% "ordinary scan" endpoint' if full_stage_reads else (
        'checkRebate800Lower% "ordinary scan" (some endpoint)')
    read_def = f'def reads : ℕ → PackedState → Bool := {reads_term}\n\n' if reads_term else ''
    scan = 'scanReads reads' if reads_term else 'scan'
    if extended_children:
        scan = 'scanReadsMixed reads'
    if quadratic_runs:
        scan = 'scanReadsQuadratic reads'
    if full_child_runs:
        scan = 'scanReadsFullQuadratic reads'
    before = f'({anchor_namespace}.state large fits band scope side)'
    prior = f'scan_sound checked large fits band scope side {before}'
    observations = ''
    if reads_term:
        prior = f'(scanReads_sound checked large fits band scope side {before}).1'
        observations = f'''
theorem checked_reads {{n A lo hi k : ℕ}} (large : 2^60 ≤ n) (fits : lo ≤ 33536) (band : InFiniteScore lo hi n)
    (scope : hi ≤ 31296) (side : A=n^2 ∨ A=n*(n+1)) (first : {first-1}<k) (last : k≤{last}) :
    ∃ state : PackedState, Rebate800Schedule.State n A lo k state.read ∧ reads k state=true :=
  (scanReads_sound checked large fits band scope side {before}).2 k first last

#print axioms checked_reads
'''
    if full_stage_reads:
        low_score,high_score = plans[0][1],plans[-1][1]
        stop_score = min(8193,high_score+8)
        head_tape = f'(ordinaryHeadBands% {low_score},{stop_score-low_score})' if stop_score>low_score else '[]'
        read_def = f'''private def localHead := Rebate800StageReads.headAt {low_score} {head_tape}
'''
        if packed_head:
            read_def += packed_head_checks(plans)
        else:
            read_def += '''

def reads (slot : ℕ) (p : PackedState) : Bool := Rebate800StageReads.check 25000 localHead
  Rebate800StageReads.tailAt slot p.read

'''
        head_geometry = f'''
open Rebate800Schedule (headSlot level_mono)
open private firstHeadScore head_window from OppermannP2.HalfTerminalQuadraticRebate800HeadCaps

private theorem coveredHead (k : ℕ) (firstScore : 1600≤k) (lastScore : k<8193)
    (low : {first-1}<headSlot k) (high : headSlot k≤{last}) :
    Rebate800RightEndpoints.checkCoverAt 25000 k 0 (localHead k).bands = true := by
  have lower : firstHeadScore {first} ≤ firstHeadScore (headSlot k) := max_le_max le_rfl (level_mono low)
  have upper : firstHeadScore (headSlot k) ≤ firstHeadScore {last} := max_le_max le_rfl (level_mono high)
  rw [show firstHeadScore {first}={low_score} by decide +kernel] at lower
  rw [show firstHeadScore {last}={high_score} by decide +kernel] at upper
  obtain ⟨starts,ends⟩ := head_window firstScore lastScore
  have atStart : {low_score}≤k := lower.trans starts
  have beforeEnd : k<{stop_score} := by omega
  interval_cases k <;> decide +kernel
'''
        observations += head_geometry + f'''
theorem covered : Rebate800StageReads.CoveredStages 25000 {first} {last+1} :=
  (Rebate800StageReads.certified_block {anchor_namespace}.state checked
    coveredHead Rebate800StageReads.routing_checked).1

#print axioms covered
'''
    state = f'''theorem state {{n A lo hi : ℕ}} (large : 2^60 ≤ n) (fits : lo ≤ 33536) (band : InFiniteScore lo hi n)
    (scope : hi ≤ 31296) (side : A=n^2 ∨ A=n*(n+1)) : Rebate800Schedule.State n A lo {last} endpoint.read :=
  {prior}
'''
    axioms = '#print axioms state'
    if independent:
        state = ''
        axioms = '#print axioms block'
        certify = ('OrdinaryPackedRuns.certified_block_mixed' if extended_children else
                   'Rebate800StageReads.certified_block_independent')
        if quadratic_runs:
            certify = 'OrdinaryPackedRuns.certified_block_quadratic'
        if full_child_runs:
            certify = 'OrdinaryPackedRuns.certified_block_full_quadratic'
        arguments = 'checked coveredHead Rebate800StageReads.routing_checked'
        if packed_head:
            certify = 'Rebate800StageReads.certified_block_packed_head'
            arguments = 'checked coveredCaps coveredHead Rebate800StageReads.routing_checked'
            head_geometry += f'''
private theorem coveredCaps (slot : ℕ) (low : {first-1}<slot) (high : slot≤{last}) :
    (stageCaps slot).coverStage localHead slot = true := by
  interval_cases slot <;> decide +kernel

'''
        observations = f'''{head_geometry}theorem block : Rebate800StageReads.CertifiedBlock 25000 {first-1} {last}
    {anchor_namespace}.packed packed :=
  {certify} {arguments}
'''
    return f'''import OppermannP2.HalfTerminalQuadraticOrdinaryPackedScan
import OppermannP2.{anchor_module}
{read_import}
namespace OppermannP2.HalfTerminalQuadratic.{namespace}

open LegendreP2 LegendreP2.FiniteSieve
open LegendreP2.Joint.Packed (biasWord)
open OrdinaryPackedRuns

set_option Elab.async false
set_option maxRecDepth 65000
set_option maxHeartbeats 0
set_option exponentiation.threshold 10000000

noncomputable section

{sources}
private def plans : List {plan_type} := [{values}]

{endpoint}
abbrev endpoint := packed

{read_def}theorem checked : {scan} {first-1} {anchor_namespace}.packed plans=some endpoint :=
  {receipt}

{state}
{observations}
#print axioms checked
{axioms}

end
end OppermannP2.HalfTerminalQuadratic.{namespace}
'''


def scan_bundle(first, last, blocks, full_stage_reads, independent=False, packed_head=False):
    if len(blocks)==1 and not independent:
        return blocks[0][1]
    namespace = scan_batch_namespace(first,last,packed_head)
    intermediate = '\n'.join(source.split('\n\n',1)[1] for _,source in blocks[1:])
    last_namespace = blocks[-1][0]
    proof = ''
    if independent:
        start,stop = boundary_names(first-1)[1],boundary_names(last)[1]
        chain = f'{blocks[0][0]}.block'
        for name,_ in blocks[1:]:
            chain = f'({chain}).append {name}.block'
        return f'''{blocks[0][1]}
{intermediate}
namespace OppermannP2.HalfTerminalQuadratic.{namespace}

theorem certified : Rebate800StageReads.CertifiedBlock 25000 {first-1} {last} {start}.packed {stop}.packed :=
  {chain}

#print axioms certified

end OppermannP2.HalfTerminalQuadratic.{namespace}
'''
    if full_stage_reads:
        covered = f'{blocks[0][0]}.covered'
        for name,_ in blocks[1:]:
            covered = f'({covered}).append {name}.covered'
        proof = f'''
theorem covered : Rebate800StageReads.CoveredStages 25000 {first} {last+1} := {covered}

#print axioms covered
'''
    return f'''{blocks[0][1]}
{intermediate}
namespace OppermannP2.HalfTerminalQuadratic.{namespace}

noncomputable def packed := {last_namespace}.packed

theorem state {{n A lo hi : ℕ}} (large : 2^60 ≤ n) (fits : lo ≤ 33536) (band : InFiniteScore lo hi n)
    (scope : hi ≤ 31296) (side : A=n^2 ∨ A=n*(n+1)) : Rebate800Schedule.State n A lo {last} packed.read :=
  {last_namespace}.state large fits band scope side
{proof}
end OppermannP2.HalfTerminalQuadratic.{namespace}
'''


def compile_bundle(output, destination, memory):
    args = ['/usr/bin/time','-l','lean','-j1',f'-M{memory}','-o',destination,output]
    lines = []
    with subprocess.Popen(args,stdout=subprocess.PIPE,stderr=subprocess.STDOUT,text=True) as process:
        for line in process.stdout:
            sys.stdout.write(line)
            sys.stdout.flush()
            lines.append(line)
        status = process.wait()
    return status,lines


def write_endpoint(stage, tape, archive):
    endpoint = archive/f'stage{stage}-endpoint.bin'
    if not endpoint.exists():
        with NamedTemporaryFile(dir=archive) as pending:
            pending.write(tape)
            pending.flush()
            # A concurrent replay can publish the same endpoint before this one.
            try:
                os.link(pending.name,endpoint)
            except FileExistsError:
                pass
            else:
                return
    if endpoint.read_bytes()!=tape:
        raise ValueError(f'archived endpoint differs from the physical words at stage {stage}')


def write_boundary(stage, tape, archive, source_dir, olean_dir, memory):
    write_endpoint(stage,tape,archive)
    relative = Path('FiniteTerminalHead')/f'OrdinaryBoundary{stage}'
    source,dest = source_dir/relative.with_suffix('.lean'),olean_dir/relative.with_suffix('.olean')
    code = boundary_source(stage)
    if source.exists() and source.read_text()==code and dest.exists():
        return
    source.write_text(code)
    status,_ = compile_bundle(source,dest,memory)
    if status!=0:
        raise SystemExit(status)


def failed_scans(source, lines):
    source_lines = source.splitlines()
    spans = set()
    for line in lines:
        error = re.search(r'\.lean:(\d+):\d+: error: (.*)',line)
        if not error:
            continue
        if 'excessive memory consumption' not in error[2]:
            return set()
        prefix = '\n'.join(source_lines[:int(error[1])])
        scan = re.findall(r'^namespace OppermannP2\.HalfTerminalQuadratic\.Rebate800OrdinaryScan(?:PackedHead)?(?:Reads)?(\d+)To(\d+)$',
                          prefix,flags=re.MULTILINE)
        if not scan:
            return set()
        prior,finish = map(int,scan[-1])
        spans.add((prior+1,finish))
    return spans


def write_adaptive_bundle(block_plans, endpoints, output, destination, memory, archive,
                          anchor_module, anchor_namespace, reads_modules, reads_term, full_stage_reads,
                          independent=False, extended_children=False, quadratic_runs=False, full_child_runs=False,
                          packed_head=False):
    first_module = block_plans[0][0][0]
    last_module = block_plans[-1][-1][0]
    if independent:
        anchor_module,anchor_namespace = boundary_names(first_module-1)
        write_boundary(last_module,endpoints[last_module],archive,output.parent,destination.parent,memory)
        reads_modules = [*reads_modules,boundary_names(last_module)[0]]
    while True:
        sources = []
        namespace = anchor_namespace
        for block in block_plans:
            first, last = block[0][0],block[-1][0]
            if not independent or last!=last_module:
                write_endpoint(last,endpoints[last],archive)
            source = scan_source(first,last,block,anchor_module,namespace,reads_modules,reads_term,full_stage_reads,
                                 independent,last_module if independent and last==last_module else None,
                                 extended_children,quadratic_runs,full_child_runs,packed_head)
            namespace = scan_namespace(first,last,reads_term,packed_head)
            sources.append((namespace,source))
        source = scan_bundle(first_module,last_module,sources,full_stage_reads,independent,packed_head)
        output.write_text(source)
        print(f'Checking stages {first_module}–{last_module} in {output}',flush=True)
        status,lines = compile_bundle(output,destination,memory)
        if status==0:
            print(f'Checked physical stages through {last_module}',flush=True)
            final_namespace = (namespace if len(sources)==1 and not independent else
                               scan_batch_namespace(first_module,last_module,packed_head))
            sizes = sorted(map(len,block_plans))
            return final_namespace,sizes[len(sizes)//2]
        failed = failed_scans(source,lines)
        smaller = []
        for block in block_plans:
            bounds = block[0][0],block[-1][0]
            if bounds in failed and len(block)>1:
                half = len(block)//2
                smaller.extend((block[:half],block[half:]))
                print(f'Splitting stages {bounds[0]}–{bounds[1]} after a kernel memory limit',flush=True)
            else:
                smaller.append(block)
        if len(smaller)==len(block_plans):
            raise SystemExit(status)
        block_plans = smaller


def main():
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument('source',type=Path)
    parser.add_argument('hard_bank',type=Path)
    parser.add_argument('archive',type=Path)
    parser.add_argument('lean_output',type=Path,help='a single Lean file or, with --through, a source directory')
    parser.add_argument('--stage',type=int,default=1)
    parser.add_argument('--through',type=int,help='capture this adjacent batch in one native invocation')
    parser.add_argument('--proof-dir',type=Path,help='write common continuation receipts for stages after the seed')
    parser.add_argument('--combine',action='store_true',help='keep each continuation and its data in one Lean module')
    parser.add_argument('--batch-output',type=Path,help='write the adjacent continuation proofs in a single Lean module')
    parser.add_argument('--scan-output',type=Path,help='write one scan proof with only the last output words')
    parser.add_argument('--anchor-module',help='module after OppermannP2 exporting the initial packed stage')
    parser.add_argument('--anchor-namespace',help='namespace exporting the initial packed stage and proof')
    parser.add_argument('--reads-module',action='append',default=[],help='module after OppermannP2 for the read checker')
    parser.add_argument('--reads-term',help='Lean function of type ℕ → PackedState → Bool')
    parser.add_argument('--full-stage-reads',action='store_true',help='check all ordinary rebate-800 head and tail reads')
    parser.add_argument('--block-size',type=int,help='step count per reflected scan within a single Lean module')
    parser.add_argument('--module-stages',type=int,help='write this many steps per module in the --scan-output directory')
    parser.add_argument('--olean-dir',type=Path,help='compile each emitted module serially to this directory')
    parser.add_argument('--lean-memory',type=int,default=14500,help='Lean memory limit in MB for serial compilation')
    parser.add_argument('--stop-file',type=Path,help='stop after the next successful compiled module if this path exists')
    parser.add_argument('--independent',action='store_true',help='import shared boundary words and certify a conditional block')
    parser.add_argument('--extended-children',action='store_true',help='use the extended high register at stages 1217–1224')
    parser.add_argument('--quadratic-runs',action='store_true',help='export quadratic runs from score 3205 as separate spans')
    parser.add_argument('--full-child-runs',action='store_true',help='pack consecutive full-weight high children as affine runs')
    parser.add_argument('--packed-head',action='store_true',help='check head caps on a common packed address window')
    args = parser.parse_args()
    if args.combine and (args.stage<2 or args.proof_dir is None):
        parser.error('--combine requires --stage at least 2 and --proof-dir')
    if args.batch_output and (args.stage<2 or args.proof_dir or not args.through):
        parser.error('--batch-output requires --stage at least 2 and --through and supplies the proof destination')
    if args.scan_output and (args.stage<3 or args.proof_dir or args.batch_output or not args.through):
        parser.error('--scan-output requires --stage at least 3 and --through and supplies the proof destination')
    if (args.reads_module or args.reads_term) and not args.scan_output:
        parser.error('--reads-module and --reads-term need --scan-output')
    if args.full_stage_reads:
        if not args.scan_output or args.reads_module or args.reads_term:
            parser.error('--full-stage-reads requires --scan-output and supplies the read checker')
        args.reads_module = ['HalfTerminalQuadraticRebate800StageReadData','HalfTerminalQuadraticRebate800BandTape',
                             'HalfTerminalQuadraticRebate800StageCoverage','HalfTerminalQuadraticRebate800StateReceipt']
        args.reads_term = 'reads'
    if args.block_size is not None and (args.block_size<1 or not args.scan_output):
        parser.error('--block-size requires --scan-output and a positive count')
    if args.module_stages is not None and (not args.scan_output or not args.block_size or
                                          args.module_stages<args.block_size or args.module_stages%args.block_size):
        parser.error('--module-stages requires --scan-output and a multiple of --block-size')
    if args.olean_dir and not args.module_stages:
        parser.error('--olean-dir requires --module-stages and an existing Lean import path')
    if args.stop_file and not args.olean_dir:
        parser.error('--stop-file requires serial compilation with --olean-dir')
    if args.independent and (not args.olean_dir or not args.full_stage_reads):
        parser.error('--independent needs --olean-dir and --full-stage-reads')
    if args.extended_children:
        if not args.independent:
            parser.error('--extended-children requires --independent')
        args.reads_module.append('HalfTerminalQuadraticOrdinaryPackedExtendedScan')
    if args.quadratic_runs and args.scan_output:
        if not args.independent or args.extended_children:
            parser.error('quadratic scan sources require --independent without --extended-children')
        args.reads_module.append('HalfTerminalQuadraticOrdinaryPackedQuadraticScan')
    if args.full_child_runs:
        if not args.quadratic_runs:
            parser.error('--full-child-runs requires --quadratic-runs')
        if args.scan_output:
            args.reads_module.append('HalfTerminalQuadraticOrdinaryPackedFullScan')
    if args.packed_head:
        if not args.independent or not args.full_child_runs:
            parser.error('--packed-head requires --independent --full-child-runs')
        args.reads_module.append('HalfTerminalQuadraticRebate800PackedHead')
    batch = []
    plans = []
    blocks = []
    block_plans = []
    endpoints = {}
    block_first = args.stage
    module_first = args.stage
    block_size = args.block_size
    anchor_module = args.anchor_module or f'HalfTerminalQuadraticRebate800OrdinaryStage{args.stage-1}'
    anchor_namespace = args.anchor_namespace or f'Rebate800OrdinaryStage{args.stage-1}'
    initial_anchor_namespace = anchor_namespace
    stage_plans = defaultdict(list)
    for entry in json.loads((args.archive/'branch-plan.json').read_text())['plans']:
        stage_plans[entry[0]].append(entry)
    with TemporaryDirectory(prefix='oppermann-ordinary-marked-') as directory:
        through = args.through or args.stage
        prior = None
        captures = capture(args.source.resolve(),args.hard_bank,Path(directory),max(1,args.stage-1),through)
        for stage,level,state in captures:
            if stage<args.stage:
                if args.independent:
                    write_boundary(stage,endpoint_tape(level,state),args.archive,args.scan_output,args.olean_dir,args.lean_memory)
                prior = level,state
                continue
            output = (args.lean_output/f'HalfTerminalQuadraticRebate800OrdinaryStage{stage}Data.lean'
                      if args.through else args.lean_output)
            block_end = args.scan_output and (stage==through or stage-block_first+1==block_size)
            data_source,plan,tape = export(stage,level,state,args.hard_bank,args.archive,stage_plans[level],prior,
                                          not args.scan_output or (block_end and not args.olean_dir),
                                          bool(args.scan_output),args.extended_children,args.quadratic_runs,
                                          args.full_child_runs)
            prior = level,state
            if args.scan_output:
                plans.append((stage,level,plan))
                if args.olean_dir:
                    endpoints[stage] = tape
                if block_end:
                    block_plans.append(plans)
                    source = scan_source(block_first,stage,plans,anchor_module,anchor_namespace,
                                         args.reads_module,args.reads_term,args.full_stage_reads)
                    anchor_namespace = scan_namespace(block_first,stage,args.reads_term)
                    blocks.append((anchor_namespace,source))
                    block_first = stage+1
                    plans = []
                    if args.module_stages and (stage==through or stage-module_first+1==args.module_stages):
                        block_namespace = scan_batch_namespace(module_first,stage,args.packed_head)
                        module = f'HalfTerminalQuadratic{block_namespace}'
                        output = args.scan_output/f'{module}.lean'
                        if args.olean_dir:
                            anchor_namespace,stable_block_size = write_adaptive_bundle(block_plans,endpoints,output,
                                args.olean_dir/f'{module}.olean',args.lean_memory,args.archive,anchor_module,
                                initial_anchor_namespace,args.reads_module,args.reads_term,args.full_stage_reads,
                                args.independent,args.extended_children,args.quadratic_runs,args.full_child_runs,
                                args.packed_head)
                            if stable_block_size<block_size:
                                block_size = stable_block_size
                                print(f'Using blocks of at most {block_size} stages for subsequent modules',flush=True)
                            endpoints = {}
                        else:
                            output.write_text(scan_bundle(module_first,stage,blocks,args.full_stage_reads))
                            if len(blocks)>1:
                                anchor_namespace = block_namespace
                        anchor_module = module
                        initial_anchor_namespace = anchor_namespace
                        module_first = stage+1
                        blocks = []
                        block_plans = []
                        if args.stop_file and args.stop_file.exists():
                            print(f'Stopped after checked stage {stage}',flush=True)
                            captures.close()
                            return
            if not args.combine and not args.batch_output and not args.scan_output:
                output.write_text(data_source)
            if (args.proof_dir or args.batch_output) and stage>1:
                source = proof_source(stage)
                if args.combine or args.batch_output:
                    imports = '\n'.join(source.splitlines()[:2])
                    definitions = data_source.split('\n',1)[1]
                    receipt = source.split('\n',3)[3]
                    body = f'{definitions}\n{receipt}'
                    if args.batch_output:
                        if not batch:
                            batch.append(imports)
                        batch.append(body)
                    else:
                        source = f'{imports}\n{body}'
                if args.proof_dir:
                    proof = args.proof_dir/f'HalfTerminalQuadraticRebate800OrdinaryStage{stage}.lean'
                    proof.write_text(source)
    if args.batch_output:
        args.batch_output.write_text('\n'.join(batch))
    if args.scan_output and not args.module_stages:
        args.scan_output.write_text(scan_bundle(args.stage,through,blocks,args.full_stage_reads))


if __name__=='__main__':
    main()
