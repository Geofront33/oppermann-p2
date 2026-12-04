#!/usr/bin/env python3
"""Check recorded stages on adjacent endpoint windows without intermediate checkpoints."""

import argparse

from gen_compressed_quadratic_unit_batch import load, program
from gen_compressed_quadratic_unit_stage import ARCHIVE, MODULE, ROOT, WIDTH


TERMINAL_STOP = 34048
FALLBACK = ['column', 1]


def write_source(stem, lines):
    source = ROOT / 'OppermannP2' / f'HalfTerminalQuadraticPackedUnit{stem}.lean'
    content = '\n'.join(lines)
    if not source.exists() or source.read_text() != content:
        source.write_text(content)
    print(source.relative_to(ROOT))


def local_routes(routes, first, stop, score):
    result = []
    for route in routes:
        cursor = max(first, (route['channel'] + 1) * score)
        pieces = []
        for lower, upper, choice in route['pieces']:
            left, right = max(cursor, lower), min(stop, upper)
            if left >= right:
                continue
            if cursor < left:
                pieces.append((cursor, left, FALLBACK))
            pieces.append((left, right, choice))
            cursor = right
        if cursor < TERMINAL_STOP:
            pieces.append((cursor, TERMINAL_STOP, FALLBACK))
        result.append({**route, 'pieces': pieces})
    return result


def endpoint_data(raw, first, size, output):
    words = b''.join(raw[8*(lane*WIDTH+first):8*(lane*WIDTH+first+size)] for lane in range(10))
    if not output.exists() or output.read_bytes() != words:
        output.write_bytes(words)


def declarations(index, first, size, stages, data, previous_level):
    one, final = stages[0][1], stages[-1][1]
    lengths = [size]*len(stages)
    for offset in reversed(range(len(stages)-1)):
        later = stages[offset+1][1]
        lengths[offset] = min(TERMINAL_STOP-first, lengths[offset+1]+max(2,later['size'])*later['score'])
    lines = []
    plans, conditions = [], []
    for offset, ((_, meta, routes), width) in enumerate(zip(stages,lengths)):
        score = meta['score']
        pieces = local_routes(routes, first, first + width, score)
        emitted = program(meta, pieces, canonical=True)
        lines.extend(line.replace(f'routes{score}', f'routes{index}_{offset}') for line in emitted[:-3])
        plans.append(f'⟨{meta["nominal"]},routes{index}_{offset}⟩')
        alignment = 'rfl' if meta['previous_index'] == meta['nominal'] else 'by decide +kernel'
        conditions.append(f'by decide,by decide,by decide +kernel,by decide,{alignment},')
    seed = f'(StageThin{previous_level}.output.suffix {first})'
    agreement = f'(readSuffix_agrees {first} StageThin{previous_level}.output)'
    previous_index = one['previous_index']
    if len(stages) == 2:
        lines.extend(f'private def plan{index}_{i} : PlannedStage := {plan}' for i,plan in enumerate(plans))
        plan = f'[plan{index}_0,plan{index}_1]'
        run = [f'runTwoWindows {first} {size} {previous_index}', f'    {seed} plan{index}_0 plan{index}_1']
        proof = 'runTwoWindows_sound'
    else:
        plan = f'plan{index}'
        lines.append(f'private def {plan} : List PlannedStage := [{",".join(plans)}]')
        run = [f'runWindows {first} {size} {seed}', f'    (programs {previous_index} {plan})']
        agreement = f'(TerminalWords.SameWindow.of_suffix {agreement})'
        proof = 'runWindows_sound'
    words = []
    for lane in range(10):
        name = f'word{index}_{lane}'
        sign = 'false' if lane < 2 else 'true'
        lines.append(f'private def {name} := PackedUnitSpread.expand {sign} {size}')
        lines.append(f'  (unitCompactWindowColumn% "{data}" {size} {lane})')
        words.append(name)
    packed = ','.join(f'⟨{left},{right}⟩' for left, right in zip(words[::2], words[1::2]))
    lines.extend([
        f'private def end{index} : PackedStage := ⟨{packed}⟩',
        f'def words{index} : TerminalWords := readSuffix {first} end{index}',
        f'private theorem receipt{index} : {run[0]}',
        f'{run[1]}=some end{index} :=',
        f'  checkPackedUnit% "LocalWindow{first}By{size}" (some end{index})',
        '',
        f'private theorem valid{index} : planned {previous_index} {plan} := by',
        f'  exact ⟨{conditions[0]}',
        *[f'    {condition}' for condition in conditions[1:-1]],
        f'    {conditions[-1]}trivial⟩',
        '',
        f'theorem verified{index} {{n A lo hi : ℕ}} (large : 2^60 ≤ n) (fits : lo ≤ 33536)',
        '    (band : InFiniteScore lo hi n) (scope : hi ≤ 31552) (side : A=n^2 ∨ A=n*(n+1)) :',
        f'    ∃ state : TerminalWords,state.Sound Grid.Q n A lo (level {final["nominal"]+1}) false',
        f'      (priorAt 0) (markedAt {final["nominal"]+1}) weight ∧',
        f'      state.SameWindow words{index} {first} {first+size} := by',
        f'  exact {proof} (by decide) (by decide) valid{index} receipt{index}',
        f'    (StageThin{previous_level}.sound large fits band scope side)',
        f'    {agreement} large fits band scope side',
        '',
        f'#print axioms verified{index}',
        '',
    ])
    return lines


def generate(middle, end, windows, batch_size=None):
    return generate_plan([middle,end],windows,batch_size)


def generate_plan(scores, windows, batch_size=None):
    if len(scores)<2:
        raise ValueError('supply at least two recorded stage scores')
    stages = [load(score) for score in scores]
    previous = stages[0][1]['previous_level']
    final = stages[-1][1]
    for (_, earlier, _), (_, later, _) in zip(stages,stages[1:]):
        if later['previous_level'] != earlier['score'] or later['previous_index'] != earlier['nominal'] + 1:
            raise ValueError('the stages must be consecutive in the recorded plan')
    for first, size in windows:
        if not 0 <= first < first + size <= TERMINAL_STOP:
            raise ValueError('windows must be nonempty and inside the terminal address range')
    for (first, size), (next_first, _) in zip(windows, windows[1:]):
        if first + size != next_first:
            raise ValueError('windows must be adjacent in ascending order')
    last = len(windows) - 1
    begin, stop = windows[0][0], sum(windows[-1])
    stem = f'LocalWindows{previous}To{scores[-1]}From{begin}To{stop}'
    namespace = f'OppermannP2.HalfTerminalQuadratic.PackedUnitReplay.{stem}'
    if batch_size is not None and len(windows) > batch_size:
        batches = [windows[i:i+batch_size] for i in range(0,len(windows),batch_size)]
        modules = [generate_plan(scores, batch) for batch in batches]
        join_batches(namespace, stem, modules, batches, final['nominal']+1)
        return stem
    archive = ARCHIVE / stem
    (ROOT / archive).mkdir(exist_ok=True)
    raw = (ROOT / stages[-1][0] / 'columns.bin').read_bytes()
    if len(raw) != 80*WIDTH:
        raise ValueError('expected ten native 64-bit endpoint columns')
    lines = [
        f'import OppermannP2.{MODULE}Thin{previous}',
        ('import OppermannP2.HalfTerminalQuadraticPackedUnitLocalWindowSound' if len(stages)==2
         else 'import OppermannP2.HalfTerminalQuadraticPackedUnitWindowPlan'),
        'import OppermannP2.HalfTerminalQuadraticPackedUnitSpread', '',
        f'namespace {namespace}', '',
        'open LegendreP2 LegendreP2.FiniteSieve PackedUnitTileConstruct PackedUnitCompactWords',
        'open PackedUnitSuffixSound (readSuffix readSuffix_agrees)',
        'open CompressedSchedule (level priorAt markedAt weight)', '',
        'set_option Elab.async false', 'set_option maxHeartbeats 0',
        'set_option maxRecDepth 55000', 'set_option exponentiation.threshold 30000000',
        'noncomputable section', '',
    ]
    for index, (first, size) in enumerate(windows):
        data = archive / f'endpoint{index}.bin'
        endpoint_data(raw, first, size, ROOT / data)
        lines.extend(declarations(index, first, size, stages, data, previous))
    lines += ['private def combined0 : TerminalWords := words0']
    for index, (first, size) in enumerate(windows[1:], 1):
        lines.append(f'private def combined{index} : TerminalWords := combined{index-1}.patchWindow words{index} {first} {first+size}')
    lines.extend([
        f'abbrev endpoint : TerminalWords := combined{last}', '',
        'theorem verified {n A lo hi : ℕ} (large : 2^60 ≤ n) (fits : lo ≤ 33536)',
        '    (band : InFiniteScore lo hi n) (scope : hi ≤ 31552) (side : A=n^2 ∨ A=n*(n+1)) :',
        f'    ∃ state : TerminalWords,state.Sound Grid.Q n A lo (level {final["nominal"]+1}) false',
        f'      (priorAt 0) (markedAt {final["nominal"]+1}) weight ∧ state.SameWindow endpoint {begin} {stop} := by',
        '  obtain ⟨state0,sound0,agrees0⟩ := verified0 large fits band scope side',
    ])
    for index in range(1, len(windows)):
        lines.extend([
            f'  obtain ⟨_,next{index},nextAgrees{index}⟩ := verified{index} large fits band scope side',
            f'  obtain ⟨state{index},sound{index},agrees{index}⟩ := TerminalWords.combine_adjacent',
            f'    sound{index-1} next{index} agrees{index-1} nextAgrees{index}',
        ])
    lines.extend([f'  exact ⟨state{last},sound{last},agrees{last}⟩', '', '#print axioms verified', '',
                  'end', f'end {namespace}', ''])
    write_source(stem, lines)
    return stem


def join_batches(namespace, stem, modules, batches, stage):
    begin, stop = batches[0][0][0], sum(batches[-1][-1])
    last = len(modules)-1
    lines = [f'import OppermannP2.HalfTerminalQuadraticPackedUnit{module}' for module in modules]
    lines.extend([
        '', f'namespace {namespace}', '',
        'open LegendreP2 LegendreP2.FiniteSieve',
        'open CompressedSchedule (level priorAt markedAt weight)', '',
        'set_option Elab.async false', 'set_option maxHeartbeats 0', 'set_option maxRecDepth 12000',
        'noncomputable section', '',
        f'private def combined0 : TerminalWords := {modules[0]}.endpoint',
    ])
    for i, (module, batch) in enumerate(zip(modules[1:],batches[1:]),1):
        lines.append(f'private def combined{i} : TerminalWords := combined{i-1}.patchWindow {module}.endpoint {batch[0][0]} {sum(batch[-1])}')
    lines.extend([
        f'abbrev endpoint : TerminalWords := combined{last}', '',
        'theorem verified {n A lo hi : ℕ} (large : 2^60 ≤ n) (fits : lo ≤ 33536)',
        '    (band : InFiniteScore lo hi n) (scope : hi ≤ 31552) (side : A=n^2 ∨ A=n*(n+1)) :',
        f'    ∃ state : TerminalWords,state.Sound Grid.Q n A lo (level {stage}) false',
        f'      (priorAt 0) (markedAt {stage}) weight ∧ state.SameWindow endpoint {begin} {stop} := by',
        f'  obtain ⟨_,sound0,agrees0⟩ := {modules[0]}.verified large fits band scope side',
    ])
    for i, module in enumerate(modules[1:],1):
        lines.extend([
            f'  obtain ⟨_,next{i},nextAgrees{i}⟩ := {module}.verified large fits band scope side',
            f'  obtain ⟨state{i},sound{i},agrees{i}⟩ := TerminalWords.combine_adjacent',
            f'    sound{i-1} next{i} agrees{i-1} nextAgrees{i}',
        ])
    lines.extend([f'  exact ⟨state{last},sound{last},agrees{last}⟩', '', '#print axioms verified', '',
                  'end', f'end {namespace}', ''])
    write_source(stem, lines)


if __name__ == '__main__':
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument('scores', nargs='+', type=int)
    parser.add_argument('--window', nargs=2, action='append', type=int, required=True, metavar=('FIRST', 'SIZE'))
    parser.add_argument('--batch-size', type=int, help='maximum number of windows per Lean module')
    args = parser.parse_args()
    if args.batch_size is not None and args.batch_size < 1:
        parser.error('--batch-size must be positive')
    try:
        generate_plan(args.scores, args.window, args.batch_size)
    except (OSError, ValueError) as error:
        parser.error(str(error))
