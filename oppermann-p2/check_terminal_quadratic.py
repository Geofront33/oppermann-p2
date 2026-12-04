"""Replay the finite sieve with quadratic block bounds."""

import argparse
from fractions import Fraction
import os
import shutil
from pathlib import Path
from struct import iter_unpack
import subprocess
import sys
from tempfile import TemporaryDirectory

from check_terminal_half import ARCHIVE, PROJECT


START, END, WIDTH = 30812, 31552, 4
EXPECTED_MINIMUM = 1365450, 31548, 31552
COMPRESSED_END = 31168
COMPRESSED_MINIMUM = 14226117, 31164, 31168
COMPRESSED_BRIDGE_START = 29504
PACKED_NARROW_MINIMUM = 58504202, 30812, 30813
PACKED_BATCH_END = 30952
PACKED_BATCH_MINIMUM = 817164, 30948, 30952
PACKED_GAP_START, PACKED_GAP_END = 29504, 30812
PACKED_GAP_MINIMUM = 35743185, 30808, 30812
PACKED_GAP_PROFILE = (
    '9184776 requests, 2164040 distinct stage/address/span triples, '
    '22024 shared triples, maximum reuse 327, 3261 observed stages, '
    '6521 stage/span profiles, 19800 common relative-bin keys, 2144240 earlier-bin keys'
)
PACKED_GAP_SHARED_LOSS = 4087895, 30808
PACKED_GAP_SHARED_ROOM = 32081813, 30808
PACKED_GAP_ELIGIBLE_LIMIT = (30808 + 7440) // 4


def gap_stage_width(value):
    try:
        start, width = map(int, value.split(':'))
    except ValueError as error:
        raise argparse.ArgumentTypeError('expected START:WIDTH') from error
    if not 3200 <= start < PACKED_GAP_ELIGIBLE_LIMIT or start % 2:
        raise argparse.ArgumentTypeError('START must be even and in [3200, 9562)')
    if not 2 <= width <= 10400 or width % 2:
        raise argparse.ArgumentTypeError('WIDTH must be an even integer in [2, 10400]')
    return start, width


def configure_gap_scout(source, widths):
    """Keep only eligible stages and change widths in the implicit sieve bank."""
    terminal = source / 'terminal.cpp'
    code = terminal.read_text()
    width_expression = ''.join(f'a >= {start} ? {width} : ' for start, width in reversed(widths)) + '2'
    replacements = {
        'stopScore = 10401': f'stopScore = {PACKED_GAP_ELIGIBLE_LIMIT}',
        '    const int b = a + (a < 1600 ? 1 : a < 2816 ? 2 : a < 3200 ? 4 : 2);':
            f'    const int implicitStep = {width_expression};\n'
            '    const int b = std::min(bankEnd, a + (a < 1600 ? 1 : a < 2816 ? 2 : a < 3200 ? 4 : implicitStep));',
        '  constexpr size_t sharedLength = 19800;':
            '  std::cerr << "stage transitions " << stage << \'\\n\';\n'
            '  constexpr size_t sharedLength = 19800;',
    }
    for original, replacement in replacements.items():
        if code.count(original) != 1:
            raise ValueError(f'cannot locate the packed gap scout rule {original!r}')
        code = code.replace(original, replacement)
    terminal.write_text(code)


def compressed_stage_widths(value):
    cuts = dict(value)
    if len(cuts) != len(value) or any(not 3200 <= start < 8192 for start in cuts):
        raise ValueError("each compressed cut must be distinct and in [3200, 8192)")
    cuts.setdefault(3200, 2)
    schedule = sorted(cuts.items())
    for (start, width), stop in zip(schedule, [cut for cut, _ in schedule[1:]] + [8192], strict=True):
        if (stop - start) % width:
            raise ValueError(f"width {width} leaves a partial group at {stop}")
    return schedule


def centered_compressed_cost(code):
    from scripts.check_compressed_quadratic_choices import substitute

    start = code.index('  // Pointwise reciprocal-prime error bound at score k >= 3200.')
    stop = code.index('  i64 cost = 0, nextFee = 0;', start)
    code = code[:start] + '''  constexpr i64 precision = 1'000'000'000'000LL;
  auto upperTicks = [](int score) -> i64 {
    if (score < 3584) return 50'000'000;
    const i64 scaled = ceildiv(i128(4)*69315*score*precision, 1280000000);
    const int exponent = score / 256;
    const i64 tail = exponent >= 63 ? i64(scaled > 0) : ceildiv(scaled, i64(1) << exponent);
    return std::min<i64>(66'000'000, 21'100'000 + tail);
  };
''' + code[stop:]
    code = substitute(code, '    cost += increment + endpoint(std::abs(fee - nextFee), k + 1);',
                      '''    const i64 variation = fee >= nextFee
        ? ceildiv(i128(fee - nextFee)*upperTicks(k+1), precision)
        : ceildiv(nextFee - fee, 12001);
    cost += increment + variation;''')
    return substitute(code, '  cost += endpoint(nextFee, 3200);\n', '')


def check_shared_gap_tail(work, budgets, observed):
    """Price the common right tail with four directed reciprocal moments."""
    base, length, scale = 9236, 19800, 10**18
    end = base + length - 1
    ticks, precision = 21100100, 10**12
    raw_bytes = (work / 'common-tail.bin').read_bytes()
    if raw_bytes != (PROJECT / 'data/terminal-packed-gap-shared-tail.bin').read_bytes():
        raise ValueError('the generated shared tail differs from the Lean witness')
    raw = [word for word, in iter_unpack('<Q', raw_bytes)]
    if len(raw) != length or len(observed) != len(budgets):
        raise ValueError('incomplete shared tail data')
    negative = sum(max(0, next_word - word) for word, next_word in zip(raw, raw[1:] + [0]))
    positive = raw[0] + negative
    moments = []
    for power in range(1, 5):
        total = 0
        for j, word in enumerate(raw):
            denominator = (base + j)**power
            value, remainder = divmod(word * scale, denominator)
            total += value + (power % 2 == 1 and remainder > 0)
        moments.append(Fraction(total, scale))
    first, second, third, fourth = moments
    variational = Fraction(positive * ticks, precision) + Fraction(negative, 12001)
    if Fraction(length, base) + length * (Fraction(ticks, precision) + Fraction(1, 12001)) > 5:
        raise ValueError('insufficient shared-tail rounding allowance')
    losses, rooms = [], []
    for (lo, _, basis, *debits, _), (tail_lo, principal, variation) in zip(budgets, observed):
        if lo != tail_lo:
            raise ValueError('shared tail records did not match the row budgets')
        shift = lo - PACKED_GAP_START
        secant = (base*end + shift*(base+end))*third - shift*base*end*fourth
        envelope = first - shift*second + shift**2*secant/((base+shift)*(end+shift))
        shared = (envelope + variational) / (lo - 468)
        upper = -(-shared.numerator // shared.denominator) + 3*length + 5
        loss = upper - principal - variation
        if loss < 0:
            raise ValueError(f'shared tail fell below the exact word at score {lo}')
        losses.append((loss, lo))
        rooms.append((basis - sum(debits[:-1]) - 18000001 - loss, lo))
    if max(losses) != PACKED_GAP_SHARED_LOSS or min(rooms) != PACKED_GAP_SHARED_ROOM:
        raise ValueError('unexpected shared-tail loss or minimum room')
    print(f'Four shared reciprocal moments and one variation sum give at most {max(losses)[0]} extra debit '
          f'and at least {min(rooms)[0]} remaining room.')


def export_hard_columns(work):
    legendre = PROJECT.parent / 'legendre-p2/lean/.lake/build/lib/lean'
    lake_path = subprocess.check_output(['lake', 'env', 'printenv', 'LEAN_PATH'], cwd=PROJECT, text=True).strip()
    env = os.environ.copy()
    env['LEAN_PATH'] = os.pathsep.join((str(legendre), lake_path))
    env['LEAN_NUM_THREADS'] = '1'
    env['OPPERMANN_TERMINAL_HARD_EXPORT'] = str(work / 'lean-hard.bin')
    subprocess.run(['lean', '-j1', 'scripts/export_terminal_hard.lean'], cwd=PROJECT, env=env, check=True)


def replay(work, archive, compressed=False, even_checkpoint=None, even_stage=1, packed_narrow=False,
           packed_batch=False, packed_gap=False, gap_witness=None, suffix_window=(3, 5),
           moving_window=False, gap_stage3=None, gap_eligible_cutoff=False, gap_stage_widths=(),
           compressed_bridge=False, compressed_prices=None, compressed_simple=False,
           compressed_width4=False, compressed_channels=None, compressed_uniform_width=None,
           compressed_proportional_only=False, compressed_max_offset=None, compressed_routes=False, cached_hard=None,
           compressed_width_schedule=(), compressed_start=COMPRESSED_BRIDGE_START,
           compressed_end=COMPRESSED_END, compressed_row_width=WIDTH, compressed_centered=False):
    lower_log = sum(Fraction(2, (2 * j + 1) * 3 ** (2 * j + 1)) for j in range(5))
    if lower_log <= Fraction(69314, 100000):
        raise ValueError('incorrect rational lower bound on log(2)')

    subprocess.run(['tar', '-xf', archive, '-C', work, 'numerical-verification/finite'],
                   check=True)
    source = work / 'numerical-verification' / 'finite'
    patches = (
        'terminal-half.patch',
        'terminal-edge.patch',
        'terminal-residual.patch',
        'terminal-batch.patch',
        'terminal-prime-mass.patch',
        'terminal-quadratic.patch',
    )
    packed = packed_narrow or packed_batch or packed_gap
    if compressed or compressed_bridge or even_checkpoint is not None or packed:
        compressed = True
        patches += ('terminal-compressed-scout.patch',)
        if cached_hard is None:
            export_hard_columns(work)
        else:
            if cached_hard.stat().st_size != 34048*16:
                raise ValueError('incorrect cached hard-column length')
            shutil.copyfile(cached_hard, work / 'lean-hard.bin')
    if packed:
        patches += ('terminal-packed-narrow-scout.patch',)
    if packed_gap:
        patches += ('terminal-packed-gap-scout.patch',)
    if gap_witness is not None:
        patches += ('terminal-packed-gap-witness.patch',)
    if even_checkpoint is not None:
        patches += ('terminal-first-even-checkpoint.patch',)
    for name in patches:
        with (PROJECT / name).open('rb') as patch:
            subprocess.run(['patch', '-s', '-f', '-F', '0'], cwd=source, stdin=patch,
                           check=True)
    custom_gap = gap_eligible_cutoff or bool(gap_stage_widths)
    changed_gap = custom_gap or gap_stage3 is not None
    changed_bridge = any((compressed_simple, compressed_width4, compressed_channels,
                          compressed_uniform_width, compressed_proportional_only, compressed_max_offset is not None,
                          compressed_width_schedule, compressed_start != COMPRESSED_BRIDGE_START,
                          compressed_end != COMPRESSED_END, compressed_row_width != WIDTH, compressed_centered))
    if custom_gap:
        configure_gap_scout(source, gap_stage_widths)
    if compressed_bridge:
        terminal = source / 'terminal.cpp'
        code = terminal.read_text()
        replacements = {
            'firstScore = 30812, endScore = 31168,': 'firstScore = 29504, endScore = 31168,',
            'constexpr i64 square = 17200001;': 'const i64 square = r.low < 30812 ? 18000001 : 17200001;',
        }
        for original, replacement in replacements.items():
            if code.count(original) != 1:
                raise ValueError(f'cannot locate the compressed bridge rule {original!r}')
            code = code.replace(original, replacement)
        terminal.write_text(code)
        with (PROJECT / 'terminal-compressed-head.patch').open('rb') as patch:
            subprocess.run(['patch', '-s', '-f', '-F', '0'], cwd=source, stdin=patch, check=True)
        if compressed_prices is not None:
            with (PROJECT / 'terminal-compressed-shared.patch').open('rb') as patch:
                subprocess.run(['patch', '-s', '-f', '-F', '0'], cwd=source, stdin=patch, check=True)
        if changed_bridge:
            from scripts.check_compressed_quadratic_choices import simplified_recurrence, substitute
            code = terminal.read_text()
            if compressed_simple:
                code = simplified_recurrence(code)
            if compressed_width4:
                code = substitute(code, 'a < 3200 ? 4 : a < 6400 ? 2 : 4', '4')
            if compressed_channels is not None:
                code = substitute(code, 'constexpr int channels = 4;',
                                  f'constexpr int channels = {compressed_channels};')
            if compressed_uniform_width is not None:
                code = substitute(code, '(a < 2816 ? 1 : a < 3200 ? 4 : a < 6400 ? 2 : 4)',
                                  str(compressed_uniform_width))
            if compressed_width_schedule:
                implicit = str(compressed_width_schedule[0][1])
                for start, width in compressed_width_schedule[1:]:
                    implicit = f'a >= {start} ? {width} : {implicit}'
                code = substitute(code, 'a < 6400 ? 2 : 4', implicit)
                code = substitute(code, '  if (stage != int(groups.size() - first))',
                                  '  std::cerr << "recorded transitions " << stage << \'\\n\';\n'
                                  '  if (stage != int(groups.size() - first))')
            if compressed_proportional_only:
                code = substitute(code, '''        if (a < target && target < previousWeight)
          bound = std::min<i128>(bound, ceildiv(i128(previousWeight - target) * positive.back()[s]
                                                + (target - a) * full, previousWeight - a));
''', '')
            if compressed_max_offset is not None:
                offsets = 'std::array<int, 1> offsets = {0}' if compressed_max_offset == 0 else 'std::array<int, 2> offsets = {0, 4}'
                code = substitute(code, '''    constexpr std::array<int, 13> offsets = {
        0, 4, 16, 32, 48, 64, 96, 128, 160, 192, 256, 384, 512};''',
                                  f'    constexpr {offsets};')
            if compressed_centered:
                code = centered_compressed_cost(code)
            if compressed_prices is None:
                code = substitute(code, '  return net;',
                                  '''  std::cerr << "basis " << r.low << ' ' << initial << ' ' << square << ' ' << cost << '\\n';
  return net;''')
            terminal.write_text(code)
        from scripts.check_compressed_quadratic_choices import substitute, widen_child_quotients
        terminal.write_text(widen_child_quotients(terminal.read_text()))
        if compressed_routes:
            route_patch = PROJECT / 'terminal-compressed-routes.patch'
            with route_patch.open('rb') as patch:
                subprocess.run(['patch', '-s', '-f', '-F', '0', '-p0'], cwd=source, stdin=patch, check=True)
        terminal.write_text(substitute(terminal.read_text(), 'firstScore = 29504, endScore = 31168, rowWidth = 4;',
                                       f'firstScore = {compressed_start}, endScore = {compressed_end}, '
                                       f'rowWidth = {compressed_row_width};'))
    compiler = os.environ.get('CXX', 'c++')
    flags = ['-std=c++20', '-O3', '-fsanitize=signed-integer-overflow',
             '-fno-sanitize-recover=signed-integer-overflow']
    if packed_batch or packed_gap:
        flags.append('-DOPPERMANN_PACKED_BATCH')
    for name in (('terminal',) if compressed else ('wheel_corners', 'terminal')):
        subprocess.run([compiler, *flags, source / f'{name}.cpp', '-o', work / name],
                       check=True)
    if not compressed:
        wheel = work / 'wheel2310.bin'
        subprocess.run([work / 'wheel_corners', '2310', wheel], check=True)
        subprocess.run([sys.executable, source / 'geometry.py', wheel], check=True)
    if even_checkpoint is not None:
        candidate = work / 'first-even.bin'
        subprocess.run([work / 'terminal', candidate, str(even_stage)], cwd=work, check=True)
        data = candidate.read_bytes()
        if len(data) != 17024 * 80:
            raise ValueError('invalid even checkpoint length')
        with even_checkpoint.open('xb') as save:
            save.write(data)
        print(f'Generated 17024 proposed even-address words for stage {even_stage} in {even_checkpoint}.')
        return
    env = os.environ.copy()
    if gap_witness is not None:
        env['OPPERMANN_QUADRATIC_SUFFIX_FIRST'], env['OPPERMANN_QUADRATIC_SUFFIX_LAST'] = map(str, suffix_window)
        env.pop('OPPERMANN_QUADRATIC_SUFFIX_MOVING', None)
        env.pop('OPPERMANN_QUADRATIC_SUFFIX_STAGE3', None)
        if moving_window:
            env['OPPERMANN_QUADRATIC_SUFFIX_MOVING'] = '1'
        if gap_stage3 is not None:
            if gap_stage3.stat().st_size != 17024*10*8:
                raise ValueError('incorrect size for the exported stage 3 state')
            env['OPPERMANN_QUADRATIC_SUFFIX_STAGE3'] = str(gap_stage3.resolve())
    run = subprocess.run([work / 'terminal'], cwd=work, env=env, text=True, capture_output=True)
    rows = [tuple(map(int, line.split())) for line in run.stdout.splitlines()]
    start, end, width, minimum = START, END, WIDTH, EXPECTED_MINIMUM
    if packed_narrow:
        end, width, minimum = START + 1, 1, PACKED_NARROW_MINIMUM
    elif packed_batch:
        end, minimum = PACKED_BATCH_END, PACKED_BATCH_MINIMUM
    elif packed_gap:
        start, end, minimum = PACKED_GAP_START, PACKED_GAP_END, PACKED_GAP_MINIMUM
    elif compressed_bridge:
        start, end, width, minimum = compressed_start, compressed_end, compressed_row_width, COMPRESSED_MINIMUM
    elif compressed:
        end, minimum = COMPRESSED_END, COMPRESSED_MINIMUM
    expected = [(lo, lo + width) for lo in range(start, end, width)]
    if [(lo, hi) for lo, hi, _ in rows] != expected:
        raise ValueError(f'unexpected covered rows, status {run.returncode}: {run.stderr}')
    value, lo, hi = min((value, lo, hi) for lo, hi, value in rows)
    if changed_gap or changed_bridge:
        if run.returncode != int(value <= 0):
            raise ValueError(f'packed gap scout failed with status {run.returncode}: {run.stderr}')
    elif run.returncode != 0 or value <= 0:
        raise ValueError(f'nonpositive minimum {value} at [{lo}, {hi}]: {run.stderr}')
    if not (changed_gap or changed_bridge) and (value, lo, hi) != minimum:
        raise ValueError(f'unexpected minimum {(value, lo, hi)}')
    print(f'{len(rows)} rows [{start}, {end}], minimum {value} at [{lo}, {hi}].')
    if compressed_bridge:
        prefix = [(net, first, past) for first, past, net in rows if past <= START]
        if prefix:
            prefix_value, prefix_lo, prefix_hi = min(prefix)
            print(f'The prefix through {START} has minimum {prefix_value} at [{prefix_lo}, {prefix_hi}].')
        basis = next((line for line in run.stderr.splitlines() if line.startswith(f'basis {lo} ')), None)
        if basis is not None:
            _, _, gross, squares, marks = basis.split()
            print(f'Minimum row charges: gross {gross}, squares {squares}, marking {marks}.')
        if compressed_width_schedule:
            print(run.stderr.splitlines()[0])
        if compressed_prices is not None:
            compressed_prices.mkdir(parents=True, exist_ok=True)
            exports = ('shared-compressed-tail.bin', 'compressed-fees.bin')
            if compressed_routes:
                exports += ('tail-routes.bin', 'head-stages.bin', 'head-offsets.bin')
            for name in exports:
                shutil.move(work / name, compressed_prices / name)
            (compressed_prices / 'budgets.log').write_text(run.stderr)
            (compressed_prices / 'intervals.tsv').write_text(run.stdout)
            print(next(line for line in run.stderr.splitlines() if ' shared relative words cover ' in line))
    if packed_batch:
        print(run.stderr.strip())
    if packed_gap:
        summary, *records = run.stderr.strip().splitlines()
        if custom_gap:
            prefix = 'stage transitions '
            if not summary.startswith(prefix) or int(summary.removeprefix(prefix)) <= 0:
                raise ValueError('missing packed gap transition count')
            print(f'Eligibility cutoff {PACKED_GAP_ELIGIBLE_LIMIT}, {summary}.')
            summary, *records = records
        elif not changed_gap and summary != PACKED_GAP_PROFILE:
            raise ValueError(f'unexpected quote profile: {summary}')
        budget_lines = [line for line in records if line.startswith('budget ')]
        tail_lines = [line for line in records if line.startswith('tail ')]
        budgets = [tuple(map(int, line.removeprefix('budget ').split())) for line in budget_lines]
        tails = [tuple(map(int, line.removeprefix('tail ').split())) for line in tail_lines]
        if [(low, high, net) for low, high, *_, net in budgets] != rows:
            raise ValueError('budget rows did not match the reported margins')
        for low, high, basis, *debits, net in budgets:
            if len(debits) != 6 or basis - sum(debits) != net:
                raise ValueError(f'inconsistent budget for [{low}, {high}]')
        _, _, basis, low_cost, middle, tail, variation, anchor, square, _ = budgets[(lo - start) // width]
        print(summary)
        if anchor != 0:
            raise ValueError('the centered budget must have zero initial Abel error')
        print(f'Minimum-margin row budget has basis {basis}, low and middle debits {low_cost} and {middle}, '
              f'tail principal {tail}, centered tail variation {variation}, square debit {square}.')
        if custom_gap:
            return
        if gap_stage3 is None:
            check_shared_gap_tail(work, budgets, tails)
        if gap_witness is not None:
            tail_stages = (work / 'common-tail-stages.bin').read_bytes()
            stage_levels = (work / 'common-tail-stage-levels.bin').read_bytes()
            if len(tail_stages) != 2*19800 or len(stage_levels) % 2:
                raise ValueError('incomplete common tail stage words')
            stages = [s for (s,) in iter_unpack('<H', tail_stages)]
            levels = [level for (level,) in iter_unpack('<H', stage_levels)]
            if not levels or levels[0] != 0 or any(a > b for a, b in zip(levels, levels[1:])):
                raise ValueError('unordered common tail stages')
            if any(s >= len(levels) or levels[s] > min(10400, 9236+j) for j, s in enumerate(stages)):
                raise ValueError('ineligible common tail stage')
            head_cells, head_rows, last_head_stage, latest_cells = map(
                int, (work / 'common-head-summary.tsv').read_text().split())
            if (head_cells, head_rows, last_head_stage, latest_cells) != (6165, len(rows), 3721, 1472):
                raise ValueError('unexpected common head stage schedule')
            head_sample = (work / 'common-head-1604.bin').read_bytes()
            if len(head_sample) != 8*head_rows:
                raise ValueError('incomplete common head sample')
            gap_witness.mkdir(parents=True, exist_ok=True)
            (gap_witness / 'common-tail-stages.bin').write_bytes(tail_stages)
            (gap_witness / 'common-tail-stage-levels.bin').write_bytes(stage_levels)
            (gap_witness / 'common-head-1604.bin').write_bytes(head_sample)
            if gap_stage3 is not None:
                shutil.move(work / 'common-tail.bin', gap_witness / 'common-tail.bin')
            for stage in range(suffix_window[0], suffix_window[1] + 1):
                stage_name = f'packed-suffix-{stage}'
                state_path = work / f'{stage_name}.bin'
                group_path = work / f'{stage_name}.group'
                group = group_path.read_text(encoding='ascii')
                first_line = group.splitlines()[0]
                lanes = 17024 - (2730 + levels[stage]) // 2 if moving_window else 10389
                if state_path.stat().st_size != lanes*10*8 or int(first_line.split()[0]) != levels[stage]:
                    raise ValueError(f'invalid retained checkpoint for stage {stage}')
                shutil.move(state_path, gap_witness / state_path.name)
                shutil.move(group_path, gap_witness / group_path.name)
            print(f'{len(stages)} common quotes use {len(set(stages))} of {len(levels)} stages.')
            print(f'{head_cells} head scores share one stage schedule across {head_rows} rows.')
            print(f'The next {latest_cells} scores match the raw quotes at the largest eligible stage, through stage {last_head_stage}.')


if __name__ == '__main__':
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument('archive', type=Path, nargs='?', default=ARCHIVE)
    parser.add_argument('--compressed', action='store_true',
                        help='numerically replay the first 89 rows from the Lean hard columns')
    packed = parser.add_mutually_exclusive_group()
    packed.add_argument('--packed-narrow-scout', action='store_true',
                        help='numerically replay the first narrow row with simplified packed-replay offers')
    packed.add_argument('--packed-batch-scout', action='store_true',
                        help='numerically replay 35 consecutive rows from one set of packed-replay offers')
    packed.add_argument('--packed-gap-scout', action='store_true',
                        help='numerically replay the 327 bridge rows using the two parity spans')
    packed.add_argument('--compressed-bridge-scout', action='store_true',
                        help='numerically replay the 416 rows through the low D9 seam with the compressed sieve')
    parser.add_argument('--compressed-end', type=int, default=COMPRESSED_END, metavar='SCORE',
                        help='set the last score of the compressed bridge scout')
    parser.add_argument('--compressed-start', type=int, default=COMPRESSED_BRIDGE_START, metavar='SCORE',
                        help='set the first score of the compressed bridge scout')
    parser.add_argument('--compressed-row-width', type=int, choices=(1,2,4), default=WIDTH,
                        help='set the width of the finite rows sharing the compressed sieve')
    parser.add_argument('--compressed-centered', action='store_true',
                        help='use the signed centered Abel bound on the reciprocal-prime tail')
    parser.add_argument('--emit-gap-witness', type=Path,
                        help='retain the common bridge tail stage and level words')
    parser.add_argument('--gap-stage-range', type=int, nargs=2, metavar=('FIRST', 'LAST'),
                        help='retain this closed range of packed suffix checkpoints with --emit-gap-witness')
    parser.add_argument('--gap-moving-window', action='store_true',
                        help='retain all future head and tail addresses in each emitted checkpoint')
    parser.add_argument('--gap-stage3', type=Path,
                        help='seed the native checkpoint generator with the Lean export at stage 3')
    parser.add_argument('--emit-compressed-prices', type=Path,
                        help='retain the compressed bridge shared tail, integer fees, and row ledgers')
    parser.add_argument('--emit-compressed-routes', action='store_true',
                        help='retain the shared stage and offset choices alongside compressed prices')
    parser.add_argument('--compressed-simple', action='store_true',
                        help='use ordinary hard updates and translation-only marked reads in the compressed bridge')
    parser.add_argument('--compressed-width4', action='store_true',
                        help='test width four throughout the implicit compressed bridge schedule')
    parser.add_argument('--compressed-channels', type=int, choices=(1,2,3,4),
                        help='retain this many marked channels in the compressed bridge')
    parser.add_argument('--compressed-uniform-width', type=int, choices=(4,8,16,32),
                        help='use the same prime-block width before and after the implicit boundary')
    parser.add_argument('--compressed-stage-width', type=gap_stage_width, action='append', default=[],
                        metavar='START:WIDTH', help='change the implicit width at START, beginning with width two')
    parser.add_argument('--compressed-proportional-only', action='store_true',
                        help='keep proportional extrapolation and drop the full-weight chord')
    parser.add_argument('--compressed-max-offset', type=int, choices=(0,4),
                        help='limit compressed bridge offers to offsets zero or zero and four')
    parser.add_argument('--cached-hard', type=Path,
                        help='reuse a previously exported checked compressed hard table')
    parser.add_argument('--gap-eligible-cutoff', action='store_true',
                        help='numerically replay only eligible scores in the packed bridge scout')
    parser.add_argument('--gap-stage-width', type=gap_stage_width, action='append', default=[],
                        metavar='START:WIDTH',
                        help='use the given implicit group width from START onward, with the eligibility cutoff')
    parser.add_argument('--emit-even-checkpoint', type=Path,
                        help='generate a two-score checkpoint for the Lean replay')
    parser.add_argument('--even-stage', type=int, choices=(1, 2), default=1,
                        help='stage to generate with --emit-even-checkpoint')
    args = parser.parse_args()
    if args.emit_gap_witness is not None and not args.packed_gap_scout:
        parser.error('--emit-gap-witness requires --packed-gap-scout')
    if (args.gap_eligible_cutoff or args.gap_stage_width) and not args.packed_gap_scout:
        parser.error('--gap-eligible-cutoff and --gap-stage-width require --packed-gap-scout')
    if (args.gap_eligible_cutoff or args.gap_stage_width) and args.emit_gap_witness is not None:
        parser.error('--emit-gap-witness replays the fixed Lean witness schedule')
    widths = sorted(args.gap_stage_width)
    if len({start for start, _ in widths}) != len(widths):
        parser.error('use one --gap-stage-width per START')
    if args.gap_stage_range is not None:
        if args.emit_gap_witness is None:
            parser.error('--gap-stage-range requires --emit-gap-witness')
        if not 1 <= args.gap_stage_range[0] <= args.gap_stage_range[1] <= 4303:
            parser.error('--gap-stage-range must lie in stages 1 through 4303')
    if args.gap_moving_window and args.emit_gap_witness is None:
        parser.error('--gap-moving-window requires --emit-gap-witness')
    if args.gap_stage3 is not None and args.emit_gap_witness is None:
        parser.error('--gap-stage3 requires --emit-gap-witness')
    if args.emit_compressed_prices is not None and not args.compressed_bridge_scout:
        parser.error('--emit-compressed-prices requires --compressed-bridge-scout')
    if args.emit_compressed_routes and args.emit_compressed_prices is None:
        parser.error('--emit-compressed-routes requires --emit-compressed-prices')
    if any((args.compressed_simple, args.compressed_width4, args.compressed_channels,
            args.compressed_uniform_width, args.compressed_proportional_only,
            args.compressed_max_offset is not None, args.compressed_stage_width,
            args.compressed_start != COMPRESSED_BRIDGE_START, args.compressed_end != COMPRESSED_END,
            args.compressed_row_width != WIDTH, args.compressed_centered)) and not args.compressed_bridge_scout:
        parser.error('compressed bridge options require --compressed-bridge-scout')
    if not COMPRESSED_BRIDGE_START <= args.compressed_start < args.compressed_end <= END:
        parser.error('compressed scores must define a nonempty range inside [29504, 31552]')
    if (args.compressed_end-args.compressed_start) % args.compressed_row_width != 0:
        parser.error('the compressed score range must be a multiple of the row width')
    if args.compressed_width4 and args.compressed_uniform_width is not None:
        parser.error('--compressed-width4 and --compressed-uniform-width cannot be combined')
    if args.compressed_stage_width and (args.compressed_width4 or args.compressed_uniform_width is not None):
        parser.error('--compressed-stage-width requires the mixed explicit and implicit schedule')
    try:
        compressed_schedule = compressed_stage_widths(args.compressed_stage_width) if args.compressed_stage_width else ()
    except ValueError as error:
        parser.error(str(error))
    if args.even_stage != 1 and args.emit_even_checkpoint is None:
        parser.error('--even-stage requires --emit-even-checkpoint')
    scout = args.packed_narrow_scout or args.packed_batch_scout or args.packed_gap_scout or args.compressed_bridge_scout
    if scout and args.emit_even_checkpoint is not None:
        parser.error('the bridge and packed scouts use a different recurrence from --emit-even-checkpoint')
    with TemporaryDirectory(prefix='oppermann-terminal-quadratic-') as work:
        replay(Path(work), args.archive.resolve(), args.compressed, args.emit_even_checkpoint, args.even_stage,
               packed_narrow=args.packed_narrow_scout, packed_batch=args.packed_batch_scout,
               packed_gap=args.packed_gap_scout, gap_witness=args.emit_gap_witness,
               suffix_window=args.gap_stage_range or (3, 5), moving_window=args.gap_moving_window,
               gap_stage3=args.gap_stage3, gap_eligible_cutoff=args.gap_eligible_cutoff,
               gap_stage_widths=widths, compressed_bridge=args.compressed_bridge_scout,
               compressed_prices=args.emit_compressed_prices, compressed_simple=args.compressed_simple,
               compressed_width4=args.compressed_width4, compressed_channels=args.compressed_channels,
               compressed_uniform_width=args.compressed_uniform_width,
               compressed_proportional_only=args.compressed_proportional_only,
               compressed_max_offset=args.compressed_max_offset, compressed_routes=args.emit_compressed_routes,
               cached_hard=args.cached_hard, compressed_width_schedule=compressed_schedule,
               compressed_start=args.compressed_start, compressed_end=args.compressed_end,
               compressed_row_width=args.compressed_row_width, compressed_centered=args.compressed_centered)
