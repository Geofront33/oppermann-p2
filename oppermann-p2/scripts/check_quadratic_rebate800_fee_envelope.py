#!/usr/bin/env python3
"""Construct shared centered fee envelopes for the two rebate-800 row widths."""

import argparse
from array import array
from fractions import Fraction
import gzip
import json
from pathlib import Path
from struct import iter_unpack, unpack_from
import sys

from check_quadratic_compressed_shared import MOMENT_SCALE, PRECISION, TICKS, moment_price, suffix_moments
from check_quadratic_head_chords import prefix_cost
from gen_joint_implicit_centered import centered_term, rounded_up


PROJECT = Path(__file__).resolve().parents[1]
BRIDGE = PROJECT / 'data/handoff-2026-12-03/quadratic/bridge-to-d9'
DATA = BRIDGE / 'rebate800-phase'
HEAD = 6593
GUARD = 667 * 243
RESERVE = 1_000_000


def tail_upper(raw, moments, base, start, shift, trim):
    cutoff = 10000 - base
    end = len(raw)
    count = end - start
    left = base + start
    principal = moment_price(moments, start, cutoff, shift, base) + moment_price(moments, cutoff, end, shift, base)
    principal -= Fraction(4999, 10000) * Fraction(left, left + shift)**2 * Fraction(moments[start][1], MOMENT_SCALE)
    variation = moments[start][-1]
    variation_price = Fraction((raw[start] + variation) * TICKS, PRECISION) + Fraction(variation, 12001)
    value = (principal + variation_price) / trim
    rounding = Fraction(count, left) + Fraction(count * TICKS, PRECISION) + Fraction(count, 12001)
    if rounding > 6:
        raise ValueError('the tail rounding allowance is too small')
    return rounded_up(value.numerator, value.denominator) + 3 * count + 6


def fee_inputs():
    ledgers = [tuple(map(int, row.split())) for row in (DATA / 'margins.tsv').read_text().splitlines()]
    tape = gzip.decompress((DATA / 'head-fees.bin.gz').read_bytes())
    if len(ledgers) != 544 or len(tape) != 8 * HEAD * len(ledgers):
        raise ValueError('the input does not contain 544 head and budget rows')
    masses = [int.from_bytes(word, 'little') for word, in iter_unpack(
        '16s', (BRIDGE / 'head-chords/bank-masses.bin').read_bytes())]
    rows = [unpack_from(f'<{HEAD}Q', tape, 8 * HEAD * i) for i in range(len(ledgers))]
    caps, first_tail, tails, extra = [], [], [], []
    for width, first, last in [(4, 29504, 31168), (1, 31168, 31296)]:
        raw = [word for word, _ in iter_unpack('<QI', (DATA / f'tail-{width}.bin').read_bytes())]
        base = 8193 - (last - width - first)
        if len(raw) != last - 400 - 8193:
            raise ValueError(f'incorrect number of width-{width} tail positions')
        moments = suffix_moments(raw, base)
        for i, (lo, hi, gross, square, marked, _) in enumerate(ledgers):
            if not first <= lo < last:
                continue
            start, shift, trim = last - width - lo, lo - first, hi - 400
            initial = rounded_up(raw[start], trim)
            estimated = tail_upper(raw, moments, base, start, shift, trim)
            head = prefix_cost(rows[i], masses) + centered_term(8192, rows[i][-1], initial)
            actual = marked - head
            if lo in (first, last - width):
                words = [rounded_up(word, trim) for word in raw[start:]] + [0]
                measured = sum(centered_term(8193 + j, here, after)
                               for j, (here, after) in enumerate(zip(words, words[1:])))
                if actual != measured:
                    raise ValueError(f'the baseline tail charge does not match at {lo}')
            if estimated < actual:
                raise ValueError(f'the tail estimate is below the actual charge at {lo}')
            caps.append(gross - square - GUARD - RESERVE - estimated)
            first_tail.append(initial)
            tails.append(estimated)
            extra.append(estimated - actual)
    return rows, masses, caps, first_tail, tails, max(extra)


def shared_heads(rows, masses, caps, first_tail):
    def panel(start, end):
        head = tuple(map(max, zip(*rows[start:end], strict=True)))
        cost = prefix_cost(head, masses)
        slack = min(caps[i] - cost - centered_term(8192, head[-1], first_tail[i]) for i in range(start, end))
        return head, cost, slack

    start = 0
    while start < len(rows):
        end, upper = start + 1, len(rows)
        certificate = panel(start, end)
        if certificate[2] < 0:
            raise ValueError(f'the single row exceeds its budget at index {start}')
        while end < upper:
            probe = (end + upper + 1) // 2
            candidate = panel(start, probe)
            if candidate[2] >= 0:
                end, certificate = probe, candidate
            else:
                upper = probe - 1
        yield start, end, *certificate
        start = end


def generate(output):
    rows, masses, caps, first_tail, tails, tail_extra = fee_inputs()
    groups = list(shared_heads(rows, masses, caps, first_tail))
    payload = dict(groups=[dict(start=a, stop=b, cost=cost, seam=words[-1], slack=slack)
                           for a, b, words, cost, slack in groups],
                   tail_prices=tails, guard=667, reserve=RESERVE, largest_tail_addition=tail_extra)
    words = array('Q', (v for _, _, row, _, _ in groups for v in row))
    if sys.byteorder != 'little':
        words.byteswap()
    output.mkdir(parents=True, exist_ok=True)
    (output / 'head-envelopes.bin').write_bytes(words.tobytes())
    (output / 'fee-envelopes.json').write_text(json.dumps(payload, indent=2) + '\n')
    slack = RESERVE + min(g['slack'] for g in payload['groups'])
    print(f'{len(groups)} common head envelopes for {len(rows)} rows, residual after guard at least {slack:,}.')


if __name__ == '__main__':
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument('output', type=Path)
    generate(parser.parse_args().output)
