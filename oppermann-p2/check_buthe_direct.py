"""Independently check the signed Büthe budgets and regenerate the Lean block indices."""

import argparse
from bisect import bisect_right
from decimal import Decimal, ROUND_CEILING, localcontext
from math import isqrt, sqrt
from pathlib import Path


DEGREE = 4096
MANTISSA_BITS = 24
DEN = DEGREE * 10**10
LN_LOW, LN_HIGH = 6931471803, 6931471808
GOAL = 10**7
CHUNK_WIDTH = 65536
CHUNKS_PER_FILE = 3
PILOT_END = 131101
PILOT_LO, PILOT_HI = 5352691212098172921, 5353093608692193280


def checked_grid():
    with localcontext() as ctx:
        ctx.prec = 80
        grid = [
            int((Decimal(2) ** (MANTISSA_BITS + Decimal(j) / DEGREE))
                .to_integral_value(rounding=ROUND_CEILING))
            for j in range(DEGREE + 1)
        ]
    for j, a in enumerate(grid):
        bound = 1 << (MANTISSA_BITS * DEGREE + j)
        if not (a - 1) ** DEGREE < bound <= a ** DEGREE:
            raise ValueError(f"invalid grid ceiling at {j}")
    return grid


def prime_flags(top):
    flags = bytearray(b"\x01") * (top + 1)
    flags[0] = flags[1] = 0
    for p in range(2, isqrt(top) + 1):
        if flags[p]:
            flags[p * p::p] = bytes((top - p * p) // p + 1)
    return flags


def checked_chunks():
    grid = checked_grid()
    flags = prime_flags(GOAL + 1024)
    if not flags[PILOT_END]:
        raise ValueError("pilot must end at a prime")
    start = prev = PILOT_END
    lo, hi = PILOT_LO, PILOT_HI
    count = 0
    worst_upper = (0.0, 0, 0)
    worst_lower = (float("inf"), 0, 0)
    chunks = []
    for p in range(PILOT_END + 1, len(flags)):
        if not flags[p]:
            continue
        if not 0 < p - prev < 256:
            raise ValueError(f"gap outside the row format at {prev}, {p}")
        upper_error = max(DEN * p - lo, 0)
        lower_error = DEN * prev - hi
        if 400 * upper_error**2 > 1521 * p * DEN**2:
            raise ValueError(f"upper budget fails on [{prev}, {p})")
        if lower_error <= 0 or 400 * lower_error**2 <= (prev + 1) * DEN**2:
            raise ValueError(f"lower budget fails on [{prev}, {p})")
        worst_upper = max(worst_upper, (upper_error / DEN / sqrt(p), prev, p))
        worst_lower = min(worst_lower, (lower_error / DEN / sqrt(prev + 1), prev, p))
        e = p.bit_length() - 1
        u = p << (MANTISSA_BITS - e)
        j = bisect_right(grid, u) - 1
        if not (0 <= j < DEGREE and grid[j] <= u < grid[j + 1]):
            raise ValueError(f"logarithm bin fails at {p}")
        k = e * DEGREE + j
        lo += LN_LOW * k
        hi += LN_HIGH * (k + 1)
        count += 1
        prev = p
        if p >= start + CHUNK_WIDTH or p > GOAL:
            chunks.append((start, p, count, lo, hi))
            start = p
            count = 0
        if p > GOAL:
            print(f"Checked {sum(row[2] for row in chunks)} rows in {len(chunks)} chunks through {p}.")
            print(f"Worst upper ratio {worst_upper}. Worst lower ratio {worst_lower}.")
            return chunks
    raise ValueError("the sieve ended before the prime following the goal")


def write_lean(chunks):
    directory = Path(__file__).resolve().parent / "OppermannP2/Analytic/ButheCertificate"
    directory.mkdir(exist_ok=True)
    parent = "OppermannP2.Analytic"
    namespace = "OppermannP2.ExplicitChebyshevButhe"
    for begin in range(0, len(chunks), CHUNKS_PER_FILE):
        block = begin // CHUNKS_PER_FILE + 1
        imported = (
            f"import {parent}.ExplicitChebyshevButheChunkPilot\n"
            f"import {parent}.ExplicitChebyshevButheMasks"
            if block == 1 else f"import {parent}.ButheCertificate.Block{block - 1:03}"
        )
        lines = [
            imported, "", f"namespace {namespace}", "",
            "set_option Elab.async false",
            "set_option maxHeartbeats 0",
            "set_option maxRecDepth 65536",
            "set_option exponentiation.threshold 200000",
            "",
        ]
        for offset, row in enumerate(chunks[begin:begin + CHUNKS_PER_FILE], start=begin + 1):
            fields = " ".join(map(str, row))
            lines.append(f"checkedButheChunk through_{offset:03} after through_{offset - 1:03} {fields}")
        lines.extend(["", f"end {namespace}", ""])
        (directory / f"Block{block:03}.lean").write_text("\n".join(lines), encoding="utf-8")


if __name__ == "__main__":
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("--write-lean", action="store_true", help="regenerate the Lean block files")
    options = parser.parse_args()
    chunks = checked_chunks()
    if options.write_lean:
        write_lean(chunks)
