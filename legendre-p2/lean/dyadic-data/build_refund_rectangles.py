"""Rebuild the lower-bound refund witnesses from the shared physical sieve.

From the Lean directory, export the native proposals with
    lake env lean --run dyadic-data/export_refund_lanes.lean /tmp/refund-lanes.bin
and then run
    python3 dyadic-data/build_refund_rectangles.py /tmp/refund-lanes.bin OUT.bin

NumPy ranks candidate rectangles. The selected fees are recalculated with
Python integers. DyadicAllRefunds checks the resulting data in the Lean kernel.
"""

import argparse
from pathlib import Path
from struct import pack

import numpy as np


SCALE = 2**43
WIDTH = 7689
FIRST = 212
LAST = 386
GRIDS = [(32, 128), (16, 64), (8, 32), (4, 16), (2, 8), (1, 4), (1, 2), (1, 1)]


def rows(path):
    return [list(map(int, line.split())) for line in path.read_text().splitlines()]


def ceil_div(x, y):
    return (x + y - 1) // y


def lower_mass(v):
    if v <= FIRST:
        return 0
    x = v - 1
    log_floor = 69 * x // 400
    return max(0, SCALE // x - ceil_div(SCALE, 2 * x**2) - ceil_div(650 * SCALE, log_floor**5))


def choose(lanes, masses, a, b, z, y, needed, first_step, second_step):
    offset = 2 * (3820 - a)
    cap = (WIDTH - offset - 1) // 4
    right = np.arange(z + first_step, min(z + 100, LAST) + 1, first_step)[:, None]
    if not len(right):
        return 0, []

    columns = np.arange(ceil_div(cap - 2 * int(right[0, 0]), second_step) + 1)[None, :]
    diagonal = columns == 0
    qlo = np.where(diagonal, right - first_step, right + second_step * (columns - 1))
    qhi = np.maximum(0, np.minimum(np.where(diagonal, right, right + second_step * columns), cap - right))
    mass_p = masses[right] - masses[right - first_step]
    mass_q = np.maximum(0, masses[qhi] - masses[qlo]) - diagonal
    error = lanes[right - FIRST, offset + 4 * (right + qhi)]
    denominator = z * 36**4
    weights = np.maximum(0, b - y - right - qhi)

    approx = (np.maximum(0., SCALE - error.astype(float)) * mass_p.astype(float) *
              mass_q.astype(float) * denominator * weights /
              ((SCALE**2) * (right.astype(float) * (36**4 + 65)) * y * np.where(diagonal, 2., 1.)))
    candidate = approx.astype(np.int64).ravel()
    by_fee = candidate.argsort()[::-1]
    prefix = candidate[by_fee].cumsum()
    take = min(np.searchsorted(prefix, needed, side="left") + 1, np.count_nonzero(candidate > 0))

    rects = []
    gain = 0
    for i, j in zip(*np.unravel_index(by_fee[:take], approx.shape)):
        p = int(right[i, 0])
        q = int(qhi[i, j])
        numerator = (int(mass_p[i, 0]) * int(mass_q[i, j]) * max(0, SCALE - int(error[i, j])) *
                     denominator * max(0, b - y - p - q))
        fee = numerator // (SCALE**2 * p * (36**4 + 65) * y * (2 if j == 0 else 1))
        if fee:
            gain += fee
            rects.append((p - first_step, p, int(qlo[i, j]), q))
    return gain, sorted(rects)


def main():
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("lanes", type=Path)
    parser.add_argument("output", type=Path)
    args = parser.parse_args()
    directory = Path(__file__).resolve().parent
    heights = rows(directory / "window3820.rows")
    charges = {row[0]: row[-2] for row in rows(directory / "front-totals.rows")}
    lanes = np.memmap(args.lanes, dtype="<u8", mode="r", shape=(LAST - FIRST + 1, WIDTH))
    masses = np.cumsum(np.array([lower_mass(i) for i in range(2501)], dtype=np.int64))
    result = bytearray()
    for a, b, z, y, base, tail in heights:
        coefficient = SCALE * (3 * y - b) // y
        penalty = ceil_div(6 * ceil_div(SCALE * 124 * z, 400), SCALE)
        needed = 1 - (base * coefficient // SCALE - tail - charges[a] - penalty)
        fee, rects = 0, []
        if needed > 0:
            for dp, dq in GRIDS:
                fee, rects = choose(lanes, masses, a, b, z, y, needed, dp, dq)
                if fee >= needed:
                    break
            if fee < needed:
                raise ValueError(f"height {a} needs {needed}, largest tested fee is {fee}")
        result.extend(pack("<HQ", len(rects), fee))
        for p0, p1, q0, q1 in rects:
            result.extend(pack("<Q", p0 | (p1 << 11) | (q0 << 22) | (q1 << 33)))
    args.output.write_bytes(result)


if __name__ == "__main__":
    main()
