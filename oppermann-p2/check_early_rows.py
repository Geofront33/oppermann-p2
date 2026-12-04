"""Replay the early A10 model rows using the score-1792 Legendre checkpoint.

The checkpoint is proof-sources/lean/dyadic-data/scored-starts/1792.bin
inside legendre-p2-journal/proof-sources.tar.gz. It contains lower-side
and upper-side deviation bounds after completing block 1792, each as
28,252 little-endian unsigned 64-bit integers in units of 2**-48. The
recorded SHA-256 identifies the exact input. The argument uses monotonicity
of the deviation bounds under adjoining primes to use this later state for
earlier cutoffs. It does not regenerate the sieving recurrence.

All score ranges are rounded down at both endpoints, with both endpoints
included. The reciprocal bin masses, the marked weight, and all losses
are rounded up. The gain is rounded down. These are the same operations
as in the Legendre source's build_scored_slabs.cpp and its bin design.
"""

import argparse
import hashlib
from pathlib import Path
import struct
import tarfile


CHECKPOINT_MEMBER = "proof-sources/lean/dyadic-data/scored-starts/1792.bin"
CHECKPOINT_HASH = "d1d73f4ff57729531496bb497e70d411357124a5e418467203bea4ce22d841b7"
DEFAULT_CHECKPOINT = Path(__file__).with_name("data") / "1792.bin"
LEVEL_COUNT = 28_252
SCALE = 2**48
BINS_PER_SEGMENT = 512
SCORE_DENOMINATOR = 3_813_500 * BINS_PER_SEGMENT
G = 11 * SCORE_DENOMINATOR // 20
U = 31 * SCORE_DENOMINATOR // 250
BETA = 14 * SCORE_DENOMINATOR // 29
B_NUMERATOR = 263
V = 125 * SCORE_DENOMINATOR // B_NUMERATOR
TAU = 2 * BETA - G
EXPECTED_NUMERATORS = {
    1782: 1_704_298_485_467,
    1783: 1_845_922_382_077,
    1784: 1_984_031_922_172,
    1785: 2_122_356_277_116,
    1786: 2_262_937_196_575,
    1787: 2_400_595_736_232,
}


def ceil_div(numerator, denominator):
    return (numerator + denominator - 1) // denominator


def read_checkpoint(path):
    if tarfile.is_tarfile(path):
        with tarfile.open(path) as archive:
            entry = archive.extractfile(CHECKPOINT_MEMBER)
            if entry is None:
                raise ValueError("Checkpoint member has no data")
            with entry:
                data = entry.read()
    else:
        data = path.read_bytes()
    if hashlib.sha256(data).hexdigest() != CHECKPOINT_HASH:
        raise ValueError("SHA-256 mismatch for the score-1792 checkpoint")
    if len(data) != 2 * LEVEL_COUNT * 8:
        raise ValueError("Unexpected length for the score-1792 checkpoint")

    words = struct.unpack(f"<{2 * LEVEL_COUNT}Q", data)
    return words[:LEVEL_COUNT], words[LEVEL_COUNT:]


def marked_bins():
    for start, stop in ((U, TAU), (TAU, V)):
        step = (stop - start) // BINS_PER_SEGMENT
        for left in range(start, stop, step):
            right = left + step
            log_floor = 2500 * left // SCORE_DENOMINATOR
            mass = ceil_div(SCALE * step, left) + ceil_div(5 * SCALE, log_floor**3)
            weight = SCALE - (SCALE * B_NUMERATOR * left) // (125 * SCORE_DENOMINATOR)
            yield min(G - right, 2 * (BETA - right)), min(
                G - left, 2 * (BETA - left)
            ), ceil_div(weight * mass, SCALE)


def row_numerator(score, lower_side, upper_side, bins):
    def deviation_bound(side, left_score, right_score):
        first = (score - 1) * left_score // U
        last = score * right_score // U
        if not 0 <= first <= last < LEVEL_COUNT:
            raise ArithmeticError(f"Invalid score range at row {score}")
        return max(side[first : last + 1])

    base = deviation_bound(lower_side, G, G)
    gain = (SCALE - base) * (375 - B_NUMERATOR) // 125
    loss = sum(
        ceil_div(mass * (SCALE + deviation_bound(upper_side, left, right)), SCALE)
        for left, right, mass in bins
    )
    return gain - loss


def main():
    parser = argparse.ArgumentParser(description=__doc__.splitlines()[0])
    parser.add_argument(
        "source",
        nargs="?",
        type=Path,
        default=DEFAULT_CHECKPOINT,
        help="extracted checkpoint or original Legendre source archive",
    )
    args = parser.parse_args()
    lower_side, upper_side = read_checkpoint(args.source)
    bins = tuple(marked_bins())
    for score, expected in EXPECTED_NUMERATORS.items():
        actual = row_numerator(score, lower_side, upper_side, bins)
        if actual != expected:
            raise ArithmeticError(f"c={score}: expected {expected}, got {actual}")
        print(f"c={score}: {actual}/{SCALE}")


if __name__ == "__main__":
    main()
