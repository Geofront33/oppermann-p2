#!/usr/bin/env python3
"""Check the ordinary 128-stage prefix leading to archived SpacedSix stage zero."""

import argparse
from array import array
import gzip
from hashlib import sha256
from pathlib import Path

from check_spaced_recurrence import (
    Frame,
    LENGTH,
    Q,
    SEED_STAGE,
    TOP,
    decode,
    parse_groups,
    read_manifest,
)


HERE = Path(__file__).resolve().parent
START_SCORE = 1664
MIN_PRIME = 8192
MAX_PRIME = 16384
CHECKPOINT = 8
STARTER_HASH = "5b5528edf3a38e1fdf4466897faa95bfca5272df54bc58b6049c149886119889"


def bucket_primes():
    """Enumerate and bucket the primes by 128-bit log score using only integers."""
    sieve = bytearray(b"\x01") * MAX_PRIME
    sieve[:2] = b"\0\0"
    candidate = 2
    while candidate * candidate < MAX_PRIME:
        if sieve[candidate]:
            for multiple in range(candidate * candidate, MAX_PRIME, candidate):
                sieve[multiple] = 0
        candidate += 1

    buckets = [[] for _ in range(SEED_STAGE)]
    for prime in range(MIN_PRIME, MAX_PRIME):
        if sieve[prime]:
            power = prime**128
            exponent = (power - 1).bit_length()
            buckets[exponent - START_SCORE - 1].append(prime)
    return buckets


def verify_coefficients(groups):
    primes_seen = 0
    words_checked = 0
    for group, primes in zip(groups, bucket_primes()):
        if group.size != len(primes):
            raise ValueError(f"Coefficient group {group.score} has wrong prime count")
        primes_seen += len(primes)
        # The coefficient of t^j in the integer polynomial product(p+t)
        # is the j-th elementary symmetric reciprocal sum times product(p).
        numerators = [1]
        for prime in primes:
            numerators = [
                prime * (numerators[j] if j < len(numerators) else 0)
                + (numerators[j - 1] if j else 0)
                for j in range(len(numerators) + 1)
            ]
        denominator = numerators[0]
        for order, (lo, hi) in enumerate(group.coefficients):
            target = Q * numerators[order]
            if not lo * denominator <= target <= hi * denominator:
                raise ValueError(f"Coefficient order {order} at score {group.score} does not enclose primes")
            words_checked += 2
    return primes_seen, words_checked


def hard_columns(raw):
    if len(raw) != 16 * LENGTH:
        raise ValueError(f"Unexpected size {len(raw)} for a packed ordinary checkpoint")
    entries = decode(raw, "q", 8)
    if any(entry < 0 for entry in entries):
        raise ValueError("Packed ordinary checkpoint uses unsigned column magnitudes")
    return entries[:LENGTH], array("q", (-entry for entry in entries[LENGTH:]))


def transition(upper, negative, group):
    """Apply the signed prefix minima in the finite ordinary recurrence."""
    if not group.size:
        return upper, negative
    result_upper = array("q", [0]) * LENGTH
    result_negative = array("q", [0]) * LENGTH
    score, size = group.score, group.size
    for s in range(LENGTH):
        running_upper, running_negative = upper[s], negative[s]
        candidate_upper, candidate_negative = running_upper, 0
        terms = min(size, (TOP - s) // score)
        for order in range(1, terms + 1):
            child = s + order * score
            if order % 2:
                running_upper += group.term(negative[child], order)
                running_negative += group.term(upper[child], order)
                candidate_negative = min(candidate_negative, running_negative)
                if order == size:
                    candidate_upper = min(candidate_upper, running_upper)
            else:
                running_upper += group.term(upper[child], order)
                running_negative += group.term(negative[child], order)
                candidate_upper = min(candidate_upper, running_upper)
                if order == size:
                    candidate_negative = min(candidate_negative, running_negative)
        result_upper[s] = candidate_upper
        result_negative[s] = candidate_negative
    return result_upper, result_negative


def checkpoint_bytes(input_root, manifest, stage):
    path = input_root / "shared-hard" / f"{stage}.hard"
    digest = manifest.get(f"generated/spaced-inputs/shared-hard/{stage}.hard")
    raw = path.read_bytes()
    if sha256(raw).hexdigest() != digest:
        raise ValueError(f"Missing or incorrect checksum for {path}")
    return raw


def assert_equal(computed, expected, context):
    for label, got, want in zip(("upper", "negative"), computed, expected):
        if got != want:
            address = next(i for i in range(LENGTH) if got[i] != want[i])
            raise ValueError(f"{context}: {label} word at {address}: {got[address]} != {want[address]}")


def main():
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("input_root", type=Path, help="extracted generated/spaced-inputs directory")
    parser.add_argument("--groups", type=Path, default=HERE / "spaced-group-candidates.tsv")
    parser.add_argument("--starter", type=Path, default=HERE / "spaced-wheel-1664.bin.gz")
    parser.add_argument("--manifest", type=Path, help="spaced-assets.sha256 from the pinned Lean tree")
    parser.add_argument("--from-checkpoint", type=int, default=0)
    parser.add_argument("--through", type=int, default=SEED_STAGE)
    args = parser.parse_args()
    if not (0 <= args.from_checkpoint < args.through <= SEED_STAGE
            and args.from_checkpoint % CHECKPOINT == args.through % CHECKPOINT == 0):
        parser.error("require increasing checkpoint stages from 0 to 128 in multiples of 8")
    root = args.input_root.resolve()
    manifest_path = args.manifest or root.parents[1] / "spaced-assets.sha256"
    lines = manifest_path.read_text(encoding="utf-8").splitlines()
    asset_hashes = {line.split(maxsplit=1)[1]: line.split(maxsplit=1)[0] for line in lines}
    groups = parse_groups(args.groups)[:SEED_STAGE]
    prime_count, bound_count = verify_coefficients(groups)
    print(f"Verified {bound_count} coefficient bounds from {prime_count} primes in 128 buckets.")

    if args.from_checkpoint:
        raw = checkpoint_bytes(root, asset_hashes, args.from_checkpoint)
    else:
        raw = (gzip.decompress(args.starter.read_bytes()) if args.starter.suffix == ".gz"
               else args.starter.read_bytes())
        if sha256(raw).hexdigest() != STARTER_HASH:
            raise ValueError(f"Unexpected checksum for {args.starter}")
    state = hard_columns(raw)
    for stage in range(args.from_checkpoint + 1, args.through + 1):
        state = transition(*state, groups[stage - 1])
        if stage % CHECKPOINT == 0:
            expected = hard_columns(checkpoint_bytes(root, asset_hashes, stage))
            assert_equal(state, expected, f"check point {stage}")
    if args.through == SEED_STAGE:
        stage_zero = Frame(root / "spacing6", 0, read_manifest(manifest_path))
        assert_equal(state, (stage_zero.upper, stage_zero.negative), "SpacedSix stage zero")
        print("Final ordinary words match the SpacedSix stage-zero frame.")
    print(f"Replayed ordinary stages {args.from_checkpoint + 1}–{args.through}.")


if __name__ == "__main__":
    main()
