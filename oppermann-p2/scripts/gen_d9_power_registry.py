#!/usr/bin/env python3
"""Extract shared directed-power words from a coarse D9 band."""

import argparse
from collections import Counter
from pathlib import Path
import re

from gen_terminal_1837_spatial import exponents

ROOT = Path(__file__).resolve().parents[1]
ANALYTIC = ROOT / "OppermannP2" / "Analytic"


def powers(height):
    levels_source = (ANALYTIC / f"D9CoarseLevels{height}.lean").read_text()
    anchor, cutoff, _ = map(int, re.search(r"def anchor : Anchor := ⟨(\d+),(\d+),(\d+)⟩", levels_source).groups())
    levels = list(map(int, re.search(r"levelsData.*?#\[([^\]]+)\]", levels_source).group(1).split(",")))
    data = ROOT / "data" / f"d9-coarse-{height}.methods.tsv"
    positions = Counter()
    for line in data.read_text().splitlines():
        i, mode, choice, x, y, z, length, lag = map(int, line.split())
        level = levels[i-cutoff//4]
        skip = min((level+3)//4-2, max(0, (anchor-1)//2+1-(i+22)))
        r = skip+positions[i]
        positions[i] += 1
        if mode == 0:
            exponent = 8*(i+r)-4*anchor
            yield exponent, 8, choice
            yield exponent, 4, x
            continue
        p, t = (i, r) if mode in (2, 4) else (r, i)
        shift = choice if mode in (3, 4) else p
        u, v, w = exponents(4*anchor, p, t, shift)
        yield u, 8, x
        yield v, 32, y
        yield w, 32, z
        yield shift-p, 1, length
        if mode == 4:
            yield -shift, 8, lag


def lean_source(height, registry):
    ordered = sorted(registry.items())
    words = ",\n  ".join(f"⟨{m},{w}⟩" for m, w in ordered)
    lower = ordered[0][0]
    bits = max(1, (len(ordered)-1).bit_length())
    chunk_size = 32
    indices = [0] * (1 + (ordered[-1][0]-lower)//chunk_size)
    for k, (m, _) in enumerate(ordered):
        chunk, offset = divmod(m-lower, chunk_size)
        indices[chunk] |= k << (bits*offset)
    packed = ",\n  ".join(map(hex, indices))
    return f"""import OppermannP2.Analytic.BrunPowerRegistry

namespace OppermannP2.BrunBudget.Registry{height}

set_option Elab.async false
set_option maxRecDepth 50000
set_option maxHeartbeats 0
set_option exponentiation.threshold 50000

def entries : Array PowerEntry := #[
  {words}]

private def indexWords : Array ℕ := #[
  {packed}]

def lookup (m : ℤ) : ℕ :=
  if m < {lower} then entries.size else
    let i := (m-({lower}:ℤ)).toNat
    let word := indexWords[i/{chunk_size}]?.getD 0
    (word >>> ({bits}*(i%{chunk_size}))) % 2^{bits}

theorem checked : checkPowerRegistry entries=true := by decide +kernel

#print axioms checked

end OppermannP2.BrunBudget.Registry{height}
"""


def packed_source(name, registry, sequential=False):
    ordered = sorted(registry.items())
    lower = ordered[0][0]
    key_bits = max(1,(ordered[-1][0]-lower).bit_length())
    word_bits = max(1,max(w.bit_length() for _,w in ordered))
    keys = sum((m-lower) << (key_bits*i) for i,(m,_) in enumerate(ordered))
    words = sum(w << (word_bits*i) for i,(_,w) in enumerate(ordered))
    checker = "D9PackedPowerSequential" if sequential else "D9PackedPowers"
    if sequential:
        count = len(ordered)
        proofs = f"""private theorem verified{count} : bank.checkSlice entries 0 {count}=true :=
  (PackedPowers.checkSliceSequential_eq bank entries 0 {count}).symm.trans
    (show bank.checkSliceSequential entries 0 {count}=true from checkedPowerSlice%)"""
    else:
        chunks = []
        for start in range(0,len(ordered),32):
            count = min(32,len(ordered)-start)
            chunks.append(f"private theorem slice{start} : bank.checkSlice entries {start} {count}=true := by decide +kernel")
            joined = f"PackedPowers.joinChecks verified{start} slice{start}" if start else "slice0"
            chunks.append(f"private theorem verified{start+count} : bank.checkSlice entries 0 {start+count}=true := {joined}")
        proofs = "\n\n".join(chunks)
    return f"""import OppermannP2.Analytic.{checker}
import OppermannP2.Analytic.BrunPowerRegistry{name}

namespace OppermannP2.BrunBudget.Registry{name}

open D9CoarseProfile

set_option maxRecDepth 50000
set_option maxHeartbeats 0
set_option Elab.async false

private def bank : PackedPowers := ⟨{len(ordered)},{lower},{key_bits},{word_bits},{hex(keys)},{hex(words)}⟩

{proofs}

private theorem same : bank.asArray=entries :=
  PackedPowers.asArray_eq_of_check (by decide +kernel) verified{len(ordered)}

def packedPrice (exponent : ℤ) : ℕ := bank.word lookup exponent

theorem packedPrice_eq (exponent : ℤ) : packedPrice exponent=registryWord entries lookup exponent :=
  PackedPowers.word_eq same lookup exponent

#print axioms packedPrice_eq

end OppermannP2.BrunBudget.Registry{name}
"""


def registry_for_height(height):
    requests = Counter(powers(height))
    registry = {}
    for m, d, w in requests:
        exponent = m*(32//d)
        registry[exponent] = min(w, registry.get(exponent, w))
    return requests, registry


def registry_for_heights(heights):
    requests = Counter()
    registry = {}
    for height in heights:
        local_requests, local_registry = registry_for_height(height)
        requests.update(local_requests)
        for exponent, word in local_registry.items():
            registry[exponent] = min(word, registry.get(exponent, word))
    return requests, registry


def main():
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("height", type=int, nargs="+")
    parser.add_argument("--name", help="Lean namespace suffix for the shared bank")
    parser.add_argument("--out", type=Path)
    parser.add_argument("--packed-out", type=Path,help="emit the equivalent packed representation")
    args = parser.parse_args()
    name = args.name or (str(args.height[0]) if len(args.height)==1 else None)
    if (args.out or args.packed_out) and (name is None or re.fullmatch(r"[0-9][A-Za-z0-9_]*", name) is None):
        parser.error("supply a Lean namespace suffix with --name when combining heights")
    requests, registry = registry_for_heights(args.height)
    print(f"{sum(requests.values())} requests, {len(requests)} exact keys, {len(registry)} normalized exponents")
    if args.out:
        args.out.write_text(lean_source(name, registry))
    if args.packed_out:
        args.packed_out.write_text(packed_source(name,registry))


if __name__ == "__main__":
    main()
