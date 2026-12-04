#!/usr/bin/env python3
"""Propose and kernel-check zero brackets through the chosen Turing anchor.

Run from the Oppermann project with a built checkout of the pinned Zeta project.
The Zeta checkout's ordinate file supplies candidates. Lean checks each sign
and bracket and derives completeness from the checked Gram-point count.
"""

import argparse
from dataclasses import dataclass
import os
from pathlib import Path
import subprocess
import time

import numpy as np

from scout_buthe_first_cell import hardy_rs1, rs_radius_profile


SCALE = 1_000_000
PROJECT = Path(__file__).resolve().parents[1]


@dataclass(frozen=True)
class Prefix:
    anchor: int
    first: int
    last: int
    start: str
    cutoff: str

    @property
    def module(self):
        return f"OppermannP2.Analytic.ButheZero{self.anchor}"

    @property
    def namespace(self):
        return f"OppermannP2.ButheTransfer.Gram{self.anchor}.Replay"

    @property
    def module_dir(self):
        return Path(*self.module.split("."))


PREFIXES = {
    22003: Prefix(22003, 10357, 25079, "10181.405", "22003.70687"),
    40000: Prefix(40000, 25080, 49422, "22003.70687", "40019.61178"),
}


@dataclass(frozen=True)
class Interval:
    number: int
    low: int
    high: int

    def lean(self):
        return f"⟨{self.low}, {SCALE}, {self.high}, {SCALE}⟩"


@dataclass(frozen=True)
class Batch:
    name: str
    first: Interval
    last: Interval

    @property
    def size(self):
        return self.last.number - self.first.number + 1


def candidates(stock, prefix):
    ordinates = np.loadtxt(stock, max_rows=prefix.last + 1, usecols=1)
    numbers = np.arange(prefix.first, prefix.last + 1)
    center = ordinates[numbers - 1]
    radii, failures = rs_radius_profile(ordinates, center[0])
    left = np.floor((center - radii[numbers - 1]) * SCALE).astype(np.int64)
    right = np.ceil((center + radii[numbers - 1]) * SCALE).astype(np.int64)
    lower, lower_error = hardy_rs1(left / SCALE)
    upper, upper_error = hardy_rs1(right / SCALE)
    if (np.any(failures[numbers - 1]) or np.any(lower * upper >= 0)
            or np.any(abs(lower) <= 1.1 * lower_error)
            or np.any(abs(upper) <= 1.1 * upper_error)):
        raise ValueError("a proposed bracket needs refinement")
    if np.any(left[1:] <= right[:-1]):
        raise ValueError("overlapping proposed brackets")
    if not (round(float(prefix.start) * SCALE) <= left[0]
            and right[-1] <= round(float(prefix.cutoff) * SCALE)):
        raise ValueError("candidate endpoint outside the count range")
    return [Interval(int(i), int(a), int(b)) for i, a, b in zip(numbers, left, right)]


def decimal(word):
    return f"{word // SCALE}.{word % SCALE:06d}"


def write(path, content):
    path.parent.mkdir(parents=True, exist_ok=True)
    if not path.exists() or path.read_text() != content:
        path.write_text(content)


def wrap(prefix, name, imports, body):
    use = "\n".join(f"import {module}" for module in imports)
    return f"""{use}

namespace {prefix.namespace}.{name}

set_option maxRecDepth 60000
set_option maxHeartbeats 0

{body}
end {prefix.namespace}.{name}
"""


def leaf(prefix, rows, index):
    batch = Batch(f"Block{index:04}", rows[0], rows[-1])
    data = Path(f"data/buthe-zero-{prefix.anchor}") / f"{batch.name}.csv"
    write(PROJECT / data, "".join(
        f"{row.number}, {decimal(row.low)}, {decimal(row.high)}\n" for row in rows
    ))
    body = f"""def labels : List RationalZeroBracket :=
  rs_rational_brackets% {batch.first.number} "{data}"

theorem certified : RationalZeroBatch labels := by
  verify_rs_rational_brackets {batch.first.number} "{data}"

theorem first_eq : labels.head? = some {batch.first.lean()} := rfl

theorem last_eq : labels.getLast? = some {batch.last.lean()} := rfl

theorem size_eq : labels.length = {batch.size} := by decide +kernel
"""
    source = wrap(prefix, batch.name, ["OppermannP2.Analytic.ButheRationalZeroBatch"], body)
    return batch, source


def append(prefix, left, right, level, index):
    batch = Batch(f"Join{level:02}_{index:04}", left.first, right.last)
    body = f"""def labels : List RationalZeroBracket := {left.name}.labels ++ {right.name}.labels

theorem certified : RationalZeroBatch labels :=
  {left.name}.certified.append {right.name}.certified {left.name}.last_eq {right.name}.first_eq
    (by norm_num [RationalZeroBracket.endpoints, Enclosure.sfrac])

theorem first_eq : labels.head? = some {batch.first.lean()} := by
  simp [labels, List.head?_append, {left.name}.first_eq]

theorem last_eq : labels.getLast? = some {batch.last.lean()} := by
  simp [labels, List.getLast?_append, {right.name}.last_eq]

theorem size_eq : labels.length = {batch.size} := by
  rw [labels, List.length_append, {left.name}.size_eq, {right.name}.size_eq]
"""
    source = wrap(prefix, batch.name, [f"{prefix.module}.{part.name}" for part in (left, right)], body)
    return batch, source


def complete(prefix, batch):
    body = f"""open Zeta.Certificates Complex

set_option exponentiation.threshold 12000

private theorem firstBracket :
    {batch.name}.certified.bundle.intervals.head?.map (·.fst) =
      some (Enclosure.sfrac false {batch.first.low} {SCALE}) :=
  {batch.name}.certified.first_endpoint {batch.name}.first_eq

private theorem bracketCount : {batch.name}.certified.bundle.intervals.length = {batch.size} :=
  {batch.name}.certified.length.trans {batch.name}.size_eq

private theorem height : {batch.name}.certified.bundle.height ≤ {prefix.cutoff} := by
  apply CertifiedZeroIntervals.height_le_of_getLast?_snd _
    ({batch.name}.certified.last_endpoint {batch.name}.last_eq)
  norm_num [RationalZeroBracket.endpoints, Enclosure.sfrac]

private theorem startGap : ({prefix.start} : ℝ) ≤ Enclosure.sfrac false {batch.first.low} {SCALE} := by
  norm_num [Enclosure.sfrac]
"""
    imports = ["OppermannP2.Analytic.ButheCertifiedXiSet", f"{prefix.module}.{batch.name}"]
    if prefix.anchor == 22003:
        body += """

noncomputable def certificate : CertifiedZeroCount :=
  prefixFromTail _ firstBracket startGap bracketCount height

theorem positive_count : riemannZeta.N 22003.70687 = 25079 :=
  count_at_cutoff_from_tail _ firstBracket startGap bracketCount height

theorem certificate_height : certificate.height ≤ 22003.70687 :=
  prefixFromTail_height _ firstBracket startGap bracketCount height
"""
    else:
        imports += ["OppermannP2.Analytic.ButhePrefix40000", "OppermannP2.Analytic.ButheZero22003.Complete"]
        body += f"""

private noncomputable abbrev short := Gram22003.Replay.Complete.certificate

private theorem shortCount : short.intervals.length = 25079 := short.count.symm

noncomputable def certificate : CertifiedZeroCount :=
  extend22003 short.toCertifiedZeroIntervals _ shortCount Gram22003.Replay.Complete.certificate_height
    firstBracket startGap bracketCount height

theorem certificate_height : certificate.height ≤ {prefix.cutoff} :=
  extend22003_height short.toCertifiedZeroIntervals _ shortCount Gram22003.Replay.Complete.certificate_height
    firstBracket startGap bracketCount height

theorem positive_count : riemannZeta.N {prefix.cutoff} = {prefix.last} := by
  have exactAt := riemannZeta.N_gramPoint_eq certificate
  have length : certificate.intervals.length = {prefix.last} := certificate.count.symm
  change riemannZeta.N (gramPoint 49421) = (certificate.intervals.length : ℝ) at exactAt
  rw [length] at exactAt
  have upper := (riemannZeta.N_mono anchor_bracket.1.le).trans exactAt.le
  have lower := riemannZeta.le_N_of_zeros (T:={prefix.cutoff}) certificate.zeros (fun z hz =>
    let ⟨ordinate,zero⟩ := certificate.zeros_spec z hz
    ⟨⟨ordinate.1,ordinate.2.trans_le certificate_height⟩,zero⟩) certificate.zeros_nodup
  rw [certificate.zeros_length,length] at lower
  exact le_antisymm upper lower
"""
    body += f"""

noncomputable def zeros : Finset CubicXiZeros := certifiedXi certificate

theorem mem_zeros (z : CubicXiZeros) : z ∈ zeros ↔ |(z : ℂ).im| ≤ {prefix.cutoff} :=
  mem_certifiedXi certificate certificate_height anchor_bracket.1 z

theorem zeros_card : zeros.card = {2 * prefix.last} := by
  have length := certificate.count.symm
  change certificate.intervals.length = {prefix.last} at length
  rw [zeros, certifiedXi_card, length]

theorem zeros_simple {{z : CubicXiZeros}} (mem : z ∈ zeros) :
    analyticOrderNatAt Complex.riemannXi z = 1 :=
  certifiedXi_simple mem

theorem completeXi :
    ∃ s : Finset CubicXiZeros,
      ∀ z : CubicXiZeros, |(z : ℂ).im| ≤ {prefix.cutoff} → z ∈ s :=
  ⟨zeros, fun z => (mem_zeros z).2⟩

#print axioms positive_count
#print axioms mem_zeros
#print axioms zeros_card
#print axioms zeros_simple
"""
    return wrap(prefix, "Complete", imports, body)


def main():
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("zeta_project", type=Path)
    parser.add_argument("--anchor", choices=PREFIXES, type=int, default=22003)
    parser.add_argument("--memory", type=int, default=8192)
    parser.add_argument("--batch-size", type=int, default=200)
    parser.add_argument("--through-block", type=int)
    args = parser.parse_args()
    if args.batch_size < 1 or args.memory < 1:
        parser.error("memory and batch size must be positive")
    zeta = args.zeta_project.resolve()
    prefix = PREFIXES[args.anchor]
    local = PROJECT / ".lake/build/lib/lean"
    lean_path = subprocess.check_output(["lake", "env", "printenv", "LEAN_PATH"], cwd=zeta, text=True).strip()
    env = os.environ.copy()
    env["LEAN_NUM_THREADS"] = "1"
    env["LEAN_PATH"] = os.pathsep.join(filter(None, (lean_path, str(local), env.get("LEAN_PATH"))))
    rows = candidates(zeta / "data/lmfdb_zeta.txt", prefix)

    def build(name, text, inputs=()):
        path = prefix.module_dir / f"{name}.lean"
        write(PROJECT / path, text)
        output = local / path.with_suffix(".olean")
        output.parent.mkdir(parents=True, exist_ok=True)
        deps = [PROJECT / path, *(local / prefix.module_dir / f"{other}.olean" for other in inputs)]
        if output.exists() and output.stat().st_mtime >= max(dep.stat().st_mtime for dep in deps):
            print(f"Using checked {name}", flush=True)
            return
        start = time.monotonic()
        subprocess.run(["lean", "-j1", f"-M{args.memory}", "-o", str(output), str(path)],
                       cwd=PROJECT, check=True, env=env)
        print(f"Checked {name} in {time.monotonic() - start:.2f}s", flush=True)

    batches = []
    for i, start in enumerate(range(0, len(rows), args.batch_size)):
        if args.through_block is not None and i > args.through_block:
            return
        batch, source = leaf(prefix, rows[start:start + args.batch_size], i)
        build(batch.name, source)
        batches.append(batch)
    level = 0
    while len(batches) > 1:
        joined = []
        for i in range(0, len(batches), 2):
            if i + 1 == len(batches):
                joined.append(batches[i])
                continue
            left, right = batches[i:i + 2]
            batch, source = append(prefix, left, right, level, i // 2)
            build(batch.name, source, (left.name, right.name))
            joined.append(batch)
        batches = joined
        level += 1
    final = batches[0]
    build("Complete", complete(prefix, final), (final.name,))


if __name__ == "__main__":
    main()
