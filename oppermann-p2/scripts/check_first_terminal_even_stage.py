#!/usr/bin/env python3
"""Kernel-check a proposed two-score checkpoint, one address page at a time."""

import argparse
import hashlib
import os
from pathlib import Path
import subprocess
from time import monotonic


PROJECT = Path(__file__).resolve().parents[1]
WORDS_PER_PAGE = 128
PAGE_COUNT = 133
BYTES_PER_ADDRESS = 80
NAMESPACE = "TerminalEvenReplay"


def literal_cache(blocks):
    if len(blocks) == 1:
        return "(.packed 0x" + blocks[0][::-1].hex() + ")"
    split = len(blocks) // 2
    return (f"(.branch {split * WORDS_PER_PAGE}\n"
            f"  {literal_cache(blocks[:split])}\n"
            f"  {literal_cache(blocks[split:])})")


def block_source(name, start, count, children=(), stage=1):
    cache = "Cache" if stage == 1 else "SecondCache"
    expected, stored, level = ("firstExpected", "saved", 1602) if stage == 1 else ("nextExpected", "nextSaved", 1604)
    imports = "\n".join(f"import {NAMESPACE}.{child}" for child in (children or (cache,)))
    imports += "\nimport OppermannP2.HalfTerminalQuadraticStepCheck"
    lemma = name[0].lower() + name[1:]
    if children:
        arithmetic = ""
        half = count // 2
        parts = " ".join(child[0].lower() + child[1:] for child in children)
        proof = (f"exact checkStride_append_at (count:={count}) (next:={start + half}) "
                 f"(first:={half}) (second:={count - half}) rfl rfl {parts}")
    elif stage == 1:
        arithmetic = f"""private theorem numeric :
    checkFastStepWindow (TerminalWords.seed HardReplay.cachedPages.table) saved
      HardReplay.cachedPages.table true Grid.Q 0 0 9 firstGroup 2 {start} {count}=true := by
  decide +kernel

"""
        proof = "exact first_stride_of_fast_check numeric"
    else:
        arithmetic = f"""private theorem numeric :
    checkFastStepWindow before nextSaved HardReplay.cachedPages.table false Grid.Q 1602 658 8
      secondGroup 2 {start} {count}=true := by
  decide +kernel

"""
        proof = "exact second_stride_of_fast_check numeric"
    return f"""{imports}

open OppermannP2 OppermannP2.HalfTerminalQuadratic OppermannP2.HalfTerminalQuadratic.EvenPilot
open LegendreP2 LegendreP2.FiniteSieve

namespace {NAMESPACE}

set_option Elab.async false
set_option maxHeartbeats 0
set_option maxRecDepth 85000
set_option exponentiation.threshold 50000

{arithmetic}theorem {lemma} : checkStrideWindow {expected} {stored} false {level} 2
    {start} {count}=true := by
  {proof}

#print axioms {lemma}

end {NAMESPACE}
"""


def replay_env(work):
    legendre = PROJECT.parent / "legendre-p2/lean/.lake/build/lib/lean"
    default = subprocess.check_output(["lake", "env", "printenv", "LEAN_PATH"], cwd=PROJECT, text=True).strip()
    env = os.environ.copy()
    env["LEAN_PATH"] = os.pathsep.join((str(work), str(legendre), default))
    env["LEAN_NUM_THREADS"] = "1"
    return env


def checked_module(work, name, source, env, memory, redo=False, namespace=NAMESPACE):
    folder = work / namespace
    path = folder / (name + ".lean")
    output = path.with_suffix(".olean")
    log = path.with_suffix(".log")
    if not redo and output.exists() and path.exists() and path.read_text() == source:
        return
    path.write_text(source)
    pending = path.with_suffix(".pending.olean")
    with log.open("w") as stdout:
        subprocess.run(["nice", "-n", "10", "lean", "-j1", f"-M{memory}", "--root=" + str(work),
                        "-o", str(pending), str(path)], cwd=PROJECT, env=env, stdout=stdout,
                       stderr=subprocess.STDOUT, check=True)
    for generated in folder.glob(name + ".pending.olean*"):
        generated.replace(folder / generated.name.replace(".pending", "", 1))


def check_block(work, name, start, count, env, memory, stage):
    folder = work / NAMESPACE
    if (folder / (name + ".olean")).exists():
        return
    log = folder / (name + ".log")
    limits = ("memory consumption", "recursion depth", "interrupted")

    def hit_limit():
        return log.exists() and any(limit in log.read_text() for limit in limits)

    if count == 1 or not hit_limit():
        try:
            checked_module(work, name, block_source(name, start, count, stage=stage), env, memory)
            return
        except subprocess.CalledProcessError:
            if count == 1 or not hit_limit():
                raise
    half = count // 2
    children = name + "Lo", name + "Hi"
    check_block(work, children[0], start, half, env, memory, stage)
    check_block(work, children[1], start + half, count - half, env, memory, stage)
    checked_module(work, name, block_source(name, start, count, children, stage), env, memory)


def summary_source(stage):
    stem = "Page" if stage == 1 else "SecondPage"
    expected, stored, level = ("firstExpected", "saved", 1602) if stage == 1 else ("nextExpected", "nextSaved", 1604)
    suffix = "" if stage == 1 else "Second"
    imports = "\n".join(f"import {NAMESPACE}.{stem}{i}" for i in range(PAGE_COUNT))
    branches = "\n".join(
        f"  · exact checkedAtIndex{suffix} {i} {WORDS_PER_PAGE * i} rfl {stem[0].lower() + stem[1:]}{i}"
        for i in range(PAGE_COUNT)
    )
    if stage == 1:
        physical = """theorem physical {n A lo hi : ℕ} {w : ℕ→ℝ} (large : 2^60≤n) (fit : lo≤33536)
    (row : InFiniteScore lo hi n) (fresh : ∀ p ∈ bucket 1600 1602,w p=(658:ℝ)) :
    (latticeFill HardReplay.cachedPages.table saved 2 658).Sound Grid.Q n A lo 1602 false
      ((5793:ℕ).primesBelow) (bucket 1600 1602) w :=
  firstStored_sound large fit row fresh checkpoint

#print axioms physical"""
    else:
        imports += f"\nimport {NAMESPACE}.Verified"
        physical = """theorem physicalSecond {n A : ℕ} {w : ℕ→ℝ} (large : 2^60≤n)
    (row : InFiniteScore 30812 30813 n) (old : ∀ p ∈ bucket 1600 1602,w p=(658:ℝ))
    (fresh : ∀ p ∈ bucket 1602 1604,w p=(660:ℝ)) :
    (latticeFill HardReplay.cachedPages.table nextSaved 2 660).Sound Grid.Q n A 30812 1604 false
      ((5793:ℕ).primesBelow) (bucket 1600 1602 ∪ bucket 1602 1604) w :=
  secondStored_sound row (physical large (by decide) row old) old fresh checkpointSecond

#print axioms physicalSecond"""
    return f"""{imports}

open OppermannP2 OppermannP2.HalfTerminalQuadratic OppermannP2.HalfTerminalQuadratic.EvenPilot
open LegendreP2 LegendreP2.FiniteSieve
open LegendreP2.MarkBuckets (bucket)

namespace {NAMESPACE}

set_option maxHeartbeats 0
set_option maxRecDepth 85000

private theorem checkedAtIndex{suffix} (i start : ℕ) (offset : {WORDS_PER_PAGE}*i=start)
    (checked : checkStrideWindow {expected} {stored} false {level} 2 start {WORDS_PER_PAGE}=true) :
    checkStrideWindow {expected} {stored} false {level} 2 ({WORDS_PER_PAGE}*i) {WORDS_PER_PAGE}=true := by
  simpa only [offset] using checked

private theorem checkpointNat{suffix} (i : ℕ) (room : i < {PAGE_COUNT}) :
    checkStrideWindow {expected} {stored} false {level} 2 ({WORDS_PER_PAGE}*i) {WORDS_PER_PAGE}=true := by
  interval_cases i
{branches}

theorem checkpoint{suffix} (i : Fin {PAGE_COUNT}) :
    checkStrideWindow {expected} {stored} false {level} 2 ({WORDS_PER_PAGE}*i.val) {WORDS_PER_PAGE}=true :=
  checkpointNat{suffix} i.val i.isLt

#print axioms checkpoint{suffix}

{physical}

end {NAMESPACE}
"""


def main():
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("checkpoint", type=Path, help="little-endian words, in even-address order")
    parser.add_argument("work", type=Path, help="directory to retain Lean proof pages")
    parser.add_argument("--stage", type=int, choices=(1, 2), default=1)
    parser.add_argument("--start", type=int, default=0)
    parser.add_argument("--stop", type=int, default=PAGE_COUNT)
    parser.add_argument("--memory", type=int, default=8000)
    args = parser.parse_args()
    if not 0 <= args.start <= args.stop <= PAGE_COUNT:
        parser.error("invalid page range")
    data = args.checkpoint.read_bytes()
    width = WORDS_PER_PAGE * BYTES_PER_ADDRESS
    if len(data) != width * PAGE_COUNT:
        parser.error(f"checkpoint must contain exactly {width * PAGE_COUNT} bytes")
    work = args.work.resolve()
    (work / NAMESPACE).mkdir(parents=True, exist_ok=True)
    if args.stage == 2 and not (work / NAMESPACE / "Cache.olean").exists():
        parser.error("stage 2 requires the first stage cache in the same replay directory")
    manifest = work / ("checkpoint.sha256" if args.stage == 1 else "checkpoint-second.sha256")
    digest = hashlib.sha256(data).hexdigest()
    if manifest.exists() and manifest.read_text().strip() != digest:
        parser.error("this replay directory belongs to a different checkpoint")
    manifest.write_text(digest + "\n")
    env = replay_env(work)
    blocks = [data[i:i + width] for i in range(0, len(data), width)]
    if args.stage == 1:
        cache = f"""import OppermannP2.HalfTerminalQuadraticEvenPilot
import OppermannP2.HalfTerminalQuadraticWordTree

open OppermannP2.HalfTerminalQuadratic

namespace {NAMESPACE}

def packed : WordTree := {literal_cache(blocks)}

def saved : TerminalWords := packed.readStride 2 0

end {NAMESPACE}
"""
        cache_name, stem = "Cache", "Page"
    else:
        cache = f"""import {NAMESPACE}.Cache
import OppermannP2.HalfTerminalQuadraticEvenFirstFees
import OppermannP2.HalfTerminalQuadraticStepCheck

open LegendreP2 OppermannP2.HalfTerminalQuadratic OppermannP2.HalfTerminalQuadratic.EvenPilot

namespace {NAMESPACE}

def packedNext : WordTree := {literal_cache(blocks)}
def nextSaved : TerminalWords := packedNext.readStride 2 0
noncomputable def before : TerminalWords := latticeFill HardReplay.cachedPages.table saved 2 658
noncomputable def nextExpected : TerminalWords := secondFrom before

theorem second_stride_of_fast_check {{start count : ℕ}}
    (checked : checkFastStepWindow before nextSaved HardReplay.cachedPages.table false Grid.Q 1602 658 8
        secondGroup 2 start count=true) : checkStrideWindow nextExpected nextSaved false 1604 2 start count=true :=
  stride_of_fast_step_check (old:=before) (base:=HardReplay.cachedPages.table) (initial:=false)
    (Q:=Grid.Q) (level:=1602) (previousWeight:=658) (M:=8) (g:=secondGroup) (stepSize:=2) checked

end {NAMESPACE}
"""
        cache_name, stem = "SecondCache", "SecondPage"
    checked_module(work, cache_name, cache, env, args.memory)
    for i in range(args.start, args.stop):
        begin = monotonic()
        check_block(work, f"{stem}{i}", i * WORDS_PER_PAGE, WORDS_PER_PAGE, env, args.memory, args.stage)
        print(f"Checked stage {args.stage} even-address page {i} in {monotonic() - begin:.2f}s", flush=True)
    verified = work / NAMESPACE / "Verified.olean"
    if all((work / NAMESPACE / f"{stem}{i}.olean").exists() for i in range(PAGE_COUNT)):
        if args.stage == 2 and not verified.exists():
            print("Kernel checked all stage 2 words. Build the first stage summary to join their physical bounds.")
        else:
            module = "Verified" if args.stage == 1 else "VerifiedSecond"
            checked_module(work, module, summary_source(args.stage), env, args.memory)
            print(f"Kernel checked all even addresses in stage {args.stage}.")


if __name__ == "__main__":
    main()
