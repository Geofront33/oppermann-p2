#!/usr/bin/env python3
"""Check rough-15 packed stages from a joint-anchors.bin made by the exporter."""

import argparse
import csv
import os
from pathlib import Path
import time

from check_joint_refined_family import BUILD, ROOT, SOURCE, audited, compile_module, hash_file, put


ANCHOR_WIDTH = 6 * 7660 * 8
ANCHOR_DATA = "joint-implicit15-first-anchors.bin"


def stage_module(first):
    return f"HalfJointImplicitReplayBlock{first}"


def stage_source(first, length, dense_file=None):
    ns = f"OppermannP2.HalfJoint.ImplicitJoint.ReplayBlock{first}"
    existing = first == 0 and length == 16
    loader = "HalfJointImplicitDenseReplay" if dense_file else "HalfJointImplicitReplayProgram"
    imports = ["HalfJointImplicitTrace", "HalfJointImplicitStages00" if existing else loader]
    lines = [f"import OppermannP2.{module}" for module in imports]
    lines += ["", f"namespace {ns}", "", "open LegendreP2.Joint.Packed (State)", "",
              "set_option Elab.async false", "set_option maxRecDepth 100000", "set_option maxHeartbeats 0", "",
              "attribute [local irreducible] roughWord", ""]
    if existing:
        lines.append("open Stages00")
    elif dense_file:
        lines.append(f'implicitDenseStages% "{dense_file}", {first}, {length}')
    else:
        lines.append(f'implicitStages% "{ANCHOR_DATA}", {first}, {length}')
    lines += ["", "noncomputable def values : ℕ → State"]
    for j in range(length):
        lines.append(f"  | {j} => state{first + j}")
    lines += [f"  | _ => state{first + length}", "",
              f"noncomputable def trace : StageTrace {first} {length} where", "  state := values", "  step := by",
              "    intro i hi", "    interval_cases i"]
    for j in range(first, first + length):
        lines.append(f"    · exact step{j}")
    lines += ["", "#print axioms trace", "", f"end {ns}", ""]
    return "\n".join(lines)


def stage_ranges(last, width=16):
    first = 0
    while first < last:
        length = min(16 if first < 32 else width, last - first)
        yield first, length
        first += length


def joined_namespace(last):
    parent = "OppermannP2.HalfJoint.ImplicitJoint"
    return parent if last == 32 else f"{parent}.Prefix{last}"


def join_source(last, width=16):
    blocks = list(stage_ranges(last, width))
    lines = [f"import OppermannP2.{stage_module(first)}" for first, _ in blocks]
    namespace = joined_namespace(last)
    lines += ["", f"namespace {namespace}", "",
              "open LegendreP2.Joint.Packed", "", "set_option Elab.async false", "set_option maxRecDepth 100000",
              "set_option maxHeartbeats 0", "", "attribute [local irreducible] roughWord", ""]
    for first, length in blocks:
        stop = first + length
        value = f"ReplayBlock{first}.trace"
        if first > 0:
            lines += [f"private theorem seam{first} : traceThrough{first}.state {first} = {value}.state 0 := by rfl", ""]
            value = f"traceThrough{first}.append {value} seam{first}"
        lines += [f"noncomputable def traceThrough{stop} : StageTrace 0 {stop} := {value}", ""]
    lines += [f"theorem trace_started : Family.start roughWord = some ((traceThrough{last}).state 0) := by",
              "  change Family.start roughWord = some Stages00.state0", "  exact Stages00.started"]
    lines += ["", f"#print axioms traceThrough{last}", "#print axioms trace_started", "",
              f"end {namespace}", ""]
    return "\n".join(lines)


def first_row_source(last):
    trace = f"Prefix{last}.traceThrough{last}"
    return f'''import OppermannP2.HalfJointImplicitReplayThrough{last}
import OppermannP2.HalfJointImplicitFirstQuoteCheck

namespace OppermannP2.HalfJoint.ImplicitJoint

open LegendreP2.DyadicPrimeMass (Theta4)
open ExplicitPrimeEstimates (ThetaRoot)
open JointDusart (TailTheta)

set_option Elab.async false
set_option maxRecDepth 100000
set_option maxHeartbeats 0

private theorem checkedFees : checkFirstQuotes {trace}.state firstPicked 480 4991 = true :=
  implicitQuoteBlocks% {trace}.state, 480, 4991

theorem first_implicit_row (theta : Theta4) (root : ThetaRoot) (tail : TailTheta)
    {{n : ℕ}} (row : InFiniteScore 22196 22260 n) : HoldsAt n := by
  apply first_of_checked_batches theta root tail row Prefix{last}.trace_started _ checkedFees
  intro j hj
  simpa only [Nat.zero_add] using {trace}.step j (by omega : j < {last})

#print axioms first_implicit_row

end OppermannP2.HalfJoint.ImplicitJoint
'''


def checked_module(name, source, state, env, inputs, audit_count):
    src = SOURCE / f"{name}.lean"
    obj = BUILD / f"{name}.olean"
    marker = state / f"{name}.sha256"
    log = state / f"{name}.log"
    put(src, source.encode())
    stamp = "\n".join(hash_file(p) for p in [src, *inputs])
    if (not marker.exists() or not obj.exists() or not log.exists() or
            marker.read_text() != stamp + "\n" + hash_file(obj)):
        compile_module(name, log, env)
        audited(log, audit_count)
        put(marker, (stamp + "\n" + hash_file(obj)).encode())
    return obj


def pack_first_quotes(proposal):
    with proposal.open(newline="") as csv_file:
        rows = [tuple(map(int, row)) for row in csv.reader(csv_file)]
    if len(rows) != 21884 - 1920:
        raise ValueError("unexpected size of the first rough-15 quote list")
    runs = []
    prices = bytearray()
    previous_stage = None
    for want, (k, stage, offset, address, raw, fee) in enumerate(rows, 1920):
        if (want != k or not 0 <= stage <= 669 or offset != 0 or address != 4 * (1983 + (k + 4) // 4)
                or not 0 <= fee < 2**40 or raw > 21884 * fee):
            raise ValueError(f"inconsistent first-row candidate at score {k}")
        if k % 4 == 0:
            previous_fee = fee
        elif fee != previous_fee or stage != previous_stage:
            raise ValueError(f"four-score proposal changes within the group at score {k}")
        if stage != previous_stage:
            runs.append((k, stage))
            previous_stage = stage
        prices.extend(fee.to_bytes(5, "little"))
    stages = b"".join(word.to_bytes(2, "little") for pair in runs for word in pair)
    put(ROOT / "data" / "joint-implicit15-first-fees.bin", bytes(prices))
    put(ROOT / "data" / "joint-implicit15-first-stages.bin", stages)


def main():
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("anchors", type=Path)
    parser.add_argument("scratch", type=Path)
    parser.add_argument("--from-stage", type=int, default=0)
    parser.add_argument("--through", type=int, required=True)
    parser.add_argument("--seconds", type=int)
    parser.add_argument("--join", action="store_true")
    parser.add_argument("--certify-first-row", action="store_true", help="check the complete first row after joining all needed stages")
    parser.add_argument("--quotes", type=Path, help="pack the exporter’s 22196.csv proposals for the quote checker")
    parser.add_argument("--dense", type=Path, help="check precomputed stages between each pair of anchors")
    parser.add_argument("--width", type=int, choices=(16,32), default=16, help="number of updates per compiled block")
    args = parser.parse_args()
    data = args.anchors.read_bytes()
    opening = ROOT / "data" / "joint-implicit15-opening-anchors.bin"
    maximum = 16 * (len(data) // ANCHOR_WIDTH - 1)
    if (len(data) % ANCHOR_WIDTH or data[:2 * ANCHOR_WIDTH] != opening.read_bytes() or
            not 0 <= args.from_stage < args.through <= maximum or args.from_stage % 16):
        parser.error("expected verified-format rough-15 anchors and a range beginning at a boundary")
    if args.seconds is not None and args.seconds <= 0:
        parser.error("expected a positive duration")
    if args.dense is not None and args.dense.stat().st_size < (args.through + 1) * ANCHOR_WIDTH:
        parser.error("the dense stage file ends before the requested stage")
    if args.width == 32 and args.dense is None:
        parser.error("32-stage blocks require dense proposals")
    if args.certify_first_row and (not args.join or args.through < 669):
        parser.error("certifying the first row requires joining a prefix through stage 669")
    blocks = list(stage_ranges(args.through,args.width))
    if args.from_stage not in {first for first,_ in blocks}:
        parser.error("the start is not a boundary for the selected width")
    deadline = time.monotonic() + args.seconds if args.seconds else None
    args.scratch.mkdir(parents=True, exist_ok=True)
    output = ROOT / "data" / ANCHOR_DATA
    put(output, data)
    if args.quotes is not None:
        pack_first_quotes(args.quotes)
    env = os.environ.copy()
    sibling = ROOT.parent / "legendre-p2" / "lean" / ".lake" / "build" / "lib" / "lean"
    env["LEAN_PATH"] = os.pathsep.join([str(sibling), env.get("LEAN_PATH", "")]).rstrip(os.pathsep)
    env["LEAN_NUM_THREADS"] = "1"
    dependencies = []
    basics = ["HalfJointImplicitGroups", "HalfJointImplicitSeed", "HalfJointImplicitSeedWords",
              "HalfJointImplicitInitial", "HalfJointImplicitLayout", "HalfJointImplicitReplayProgram",
              "HalfJointImplicitStages00", "HalfJointImplicitTrace"]
    if args.dense is not None:
        basics.append("HalfJointImplicitDenseReplay")
    for name in basics:
        src = SOURCE / f"{name}.lean"
        obj = BUILD / f"{name}.olean"
        if not obj.exists() or obj.stat().st_mtime_ns < src.stat().st_mtime_ns:
            compile_module(name, args.scratch / f"{name}.log", env)
        dependencies.append(obj)
    reached = args.from_stage
    failure = None
    for first, length in blocks:
        if first < args.from_stage:
            continue
        if reached > args.from_stage and deadline is not None and time.monotonic() >= deadline:
            break
        inputs = [output, *dependencies]
        packet = None
        if args.dense is not None and first > 0:
            with args.dense.open("rb") as dense:
                dense.seek(first * ANCHOR_WIDTH)
                block = dense.read((length + 1) * ANCHOR_WIDTH)
            expected = data[first // 16 * ANCHOR_WIDTH : (first // 16 + 1) * ANCHOR_WIDTH]
            if block[:ANCHOR_WIDTH] != expected:
                raise ValueError(f"dense start differs from the proposed anchor at {first}")
            packet = ROOT / "data" / f"joint-implicit15-dense-{first}.bin"
            put(packet, block)
            inputs.append(packet)
        try:
            checked_module(stage_module(first), stage_source(first, length, packet.name if packet else None),
                           args.scratch, env, inputs, 1)
        except RuntimeError as rejected:
            failure = rejected
            print(f"stopped at verified stage {reached}", flush=True)
            break
        reached = first + length
        print(f"verified packed stages {first} through {reached}", flush=True)
    if args.join and reached > 0:
        objects = [BUILD / f"{stage_module(first)}.olean" for first,_ in stage_ranges(reached,args.width)]
        if not all(obj.exists() for obj in objects):
            raise ValueError("complete staged prefix required to join reachability")
        trace = checked_module(f"HalfJointImplicitReplayThrough{reached}", join_source(reached,args.width),
                               args.scratch, env, objects, 2)
        print(f"joined packed stages 0 through {reached}", flush=True)
        if args.certify_first_row and reached >= 669:
            pricing_modules = ("HalfJointImplicitStart", "HalfJointImplicitHard", "HalfJointImplicitOrder",
                               "HalfJointImplicitRule", "HalfJointImplicitSound", "HalfJointImplicitFirstPrices",
                               "HalfJointImplicitFirstRow", "HalfJointImplicitFirstQuoteCheck")
            for name in pricing_modules:
                pricing = BUILD / f"{name}.olean"
                source = SOURCE / f"{name}.lean"
                if not pricing.exists() or pricing.stat().st_mtime_ns < source.stat().st_mtime_ns:
                    compile_module(name, args.scratch / f"{name}.log", env)
            checked_module("HalfJointImplicitFirstVerified", first_row_source(reached), args.scratch, env,
                           [trace,pricing], 1)
            print("verified both halves for finite scores 22196 through 22260", flush=True)
    if failure is not None:
        raise failure


if __name__ == "__main__":
    main()
