#!/usr/bin/env python3
"""Check the five-column seed and packed checkpoint transitions in Lean."""

import argparse
import gzip
import hashlib
import json
import os
from pathlib import Path
import subprocess


PROJECT = Path(__file__).resolve().parents[1]
PILOT = PROJECT / "data" / "terminal-five" / "first-eight.bin.gz"
PILOT_LIMITS = PILOT.parent / "limits"
STAGES = 2708
RECORD_BYTES = 5 * 34048 * 8
HEADER = """import OppermannP2.HalfTerminalFiveReplayCheck

open OppermannP2.HalfTerminalFive

set_option maxRecDepth 100000
set_option exponentiation.threshold 10000000
set_option maxHeartbeats 0
set_option Elab.async false
"""


def load_checkpoint(tape, stage, block_size, output):
    record = (stage + block_size - 1) // block_size
    tape.seek(record * RECORD_BYTES)
    data = tape.read(RECORD_BYTES)
    if len(data) != RECORD_BYTES:
        raise ValueError(f"checkpoint after stage {stage} is absent")
    output.write_bytes(data)


def compile_lean(source, output, memory):
    env = os.environ.copy()
    env["LEAN_NUM_THREADS"] = "1"
    env["LEAN_PATH"] = os.pathsep.join(filter(None, (str(output), env.get("LEAN_PATH"))))
    subprocess.run(["lean", "-j1", f"-M{memory}", "--root", str(output),
                    "-o", str(source.with_suffix(".olean")), str(source)],
                   cwd=PROJECT, env=env, check=True)


def checkpoint_module(output, stage, memory):
    name = f"FiveCheckpoint{stage}"
    source = output / f"{name}.lean"
    data = output / f"checkpoint-{stage}.bin"
    digest = hashlib.sha256(data.read_bytes()).hexdigest()
    encoded = json.dumps(str(data), ensure_ascii=False)
    code = f"""import OppermannP2.HalfTerminalFiveReplayCheck

/- Checkpoint SHA-256 {digest} -/
open OppermannP2.HalfTerminalFive
set_option Elab.async false
def {name}.packed : PackedState := fiveCheckpoint% {encoded}
"""
    if not source.with_suffix(".olean").is_file() or not source.is_file() or source.read_text() != code:
        source.write_text(code)
        compile_lean(source, output, memory)
    return name


def check(output, first, end, memory, limits, shared=False):
    title = f"Through{end}"
    source = output / f"{title}.lean"
    start = json.dumps(str(output / f"checkpoint-{first}.bin"), ensure_ascii=False)
    finish = json.dumps(str(output / f"checkpoint-{end}.bin"), ensure_ascii=False)
    checkpoints = {
        stage: checkpoint_module(output, stage, memory) for stage in sorted({0, first, end})
    } if shared else {}
    initial_word = f"{checkpoints[first]}.packed" if shared else f"fiveCheckpoint% {start}"
    ending_word = f"{checkpoints[end]}.packed" if shared else f"fiveCheckpoint% {finish}"
    seed = """checkFive% seed startPacked against initial
#print axioms seed
""" if first == 0 else ""
    header = HEADER
    origin = "initial"
    base = ""
    if first == 0:
        header = "import OppermannP2.HalfTerminalFivePackedRun\n" + header
    else:
        origin = "hardOrigin"
        root = json.dumps(str(output / "checkpoint-0.bin"), ensure_ascii=False)
        word = f"{checkpoints[0]}.packed" if shared else f"fiveCheckpoint% {root}"
        base = f"def {origin} : PackedState := {word}\n"
    if shared:
        header = "".join(f"import {name}\n" for name in checkpoints.values()) + header
    observations = ""
    observer = "(fun _ _ => true)"
    if limits is not None:
        header = "import OppermannP2.HalfTerminalFiveLimitsRead\n" + header
        names = {i: f"caps{i}" for i in range(first, end)}
        for i, name in names.items():
            path = limits / f"{i}.bin"
            if not path.is_file():
                raise FileNotFoundError(path)
            encoded = json.dumps(str(path), ensure_ascii=False)
            observations += f"def {name} : Limits := fiveLimits% {encoded}\n"
        observations += "noncomputable def observe : Observe := fun a s => match a with\n"
        observations += "".join(f"  | {i} => {name}.check s\n" for i, name in names.items())
        observations += "  | _ => false\n"
        observer = "observe"
    source.write_text(f"""{header}
namespace FivePackedReplay.{title}

def initial : PackedState := {initial_word}
def ending : PackedState := {ending_word}
{base}{observations}
{seed}checkFive% replay (runPackedFrom {origin}.hard {observer} {first} {end - first} initial) against ending
#print axioms replay

end FivePackedReplay.{title}
""")
    compile_lean(source, output, memory)


def observe_last(output, stage, memory, limits):
    checkpoint = checkpoint_module(output, stage, memory)
    path = limits / f"{stage}.bin"
    if not path.is_file():
        raise FileNotFoundError(path)
    encoded = json.dumps(str(path), ensure_ascii=False)
    title = f"ObservedAt{stage}"
    source = output / f"{title}.lean"
    source.write_text(f"""import {checkpoint}
import OppermannP2.HalfTerminalFiveLimitsRead

open OppermannP2.HalfTerminalFive

set_option Elab.async false
set_option maxRecDepth 100000
set_option maxHeartbeats 0

namespace FivePackedReplay.{title}

def caps : Limits := fiveLimits% {encoded}
theorem checked : caps.check {checkpoint}.packed=true := by decide +kernel

#print axioms checked

end FivePackedReplay.{title}
""")
    compile_lean(source, output, memory)


def main():
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("output", type=Path)
    parser.add_argument("--tape", type=Path, default=PILOT)
    parser.add_argument("--limits", type=Path,
                        help="directory of per-stage debit ceilings; the bundled pilot uses its own limits")
    parser.add_argument("--first", type=int, default=0)
    parser.add_argument("--through", type=int, default=8)
    parser.add_argument("--memory", type=int, default=14400)
    parser.add_argument("--block-size", type=int, choices=(2,4,8), default=8)
    parser.add_argument("--shared-checkpoints", action="store_true",
                        help="compile each boundary once and reuse it in adjoining replay modules")
    parser.add_argument("--observe-last", action="store_true",
                        help="check the last checkpoint's ceilings; equal endpoints check only these ceilings")
    args = parser.parse_args()
    if (not 0 <= args.first <= args.through <= STAGES
            or (args.first < args.through and args.first % args.block_size)):
        parser.error("require aligned endpoints in 0 ≤ first ≤ through ≤ 2708")
    if args.first == args.through and not args.observe_last:
        parser.error("equal endpoints require --observe-last")
    if args.through != STAGES and args.through % args.block_size:
        parser.error("a checkpoint ends at a multiple of the tape block size or at stage 2708")
    limits = args.limits.resolve() if args.limits else None
    if limits is None and args.tape.resolve() == PILOT:
        limits = PILOT_LIMITS
    if args.observe_last and limits is None:
        parser.error("--observe-last requires per-stage ceilings supplied with --limits")
    output = args.output.resolve()
    output.mkdir(parents=True, exist_ok=True)
    reader = gzip.open if args.tape.suffix == ".gz" else open
    with reader(args.tape, "rb") as tape:
        if args.first and args.first < args.through:
            load_checkpoint(tape, 0, args.block_size, output / "checkpoint-0.bin")
        for first in range(args.first, args.through, args.block_size):
            end = min(first + args.block_size, args.through)
            for stage in (first, end):
                load_checkpoint(tape, stage, args.block_size, output / f"checkpoint-{stage}.bin")
            check(output, first, end, args.memory, limits, args.shared_checkpoints)
            print(f"Kernel checked checkpoint {first}–{end}", flush=True)
        if args.observe_last:
            if args.first == args.through:
                load_checkpoint(tape, args.through, args.block_size, output / f"checkpoint-{args.through}.bin")
            observe_last(output, args.through, args.memory, limits)
            print(f"Kernel checked terminal observation {args.through}", flush=True)


if __name__ == "__main__":
    main()
