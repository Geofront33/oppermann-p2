#!/usr/bin/env python3
"""Close cumulative score intervals from completed row shards of a shared batch."""

import argparse
import os
from pathlib import Path
import re
import subprocess
from time import perf_counter, sleep
from types import SimpleNamespace

from gen_five_observed_assembly import write_module
from gen_five_receipt_arithmetic import band
from gen_five_shared_batch import verified_source


def wait_for(output, modules, producer):
    paths = [output / f"{module}.olean" for module in modules]
    while missing := [path for path in paths if not path.is_file()]:
        if producer is None:
            raise ValueError(f"missing checked row shard {missing[0]}")
        try:
            os.kill(producer, 0)
        except ProcessLookupError as exc:
            raise ValueError(f"the producer exited before {missing[0]}") from exc
        sleep(5)


def close_source(group, origin, first, past, shards, previous):
    rows = [SimpleNamespace(index=i, left=band(i)[0], right=band(i)[1]) for i in range(first, past)]
    lemma = f"holdsAtThrough{past-1}"
    source = verified_source(group, rows, shards)
    if previous is None:
        return source.replace("theorem holdsAt ", f"theorem {lemma} ").replace(
            "#print axioms holdsAt", f"#print axioms {lemma}")
    source = f"import {previous}\n" + source.replace("theorem holdsAt ", "private theorem nextBlock ")
    first_score, split, last_score = band(origin)[0], rows[0].left, rows[-1].right
    link = f"""theorem {lemma} {{n : ℕ}} (band : InFiniteScore {first_score} {last_score} n) : HoldsAt n := by
  by_cases early : (n+1)^128 ≤ 2^{split}
  · exact holdsAtThrough{first-1} ⟨band.1,early⟩
  · exact nextBlock ⟨(lt_of_not_ge early).le,band.2⟩

#print axioms {lemma}"""
    return source.replace("#print axioms holdsAt", link)


def suffix_source(group, first, past, end, shards, previous):
    rows = [SimpleNamespace(index=i, left=band(i)[0], right=band(i)[1]) for i in range(first, past)]
    lemma = f"holdsAtFrom{first}"
    source = verified_source(group, rows, shards)
    if previous is None:
        return source.replace("theorem holdsAt ", f"theorem {lemma} ").replace(
            "#print axioms holdsAt", f"#print axioms {lemma}")
    source = f"import {previous}\n" + source.replace("theorem holdsAt ", "private theorem nextBlock ")
    left, split, right = rows[0].left, rows[-1].right, band(end-1)[1]
    link = f"""theorem {lemma} {{n : ℕ}} (band : InFiniteScore {left} {right} n) : HoldsAt n := by
  by_cases early : (n+1)^128 ≤ 2^{split}
  · exact nextBlock ⟨band.1,early⟩
  · exact holdsAtFrom{past} ⟨(lt_of_not_ge early).le,band.2⟩

#print axioms {lemma}"""
    return source.replace("#print axioms holdsAt", link)


def free_memory_percentage():
    try:
        command = subprocess.run(["memory_pressure", "-Q"], capture_output=True, text=True, check=True)
    except (FileNotFoundError, subprocess.CalledProcessError):
        return None
    match = re.search(r"System-wide memory free percentage:\s*(\d+)%", command.stdout)
    return int(match[1]) if match else None


def replay_tail(output, batch, first, past, shard_size, every, memory):
    starts = list(range(first, past, shard_size))
    shards = [f"{batch}Rows{i}To{min(i+shard_size,past)-1}" for i in starts]
    if len(starts) == 1:
        shards = [f"{batch}Rows"]
    pending = []
    tail = past
    previous = None
    initial_memory = free_memory_percentage()
    can_close = True

    def close_pending():
        nonlocal tail, previous
        index = pending[-1]
        lower = starts[index]
        module = f"{batch}From{lower}"
        write_module(output, module, suffix_source(batch, lower, tail, past,
                     [shards[j] for j in reversed(pending)], previous), memory)
        print(f"Checked from row {lower} to {past-1}, scores {band(lower)[0]}–{band(past-1)[1]} in {module}", flush=True)
        tail, previous = lower, module
        pending.clear()

    for index in range(len(shards)-1, -1, -1):
        ready = [((output / f"{module}.olean").is_file()) for module in shards]
        frontier = next((j for j, checked in enumerate(ready) if not checked), len(shards))
        if index <= frontier+1:
            print(f"Reverse worker stopped near row {starts[index]} to leave the forward worker its next shards", flush=True)
            break
        free = free_memory_percentage()
        if free is not None and (free < 25 or (initial_memory is not None and free < 50 and initial_memory-free >= 30)):
            print(f"Reverse worker stopped with {free}% system memory free", flush=True)
            can_close = False
            break
        module = shards[index]
        source = output / f"{module}.lean"
        if not source.is_file():
            raise ValueError(f"missing generated source {source}")
        started = perf_counter()
        write_module(output, module, source.read_text(), memory)
        print(f"Reverse worker checked {module} in {perf_counter()-started:.2f} s", flush=True)
        pending.append(index)
        if len(pending) == every // shard_size:
            close_pending()
    if pending and can_close:
        close_pending()


def main():
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("output", type=Path)
    parser.add_argument("first", type=int)
    parser.add_argument("past", type=int)
    parser.add_argument("--row-shard-size", type=int, required=True)
    parser.add_argument("--every", type=int, default=24, help="rows between cumulative checkpoints")
    parser.add_argument("--lean-memory", type=int, required=True)
    parser.add_argument("--archive-proof-dir", type=Path, required=True)
    parser.add_argument("--producer", type=int, help="wait for shards while this process exists")
    parser.add_argument("--start-module", help="an existing checked cumulative module")
    parser.add_argument("--start-past", type=int, help="first row outside --start-module")
    parser.add_argument("--reverse-worker", action="store_true", help="check existing row sources from the tail")
    args = parser.parse_args()
    if not 0 <= args.first < args.past <= 442:
        parser.error("the batch must be a nonempty row range")
    if args.row_shard_size <= 0 or args.every <= 0 or args.every % args.row_shard_size:
        parser.error("the checkpoint interval must be a positive multiple of the shard size")
    if (args.start_module is None) != (args.start_past is None):
        parser.error("--start-module and --start-past must be supplied together")
    if args.start_past is not None and (not args.first < args.start_past < args.past or
            (args.start_past - args.first) % args.row_shard_size):
        parser.error("--start-past must be an internal shard boundary")

    output = args.output.resolve()
    archive = args.archive_proof_dir.resolve()
    if not (archive / "FiveArchiveThrough2428.olean").is_file():
        parser.error(f"no checked physical archive in {archive}")
    os.environ["LEAN_PATH"] = os.pathsep.join(filter(None, (str(archive), os.getenv("LEAN_PATH"))))
    batch = f"FiveSharedRows{args.first}To{args.past-1}"
    if args.reverse_worker:
        replay_tail(output, batch, args.first, args.past, args.row_shard_size, args.every, args.lean_memory)
        return
    first = args.start_past or args.first
    previous = args.start_module
    if previous is not None:
        wait_for(output, [previous], None)
    for past in [*range(args.first+args.every, args.past, args.every), args.past]:
        if past <= first:
            continue
        shards = [f"{batch}Rows{i}To{min(i+args.row_shard_size,args.past)-1}"
                  for i in range(first, past, args.row_shard_size)]
        if args.past-args.first <= args.row_shard_size:
            shards = [f"{batch}Rows"]
        wait_for(output, shards, args.producer)
        module = f"{batch}Through{past-1}"
        write_module(output, module, close_source(batch, args.first, first, past, shards, previous),
                     args.lean_memory)
        print(f"Checked through row {past-1}, score {band(past-1)[1]} in {module}", flush=True)
        first, previous = past, module


if __name__ == "__main__":
    main()
