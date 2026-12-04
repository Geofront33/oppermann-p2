#!/usr/bin/env python3
"""Kernel-check all selected terminal spatial anchors, retaining completed modules."""

import argparse
import hashlib
import os
from pathlib import Path
from struct import unpack
import subprocess
import time

from gen_terminal_1837_spatial import exact_row
from gen_terminal_spatial_lean import write_sources


def digest(path):
    return hashlib.sha256(path.read_bytes()).hexdigest()


def replay(project, work, choices, proposals, first, last, memory):
    library = "TerminalSpatialReplay"
    module_dir = work / library
    inputs = work / "data"
    logs = work / "logs"
    for directory in (module_dir, inputs, logs):
        directory.mkdir(parents=True, exist_ok=True)

    local = project / ".lake" / "build" / "lib" / "lean"
    archive = project.parent / "legendre-p2" / "lean" / ".lake" / "build" / "lib" / "lean"
    env = os.environ.copy()
    extra = [str((project / item).resolve()) for item in env.get("LEAN_PATH", "").split(os.pathsep) if item]
    env["LEAN_PATH"] = os.pathsep.join([str(work), str(archive), str(local), *extra])
    env["LEAN_NUM_THREADS"] = "1"
    core = local / "OppermannP2" / "Analytic"
    deps = [digest(core / f"{name}.olean") for name in (
        "BrunHeightDecay", "D9TerminalSpatial", "D9TerminalSpatialCertificate", "D9TerminalSpatialInputBlocks")]

    def compile_module(name, serial):
        source = module_dir / f"{name}.lean"
        target = module_dir / f"{name}.olean"
        stamp = module_dir / f"{name}.sha256"
        key = hashlib.sha256(" ".join([digest(source), *serial, *deps]).encode()).hexdigest()
        if target.exists() and stamp.exists() and stamp.read_text() == key:
            return
        temporary = module_dir / f"{name}.pending.olean"
        logfile = logs / f"{name}.log"
        start = time.monotonic()
        with logfile.open("w") as stream:
            task = subprocess.run(["lean", "-j1", f"-M{memory}", f"--root={work}",
                                   "-o", str(temporary), str(source)], cwd=work,
                                  env=env, stdout=stream, stderr=subprocess.STDOUT)
        if task.returncode:
            raise SystemExit(f"Lean exited {task.returncode}. See {logfile}")
        temporary.replace(target)
        stamp.write_text(key)
        print(f"{name} checked in {time.monotonic()-start:.2f}s", flush=True)

    book = work / "checked.tsv"
    entries = {}
    if book.exists():
        entries = {int(line.split()[0]): line for line in book.read_text().splitlines()}

    for line in (choices / "terminal.txt").read_text().splitlines():
        height, end, cutoff, mark, *_ = map(int, line.split())
        if not first <= height <= last:
            continue
        name = f"terminal-{height}"
        levels = inputs / f"{name}.levels"
        archived_levels = choices / f"{height}.levels"
        if not archived_levels.is_file():
            archived_levels = choices / f"{name}.levels"
        levels.write_bytes(archived_levels.read_bytes())
        words = inputs / f"{name}.spatial.tsv"
        if proposals:
            words.write_bytes((proposals / f"{name}.spatial.tsv").read_bytes())
        else:
            lo, hi = cutoff // 4, (mark+3)//4 - 21
            archived = unpack(f"<{hi-lo}H", levels.read_bytes())
            rows = (exact_row(i, level, height, cutoff, mark)[0] for i, level in enumerate(archived, lo))
            words.write_text("".join("\t".join(map(str, row))+"\n" for row in rows))

        names, total, count = write_sources(work, height, cutoff, mark, blocked=True, library=library)
        serial = [digest(levels), digest(words)]
        for module in names:
            compile_module(module, serial)
        entries[height] = "\t".join(map(str, (height, end, cutoff, mark, count, total)))
        temporary_book = book.with_suffix(".pending")
        temporary_book.write_text("".join(entries[h]+"\n" for h in sorted(entries)))
        temporary_book.replace(book)
        print(f"[{height},{end}) checked, {count} marked bits, starting word {total}", flush=True)


def main():
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("work", type=Path)
    parser.add_argument("choices", type=Path, help="Extracted dyadic choices directory")
    parser.add_argument("--proposals", type=Path, help="Directory of existing spatial TSV proposals")
    parser.add_argument("--first", type=int, default=1883)
    parser.add_argument("--last", type=int, default=3555)
    parser.add_argument("--memory", type=int, default=8192)
    args = parser.parse_args()
    replay(Path(__file__).resolve().parent.parent, args.work.resolve(), args.choices.resolve(),
           args.proposals.resolve() if args.proposals else None, args.first, args.last, args.memory)


if __name__ == "__main__":
    main()
