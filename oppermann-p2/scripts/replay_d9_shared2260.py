#!/usr/bin/env python3
"""Replay the two Z233 panels and the single common D8 credit certificate."""

import argparse
import os
from pathlib import Path
import subprocess

from gen_d9_shared2260_core import ARCHIVE, MODULE, PROJECT
from replay_d9_compact_band import replay


def main():
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("--memory", type=int, default=9000)
    args = parser.parse_args()
    if args.memory <= 0:
        parser.error("Lean memory limit must be positive")
    for band, module in (("common", "RefundEndpoints"), ("common", "AffineRefund"),
                         ("2260-2276", "SharedFinish"), ("2276-2293", "SharedFinish")):
        replay(ARCHIVE / band, module, args.memory)
    source = Path(*MODULE.split(".")).with_suffix(".lean")
    output = PROJECT / ".lake/build/lib/lean"
    target = output / source.with_suffix(".olean")
    env = os.environ.copy()
    env["LEAN_PATH"] = os.pathsep.join(filter(None, [env.get("LEAN_PATH"), str(output)]))
    env["LEAN_NUM_THREADS"] = "1"
    subprocess.run(["lean", "-j1", f"-M{args.memory}", "-o", str(target), str(source)],
                   cwd=PROJECT, env=env, check=True)


if __name__ == "__main__":
    main()
