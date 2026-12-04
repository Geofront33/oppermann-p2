#!/usr/bin/env python3
"""Rebuild and verify the packed hard-sieve base of the first joint row."""
import os
from pathlib import Path
import subprocess


ROOT = Path(__file__).resolve().parents[1]
SRC = Path("OppermannP2")
LIB = ROOT / ".lake/build/lib/lean"
SIBLING = ROOT.parent / "legendre-p2/lean/.lake/build/lib/lean"
DATA = SRC / "HalfJointFirstHardChecks"
MODULE = "OppermannP2.HalfJointFirstHardChecks"
NAMESPACE = "OppermannP2.HalfJoint.PackedBase"


def build(path, env):
    obj = LIB / path.with_suffix(".olean")
    obj.parent.mkdir(parents=True, exist_ok=True)
    subprocess.run(["lean", "-j1", "-M10000", "-o", str(obj), str(path)],
                   cwd=ROOT, env=env, check=True)
    print(f"Checked {path.stem}", flush=True)


def main():
    env = os.environ.copy()
    env["LEAN_NUM_THREADS"] = "1"
    env["LEAN_PATH"] = os.pathsep.join(
        [str(SIBLING), str(LIB), env.get("LEAN_PATH", "")]
    )
    build(SRC / "HalfJointPackedBase.lean", env)
    (ROOT / DATA).mkdir(parents=True, exist_ok=True)
    previous = None
    for index in range(25):
        name = f"Stage{index:02}"
        start = index * 16
        seed = f"{previous}.output" if previous else "seedPair"
        dependency = f"{MODULE}.{previous}" if previous else "OppermannP2.HalfJointPackedBase"
        combine = (
            f"  exact replay_join (a:={start}) (b:=16) (by decide) {previous}.checked next"
            if previous else "  exact next"
        )
        source = f"""import {dependency}

namespace {NAMESPACE}.{name}

set_option Elab.async false
set_option maxRecDepth 60000
set_option maxHeartbeats 0

def output := jointBaseStage% {start} 16 from {seed}

private theorem next :
    replay {start} 16 {seed} = some output := by decide +kernel

theorem checked : replay 0 {start+16} seedPair = some output := by
{combine}

end {NAMESPACE}.{name}
"""
        path = DATA / f"{name}.lean"
        (ROOT / path).write_text(source)
        build(path, env)
        previous = name
    build(SRC / "HalfJointFirstHard.lean", env)


if __name__ == "__main__":
    main()
