#!/usr/bin/env python3
"""Build the frozen Oppermann proof from source and audit the paper's theorems."""

import argparse
from collections import deque
from concurrent.futures import FIRST_COMPLETED, ThreadPoolExecutor, wait
from graphlib import TopologicalSorter
import json
import os
from pathlib import Path
import subprocess
import sys
from time import monotonic

ROOT = Path(__file__).resolve().parent
PROOF = ROOT / "oppermann-p2"
PLAN = ROOT / "module-plan.json"


def toolchain():
    env = os.environ.copy()
    for name in ("LEAN_PATH", "LEAN_SRC_PATH", "LEAN_SYSROOT"):
        env.pop(name, None)
    env["LEAN_NUM_THREADS"] = "1"
    options = {"cwd": PROOF, "env": env, "text": True}
    prefix = subprocess.check_output(["lake", "env", "lean", "--print-prefix"], **options).strip()
    lean = Path(prefix) / "bin/lean"
    version = subprocess.check_output([str(lean), "--version"], **options).strip()
    if "version 4.35.0," not in version:
        raise ValueError(f"The release pins Lean 4.35.0, got {version}")
    search_path = subprocess.check_output(
        ["lake", "env", sys.executable, "-c", "import os; print(os.environ.get('LEAN_PATH', ''))"],
        **options,
    ).strip()
    packages = (PROOF / ".lake/packages").resolve()
    libraries = [Path(path).resolve() for path in search_path.split(os.pathsep) if path]
    libraries = [path for path in libraries if path.is_relative_to(packages)]
    if not any((path / "Mathlib.olean").is_file() for path in libraries):
        raise FileNotFoundError("The pinned Mathlib build is missing. Run lake exe cache get in oppermann-p2.")
    return lean, env, libraries


def build_modules(plan, build, lean, env, jobs, memory):
    lib = build / "lib"
    logs = build / "logs"
    lib.mkdir()
    logs.mkdir()
    env["LEAN_PATH"] = os.pathsep.join([str(lib), env["LEAN_PATH"]])

    def build_module(module):
        source = ROOT / plan[module]["source"]
        name = module.split(".")
        relative = Path(*name)
        package_root = source.parents[len(name) - 1]
        if package_root / relative.with_suffix(".lean") != source:
            raise ValueError(f"Source and logical module name disagree for {module}")
        output = lib / relative.with_suffix(".olean")
        output.parent.mkdir(parents=True, exist_ok=True)
        log = logs / (module + ".log")
        command = [str(lean), "-j1", f"-M{memory}", f"--root={package_root}",
                   "-o", str(output), str(source)]
        with log.open("w") as handle:
            result = subprocess.run(command, cwd=PROOF, env=env, stdout=handle, stderr=subprocess.STDOUT)
        if result.returncode:
            raise RuntimeError(f"{module} failed. See {log}")

    schedule = TopologicalSorter({module: row["imports"] for module, row in plan.items()})
    schedule.prepare()
    queue = deque()
    count = 0
    start = monotonic()
    with ThreadPoolExecutor(max_workers=jobs) as pool:
        active = {}
        while schedule.is_active():
            queue.extend(schedule.get_ready())
            while queue and len(active) < jobs:
                module = queue.popleft()
                active[pool.submit(build_module, module)] = module
            for task in wait(active, return_when=FIRST_COMPLETED).done:
                task.result()
                schedule.done(active.pop(task))
                count += 1
                if count % 100 == 0 or count == len(plan):
                    print(f"{count}/{len(plan)} modules built in {monotonic()-start:.1f}s", flush=True)


def audit(lean, env, memory, output):
    files = ["scripts/audit_quadratic_stock64_target.lean", "../audit/Manuscript.lean"]
    with output.open("w") as log:
        for path in files:
            subprocess.run(
                [str(lean), "-j1", f"-M{memory}", path], cwd=PROOF, env=env,
                stdout=log, stderr=subprocess.STDOUT, check=True,
            )
    print(output.read_text(), end="")


def main():
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("--jobs", type=int, default=1)
    parser.add_argument("--memory", type=int, default=22500, help="Lean memory limit in MiB per worker")
    parser.add_argument("--build-dir", type=Path, default=PROOF / ".lake/release-build")
    args = parser.parse_args()
    if args.jobs < 1 or args.memory < 1:
        parser.error("--jobs and --memory must be positive")
    lean, env, upstream = toolchain()
    env["LEAN_PATH"] = os.pathsep.join(map(str, upstream))
    build = args.build_dir.resolve()
    build.mkdir(parents=True, exist_ok=False)
    plan = json.loads(PLAN.read_text())
    for relative in plan["output_directories"]:
        (PROOF / relative).mkdir(parents=True, exist_ok=True)

    build_modules(plan["modules"], build, lean, env, args.jobs, args.memory)
    audit(lean, env, args.memory, build / "audit.log")


if __name__ == "__main__":
    main()
