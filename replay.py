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
from tempfile import TemporaryDirectory
from time import monotonic

ROOT = Path(__file__).resolve().parent
PROOF = ROOT / "oppermann-p2"
PLAN = ROOT / "module-plan.json"
STATEMENT_AUDIT = ROOT / "audit/Unified.lean"


def load_plan():
    plan = json.loads(PLAN.read_text())
    modules = plan["modules"]
    for filename in plan.get("module_fragments", []):
        fragment = json.loads((ROOT / filename).read_text())
        overlap = modules.keys() & fragment["modules"].keys()
        if overlap:
            raise ValueError(f"Duplicate source for {min(overlap)} in {filename}")
        modules.update(fragment["modules"])
        plan["inputs"].extend(
            (PROOF / relative).relative_to(ROOT).as_posix() for relative in fragment.get("inputs", [])
        )
        plan["output_directories"].extend(fragment.get("output_directories", []))
    for row in modules.values():
        row["imports"] = [dependency for dependency in row["imports"] if dependency in modules]

    reached = set()
    pending = [plan["target"]]
    while pending:
        module = pending.pop()
        if module not in reached:
            reached.add(module)
            pending.extend(modules[module]["imports"])
    if reached != modules.keys():
        raise ValueError(f"Unreachable planned module: {min(modules.keys() - reached)}")
    TopologicalSorter({module: row["imports"] for module, row in modules.items()}).prepare()
    return plan


def source_location(module, entry):
    source = ROOT / entry["source"]
    relative = Path(*module.split("."))
    package_root = source.parents[len(relative.parts) - 1]
    if not source.is_relative_to(ROOT) or package_root / relative.with_suffix(".lean") != source:
        raise ValueError(f"Source and logical module name disagree for {module}")
    return source, package_root, relative


def check_plan(plan, lean, env, upstream):
    files = {ROOT / relative for relative in plan["inputs"]}
    files.update(source_location(module, row)[0] for module, row in plan["modules"].items())
    missing = sorted(path.relative_to(ROOT) for path in files if not path.is_file())
    if missing:
        sample = "\n".join(f"  {path}" for path in missing[:8])
        raise FileNotFoundError(f"{len(missing)} source or replay input files missing:\n{sample}\nSee README.md.")

    libraries = [lean.parents[1] / "lib/lean", *upstream]
    for module in plan["external"]:
        path = Path(*module.split(".")).with_suffix(".olean")
        if not any((lib / path).is_file() for lib in libraries):
            raise FileNotFoundError(f"External import {module} absent from the pinned package cache")

    with TemporaryDirectory(prefix="oppermann-plan-") as directory:
        expanded = Path(directory) / "module-plan.json"
        expanded.write_text(json.dumps(plan))
        subprocess.run(
            [str(lean), "--run", "audit/CheckSourcePlan.lean", str(expanded)],
            cwd=ROOT, env=env, check=True,
        )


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
        source, package_root, relative = source_location(module, plan[module])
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
    with output.open("w") as log:
        subprocess.run(
            [str(lean), "-j1", f"-M{memory}", str(STATEMENT_AUDIT)], cwd=PROOF, env=env,
            stdout=log, stderr=subprocess.STDOUT, check=True,
        )
    print(output.read_text(), end="")


def main():
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("--jobs", type=int, default=1)
    parser.add_argument("--memory", type=int, default=22500, help="Lean memory limit in MiB per worker")
    parser.add_argument("--build-dir", type=Path, default=PROOF / ".lake/release-build")
    parser.add_argument("--check-plan", action="store_true", help="Check sources and inputs without compiling proof modules")
    args = parser.parse_args()
    if args.jobs < 1 or args.memory < 1:
        parser.error("--jobs and --memory must be positive")
    lean, env, upstream = toolchain()
    env["LEAN_PATH"] = os.pathsep.join(map(str, upstream))
    plan = load_plan()
    check_plan(plan, lean, env, upstream)
    if args.check_plan:
        return
    build = args.build_dir.resolve()
    build.mkdir(parents=True, exist_ok=False)
    for relative in plan["output_directories"]:
        (PROOF / relative).mkdir(parents=True, exist_ok=True)

    build_modules(plan["modules"], build, lean, env, args.jobs, args.memory)
    audit(lean, env, args.memory, build / "audit.log")


if __name__ == "__main__":
    main()
