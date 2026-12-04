"""Kernel-check the 240 adapted A10 slabs with one Lean process at a time.

Run from the project with `lake env python3 check_a10_slabs.py` after the
optional A8 bridge and the sibling Legendre ScoredSieveConclusion target
have been built. Compiled numeric batches and logs live in a scratch directory.
"""

import argparse
import os
from pathlib import Path
import re
import subprocess
import tempfile


def archived_groups(model_dir):
    groups = []
    for path in sorted(model_dir.glob("Slabs*.lean")):
        entry = int(path.stem.removeprefix("Slabs"))
        rows = [
            (int(row), int(source))
            for row, source in re.findall(
                r"^verifyScoredSlab\s+(\d+),\d+,\d+,(\d+),\d+\s*$",
                path.read_text(),
                re.MULTILINE,
            )
        ]
        if rows and all(source == entry for _, source in rows):
            groups.append((entry, [row for row, _ in rows]))
        else:
            raise SystemExit(f"Unexpected archive group: {path}")
    if sorted(row for _, rows in groups for row in rows) != list(range(240)):
        raise SystemExit("Expected one archived certificate for each of the 240 rows")
    return sorted(groups)


def write_batch(source, entry, rows):
    checks = "\n".join(f"reuseA10SlabFromEntry {index} as row{index}" for index in rows)
    source.write_text(
        "import OppermannP2.Analytic.TailA10Certificates\n"
        f"import LegendreP2.ScoredModel.Slabs{entry}\n\n"
        "namespace A10Certificates\n"
        "set_option maxRecDepth 100000\n"
        "set_option maxHeartbeats 0\n"
        "set_option pp.natLit false\n"
        f"{checks}\n"
        "end A10Certificates\n"
    )


def write_combiner(source, modules):
    imports = "\n".join(f"import A10Certificates.{module}" for module in modules)
    source.write_text("import LegendreP2.ScoredModel.Prefix6369\n" + imports + """

namespace A10Certificates
open Lean Elab Tactic
open LegendreP2.ScoredSieve.Design OppermannP2.TailA10Upstream

elab "useA10Rows" : tactic => do
  let goals ← getGoals
  unless goals.length == 240 do throwError "expected 240 indexed slab goals"
  for (goal, index) in goals.zipIdx do
    let name := Name.str (Name.mkSimple "A10Certificates") s!"row{index}"
    let some (_, lhs, _) := (← getConstInfo name).type.bindingDomain!.eq?
      | throwError "missing entry equality for slab {index}"
    let some entry := lhs.appArg!.rawNatLit? | throwError "invalid entry for slab {index}"
    let model := (``LegendreP2.ScoredSieve.Model.at0).getPrefix
    goal.assign (mkApp (mkConst name) (mkConst (Name.str model s!"at{entry}")))
  setGoals []

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem all_rows : ∀ i < 240, Certified (Slabs.lo i) (Slabs.hi i) := by
  have rows : ∀ i : Fin 240, Certified (Slabs.lo i.val) (Slabs.hi i.val) := by
    intro i
    fin_cases i
    useA10Rows
  exact fun i hi => rows ⟨i, hi⟩

end A10Certificates
""")


def main():
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("--batch-size", type=int, default=3)
    parser.add_argument("--memory", type=int, default=6144, help="Lean memory limit in MiB")
    args = parser.parse_args()
    if args.batch_size < 1 or args.memory < 1:
        parser.error("batch size and memory must be positive")

    project = Path(__file__).resolve().parent
    sibling = project.parent / "legendre-p2" / "lean"
    groups = archived_groups(sibling / "LegendreP2" / "ScoredModel")
    scratch = Path(tempfile.mkdtemp(prefix="oppermann-a10-"))
    sources = scratch / "sources"
    outputs = scratch / "oleans"
    (sources / "A10Certificates").mkdir(parents=True)
    (outputs / "A10Certificates").mkdir(parents=True)
    print(f"A10 output: {scratch}", flush=True)

    local = project / ".lake" / "build" / "lib" / "lean"
    env = os.environ.copy()
    env["LEAN_NUM_THREADS"] = "1"
    env["LEAN_PATH"] = os.pathsep.join(
        str(path)
        for path in (outputs, sibling / ".lake" / "build" / "lib" / "lean", local,
                     env.get("LEAN_PATH", ""))
        if path
    )
    module_dir = Path("OppermannP2") / "Analytic"

    def compile_lean(source, output, root, name):
        log = scratch / f"{name}.log"
        command = ["lean", "-j1", f"-M{args.memory}", f"--root={root}"]
        if output is not None:
            command.extend(["-o", str(output)])
        with log.open("w") as stream:
            result = subprocess.run(
                command + [str(source)], cwd=project, env=env, stdout=stream,
                stderr=subprocess.STDOUT, check=False,
            )
        return result.returncode, log

    def require_success(status, log):
        if status:
            raise SystemExit(f"Lean exited {status}; see {log}")

    for module in ("TailA10Certificates", "TailA10Upstream", "TailA10First"):
        require_success(*compile_lean(
            project / module_dir / f"{module}.lean",
            local / module_dir / f"{module}.olean", project, module,
        ))

    def verify_batch(entry, rows):
        name = f"Batch{rows[0]:03d}_{rows[-1]:03d}"
        source = sources / "A10Certificates" / f"{name}.lean"
        write_batch(source, entry, rows)
        status, log = compile_lean(source, outputs / "A10Certificates" / f"{name}.olean", sources, name)
        if not status:
            print(f"Checked rows {rows[0]}–{rows[-1]}", flush=True)
            return [name]
        if len(rows) > 1 and "excessive memory consumption" in log.read_text():
            middle = len(rows) // 2
            return verify_batch(entry, rows[:middle]) + verify_batch(entry, rows[middle:])
        require_success(status, log)

    modules = []
    for entry, rows in groups:
        for start in range(0, len(rows), args.batch_size):
            modules.extend(verify_batch(entry, rows[start:start + args.batch_size]))

    source = sources / "A10Certificates" / "AllRows.lean"
    write_combiner(source, modules)
    require_success(*compile_lean(source, outputs / "A10Certificates" / "AllRows.olean", sources, "AllRows"))
    status, audit = compile_lean(
        project / module_dir / "TailA10All.lean",
        local / module_dir / "TailA10All.olean", project, "TailA10All",
    )
    require_success(status, audit)
    print(audit.read_text(), end="", flush=True)


if __name__ == "__main__":
    main()
