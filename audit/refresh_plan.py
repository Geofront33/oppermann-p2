#!/usr/bin/env python3
"""Refresh the current release plan using Lean's import parser."""

import argparse
import json
from os.path import normpath
from pathlib import Path
import re
import subprocess
from tempfile import TemporaryDirectory

ROOT = Path(__file__).resolve().parents[1]
PROOF = ROOT / "oppermann-p2"
PLAN = ROOT / "module-plan.json"
TARGET = "OppermannP2.Analytic.VerifiedTarget"
PATH_PART = r'"([^"\\\n]+)"'
PATH_JOIN = r'(?:"[^"\\\n]+"\s*/\s*)*"[^"\\\n]+"'


def source_index():
    sources = {}

    def add(root, source):
        module = ".".join(source.relative_to(root).with_suffix("").parts)
        if module in sources:
            raise ValueError(f"Duplicate source for {module}: {source}")
        sources[module] = {"source": source.relative_to(ROOT).as_posix(), "imports": []}

    add(PROOF, PROOF / "OppermannP2.lean")
    for source in PROOF.glob("*.lean"):
        if source.name != "OppermannP2.lean":
            add(PROOF, source)
    directories = (
        (PROOF, PROOF / "OppermannP2"),
        (PROOF / "generated", PROOF / "generated"),
        (ROOT / "legendre-p2/lean", ROOT / "legendre-p2/lean/LegendreP2"),
        (ROOT / "vendor/grh-compact/src", ROOT / "vendor/grh-compact/src"),
        (ROOT / "vendor/schoenfeld-rh-lean", ROOT / "vendor/schoenfeld-rh-lean"),
    )
    for root, directory in directories:
        for source in directory.rglob("*.lean"):
            if not source.is_relative_to(PROOF / "generated/spaced"):
                add(root, source)
    return sources


def read_imports(lean, sources):
    with TemporaryDirectory(prefix="oppermann-imports-") as directory:
        index = Path(directory) / "sources.json"
        index.write_text(json.dumps({"modules": sources}))
        lines = subprocess.check_output(
            [lean, "--run", "audit/CheckSourcePlan.lean", "--read-imports", str(index)],
            cwd=ROOT, text=True,
        ).splitlines()
    for line in lines:
        module, imports = json.loads(line)
        sources[module]["imports"] = sorted(set(imports))


def reachable(sources):
    seen = set()
    external = set()
    pending = [TARGET]
    while pending:
        module = pending.pop()
        if module in sources:
            if module not in seen:
                seen.add(module)
                pending.extend(sources[module]["imports"])
        else:
            external.add(module)
    return seen, external


def archive_inputs(modules, additional):
    """Keep the v1 support files read by the selected source and add explicit inputs."""
    known = set()
    for manifest in ("SHA256SUMS", "REPLAY-SUPPORT-SHA256SUMS"):
        known.update(line.rstrip().split("  ", 1)[1] for line in (ROOT / manifest).read_text().splitlines())
    inputs = set(additional)
    outputs = set()
    for row in modules.values():
        source = ROOT / row["source"]
        body = source.read_text()
        for literal in re.findall(r'"([^"\\\n]*\/[^"\\\n]*)"', body):
            if literal.startswith("generated-outputs/"):
                outputs.add(Path(literal).parent.as_posix())
            path = Path(normpath(PROOF / literal))
            if path.is_relative_to(ROOT):
                relative = path.relative_to(ROOT).as_posix()
                if relative in known and not relative.endswith(".lean"):
                    inputs.add(relative)
                if re.fullmatch(r"(?:data|generated-inputs|initial-data|greaves-data)/[\w./-]+", literal):
                    inputs.add(relative)
        for expression in re.findall(r"\binclude_(?:str|bytes)\s+(" + PATH_JOIN + ")", body):
            path = source.parent.joinpath(*re.findall(PATH_PART, expression))
            inputs.add(Path(normpath(path)).relative_to(ROOT).as_posix())
        for height in re.findall(r"\bterminalSpatialLevels%\s+(\d+)", body):
            inputs.add(f"oppermann-p2/data/terminal-{height}.levels")
        for height in re.findall(r"\bterminalSpatialChoice(?:Blocks|s)%\s+(\d+)", body):
            inputs.add(f"oppermann-p2/data/terminal-{height}.spatial.tsv")
        for score in re.findall(r"\bscoreSectionStart\s+(\d+)", body):
            inputs.add(f"legendre-p2/lean/dyadic-data/scored-starts/{score}.bin")
        if re.search(r"\bverifyScoredSlab\s+\d+", body):
            inputs.add("legendre-p2/lean/dyadic-data/scored-sieve-maxima.bin")
        # These readers construct filenames relative to their source with the path operator.
        for expression in re.findall(r"IO\.FS\.read(?:Bin)?File[^\n]*?/\s*(" + PATH_JOIN + ")", body):
            path = source.parent.joinpath(*re.findall(PATH_PART, expression))
            relative = Path(normpath(path)).relative_to(ROOT).as_posix()
            if relative in known:
                inputs.add(relative)
    return sorted(inputs), sorted(outputs)


def main():
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("--lean", default="lean", help="Lean 4.35.0 executable")
    parser.add_argument("--fragment", action="append", default=[], help="root-relative source fragment")
    parser.add_argument("--input-list", type=Path, help="additional root-relative runtime inputs, one per line")
    args = parser.parse_args()
    lean = subprocess.check_output([args.lean, "--print-prefix"], cwd=PROOF, text=True).strip()
    lean = str(Path(lean) / "bin/lean")
    sources = source_index()
    fragments = {}
    for name in args.fragment:
        fragment = json.loads((ROOT / name).read_text())["modules"]
        fragments.update(fragment)
    for module in fragments:
        sources.pop(module, None)
    read_imports(lean, sources)
    all_sources = sources | fragments
    seen, external = reachable(all_sources)
    if not fragments.keys() <= seen:
        raise ValueError(f"Source fragment contains unreachable module {min(fragments.keys() - seen)}")
    modules = {name: sources[name] for name in sorted(seen & sources.keys())}
    for row in modules.values():
        row["imports"] = [dependency for dependency in row["imports"] if dependency in seen]
    additional = [] if args.input_list is None else args.input_list.read_text().splitlines()
    inputs, outputs = archive_inputs(modules, additional)
    plan = {
        "target": TARGET,
        "modules": modules,
        "module_fragments": args.fragment,
        "external": sorted(external),
        "inputs": inputs,
        "output_directories": outputs,
    }
    PLAN.write_text(json.dumps(plan, indent=2, ensure_ascii=False) + "\n")
    print(f"{len(seen)} source modules, {len(inputs)} shared input files, {len(external)} external imports.")


if __name__ == "__main__":
    main()
