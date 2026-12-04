"""Build independent Lean modules for the 540 front deductions, grouped by cutoff."""
import argparse
import concurrent.futures
import shutil
import subprocess
import tempfile
from pathlib import Path

ROOT = Path(__file__).resolve().parents[1]
OUTPUT = ROOT / "LegendreP2" / "DyadicFront"


def groups():
    result = {}
    for height in range(524, 956):
        z = (404 * height + 500) // 1000
        result.setdefault(z, []).append(height)
    return result


def anchor_scores():
    anchors = (ROOT / "dyadic-data" / "refund-anchors.rows").read_text().splitlines()
    return {int(line.split()[0]) for line in anchors}


def write_source(path, lines):
    content = "\n".join(lines)
    if not path.exists() or path.read_text() != content:
        path.write_text(content)


def write_modules(table, anchors):
    OUTPUT.mkdir(exist_ok=True)
    for z, heights in table.items():
        namespace = f"LegendreP2.DyadicBlockMachine.Trace.FrontReplay.Cut{z}"
        options = ["@[expose] public section", "", f"namespace {namespace}", "set_option maxHeartbeats 0", "set_option maxRecDepth 100000"]
        cutoff = ["module", "", "public import LegendreP2.DyadicFrontFastBatch", "", *options, f"prepareDirectModel {z}"]
        rest = ["module", "", f"public import LegendreP2.DyadicFront.Cut{z}", "", *options]
        for h in heights:
            cutoff.append(f"loadFrontHeight {h}")
            for a in range(4*h, 4*h + (4 if h < 560 else 1)):
                (cutoff if a in anchors else rest).append(f"verifyDirectScore {a}")
        write_source(OUTPUT / f"Cut{z}.lean", [*cutoff, f"end {namespace}", ""])
        write_source(OUTPUT / f"Rest{z}.lean", [*rest, f"end {namespace}", ""])


def build_group(z, logs, lake, all_rows):
    stem = "Rest" if all_rows else "Cut"
    target = f"LegendreP2.DyadicFront.{stem}{z}"
    log = logs / f"{stem.lower()}-{z}.log"
    with log.open("w") as out:
        run = subprocess.run([lake, "build", target], cwd=ROOT, stdout=out, stderr=subprocess.STDOUT)
    if run.returncode:
        raise RuntimeError(f"{target} failed. Read {log}")
    return z


if __name__ == "__main__":
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("--jobs", type=int, default=2)
    parser.add_argument("--first-cut", type=int, default=212)
    parser.add_argument("--last-cut", type=int, default=386)
    parser.add_argument("--logs", type=Path)
    parser.add_argument("--write-only", action="store_true")
    parser.add_argument("--all-rows", action="store_true", help="also check every non-anchor row")
    args = parser.parse_args()
    table = groups()
    if args.jobs < 1 or not 212 <= args.first_cut <= args.last_cut <= 386:
        parser.error("invalid cutoff range or worker count")
    anchors = anchor_scores()
    cuts = {(404*(a//4)+500)//1000 for a in anchors}
    write_modules(table, anchors)
    if not args.write_only:
        lake = shutil.which("lake") or str(Path.home() / ".elan" / "bin" / "lake")
        logs = args.logs or Path(tempfile.mkdtemp(prefix="legendre-front-"))
        logs.mkdir(parents=True, exist_ok=True)
        print(f"Build logs in {logs}", flush=True)
        queue = iter(z for z in table if args.first_cut <= z <= args.last_cut and (args.all_rows or z in cuts))
        with concurrent.futures.ThreadPoolExecutor(max_workers=args.jobs) as pool:
            active = set()
            for _ in range(args.jobs):
                z = next(queue, None)
                if z is not None:
                    active.add(pool.submit(build_group, z, logs, lake, args.all_rows))
            while active:
                done, active = concurrent.futures.wait(active, return_when=concurrent.futures.FIRST_COMPLETED)
                for task in done:
                    print(f"Verified cutoff {task.result()}", flush=True)
                    z = next(queue, None)
                    if z is not None:
                        active.add(pool.submit(build_group, z, logs, lake, args.all_rows))
