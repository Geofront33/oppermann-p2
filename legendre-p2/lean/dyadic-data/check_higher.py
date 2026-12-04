"""Rebuild or verify the contiguous height 1074–1800 front certificates."""
import argparse
from pathlib import Path
import subprocess

ROOT = Path(__file__).resolve().parents[1]
DATA = ROOT / "dyadic-data"


def main():
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("--generator", type=Path, help="regenerate witnesses using the compiled build_late_anchor.cpp")
    parser.add_argument("--lake", default="lake")
    parser.add_argument("--from-height", type=int, default=1074)
    parser.add_argument("--until-height", type=int, default=1800)
    parser.add_argument("--write-modules", action="store_true")
    parser.add_argument("--skip-build", action="store_true")
    parser.add_argument("--recheck", action="store_true", help="elaborate the source even when a build is cached")
    args = parser.parse_args()
    stop = 1074
    for row in (DATA / "high-anchors.rows").read_text().splitlines():
        height, end, cutoff, y, main_cost, error = map(int, row.split())
        if height != stop or end <= height:
            raise ValueError(f"discontinuous or empty interval at {height}")
        stop = end
        if not args.from_height <= height < args.until_height:
            continue
        file = f"high-{height}.bin"
        if args.generator:
            output = subprocess.check_output(
                [args.generator.resolve(), str(height), str(y), DATA / file, str(cutoff), "3622"], cwd=ROOT, text=True
            )
            if list(map(int, output.split())) != [height, y, main_cost, error]:
                raise ValueError(f"numerical totals changed at {height}")
        if args.write_modules:
            ns = f"LegendreP2.DyadicBlockMachine.Trace.Late.High{height}"
            content = f"""module

public import LegendreP2.DyadicH1800Snapshot

@[expose] public section

namespace {ns}
open HighSnapshot
set_option maxRecDepth 150000
set_option maxHeartbeats 0

prepareHighModel {cutoff}
certifyLateAnchor% {4*height},{cutoff},{y},3622,{cutoff//4},{(y+3)//4-21} from "{file}" via model as front

end {ns}
"""
            path = ROOT / "LegendreP2" / "DyadicLate" / f"High{height}.lean"
            if not path.exists() or path.read_text() != content:
                path.write_text(content)
        if not args.skip_build:
            subprocess.run([args.lake, "build", f"LegendreP2.DyadicLate.High{height}"], cwd=ROOT, check=True)
            if args.recheck or args.generator:
                source = Path("LegendreP2") / "DyadicLate" / f"High{height}.lean"
                subprocess.run([args.lake, "env", "lean", source], cwd=ROOT, check=True)
            print(f"Verified front at height {height}", flush=True)
    if stop != 1800:
        raise ValueError(f"unexpected final endpoint {stop}")


if __name__ == "__main__":
    main()
