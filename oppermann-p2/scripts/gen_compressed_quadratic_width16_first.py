#!/usr/bin/env python3
"""Generate the selected packed offers for the first width-16 checkpoint."""

import argparse
from hashlib import sha256
from itertools import groupby
from pathlib import Path
from struct import iter_unpack, pack

from gen_compressed_quadratic_width16_window import TERMINAL, signed


ROOT = Path(__file__).resolve().parents[1]
ARCHIVE = Path("data/handoff-2026-12-03/quadratic/bridge-to-d9/width16-window")
LANES = 34176


def generate(checkpoint, root):
    parameters = list(map(int, (checkpoint / "group.txt").read_text().split()))
    if parameters[:3] != [1616, 61, 39]:
        raise ValueError("expected the first width-16 group")
    rows = [tuple(map(signed, row)) for row in iter_unpack("<10Q", (checkpoint / "checkpoint.bin").read_bytes())]
    codes = [word for word, in iter_unpack("<I", (checkpoint / "offer-choices.bin").read_bytes())]
    if len(rows) != TERMINAL or len(codes) != TERMINAL or any(any(row[6:]) for row in rows):
        raise ValueError("unexpected native column dimensions")
    values = [[row[0] for row in rows], [-row[1] for row in rows]]
    routes = []
    for m in range(2):
        for lower in (False, True):
            start = (m+1)*1616
            shift = 4*(2*m+lower)
            field = 2+2*m+lower
            values.append([0]*start+[row[field] for row in rows[start:]])
            route = []
            next_start = start
            for code, addresses in groupby(range(start, TERMINAL), key=lambda s: (codes[s]>>shift)&15):
                count = sum(1 for _ in addresses)
                stop = next_start+count
                if code == 0:
                    route.append((stop, ".neighbor"))
                elif code == 1:
                    route.append((stop, ".fallback"))
                elif 2 <= code <= 7:
                    route.append((stop, f".truncation {code-2}"))
                elif 8 <= code <= 10:
                    route.extend((s+1, f".corner {code} ({rows[s][field]})") for s in range(next_start, stop))
                else:
                    raise ValueError(f"unknown offer code {code}")
                next_start = stop
            routes.append(route)
    out = root / ARCHIVE
    out.mkdir(parents=True, exist_ok=True)
    tape = ARCHIVE / "first-columns.bin"
    raw = b"".join(pack(f"<{LANES}q", *(col+[0]*(LANES-TERMINAL))) for col in values)
    (root / tape).write_bytes(raw)
    (out / "first-SHA256SUM").write_text(f"{sha256(raw).hexdigest()}  first-columns.bin\n")
    lines = [
        "import OppermannP2.HalfTerminalQuadraticPackedUnitInitialRuns",
        "import OppermannP2.HalfTerminalQuadraticPackedWidth16Window", "",
        "/-! Generated from the first native width-16 checkpoint. -/", "",
        "namespace OppermannP2.HalfTerminalQuadratic.PackedWidth16First", "",
        "open LegendreP2 LegendreP2.FiniteSieve PackedUnitInitialRuns PackedUnitReplay",
        "open PackedUnitPrograms (Context)",
        "open PackedWidth16Window (firstGroup)", "",
        "set_option Elab.async false",
        "set_option maxRecDepth 2400",
        "set_option maxHeartbeats 0",
        "set_option exponentiation.threshold 10000000",
        "noncomputable section", "",
    ]
    names = ("hardP","hardN","mark0U","mark0L","mark1U","mark1L")
    for i, name in enumerate(names):
        interpretation = "unsigned" if i < 2 else "signed"
        lines.append(f'private def {name} : ℕ := unitStageColumn% "{tape}" {i} {interpretation}')
    lines.extend([
        "",
        "def output : PackedStage := ⟨⟨hardP,hardN⟩,⟨mark0U,mark0L⟩,⟨mark1U,mark1L⟩,⟨0,0⟩,⟨0,0⟩⟩",
        "def context : Context := ⟨output,output,firstGroup,0,0,39,fun _ => 0⟩", "",
        "theorem hard_checked : Simd.stage HardReplay.ops terminalHigh firstGroup HardReplay.Through1600.output=",
        "    some output.hard := checkPackedUnit% \"width 16 first full hard pair\" (some output.hard)", "",
    ])
    for i, route in enumerate(routes):
        m, lower = divmod(i, 2)
        sign = "false" if lower else "true"
        name = names[i+2][4:]
        lines.append(f"private def route{name} : List PackedUnitThin.Run := [")
        lines.extend(f"  ⟨{stop},{recipe}⟩{',' if j+1 < len(route) else ']'}"
                     for j,(stop,recipe) in enumerate(route))
        lines.extend([
            f"private theorem legal{name} : valid context {m} {sign} {(m+1)*1616} route{name}=true :=",
            f'  checkPackedUnit% "width 16 first route {name}" true',
            f"private theorem prices{name} : checkPrices context {m} {sign} route{name}=true :=",
            f'  checkPackedUnit% "width 16 first prices {name}" true',
            f"private def column{name} : Column context {m} {sign} := ⟨route{name},legal{name},prices{name}⟩",
            "",
        ])
    lines.extend([
        "def columns (m : ℕ) (small : m < 2) (up : Bool) : Column context m up := by",
        "  interval_cases m <;> cases up",
        "  · exact column0L", "  · exact column0U", "  · exact column1L", "  · exact column1U", "",
        "#print axioms hard_checked", "", "end", "end OppermannP2.HalfTerminalQuadratic.PackedWidth16First", "",
    ])
    module = root / "OppermannP2/HalfTerminalQuadraticPackedWidth16First.lean"
    module.parent.mkdir(parents=True, exist_ok=True)
    module.write_text("\n".join(lines))
    print(f"four columns with {sum(map(len,routes))} directed segments")


def main():
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("checkpoint", type=Path)
    parser.add_argument("--root", type=Path, default=ROOT)
    args = parser.parse_args()
    generate(args.checkpoint, args.root)


if __name__ == "__main__":
    main()
