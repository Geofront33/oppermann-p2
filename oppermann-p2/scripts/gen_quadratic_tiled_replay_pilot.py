#!/usr/bin/env python3
"""Emit a fresh Lean pilot for consecutive terminal sieve stages.

Reuse an already proved suffix at the same cutoff. Route and output data are
only proposals; check every window in Lean and derive the physical endpoint
from the previous proof. No existing Lean source or certificate is replaced.
"""
import argparse
from pathlib import Path
import re

from gen_compressed_quadratic_unit_batch import load, program
from gen_compressed_quadratic_unit_stage import ROOT


SCOPE = "OppermannP2.HalfTerminalQuadratic.PackedUnitSuffixSound"
TEMPLATE = ROOT / "OppermannP2/HalfTerminalQuadraticPackedUnitWindowTiled1604.lean"


def generate(start, end, anchor_module, anchor_name, prefix):
    if not 1605 <= start <= end or end - start >= 8:
        raise ValueError("choose one to eight unit scores, starting at 1605 or later")
    template = TEMPLATE.read_text()
    template = template[template.index("namespace "):]
    imports = [
        f"import {anchor_module}",
        "import OppermannP2.HalfTerminalQuadraticPackedUnitWindowSound",
        *(f"import OppermannP2.HalfTerminalQuadraticPackedUnitReplayThin{s}" for s in range(start, end + 1)),
    ]
    parts = [*imports, "", "/-! Physically verified consecutive stages on the live suffix from 3977. -/", ""]
    for score in range(start, end + 1):
        _, meta, routes = load(score)
        previous, j = meta["previous_level"], meta["nominal"]
        if previous != score - 1 or meta["previous_index"] != j:
            raise ValueError(f"stage {score} needs a separate proof of nominal-stage alignment")
        anchor = anchor_name if score == start else f"{prefix}{previous}"
        body = template.replace(f"{SCOPE}.Tiled1604", f"{SCOPE}.{prefix}{score}")
        body = body.replace("StageThin1604", f"StageThin{score}").replace("score 1604", f"score {score}")
        body = body.replace("open LegendreP2 LegendreP2.FiniteSieve PackedUnitReplay",
                            "open LegendreP2 LegendreP2.FiniteSieve PackedUnitReplay PackedUnitBatch")
        body = body.replace("StageThin1603.output.suffix cutoff", f"{anchor}.output")
        first = body.index("private def routes :=")
        after = body.index("private def check ", first)
        body = (body[:first] + "\n".join(program(meta, routes, canonical=True))
                + f"\nprivate def schedule := program{score}\n" + body[after:])
        body = body.replace("(level 4)", f"(level {j+1})").replace("(markedAt 4)", f"(markedAt {j+1})")
        first = body.index("cutoff :=\n  sound_from_windows", body.index("theorem verified"))
        after = body.index("\n\n#print axioms verified", first)
        body = body[:first] + f"""cutoff := by
  obtain ⟨_, seedSound, seedAgrees⟩ := {anchor}.verified large fits band scope side
  exact sound_from_windows (previous:={j}) (j:={j}) (by decide) (by decide) (by decide +kernel)
    (by decide) rfl seedSound seedAgrees legal covered large fits band scope side""" + body[after:]
        parts.append(body)
    return "\n".join(parts)


def main():
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("output", type=Path)
    parser.add_argument("start", type=int)
    parser.add_argument("end", type=int)
    parser.add_argument("--anchor-module", default="OppermannP2.HalfTerminalQuadraticPackedUnitWindowTiled1604")
    parser.add_argument("--anchor-name", default="Tiled1604")
    parser.add_argument("--prefix", default="PilotTiled")
    args = parser.parse_args()
    for name in (args.anchor_module, args.anchor_name, args.prefix):
        if not re.fullmatch(r"[A-Za-z_][A-Za-z_0-9]*(\.[A-Za-z_][A-Za-z_0-9]*)*", name):
            parser.error(f"invalid Lean identifier: {name}")
    source = generate(args.start, args.end, args.anchor_module, args.anchor_name, args.prefix)
    with args.output.open("x", encoding="utf-8") as out:
        out.write(source)
    print(args.output)


if __name__ == "__main__":
    main()
