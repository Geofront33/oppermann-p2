#!/usr/bin/env python3
"""Generate and kernel-check the thirteen ordinary Rosser support channels."""

import argparse
import os
from pathlib import Path
import subprocess


REPLAY = '''import PROFILE_MODULE
START_IMPORT

set_option compiler.relaxedMetaCheck true
set_option maxRecDepth 60000
set_option maxHeartbeats 0
set_option exponentiation.threshold 1000000
set_option Elab.async false

namespace CoarseProfileReplay.CHANNEL

open Lean Meta Elab Command
open OppermannP2.D9CoarseProfile
open LegendreP2.Rosser.Groups ModelBank VectorWords

def spec : ModelBank.Parameters := PROFILE_PARAMETERS WIDTH (fun _ _ => 2^53)

elab "checkChannel " num:num : command => liftTermElabM do
  let chan := num.getNat
  let ns ← getCurrNamespace
  REPLAY_STEP
  addDecl (.defnDecl {
    name := ns ++ `terminal
    levelParams := []
    type := mkConst ``Words
    value := wordsExpr out
    hints := .abbrev
    safety := .safe })
  let run := mkAppN (mkConst ``ModelBank.segment) #[mkConst ``spec, mkNatLit chan, mkNatLit START_SCORE,
    (START_EXPR), mkNatLit LENGTH]
  let result := mkApp2 (mkConst ``Option.some [.zero]) (mkConst ``Words) (mkConst (ns ++ `terminal))
  let ty ← mkEq run result
  addDecl (.thmDecl { name := ns ++ `PIECE_NAME, type := ty, value := checked, levelParams := [] })
  let words := (List.range WIDTH).map (fun j => toString (out.cell WIDTH true j))
  IO.FS.writeFile "COSTS" (String.intercalate "\\n" words ++ "\\n")

checkChannel NUMBER
JOIN_PROOF
#print axioms checked

end CoarseProfileReplay.CHANNEL
'''


def main():
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("output", type=Path)
    parser.add_argument("--score", type=int, required=True)
    parser.add_argument("--start-score", type=int, default=0)
    parser.add_argument("--width", type=int, default=1932)
    parser.add_argument("--memory", type=int, default=11000)
    parser.add_argument("--compact", action="store_true",
                        help="use the checked compact reciprocal coefficients")
    args = parser.parse_args()
    if not 0 <= args.start_score < args.score <= 8192 or args.width < 1148:
        parser.error("require 0 ≤ start-score < score ≤ 8192 and width ≥ 1148")

    root = args.output.resolve()
    directory = root / "CoarseProfileReplay"
    directory.mkdir(parents=True, exist_ok=True)
    env = os.environ.copy()
    env["LEAN_PATH"] = os.pathsep.join((str(root), env.get("LEAN_PATH", "")))
    env["LEAN_NUM_THREADS"] = "1"

    profile_name = "CompactWidth" if args.compact else "Width"
    profile_module = "D9CoarseCompactProfile" if args.compact else "D9CoarseProfile"
    profile_parameters = "compactParameters" if args.compact else "parameters"
    for chan in range(1, 14):
        name = f"{profile_name}{args.width}Score{args.score}Channel{chan}"
        source = directory / f"{name}.lean"
        product = directory / f"{name}.olean"
        costs = directory / f"{name}.txt"
        if product.is_file() and costs.is_file():
            print(f"Reusing {name}", flush=True)
            continue
        if args.start_score:
            previous = f"CoarseProfileReplay.{profile_name}{args.width}Score{args.start_score}Channel{chan}"
            start_import = f"import {previous}"
            replay = f'''let info ← getConstInfo ``{previous}.terminal
  let fields := info.value!.getAppArgs
  let some low := LegendreP2.ProofNumeral.read? fields[0]! | throwError "invalid lower word"
  let some high := LegendreP2.ProofNumeral.read? fields[1]! | throwError "invalid upper word"
  let (out, checked) ← certifySegment ns spec (mkConst ``spec) chan {args.start_score} {args.score-args.start_score} ⟨low,high⟩'''
            start_expr = f"mkConst ``{previous}.terminal"
            piece_name = "checkedTail"
            join = f'''theorem checked : ModelBank.segment spec {chan} 0 (initial {args.width} {chan}) {args.score} = some terminal :=
  @append_checked spec {chan} {args.start_score} {args.score-args.start_score} (initial {args.width} {chan})
    {previous}.terminal terminal {previous}.checked checkedTail
'''
        else:
            start_import = ""
            replay = '''let start := initial WIDTH chan
  let (out, checked) ← certifySegment ns spec (mkConst ``spec) chan 0 SCORE start'''
            start_expr = "mkApp2 (mkConst ``OppermannP2.D9CoarseProfile.initial) (mkNatLit WIDTH) (mkNatLit chan)"
            piece_name = "checked"
            join = ""
        rendered = (REPLAY.replace("PROFILE_MODULE", f"OppermannP2.Analytic.{profile_module}")
                    .replace("PROFILE_PARAMETERS", profile_parameters)
                    .replace("START_IMPORT", start_import).replace("REPLAY_STEP", replay)
                    .replace("START_SCORE", str(args.start_score)).replace("START_EXPR", start_expr)
                    .replace("LENGTH", str(args.score-args.start_score)).replace("PIECE_NAME", piece_name)
                    .replace("JOIN_PROOF", join)
                    .replace("WIDTH", str(args.width)).replace("SCORE", str(args.score))
                    .replace("CHANNEL", name).replace("NUMBER", str(chan))
                    .replace("COSTS", str(costs).replace("\\", "\\\\").replace('"', '\\"')))
        source.write_text(rendered)
        subprocess.run(["lean", "-j1", f"-M{args.memory}", "--root", str(root),
                        "-o", str(product), str(source)], env=env, check=True)
        print(f"Checked {name}", flush=True)


if __name__ == "__main__":
    main()
