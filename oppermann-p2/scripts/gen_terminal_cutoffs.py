#!/usr/bin/env python3
"""Write Lean replay modules for the exact sieve cutoffs in a terminal band."""

import argparse
from pathlib import Path


def raw_origin(q):
    return 88+64*((q-88)//64)


def raw_stage_source(start):
    name = f"MiddleQuarter{start}"
    previous = f"HighQuarterStride{start}" if start<=280 else f"MiddleQuarter{start-64}"
    return f"""import OppermannP2.HalfTableHighD3Stages.{previous}
import OppermannP2.HalfTableQuarterStrideStages

/-! Extend the preceding aligned quarter-score checkpoint. -/

namespace OppermannP2.HalfTable.Packed.{name}
set_option maxHeartbeats 0
set_option maxRecDepth 60000
set_option Elab.async false
set_option trace.Oppermann.packedD3 true

namespace Seed
noncomputable abbrev output := {previous}.output
end Seed

theorem seed_checked : runQuarter4 7229 88 {start-88} HighQuarterSeed.output=some Seed.output :=
  {previous}.joined

checkPackedQuarterStrideStage% 7229, {start}, 64, 8, Seed.output

theorem joined : runQuarter4 7229 88 {start-24} HighQuarterSeed.output=some output :=
  runQuarter4_join 7229 88 {start-88} 64 _ _ _ seed_checked checked

end OppermannP2.HalfTable.Packed.{name}
"""


def raw_cutoff(q):
    start = raw_origin(q)
    name = f"MiddleQuarter{start}"
    previous = (q-start)//8*8
    module = f"import OppermannP2.HalfTableHighD3Stages.{name}"
    rows = f"{name}.row{previous}" if previous else f"{name}.Seed.output"
    proved = f"{name}.checked{previous}" if previous else "rfl"
    return module, start, previous, rows, proved


def d3_cutoff(q):
    start = 664 + 64*((q-665)//64)
    end = min(start+64, 1436)
    previous = (q-start)//8*8
    name = f"HighQuarterStride{end}From664"
    source = f"import OppermannP2.HalfTableHighD3Stages.{name}"
    if q == end:
        return source, f"noncomputable abbrev output := {name}.output\n", f"{name}.joined"
    if previous == 0:
        if start == 664:
            rows, proved = "HighQuarterSeed664.output", "rfl"
        else:
            prior = f"HighQuarterStride{start}From664"
            rows, proved = f"{prior}.output", f"{prior}.joined"
    else:
        rows = f"{name}.row{previous}"
        if start == 664:
            proved = f"{name}.checked{previous}"
        else:
            prior = f"HighQuarterStride{start}From664"
            proved = (f"runQuarter4_join 7229 664 {start-664} {previous} _ _ _ "
                      f"{prior}.joined {name}.checked{previous}")
    extra = q-start-previous
    if extra == 0:
        return source, f"noncomputable abbrev output := {rows}\n", proved
    at = start+previous
    return (
        source,
        f"checkPackedQuarterStrideStage% 7229, {at}, {extra}, {extra}, {rows}\n",
        f"runQuarter4_join 7229 664 {at-664} {extra} _ _ _ ({proved}) checked",
    )


def a8_cutoff(q):
    block = q//256*256
    previous = q//16*16
    imports = [f"import NoPsiA8Replay.Join{block}"]
    if previous > block:
        begin = block+32*((previous-block-1)//32)
        imports += [f"import NoPsiA8Replay.Batch{begin}_{begin+32}"]
    replay = ""
    if q != previous:
        namespace = f"OppermannP2.TailA8Repriced.NoFinitePsi.Block{block}"
        replay = f"""namespace {namespace}
set_option maxRecDepth 100000
set_option maxHeartbeats 0
set_option exponentiation.threshold 1000000
replayA8NoPsi {previous} through {q}
end {namespace}
"""
    proof = f"joined{block}" if q == block else f"Block{block}.at{q} joined{block}"
    return "\n".join(imports), replay, proof


def emit(q):
    if q < 664:
        d3_import, origin, previous, rows, checked = raw_cutoff(q)
        if q == origin+previous:
            d3, d3_proof = f"noncomputable abbrev output := {rows}\n", checked
        else:
            extra = q-origin-previous
            d3 = f"checkPackedQuarterStrideStage% 7229, {origin+previous}, {extra}, {extra}, {rows}\n"
            d3_proof = f"runQuarter4_join 7229 {origin} {previous} {extra} _ _ _ ({checked}) checked"
        prefix = f"MiddleQuarter{origin}.Seed.output"
        method = (f"HighD3QuarterStride.table_sound_from88 (n:=n) (A:=A) (a:=a) (len:={q-88}) "
                  f"large master height (runQuarter4_join 7229 88 {origin-88} {q-origin} _ _ _ "
                  f"MiddleQuarter{origin}.seed_checked replay_checked)")
    else:
        origin,prefix = 664,"HighQuarterSeed664.output"
        d3_import, d3, d3_proof = d3_cutoff(q)
        method = (f"HighD3QuarterStride.table_sound_checked (n:=n) (A:=A) (a:=a) (len:={q-664}) "
                  "large master height replay_checked")
    a8_import, a8, a8_proof = a8_cutoff(q)
    return f"""import OppermannP2.HalfTableHighD3QuarterStride
{d3_import}
{a8_import}

/-! Checked cofactor and Rosser cutoffs for a terminal D9 band. -/

{a8}
namespace OppermannP2.TailA8Repriced.NoFinitePsi
set_option maxRecDepth 100000
set_option maxHeartbeats 0
theorem terminalCheckpoint{q} : type_of% ({a8_proof}) := {a8_proof}
end OppermannP2.TailA8Repriced.NoFinitePsi

namespace OppermannP2.HalfTable.Packed.TerminalCutoff{q}

set_option Elab.async false
set_option maxRecDepth 60000
set_option maxHeartbeats 0
set_option exponentiation.threshold 18000

{d3}
theorem replay_checked : runQuarter4 7229 {origin} {q-origin} {prefix}=some output :=
  {d3_proof}

theorem table_sound {{n A a : ℕ}} (large : 2^48 ≤ n) (master : a ≤ 14432)
    (height : 2^a ≤ ((n+1)^2-1)^4) :
    Bounds (2*(14432-a)+16) n A 28913 (quarterPrefix {q}) (expandQuarter output) :=
  {method}

#print axioms table_sound
#print axioms TailA8Repriced.NoFinitePsi.terminalCheckpoint{q}

end OppermannP2.HalfTable.Packed.TerminalCutoff{q}
"""

def aligned_checkpoint(q):
    if q < 664:
        module, _, _, rows, checked = raw_cutoff(q)
        return module, rows, checked
    if q == 664:
        return ("import OppermannP2.HalfTableHighD3Stages.HighQuarterSeed664",
                "HighQuarterSeed664.output", "rfl")
    if q <= 1432:
        module, line, proof = d3_cutoff(q)
        rows = line.removeprefix("noncomputable abbrev output := ").strip()
        return module, rows, proof
    if q == 1440:
        return ("import OppermannP2.HalfTableHighD3Stages.TerminalStride1504",
                "HighD3RefundPilot.output", "TerminalStride1504.initial")
    end = 1504 if q <= 1504 else 1560
    start = 1440 if q <= 1504 else 1504
    name = f"TerminalStride{end}"
    module = f"import OppermannP2.HalfTableHighD3Stages.{name}"
    if q == end:
        return module, f"{name}.output", f"{name}.replay_checked"
    length = q-start
    base = f"{name}.initial" if q <= 1504 else "TerminalStride1504.replay_checked"
    return (module, f"{name}.row{length}",
            f"runQuarter4_join 7229 664 {start-664} {length} _ _ _ {base} {name}.checked{length}")


def emit_aligned(low, high, name=None):
    ns = name or f"TerminalAligned{high}"
    checkpoints = [aligned_checkpoint(q) for q in range(low, high+1, 8)]
    imports = "\n".join(sorted({module for module, _, _ in checkpoints}))
    rows = ",\n  ".join(row for _, row, _ in checkpoints)
    if low < 664:
        return emit_mixed_aligned(ns,low,high,checkpoints,imports,rows)
    proofs = "\n".join(f"  · exact {proof}" for _, _, proof in checkpoints)
    return f"""import OppermannP2.HalfTableHighD3QuarterStride
{imports}

/-! Reuse the checked cofactor rows at the aligned right sides of the rectangles. -/

namespace OppermannP2.HalfTable.Packed.{ns}

set_option Elab.async false
set_option maxRecDepth 60000
set_option maxHeartbeats 3000000

noncomputable def rows : Fin {len(checkpoints)} → Rows := ![
  {rows}]

theorem replay_checked (i : Fin {len(checkpoints)}) :
    runQuarter4 7229 664 ({low-664}+8*i.val) HighQuarterSeed664.output=some (rows i) := by
  fin_cases i
{proofs}

theorem table_sound (i : Fin {len(checkpoints)}) {{n A a : ℕ}}
    (large : 2^48 ≤ n) (master : a ≤ 14432) (height : 2^a ≤ ((n+1)^2-1)^4) :
    Bounds (2*(14432-a)+16) n A 28913 (quarterPrefix ({low}+8*i.val)) (expandQuarter (rows i)) := by
  have valid := HighD3QuarterStride.table_sound_checked (n:=n) (A:=A) (a:=a)
    (len:={low-664}+8*i.val) large master height (replay_checked i)
  rwa [show 664+({low-664}+8*i.val)={low}+8*i.val by omega] at valid

#print axioms table_sound

end OppermannP2.HalfTable.Packed.{ns}
"""


def emit_mixed_aligned(ns, low, high, checkpoints, imports, rows):
    lines = []
    for q,(_,_,proof) in zip(range(low,high+1,8),checkpoints):
        if q < 664:
            start = raw_origin(q)
            sound = (f"HighD3QuarterStride.table_sound_from88 (len:={q-88}) large master height "
                     f"(runQuarter4_join 7229 88 {start-88} {q-start} _ _ _ "
                     f"MiddleQuarter{start}.seed_checked ({proof}))")
        else:
            sound = (f"HighD3QuarterStride.table_sound_checked (len:={q-664}) "
                     f"large master height ({proof})")
        lines.append(f"  · exact {sound}")
    proofs = "\n".join(lines)
    return f"""import OppermannP2.HalfTableHighD3QuarterStride
{imports}

/-! Aligned physical rows spanning more than one reference checkpoint. -/

namespace OppermannP2.HalfTable.Packed.{ns}
set_option maxRecDepth 60000
set_option maxHeartbeats 3000000
set_option Elab.async false

noncomputable def rows : Fin {len(checkpoints)} → Rows := ![
  {rows}]

theorem table_sound (i : Fin {len(checkpoints)}) {{n A a : ℕ}}
    (large : 2^48 ≤ n) (master : a ≤ 14432) (height : 2^a ≤ ((n+1)^2-1)^4) :
    Bounds (2*(14432-a)+16) n A 28913 (quarterPrefix ({low}+8*i.val)) (expandQuarter (rows i)) := by
  fin_cases i
{proofs}

#print axioms table_sound
end OppermannP2.HalfTable.Packed.{ns}
"""


def main():
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("cutoffs", nargs="*", type=int)
    parser.add_argument("--aligned", nargs=2, type=int, metavar=("LOW", "HIGH"))
    parser.add_argument("--middle-anchor", nargs="+", type=int, metavar="CUTOFF")
    args = parser.parse_args()
    path = Path(__file__).resolve().parents[1] / "OppermannP2/HalfTableHighD3Stages"
    for base in args.middle_anchor or []:
        if not 152<=base<=600 or raw_origin(base)!=base:
            parser.error("middle anchors lie in [152,600] with increment 64")
        (path / f"MiddleQuarter{base}.lean").write_text(raw_stage_source(base))
    for q in args.cutoffs:
        if not 256 <= q <= 1436 or q == 664:
            parser.error("cutoffs must lie in [256, 1436] and differ from the exact seed 664")
        (path / f"TerminalCutoff{q}.lean").write_text(emit(q))
    if args.aligned:
        low, high = args.aligned
        if not 744 <= low <= high <= 1560 or low % 8 or high % 8:
            parser.error("aligned endpoints must be multiples of eight in [744, 1560]")
        (path / f"TerminalAligned{high}.lean").write_text(emit_aligned(low, high))


if __name__ == "__main__":
    main()
