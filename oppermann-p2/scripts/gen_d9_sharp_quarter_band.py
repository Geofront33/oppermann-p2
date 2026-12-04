#!/usr/bin/env python3
"""Join an existing sharp weighted ledger across a set of physical endpoint panels."""

import argparse
from fractions import Fraction
import json
from pathlib import Path
import re

from gen_d9_cutoff333_band import write_source
from gen_terminal_bands import ANALYTIC


def replace_numbers(source, values):
    substitutions = {str(old): str(new) for old, new in values.items()}
    pattern = r"(?<!\d)(?:" + "|".join(substitutions) + r")(?!\d)"
    return re.sub(pattern, lambda match: substitutions[match[0]], source)


def reserve_for(ledger, endpoints, stop):
    start = ledger["score"]
    Y,H = ledger["trim"],ledger["harmonic"]
    S,R = endpoints["spatial"],endpoints["rounding"]
    rows = [panel for panel in endpoints["panels"] if panel["score"] < stop]
    if not rows or rows[0]["score"] != start:
        raise ValueError("the panels must start at the ledger score")
    past = [p["score"] for p in rows[1:]] + [stop]
    bounds = []
    for p,b in zip(rows,past):
        a,B,T,F = (p[k] for k in ("score", "rough", "late", "refund"))
        for here in (a,b-1):
            margin = Fraction(B*(3*Y-here-1),Y)-H-T-1+F-R-2-S*Fraction(9371,10000)**(here-start)
            bounds.append(margin.numerator//margin.denominator)
    reserve = (min(bounds)-1)//1_000_000*1_000_000
    if reserve <= 0:
        raise ValueError("the chosen panels have no positive million-unit reserve")
    return reserve, list(zip(rows,past))


def height_source(ledger, endpoints, tag):
    a,z,y = (ledger[k] for k in ("score", "cutoff", "trim"))
    first,split = ledger["charges"][0][0],ledger["charges"][-1][0]+1
    source = (ANALYTIC/"D9WeightedLedgerHeight620.lean").read_text()
    source = source.replace("D9WeightedLedger620",f"D9WeightedLedger{tag}").replace(
        "D9Terminal.H620",f"D9Terminal.H{tag}")
    source = source.replace("height-620",f"score-{a}").replace("D9CoarseWeightedHeight\n","D9CoarseWeightedSharpHeight\n")
    source = source.replace("weightedMarkedWord","sharpWeightedMarkedWord").replace(
        "weighted_marked_sound_height anchor n A i (level i) 620 a",
        f"sharp_weighted_marked_sound_height anchor n A i (level i) {a} a")
    if ledger.get("separate_norms"):
        source = source.replace("D9CoarseWeightedSharpHeight", "D9CoarseWeightedShiftedHeight")
        source = source.replace("sharpWeightedMarkedWord", "shiftedWeightedMarkedWord")
        source = source.replace("sharp_weighted_marked_sound_height", "shifted_weighted_marked_sound_height")
    return replace_numbers(source, {2480:a,256:z,1211:y,64:first,282:split,
        436:endpoints["rounding"],53148220560:endpoints["spatial"]})


def band_source(ledger, endpoints, tag, stop):
    first,z,Y,H = (ledger[k] for k in ("score","cutoff","trim","harmonic"))
    left,split = ledger["charges"][0][0],ledger["charges"][-1][0]+1
    end_bit = (Y-1)//4+1
    tail = (2*(14432-(stop-1))+19)//4+4*split+1
    reserve,panels = reserve_for(ledger,endpoints,stop)
    refund_needs_side = any(panel.get("refund_requires_side") for panel,_ in panels)
    S,rounding = endpoints["spatial"],endpoints["rounding"]
    base=(ANALYTIC/"D9WeightedBand620.lean").read_text()
    head=base[:base.index("private theorem rough2480_eq")]
    for name in ("D9WeightedLedgerHeight", "D9WeightedPairs", "D9Terminal.H", "D9TerminalNumbers"):
        head=head.replace(f"{name}620",f"{name}{tag}")
    head=head.replace("two quarter-score endpoint panels","physical endpoint panels")
    head=head.replace("TerminalCutoff256",f"TerminalCutoff{z}")
    head=replace_numbers(head,{168:z-88,2483:stop,282:split,303:end_bit,
        256:z,1211:Y,2480:first,7108:tail})
    extra_imports = dict.fromkeys(panel["refund_module"] for panel,_ in panels if "refund_module" in panel)
    if extra_imports:
        head = "".join(f"import {module}\n" for module in extra_imports)+head
    specs=[]
    branches=[]
    for k,(panel,past) in enumerate(panels):
        a,B,T,F = (panel[key] for key in ("score","rough","late","refund"))
        specs.append(f"""private theorem rough{a}_eq : rough {a} = {B} := by decide +kernel
private theorem top{a}_eq : top {a} = {T} := by decide +kernel

private theorem margin{a}_left :
    {reserve} < quarterEnvelopeMargin {B} {Y} {first} {H}
      {T} 1 {F} {S} 0 {rounding} ({a-first}:ℕ) := by
  norm_num [quarterEnvelopeMargin,quarterSlowRatio,quarterFastRatio,Real.rpow_natCast]

private theorem margin{a}_right :
    {reserve} < quarterEnvelopeMargin {B} {Y} {first} {H}
      {T} 1 {F} {S} 0 {rounding} ({past-1-first}:ℕ) := by
  norm_num [quarterEnvelopeMargin,quarterSlowRatio,quarterFastRatio,Real.rpow_natCast]

""")
        final = k == len(panels)-1
        if not final:
            branches.append(f"  by_cases before{past} : a<{past}\n")
        refund_score = panel.get("refund_score", a)
        refund_name = f"refund{refund_score}"
        if "refund_namespace" in panel:
            refund_name = f"{panel['refund_namespace']}.{refund_name}"
        if refund_score > a:
            raise ValueError("an older refund cannot start above the physical panel score")
        lead, indent = ("  ","  ") if final else ("  · ","    ")
        side_binder = " side" if panel.get("refund_requires_side") else " _side" if refund_needs_side else ""
        side_arg = " side" if panel.get("refund_requires_side") else ""
        branches.append(f"""{lead}refine verified_panel (first:={a}) (past:={past}) (B:={B}) (T:={T}) (F:={F})
{indent}  (by decide) (by omega) (by omega) (by decide) lo hi
{indent}  rough{a}_eq top{a}_eq ?_ margin{a}_left margin{a}_right
{indent}intro A large one{side_binder}
{indent}exact {refund_name} large one{side_arg} ((Nat.pow_le_pow_right (by decide) (by omega : {refund_score}≤a)).trans lo) (by omega)
""")
    core=base[base.index("private theorem verified_panel"):base.index("private theorem verified_score_cell")]
    core=replace_numbers(core,{2480:first,2483:stop,256:z,1211:Y,282:split,64:left,
        275000000:reserve,8227519452828:H,53148220560:S,436:rounding})
    if refund_needs_side:
        core=core.replace("(credit : ∀ A, 2^48≤n → 1≤A →",
            "(credit : ∀ A, 2^48≤n → 1≤A → (A=n^2 ∨ A=n*(n+1)) →")
        core=core.replace("exact credit A large left", "exact credit A large left side")
    tail=f"""private theorem verified_score_cell {{n a : ℕ}} (first : {first}≤a) (last : a<{stop})
    (lo : 2^a≤((n+1)^2-1)^4) (hi : ((n+1)^2-1)^4<2^(a+1)) : HoldsAt n := by
{"".join(branches)}
theorem weighted_verified_band {{n : ℕ}} (lo : 2^{first}≤((n+1)^2-1)^4)
    (hi : ((n+1)^2-1)^4<2^{stop}) : HoldsAt n :=
  QuarterReadouts.of_quarter_height_cells (fun _ => verified_score_cell) lo hi

#print axioms weighted_verified_band

end OppermannP2.D9Terminal.H{tag}
"""
    return head+"".join(specs)+core+tail


def main():
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("ledger", type=Path)
    parser.add_argument("endpoints", type=Path)
    parser.add_argument("tag")
    parser.add_argument("stop_score", type=int)
    args=parser.parse_args()
    ledger=json.loads(args.ledger.read_text())
    endpoints=json.loads(args.endpoints.read_text())
    write_source(ANALYTIC/f"D9WeightedLedgerHeight{args.tag}.lean",
                 height_source(ledger,endpoints,args.tag))
    write_source(ANALYTIC/f"D9WeightedBand{args.tag}.lean",
                 band_source(ledger,endpoints,args.tag,args.stop_score))


if __name__ == "__main__":
    main()
