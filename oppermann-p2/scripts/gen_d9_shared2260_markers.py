#!/usr/bin/env python3
"""Reuse the ordinary compact marker proof for the two local Z233 chords."""

import csv
import json
from pathlib import Path
import re
import sys

PROJECT = Path(__file__).resolve().parents[1]
sys.path.insert(0, str(PROJECT))

from generate_d9_compact_ledger import band_shapes
from scripts.gen_d9_shared2260_core import ANALYTIC, ARCHIVE, NAME as COMMON, OLD, replace
from scripts.generate_d9_band_paid_receipts import mark_endpoint_proofs, physical_marks
from scripts.generate_d9_forward_proof import Band

PANELS = PROJECT / "data/compact-d9/bands/2354-2360"
MAX_RECTANGLES_PER_ENDPOINT_BLOCK = 620


def read(path):
    return json.loads(path.read_text())


def local_sources(source, band):
    path = source / "summary.json"
    original = path.read_text()
    summary = json.loads(original)
    summary["panel_heights"] = [band.stop - 1, band.stop]
    path.write_text(json.dumps(summary, indent=2) + "\n")
    try:
        band_shapes(source, marker_chunk=8, pair_chunk=32, reuse_exact_power=True, panel_source=PANELS)
    finally:
        path.write_text(original)

    def patch(name, edit):
        path = band.output / f"{name}.lean"
        path.write_text(edit(path.read_text()))

    common_module = f"OppermannP2.Analytic.{COMMON}"
    patch("Data", lambda text: "import " + common_module + ".PairData\n" + re.sub(
        r"def choiceData :[^\n]+d9VariablePairData%[^\n]+", f"abbrev choiceData := {COMMON}.choiceData", text))

    def shapes(text):
        text = re.sub(rf"^import OppermannP2\.Analytic\.{band.band}\.Choice\d+\n", "", text, flags=re.MULTILINE)
        start = text.index("theorem allChoice")
        end = text.index("#print axioms", start)
        return (f"import {common_module}.CheckedChoices\n" + text[:start] +
                f"theorem allChoice (i : ℕ) (lo : 0 ≤ i) (hi : i < 441) : ChoiceCondition i :=\n"
                f"  {COMMON}.allChoice i lo hi\n\n" + text[end:])

    patch("CheckedShapes", shapes)

    def prices(text):
        text = "import " + common_module + ".Prices\n" + text
        start, end = text.index("def choices"), text.index("def credit")
        return (text[:start] + f"abbrev choices := {COMMON}.choices\n"
                "theorem choice_sound (c : AdaptivePairRepriced.Choice) (listed : c∈choices) :\n"
                f"    ProfileChecked pairBank 233 c := {COMMON}.choice_sound c listed\n\n"
                f"abbrev boxKeys := {COMMON}.boxKeys\n\n" + text[end:])

    patch("Prices", prices)
    patch("Transfer", lambda text: text.replace("tables boxKeys choices markedFor", "tables markedFor"))
    for path in band.output.glob("Choice[0-9]*.lean"):
        path.unlink()
    for name in ("Readouts", "Gross", "PhysicalPairArithmetic", "PhysicalMonotone", "Finish"):
        (band.output / f"{name}.lean").unlink(missing_ok=True)


def axes_and_markers(source, band):
    prefix = f"OppermannP2.Analytic.{band.band}"
    header = f"namespace OppermannP2.{band.band}\n\n"
    end = f"\nend OppermannP2.{band.band}\n"
    band.save("CommonChord", f"""import {prefix}.Prices
import {prefix}.PackedPowers
import OppermannP2.Analytic.AdaptiveD9BandSeparateChords

{header}open Finset AdaptiveD9BandAxes

noncomputable section

abbrev parityLength := axisLength {band.span}
abbrev liftParity (p : Fin 2) (j : Fin (parityLength p)) : Fin {band.span} := lift p j
abbrev firstOrdinal (p : Fin 2) : Fin (parityLength p) := first (by decide : 4 ≤ {band.span}) p
abbrev terminalOrdinal (p : Fin 2) : Fin (parityLength p) := last (by decide : 4 ≤ {band.span}) p

theorem parity_parameters (p : Fin 2) (j : Fin (parityLength p)) :
    localHeight (liftParity p j)={band.start}+p.val+2*j.val ∧ trim (liftParity p j)={band.trim}+j.val :=
  coordinates {band.start} {band.trim} p j

def analyticMarkedFor (power : ℤ→ℕ) (k : Fin {band.span}) : ℕ := ∑ i∈Icc 58 255,markedFor power k i

end
{end}""")
    rows = band.summary["rows"][:-1]
    first_mark = band.last_marker + 1
    marks = physical_marks(source, rows, first_mark)
    final = [max(range(p, band.span, 2)) for p in range(2)]
    receipts = [[sum(marks[k].values()) for k in (p, final[p])] for p in (0, 1)]
    band.save("PaidReceipts", f"""import {prefix}.Prices
import OppermannP2.Analytic.AdaptiveD9BandAxes

{header}open Finset AdaptiveD9BandAxes

set_option Elab.async false
set_option maxHeartbeats 0
set_option maxRecDepth 60000

def firstPhysicalHeight (p : Fin 2) : Fin {band.span} := lift p (first (by decide) p)
def lastPhysicalHeight (p : Fin 2) : Fin {band.span} := lift p (last (by decide) p)

def firstMarkPrice (p : Fin 2) : ℕ := if p.val=0 then {receipts[0][0]} else {receipts[1][0]}
def lastMarkPrice (p : Fin 2) : ℕ := if p.val=0 then {receipts[0][1]} else {receipts[1][1]}

{mark_endpoint_proofs(band.span, band.cutoff, first_mark, marks, final)}
{end}""")
    for name in ("MarkerGeometryBase", "AnalyticRectangleCount", "MarkedChord"):
        band.port(name, {330:band.direct_anchor} if name == "MarkerGeometryBase" else None)
    starts = list(range(band.first_marker,band.last_marker+1,10))
    band.geometry("MarkerGeometry", starts, band.last_marker+1)
    band.port("MarkedRounding", {127:band.mark_norm,2413:19*band.mark_norm,26258654:band.mark_allowance})
    band.save("FastPowers", f"""import {prefix}.PackedPowers
import OppermannP2.Analytic.AdaptiveD9ResiduePower

{header}open BrunBudget

abbrev fastPackedPower := residuePower32

theorem fastPackedPower_eq (m : ℤ) : fastPackedPower m=packedPower m :=
  residuePower32_eq_packed AdaptiveD9CompactBand2000Through2008.exponent_tape_checked m
{end}""")
    band.gross()
    band.mark_tail()
    marked_endpoints(source, band)


def marked_endpoints(source, band):
    prefix = f"OppermannP2.Analytic.{band.band}"
    endpoint = (ANALYTIC / OLD / "EndpointComputations.lean").read_text()
    head = endpoint[:endpoint.index("private def rawPairWord")]
    whole = endpoint[endpoint.index("theorem markedEndpoint_whole"):endpoint.index("theorem pairEndpoint_whole")]
    split = endpoint[endpoint.index("theorem markedEndpoint_split"):endpoint.index("theorem pairEndpoint_split")]
    light = (head+whole+split).replace(OLD, band.band).replace(".SignedEndpoints", ".CommonChord")
    light = light.replace("MarkersAt232", f"MarkersAt{band.cutoff}")
    band.save("EndpointComputations", replace(light, {232:233,9:band.span,197:198}) + f"end\nend OppermannP2.{band.band}\n")
    words = {int(k): v["marks"] for k, v in read(source / "endpoint-components.json").items()}
    indices = sorted(words)
    width = len(words[0])
    if len(indices) != 4 or width != 198 or any(len(values) != width for values in words.values()):
        raise ValueError("Unexpected four endpoint mark component counts")
    with (source / "markers.tsv").open() as stream:
        work = {int(row[1]): max(0, int(row[3])-int(row[4])) for row in csv.reader(stream, delimiter="\t")
                if row[0] == "column"}
    chunks = []
    start = 0
    while start < width:
        count = min(8, width-start)
        while sum(work[58+i] for i in range(start,start+count)) > MAX_RECTANGLES_PER_ENDPOINT_BLOCK:
            count -= 1
        if count == 0:
            raise ValueError(f"A single column exceeded the marker endpoint budget at {58+start}")
        chunks.append((start,count))
        start += count
    active_files = {f"MarkedEndpoint{start}.lean" for start, _ in chunks}
    for path in band.output.glob("MarkedEndpoint*.lean"):
        if re.fullmatch(r"MarkedEndpoint\d+\.lean", path.name) and path.name not in active_files:
            path.unlink()
    prefix_end = "namespace OppermannP2." + band.band
    for start, count in chunks:
        checks = "\n\n".join(f"theorem mark{idx}_{start} : markedEndpointPart ⟨{idx},by decide⟩ {58+start} {count}="
                             f"{sum(words[idx][start:start+count])} := by decide +kernel" for idx in indices)
        band.save(f"MarkedEndpoint{start}", f"import {prefix}.EndpointComputations\n\n{prefix_end}\n\n"
                  f"set_option Elab.async false\nset_option maxRecDepth 60000\nset_option maxHeartbeats 0\n\n"
                  f"{checks}\n\nend OppermannP2.{band.band}\n")
    header = "\n".join(f"import {prefix}.MarkedEndpoint{start}" for start, _ in chunks)
    options = "set_option Elab.async false\nset_option maxRecDepth 60000\nset_option maxHeartbeats 0"
    readout = (f"{header}\n\n{prefix_end}\n\n{options}\n\nnoncomputable section\n\n"
               "attribute [local irreducible] markedEndpointPart analyticMarkedFor\n\n")
    readout += f"""private theorem certifiedMarkedConcat (k : Fin {band.span})
    (start count tail firstAmount nextAmount total : ℕ)
    (first : markedEndpointPart k start count = firstAmount)
    (next : markedEndpointPart k (start+count) tail = nextAmount)
    (sum : firstAmount+nextAmount=total) :
    markedEndpointPart k start (count+tail)=total := by
  calc
    _ = markedEndpointPart k start count + markedEndpointPart k (start+count) tail :=
      markedEndpoint_split k start count tail
    _ = firstAmount+nextAmount := congrArg₂ (fun x y : ℕ => x+y) first next
    _ = total := sum

"""
    for idx in indices:
        k = f"⟨{idx},by decide⟩"
        readout += f"theorem endpoint{idx} : analyticMarkedFor packedPower {k}={sum(words[idx])} := by\n"
        for start, count in reversed(chunks):
            word = sum(words[idx][start:start+count])
            remains = sum(words[idx][start+count:])
            readout += f"  have total{start} : markedEndpointPart {k} {58+start} {width-start} = {word+remains} :=\n"
            if start+count == width:
                readout += f"    mark{idx}_{start}\n"
            else:
                readout += (f"    certifiedMarkedConcat {k} {58+start} {count} {width-start-count} "
                            f"{word} {remains} {word+remains} mark{idx}_{start} total{start+count} (by decide)\n")
        readout += f"  exact (markedEndpoint_whole {k}).symm.trans total0\n\n"
    band.save("MarkedTotals", readout + f"end\nend OppermannP2.{band.band}\n")
    header = f"import {prefix}.MarkedTotals\nimport {prefix}.MarkedRounding"
    readout = (f"{header}\n\n{prefix_end}\n\nopen AdaptiveD9BandAxes\n\n{options}\n\nnoncomputable section\n\n"
               "attribute [local irreducible] analyticMarkedFor markedModel markedSlack\n\n")
    first, second, even, odd = band.initial[0]["a"]-band.start, band.initial[1]["a"]-band.start, band.terminal[0]["a"]-band.start, band.terminal[1]["a"]-band.start
    readout += f"""def firstMarked (p : Fin 2) : ℕ := if p.val=0 then {sum(words[first])} else {sum(words[second])}
def lastMarked (p : Fin 2) : ℕ := if p.val=0 then {sum(words[even])} else {sum(words[odd])}

def markLeft (p : Fin 2) : ℝ := ({band.trim}:ℝ)*firstMarked p
def markRight (p : Fin 2) : ℝ := (trim (liftParity p (terminalOrdinal p)):ℝ)*lastMarked p

def localMarkChord (k : Fin {band.span}) : ℝ := bandChord (by decide) markLeft markRight k

theorem localMarkChord_sound (k : Fin {band.span}) :
    (trim k:ℝ)*analyticMarkedFor packedPower k ≤ localMarkChord k+(trim k:ℝ)*{band.mark_allowance} := by
  have first_bound (p : Fin 2) : markedModel p 0 ≤ markLeft p := by
    have bound := (markedModel_between p (firstOrdinal p)).1
    rw [show (firstOrdinal p).val=0 from rfl,Nat.cast_zero,mul_zero] at bound
    fin_cases p
    · change _ ≤ (trim ⟨{first},by decide⟩:ℝ)*(analyticMarkedFor packedPower ⟨{first},by decide⟩:ℝ) at bound
      rw [endpoint{first}] at bound
      simpa [markLeft,firstMarked,trim] using bound
    · change _ ≤ (trim ⟨{second},by decide⟩:ℝ)*(analyticMarkedFor packedPower ⟨{second},by decide⟩:ℝ) at bound
      rw [endpoint{second}] at bound
      simpa [markLeft,firstMarked,trim] using bound
  have last_bound (p : Fin 2) : markedModel p (2*(terminalOrdinal p).val) ≤ markRight p := by
    have bound := (markedModel_between p (terminalOrdinal p)).1
    fin_cases p
    · change _ ≤ (trim ⟨{even},by decide⟩:ℝ)*(analyticMarkedFor packedPower ⟨{even},by decide⟩:ℝ) at bound
      rw [endpoint{even}] at bound
      simpa [markRight,lastMarked,liftParity,terminalOrdinal,AdaptiveD9BandAxes.lift,AdaptiveD9BandAxes.last,
        AdaptiveD9BandAxes.axisLength] using bound
    · change _ ≤ (trim ⟨{odd},by decide⟩:ℝ)*(analyticMarkedFor packedPower ⟨{odd},by decide⟩:ℝ) at bound
      rw [endpoint{odd}] at bound
      simpa [markRight,lastMarked,liftParity,terminalOrdinal,AdaptiveD9BandAxes.lift,AdaptiveD9BandAxes.last,
        AdaptiveD9BandAxes.axisLength] using bound
  have chord := convex_le_chord (by decide : 4 ≤ {band.span}) markedModel markLeft markRight
    markedModel_convex first_bound last_bound (phase k) (ordinal k)
  have mark := (markedModel_between (phase k) (ordinal k)).2
  have fit : ({4*band.last_marker}:ℝ)≤trim k := by
    exact_mod_cast (show {4*band.last_marker} ≤ trim k from (by decide : {4*band.last_marker}≤{band.trim}).trans (Nat.le_add_right ..))
  have slack := markedSlack_bound fit
  unfold localMarkChord bandChord
  simp only [liftParity,lift_ordinal] at mark
  linarith only [chord,mark,slack]

#print axioms localMarkChord_sound

end
end OppermannP2.{band.band}
"""
    band.save("MarkerChord", readout)


def main():
    for directory in ("2260-2276", "2276-2293"):
        source = ARCHIVE / directory
        band = Band(source,PANELS,geometry_group=1,marker_geometry_width=10)
        local_sources(source,band)
        axes_and_markers(source,band)


if __name__ == "__main__":
    main()
