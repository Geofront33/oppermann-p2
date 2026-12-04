#!/usr/bin/env python3
"""Attach a grouped spatial cap to an existing D9 band using a few endpoints."""

import argparse
import re

from gen_d9_power_registry import ANALYTIC


def endpoint_module(height, stop, cutoff, mark, harmonic, spatial, refund, ends):
    checks = []
    for index,(first,past) in enumerate(zip((height,*ends[:-1]),ends)):
        comparison = f"at_endpoint (first:={first}) (past:={past}) (by decide) "
        left = "first" if index==0 else f"(le_of_not_gt prior{index-1})"
        if past==stop:
            checks.append(f"  exact {comparison}{left} last (by decide) (by decide +kernel)")
        else:
            checks.extend((f"  by_cases prior{index} : h<{past}",
                           f"  · exact {comparison}{left} prior{index} (by decide) (by decide +kernel)"))
    body = "\n".join(checks)
    return f"""import OppermannP2.Analytic.D9HeightEnvelope
import OppermannP2.Analytic.D9TerminalNumbers{height}
import OppermannP2.HalfTableHighD3Monotone

namespace OppermannP2.D9Terminal.H{height}

open HalfTable (scale AddressMonotone)
open HalfTable.Packed (expandQuarter runQuarter4_join high_quarter_mono_from88)
open FineD9 (initialWord)
open SievePointwise (dyadicSquareDebit)
open private topLane from OppermannP2.Analytic.D9TerminalNumbers{height}

set_option Elab.async false
set_option maxRecDepth 100000
set_option maxHeartbeats 0
set_option exponentiation.threshold 18000

private theorem ordered_table : AddressMonotone 28913 (expandQuarter physical) :=
  high_quarter_mono_from88 (runQuarter4_join 7229 88 320 {cutoff-408} _ _ _
    HalfTable.Packed.MiddleQuarter408.seed_checked HalfTable.Packed.TerminalCutoff{cutoff}.replay_checked)

private theorem at_endpoint {{first past h : ℕ}} (anchor : {height} ≤ first) (left : first ≤ h)
    (right : h<past) (stop : past ≤ {stop})
    (positive : (0:ℤ)<((rough first*initialWord (4*past) {mark}/scale:ℕ):ℤ) -
      (({harmonic}+{spatial}+top first:ℕ):ℤ)-1+{refund}) :
    (0:ℤ)<((rough h*initialWord (4*(h+1)) {mark}/scale:ℕ):ℤ) -
      (({harmonic}+{spatial}+top h:ℕ):ℤ)-dyadicSquareDebit (4*h) {cutoff} scale+{refund} := by
  have address_order : offset h ≤ offset first := offset_antitone left
  have rough_bound : rough first ≤ rough h := by
    rw [←rough_checked (by omega : first<{stop}),←rough_checked (by omega : h<{stop})]
    exact Nat.sub_le_sub_left (ordered_table false _ _ address_order (by unfold offset; omega)) _
  have top_bound : top h ≤ top first := topRead_le_at_left (words:=physical) (known:=rfl) ordered_table left
      (by unfold offset; omega) (by unfold offset; omega)
  have square_bound := square_debit_le_at_left (show 4*{height} ≤ 4*h by omega) (by decide)
    (by decide +kernel : dyadicSquareDebit (4*{height}) {cutoff} scale ≤ 1)
  exact integer_margin_of_right right rough_bound top_bound square_bound positive

theorem positive_run_margin {{h : ℕ}} (first : {height} ≤ h) (last : h<{stop}) :
    (0:ℤ)<((rough h*initialWord (4*(h+1)) {mark}/scale:ℕ):ℤ) -
      (({harmonic}+{spatial}+top h:ℕ):ℤ)-dyadicSquareDebit (4*h) {cutoff} scale+{refund} := by
{body}

#print axioms positive_run_margin

end OppermannP2.D9Terminal.H{height}
"""


def main():
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("height",type=int)
    parser.add_argument("--price-height",type=int,required=True)
    parser.add_argument("--ends",type=int,nargs="+",required=True)
    args=parser.parse_args()
    height=args.height
    ends=args.ends
    if height>=ends[0] or ends!=sorted(set(ends)):
        parser.error("endpoint heights must increase past the start")
    original=ANALYTIC/f"D9CoarseVerified{height}.lean"
    text=original.read_text()
    cutoff,mark,harmonic,refund=(int(re.search(fr"\({name}:=(\d+)\)",text).group(1)) for name in ("z","Y","H","F"))
    table=(ANALYTIC/f"D9RunTable{args.price_height}.lean").read_text()
    spatial=int(re.search(r"theorem runSpatial_total[^\n]*=(\d+) :=",table).group(1))
    (ANALYTIC/f"D9RunMargin{height}.lean").write_text(endpoint_module(height,ends[-1],cutoff,mark,harmonic,spatial,refund,ends))
    text=text.replace(f"import OppermannP2.Analytic.D9CoarseBudget{args.price_height}",
        f"import OppermannP2.Analytic.D9RunTable{args.price_height}\nimport OppermannP2.Analytic.D9RunMargin{height}")
    text=text.replace("(spatial spatial_total spatial_sound)","(runSpatial runSpatial_total runSpatial_sound)")
    text=text.replace("(S:=spatialLimit h)",f"(S:={spatial})")
    text=text.replace("harmonic spatial", "harmonic runSpatial")
    text=text.replace("harmonic_exact.le spatial_total", "harmonic_exact.le runSpatial_total.le")
    text=text.replace("(positive_height first last)","(positive_run_margin first last)")
    text=text.replace("(spatial_sound theta", "(runSpatial_sound theta")
    if "runSpatial_sound" not in text or "positive_run_margin first last" not in text:
        raise ValueError("the original band does not have the expected spatial and margin calls")
    (ANALYTIC/f"D9RunVerified{height}.lean").write_text(text)


if __name__=="__main__":
    main()
