import OppermannP2.Analytic.SchoenfeldShortReciprocal
import OppermannP2.D9Ledger
import OppermannP2.HalfGreavesMixedGroups

/-! The checked Schoenfeld bounds in the existing D9 and Greaves proofs. -/

namespace OppermannP2.SchoenfeldUpstream

open LegendreP2

theorem quarterVolumeRatio_schoenfeld (rh : RiemannHypothesis) : FineD9.QuarterVolumeRatio :=
  fun {_ _} hz hv => quarter_product_ratio_schoenfeld rh hz hv

/-- The existing D9 margin proof with its cutoff-volume step supplied by
Schoenfeld. The analytic marked and pair invoices remain explicit. -/
theorem holdsAt_of_ledger_margin_schoenfeld (rh : RiemannHypothesis)
    (theta : DyadicPrimeMass.Theta4) :
    type_of% (@FineD9.holdsAt_of_ledger_margin_of_ratio theta (quarterVolumeRatio_schoenfeld rh)) :=
  @FineD9.holdsAt_of_ledger_margin_of_ratio theta (quarterVolumeRatio_schoenfeld rh)

open Greaves (GroupCertificate)
open MarkBuckets (bucket)

/-- The original archived Greaves group on scores 4608 through 6656. -/
theorem greaves_analytic_certificate_schoenfeld (rh : RiemannHypothesis) {Q top a b : ℕ}
    (positive : 0 < Q) (lo : 4608 ≤ a) (order : a ≤ b) (width : b ≤ a+64) (hi : b ≤ 6656) :
    GroupCertificate Q top (bucket a b) (Greaves.Analytic.group Q top a b) 1 :=
  HalfGreaves.analytic_certificate_of_error positive (by omega) order hi
    (greaves_group_error_schoenfeld rh lo order width)

open HalfGreaves.MixedGroups (edgeAt groupAt edgeAt_mono)

/-- Apply the same certificate to the actual indexed mixed-group bank. -/
theorem greaves_mixed_group_certified_schoenfeld (rh : RiemannHypothesis) {height i : ℕ}
    (top_le : height ≤ 16383) (lo : 68 ≤ i) (hi : edgeAt (i+1) ≤ 6656) :
    GroupCertificate Grid.Q height (bucket (edgeAt i) (edgeAt (i+1))) (groupAt i) 1 := by
  unfold groupAt
  rw [ite_eq_right (by omega : ¬i < 40)]
  have left : 4608 ≤ edgeAt i := by
    unfold edgeAt
    rw [ite_eq_right (by omega : ¬i ≤ 40)]
    omega
  have width : edgeAt (i+1) ≤ edgeAt i+64 := by
    unfold edgeAt
    rw [ite_eq_right (by omega : ¬i ≤ 40), ite_eq_right (by omega : ¬i+1 ≤ 40)]
    omega
  exact (greaves_analytic_certificate_schoenfeld rh (top:=16383) (Q:=Grid.Q) (by decide) left
    (edgeAt_mono (by omega)) width hi).restrictTop top_le

#print axioms holdsAt_of_ledger_margin_schoenfeld
#print axioms greaves_analytic_certificate_schoenfeld
#print axioms greaves_mixed_group_certified_schoenfeld

end OppermannP2.SchoenfeldUpstream
