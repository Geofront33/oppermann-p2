import OppermannP2.Analytic.SchoenfeldGreavesMixed
import OppermannP2.HalfGreavesMixedCertified

/-! Attach the finite and analytic reciprocal bounds to the archived mixed
group coefficients. The actual mixed rows use at most seven analytic groups. -/

namespace OppermannP2.SchoenfeldUpstream

open Real LegendreP2 Cutpoints
open HalfGreaves HalfGreaves.MixedGroups HalfGreaves.MixedPhysical
open LegendreP2.Greaves.First (cell_certificate)
open HalfGreaves.DescriptorCache (descriptors4096_verified)

def MixedReciprocalError (a b : ℕ) : Prop :=
  |cumulative ⌊edge b⌋₊-cumulative ⌊edge a⌋₊-(log (b:ℝ)-log (a:ℝ))| ≤
    (2/5:ℝ)/(log (edge a))^3

theorem mixed_groups_of_error {extra : ℕ} (cap : extra ≤ 60)
    (bounds : ∀ i, 40 ≤ i → i < 40+extra → MixedReciprocalError (edgeAt i) (edgeAt (i+1))) :
    GroupCertificates extra := by
  intro i h
  unfold groupAt
  split
  next exactGroup =>
    rw [HalfGreaves.DescriptorCache.descriptorAt_eq descriptors4096_verified]
    simp only [edgeAt, ite_eq_left (show i ≤ 40 by omega), ite_eq_left (show i+1 ≤ 40 by omega)]
    exact cell_certificate (by omega) (by omega)
  next analytic =>
    have floor : 2816 ≤ edgeAt i := by
      simpa only [show edgeAt 40 = 2816 by decide] using edgeAt_mono (show 40 ≤ i by omega)
    have ceiling : edgeAt (i+1) ≤ 6656 :=
      (edgeAt_mono (by omega : i+1 ≤ 100)).trans (by decide)
    exact analytic_certificate_of_error (by decide) floor (edgeAt_mono (by omega)) ceiling
      (bounds i (by omega) h)

theorem mixed_groups_of_bands (rh : RiemannHypothesis) {extra : ℕ} (cap : extra ≤ 60)
    (middle : ∀ i, 46 ≤ i → i < 58 → i < 40+extra → MixedReciprocalError (edgeAt i) (edgeAt (i+1))) :
    GroupCertificates extra := by
  apply mixed_groups_of_error cap
  intro i analytic selected
  have floor : 2816 ≤ edgeAt i := by
    simpa only [show edgeAt 40 = 2816 by decide] using edgeAt_mono analytic
  have order : edgeAt i ≤ edgeAt (i+1) := edgeAt_mono (Nat.le_succ i)
  have span : edgeAt (i+1) ≤ edgeAt i+64 := by unfold edgeAt; split_ifs <;> omega
  by_cases first : i < 46
  · exact greaves_mixed_error_25 floor order span ((edgeAt_mono (by omega : i+1 ≤ 46)).trans (by decide))
  by_cases last : 58 ≤ i
  · have large : 3968 ≤ edgeAt i := by
      simpa only [show edgeAt 58 = 3968 by decide] using edgeAt_mono last
    exact greaves_mixed_error_31 rh large order span
  · exact middle i (by omega) (by omega) selected

theorem mixed_groups_to_3200 {extra : ℕ} (cap : extra ≤ 6) : GroupCertificates extra := by
  apply mixed_groups_of_error (cap.trans (by decide))
  intro i analytic selected
  have floor : 2816 ≤ edgeAt i := by
    simpa only [show edgeAt 40 = 2816 by decide] using edgeAt_mono analytic
  have span : edgeAt (i+1) ≤ edgeAt i+64 := by unfold edgeAt; split_ifs <;> omega
  exact greaves_mixed_error_25 floor (edgeAt_mono (Nat.le_succ i)) span
    ((edgeAt_mono (by omega : i+1 ≤ 46)).trans (by decide))

theorem mixed_groups_to_3264 {extra : ℕ} (cap : extra ≤ 7)
    (last : MixedReciprocalError 3200 3264) : GroupCertificates extra := by
  apply mixed_groups_of_error (cap.trans (by decide))
  intro i analytic selected
  by_cases first : i < 46
  · have floor : 2816 ≤ edgeAt i := by
      simpa only [show edgeAt 40 = 2816 by decide] using edgeAt_mono analytic
    exact greaves_mixed_error_25 floor (edgeAt_mono (Nat.le_succ i))
      (by unfold edgeAt; split_ifs <;> omega) ((edgeAt_mono (by omega : i+1 ≤ 46)).trans (by decide))
  · have hi : i=46 := by omega
    subst i
    exact last

#print axioms mixed_groups_to_3200
#print axioms mixed_groups_to_3264

end OppermannP2.SchoenfeldUpstream
