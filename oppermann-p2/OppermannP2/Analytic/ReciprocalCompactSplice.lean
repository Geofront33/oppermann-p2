import OppermannP2.Analytic.JointReciprocalBase25
import OppermannP2.Analytic.SchoenfeldBJSFromReciprocals
import OppermannP2.Analytic.SchoenfeldJointAnchored

/-! The directed compact reciprocal carry supplies both analytic splices. -/

namespace OppermannP2.SchoenfeldUpstream

open Real LegendreP2 DusartReduction Cutpoints
open ButheTransfer.ReciprocalBins
open ExplicitChebyshevButhe (logDen)

theorem compact_splices_of_carry {s : Carry}
    (good : s.Correct 3268999 2048000000) (point : s.point=2^28)
    (fit : LogAdmissible s.point) (exit : s.hi-(logLogWords s.point).1-s.minimum≤ 409600000)
    (rangeWord : s.lateUpper-s.lateLower≤ 2048000000)
    (jointLower : -(655360000:ℤ) ≤ s.lo-(logLogWords s.point).2-
      (jointBase25.hi-(logLogWords jointBase25.point).1))
    (jointUpper : s.hi-(logLogWords s.point).1-
      (jointBase25.lo-(logLogWords jointBase25.point).2)≤(655360000:ℤ)) :
    CompactReciprocalBound ∧ CompactReciprocalExit ∧ JointCompactDeviation ∧ JointCompactExit := by
  have terminal : (s.point:ℝ)=(2:ℝ)^28 := by rw [point]; norm_cast
  have first : (jointBase25.point:ℝ)=(2:ℝ)^25 := by rw [jointBase25_point]; norm_cast
  have baseLe : (3268999:ℝ)≤(2:ℝ)^25 := by norm_num
  refine ⟨?_,?_,?_,?_⟩
  · intro x y start order stop
    have h := good.differences x y start order (terminal ▸ stop)
    change (40960000000000:ℝ)*_≤ 2048000000 at h
    linarith only [h]
  · intro x start stop
    have h := Carry.endpoint_difference (by decide : 2≤ 3268999) good fit exit start (terminal ▸ stop)
    rw [terminal] at h
    change (40960000000000:ℝ)*_≤ 409600000 at h
    change D ((2:ℝ)^28)-D x ≤ (0.00001:ℝ)
    have hq : (0:ℝ)<40960000000000 := by norm_num
    have bound : D ((2:ℝ)^28)-D x ≤ (409600000:ℝ)/40960000000000 :=
      (le_div_iff₀ hq).mpr (by simpa only [mul_comm] using h)
    have value : (409600000:ℝ)/40960000000000=(0.00001:ℝ) := by norm_num
    exact value ▸ bound
  · intro x hx high
    have lower : ((lateCut:ℕ):ℝ)=(2:ℝ)^25 := by norm_num [lateCut]
    have cap : (2:ℝ)^25≤(2:ℝ)^28 := by norm_num
    have h := Carry.absolute_late (by decide : 2≤ 3268999) good rangeWord baseLe
      (baseLe.trans hx) lower.le (lower.trans_le hx) (terminal ▸ cap) (terminal ▸ high)
    exact h.trans (by norm_num [logDen])
  · have h := Carry.absolute_of_endpoint_words jointBase25_valid good
      (by decide +kernel) fit (first ▸ (by norm_num : (1:ℝ)<(2:ℝ)^25))
      (terminal ▸ (by norm_num : (1:ℝ)<(2:ℝ)^28)) jointLower jointUpper
    rw [first,terminal] at h
    exact h.trans (by norm_num [logDen])

#print axioms compact_splices_of_carry

end OppermannP2.SchoenfeldUpstream
