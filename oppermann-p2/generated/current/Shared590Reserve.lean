import DiscreteFeeChord
import Mathlib.Tactic.NormNum

/-! Scalar endpoint test for the shared 590 certificate. The endpoint and
curvature hypotheses are the directed word-level checks of check_shared_fee.py. -/

namespace OppermannP2.FiniteFeeChord

theorem reserve_through_590 {reserve : ℕ → ℤ}
    (curvature : ∀ j, j+2≤131 → reserve (j+2)-2*reserve (j+1)+reserve j≤2962386830)
    (first : 21430686245358≤reserve 0) (last : 4123224343835≤reserve 131)
    {i : ℕ} (inside : i≤131) : 93044213*(33168+32*(i:ℤ))≤reserve i := by
  have uniform := reserve_lower_bound (error:=2962386830) (target:=93044213*37360)
    (by norm_num) (by decide) curvature first last (by norm_num) inside
  have row : 33168+32*(i:ℤ)≤37360 := by omega
  exact (mul_le_mul_of_nonneg_left row (by norm_num : (0:ℤ)≤93044213)).trans uniform

/-- A common integer scale keeps the tail convolution and the affine
funding in the same units, without rounding every interior reserve. -/
theorem affine_funding_through_590 {tail : ℕ → ℤ} {scale funding growth : ℤ}
    (positive : 0<scale)
    (curvature : ∀ j, j+2≤131 →
      -(2962386830*scale)≤tail (j+2)-2*tail (j+1)+tail j)
    (first : 21430686245358*scale≤funding-tail 0)
    (last : 4123224343835*scale≤funding+growth*131-tail 131)
    {i : ℕ} (inside : i≤131) :
    93044213*(33168+32*(i:ℤ))*scale≤funding+growth*i-tail i := by
  let reserve (j : ℕ) := funding+growth*(j:ℤ)-tail j
  have upper (j : ℕ) (live : j+2≤131) :
      reserve (j+2)-2*reserve (j+1)+reserve j≤2962386830*scale := by
    dsimp only [reserve]
    push_cast
    linarith only [curvature j live]
  have start : 21430686245358*scale≤reserve 0 := by simpa [reserve] using first
  have finish : 4123224343835*scale≤reserve 131 := last
  have bound := reserve_lower_bound (error:=2962386830*scale) (target:=93044213*37360*scale)
    (mul_pos (by norm_num) positive) (by decide) upper start finish (by
      have certificate : (4062012386658192144:ℤ)*scale^2≥0 :=
        mul_nonneg (by norm_num) (sq_nonneg _)
      norm_num
      nlinarith only [certificate]) inside
  have row : 33168+32*(i:ℤ)≤37360 := by omega
  exact (mul_le_mul_of_nonneg_right
    (mul_le_mul_of_nonneg_left row (by norm_num : (0:ℤ)≤93044213)) positive.le).trans bound

#print axioms reserve_through_590
#print axioms affine_funding_through_590

end OppermannP2.FiniteFeeChord
