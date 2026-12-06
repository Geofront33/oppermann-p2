import OppermannP2.Analytic.D8EnvelopeBox

/-! Common directed harmonic budget for the D8 box. The final rounding
occurs after summing its two reciprocal moments. -/

namespace OppermannP2.D8HarmonicWords

open Finset LegendreP2
open AdaptivePairHarmonic (cut)
open AdaptivePairSliceScore (endpoint slices)
open AdaptiveD9VariablePairScore (leftLo)
open HalfTable (scale)
open D8RightMoments (fullWord prefixWord)
open D8EnvelopeBox (leftPrefix harmonicCredit)
open private round_div from OppermannP2.Analytic.PrimeMass

noncomputable section

set_option Elab.async false
set_option maxHeartbeats 800000

def leftWord (Z p d : ℕ) : ℕ :=
  AdaptiveD9IntegratedReciprocal.mass (leftLo Z p) (endpoint (leftLo Z p) p 1 d)

def numerator (Z p q gain : ℕ) : ℕ :=
  let L := leftWord Z p 16
  let R := fullWord q
  4*gain*L*R+(∑ j ∈ slices 1, leftWord Z p j)*R+L*prefixWord q

/-- The lower bound is expressed in units of 1/(4 scale). -/
def mainWord (Z p q gain e : ℕ) : ℕ :=
  numerator Z p q gain*Z*27^4*(scale-e)/(scale^2*cut p*(27^4+11))

theorem mainWord_sound {Z J Y p q e : ℕ} (qmin : 48 ≤ q) (efit : e ≤ scale) :
    (mainWord Z p q (J-Y-(cut p+cut q)) e:ℝ)/(4*scale) ≤
      harmonicCredit Z J Y p q ((e:ℝ)/scale) := by
  let gain := J-Y-(cut p+cut q)
  let L := leftWord Z p 16
  let R := fullWord q
  let LS := ∑ j ∈ slices 1, leftWord Z p j
  let RS := prefixWord q
  let main := D8SignedBox.harmonicMoment (gain:ℝ) ((L:ℝ)/scale) ((R:ℝ)/scale)
    ((LS:ℝ)/scale) ((RS:ℝ)/scale)
  let ratio := D8SignedBox.volumeRatio Z (cut p)
  let free := 1-(e:ℝ)/scale
  have cutPos : 0 < cut p := by unfold cut; positivity
  have scalePos : 0 < scale := by decide
  have cp : 0 < (cut p:ℝ) := Nat.cast_pos.mpr cutPos
  have sp : 0 < (scale:ℝ) := by norm_num [scale]
  have free_nonneg : 0 ≤ free := by
    have h : (e:ℝ) ≤ scale := by exact_mod_cast efit
    unfold free
    exact sub_nonneg.mpr ((div_le_one sp).mpr h)
  have floor := (round_div (numerator Z p q gain*Z*27^4*(scale-e))
    (scale^2*cut p*(27^4+11)) (by positivity)).1
  have price : (mainWord Z p q gain e:ℝ)/(4*scale) ≤ main*ratio*free := by
    refine (div_le_div_of_nonneg_right floor (by positivity : (0:ℝ) ≤ 4*scale)).trans_eq ?_
    unfold main ratio free numerator L R LS RS D8SignedBox.harmonicMoment D8SignedBox.volumeRatio
    push_cast [Nat.cast_sub efit]
    field_simp [cp.ne',sp.ne']
    ring
  have right := D8RightMoments.fullWord_sound qmin
  have rightPrefix := D8RightMoments.prefixWord_sound qmin
  have lsn : 0 ≤ (LS:ℝ)/scale := by positivity
  have ln : 0 ≤ (L:ℝ)/scale := by positivity
  have gn : 0 ≤ (gain:ℝ) := by positivity
  have transform : (LS:ℝ)/scale=∑ j ∈ slices 1, leftPrefix Z p j := by
    unfold LS leftPrefix leftWord
    rw [Nat.cast_sum,sum_div]
  change (mainWord Z p q gain e:ℝ)/(4*scale) ≤ _
  refine price.trans (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right ?_ (by unfold ratio D8SignedBox.volumeRatio; positivity)) free_nonneg)
  unfold main D8SignedBox.harmonicMoment
  rw [←transform]
  have base := mul_le_mul_of_nonneg_left right (mul_nonneg gn ln)
  have left := mul_le_mul_of_nonneg_left right lsn
  have rt := mul_le_mul_of_nonneg_left rightPrefix ln
  have setEq : slices 1 = Ico 1 16 := by decide
  rw [setEq]
  change (gain:ℝ)*((L:ℝ)/scale)*((R:ℝ)/scale) +
      (((LS:ℝ)/scale)*((R:ℝ)/scale)+((L:ℝ)/scale)*((RS:ℝ)/scale))/4 ≤
    (gain:ℝ)*((L:ℝ)/scale)*D8RightMoments.rightPrefix q 16 +
      (((LS:ℝ)/scale)*D8RightMoments.rightPrefix q 16+
        ((L:ℝ)/scale)*(∑ d ∈ Ico 1 16, D8RightMoments.rightPrefix q d))/4
  linarith only [base,left,rt]

#print axioms mainWord_sound

end
end OppermannP2.D8HarmonicWords
