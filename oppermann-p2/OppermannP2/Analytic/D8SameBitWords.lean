import OppermannP2.Analytic.D8SameBitBudget
import OppermannP2.Analytic.D8GroupedWords

/-! Directed arithmetic for the full square and triple-hit charge. -/

namespace OppermannP2.D8SameBitWords

open Finset Real LegendreP2 BrunBudget
open HalfTable (scale)
open D8SameBitBudget (lowerMass upperMass diagonalPrice)
open D8GroupedWords (laneWord debitWord)
open private round_div from OppermannP2.Analytic.PrimeMass

noncomputable section

set_option Elab.async false
set_option maxHeartbeats 800000

def fullMassWord (p : ℕ) : ℕ := AdaptiveD9IntegratedReciprocal.mass (16*p) (16*p+16)

def mainWord (Z p e : ℕ) : ℕ :=
  fullMassWord p^2*Z*27^4*(scale-e)/(scale^2*(4*p)*(27^4+11))

def fullRectangleWord (a Z p T : ℕ) (eta : ℕ → ℕ) : ℕ :=
  debitWord a Z p T (fun j => upperRoot (laneWord p p eta j*unit))

def tripleWord (Z p : ℕ) : ℕ :=
  ceilDiv (4*19*Z*D8RightMoments.upperWord p^3) (15*(4*p)*scale^2)

/-- Signed credit in units of 1/(4 scale), compatible with the
distinct-bit group words. -/
def diagonalWord (Z a J Y p T e : ℕ) (eta : ℕ → ℕ) : ℤ :=
  ((J-Y-8*(p+1):ℕ):ℤ)*
    (2*((mainWord Z p e:ℤ)-fullRectangleWord a Z p T eta-1)-tripleWord Z p)

theorem diagonalWord_sound (Z a J Y p T e : ℕ) (eta : ℕ → ℕ) (hp : 0 < p) (efit : e ≤ scale) :
    (diagonalWord Z a J Y p T e eta:ℝ)/(4*scale) ≤
      diagonalPrice Z a J Y p T ((e:ℝ)/scale) (fun j => value (eta j)) := by
  have scalePos : 0 < scale := by decide
  have sp : 0 < (scale:ℝ) := Nat.cast_pos.mpr scalePos
  have pr : 0 < (p:ℝ) := Nat.cast_pos.mpr hp
  have unitEq : (scale:ℝ)=(unit:ℝ) := rfl
  have main : (mainWord Z p e:ℝ)/scale ≤
      lowerMass p^2 * D8SignedBox.volumeRatio Z (4*p)*(1-(e:ℝ)/scale) := by
    have div := (round_div (fullMassWord p^2*Z*27^4*(scale-e)) (scale^2*(4*p)*(27^4+11))
      (by positivity)).1
    refine (div_le_div_of_nonneg_right div sp.le).trans_eq ?_
    unfold D8SignedBox.volumeRatio lowerMass fullMassWord
    push_cast [Nat.cast_sub efit]
    field_simp [sp.ne',pr.ne']
    ring
  let u (i : ℕ) : ℝ := √(if i = 0 then D8GroupedSpatial.lane p p (fun j => value (eta j)) 0
    else if Odd i then D8GroupedSpatial.lane p p (fun j => value (eta j)) ((i+1)/2)
    else D8GroupedSpatial.lane p p (fun j => value (eta j)) (i/2)/2)
  have root (i : ℕ) : u i ≤ value (upperRoot (laneWord p p eta i*unit)) :=
    (sqrt_le_sqrt (D8GroupedWords.laneWord_sound p p hp hp eta i)).trans (rootWord_sound _)
  have rect : D8GroupedSpatial.boxPrice Z a p p T (fun j => value (eta j)) ≤
      (fullRectangleWord a Z p T eta:ℝ)/scale := by
    rw [unitEq]
    exact D8GroupedWords.debitWord_sound _ _ _ _ hp u _ (fun _ => sqrt_nonneg _) root
  have triple : (19:ℝ)/15*((Z:ℝ)/(4*p))*upperMass p^3 ≤ (tripleWord Z p:ℝ)/(4*scale) := by
    have up := (round_div (4*19*Z*D8RightMoments.upperWord p^3) (15*(4*p)*scale^2) (by positivity)).2
    refine (le_of_eq ?_).trans (div_le_div_of_nonneg_right up (by positivity))
    unfold upperMass
    push_cast
    field_simp [sp.ne',pr.ne']
    ring
  have sq : (1/(2:ℝ)^43) = 1/(scale:ℝ) := by norm_num [scale]
  unfold diagonalWord diagonalPrice
  push_cast
  rw [sq]
  have g : 0 ≤ ((J-Y-8*(p+1):ℕ):ℝ) := Nat.cast_nonneg _
  rw [mul_div_assoc]
  apply mul_le_mul_of_nonneg_left _ g
  rw [sub_div]
  refine sub_le_sub ?_ triple
  calc
    _ = ((mainWord Z p e:ℝ)/scale - (fullRectangleWord a Z p T eta:ℝ)/scale - 1/scale)/2 := by ring
    _ ≤ _ := div_le_div_of_nonneg_right (sub_le_sub_right (sub_le_sub main rect) _) (by norm_num)

#print axioms diagonalWord_sound

end
end OppermannP2.D8SameBitWords
