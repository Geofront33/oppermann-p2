import OppermannP2.Analytic.D8GroupedRefund
import OppermannP2.Analytic.D8GroupedWords
import OppermannP2.Analytic.D8HarmonicWords

/-! The integer debit for a whole common D8 group, and its comparison
with the physical group credit. -/

namespace OppermannP2.D8GroupedWordBudget

open Finset Real BrunBudget
open HalfTable (scale)
open D8GroupedRefund (Group groupCredit weight)
open D8GroupedSpatial (densityMoment enlarged groupPrice)
open D8GroupedWords (laneWord weightedRootWord debitWord)
open AdaptivePairHarmonic (cut)
open D8EnvelopeBox (harmonicCredit)
open D8HarmonicWords (mainWord)

noncomputable section

set_option Elab.async false
set_option maxHeartbeats 900000

def gain (J Y p q : ℕ) : ℕ := J-Y-(cut p+cut q)

def totalDebit (a Z : ℕ) (g : Group) (w : ℕ → ℕ) (increment : ℕ) (eta : ℕ → ℕ → ℕ) : ℕ :=
  debitWord a Z g.left g.productBit (fun i =>
    weightedRootWord g.columns w (fun q => laneWord g.left q (eta q) i) increment)

/-- Scale the true common-group spatial claim once. -/
theorem totalDebit_sound (a Z : ℕ) (g : Group) (w : ℕ → ℕ) (increment : ℕ) (eta : ℕ → ℕ → ℕ)
    (hp : 0 < g.left) (hq : ∀ q ∈ g.columns, 0 < q) :
    groupPrice Z a g.left g.productBit g.columns (fun q => (w q:ℝ)+increment)
      (fun q k => value (eta q k)) ≤ value (totalDebit a Z g w increment eta) := by
  let u (i q : ℕ) : ℝ := if i = 0 then D8GroupedSpatial.lane g.left q (fun j => value (eta q j)) 0
    else if Odd i then D8GroupedSpatial.lane g.left q (fun j => value (eta q j)) ((i+1)/2)
    else D8GroupedSpatial.lane g.left q (fun j => value (eta q j)) (i/2)/2
  have root (i : ℕ) := D8GroupedWords.weightedRootWord_sound g.columns w
    (fun q => laneWord g.left q (eta q) i) increment (u i)
    (fun q hq' => D8GroupedWords.laneWord_sound g.left q hp (hq q hq') (eta q) i)
  unfold totalDebit groupPrice
  apply D8GroupedWords.debitWord_sound _ _ _ _ hp _ _ _ root
  intro i
  unfold densityMoment
  exact mul_nonneg (sqrt_nonneg _) (sqrt_nonneg _)

def groupWord (a Z J Y : ℕ) (g : Group) (w : ℕ → ℕ) (increment : ℕ)
    (eta : ℕ → ℕ → ℕ) (error : ℕ → ℕ) : ℤ :=
  ((∑ q ∈ g.columns, mainWord Z g.left q (gain J Y g.left q) (error q):ℕ):ℤ)-
    (totalDebit a Z g w increment eta:ℤ)

theorem groupWord_sound (a Z J Y : ℕ) (g : Group) (w : ℕ → ℕ) (increment : ℕ)
    (eta : ℕ → ℕ → ℕ) (error : ℕ → ℕ) (hp : 0 < g.left)
    (hq : ∀ q ∈ g.columns, 48 ≤ q) (eFit : ∀ q ∈ g.columns, error q ≤ scale)
    (weights : ∀ q ∈ g.columns, w q+increment = 4*gain J Y g.left q+30) :
    (groupWord a Z J Y g w increment eta error:ℝ)/(4*scale) ≤
    groupCredit Z a g (fun q => gain J Y g.left q) (fun q => harmonicCredit Z J Y g.left q (value (error q)))
      (fun q k => value (eta q k)) := by
  have unitEq : (scale:ℝ)=(unit:ℝ) := rfl
  have main : ((∑ q ∈ g.columns, mainWord Z g.left q (gain J Y g.left q) (error q):ℕ):ℝ)/(4*scale) ≤
      ∑ q ∈ g.columns, harmonicCredit Z J Y g.left q (value (error q)) := by
    rw [Nat.cast_sum,sum_div]
    apply sum_le_sum
    intro q h
    simpa only [unitEq,value,gain] using D8HarmonicWords.mainWord_sound (J:=J) (Y:=Y) (hq q h) (eFit q h)
  have wg : ∀ q ∈ g.columns, (w q:ℝ)+increment = weight (fun q => (gain J Y g.left q:ℕ)) q := by
    intro q h
    unfold weight
    change (w q:ℝ)+increment = 4*(gain J Y g.left q:ℝ)+30
    exact_mod_cast weights q h
  have congrPrice :
      groupPrice Z a g.left g.productBit g.columns (fun q => (w q:ℝ)+increment) (fun q k => value (eta q k)) =
      groupPrice Z a g.left g.productBit g.columns (weight (fun q => (gain J Y g.left q:ℕ)))
        (fun q k => value (eta q k)) := by
    unfold groupPrice
    congr 2
    funext i
    unfold densityMoment
    have eq (F : ℕ → ℝ) : (∑ q ∈ g.columns, ((w q:ℝ)+increment)*F q) =
        ∑ q ∈ g.columns, weight (fun q => (gain J Y g.left q:ℕ)) q*F q :=
      sum_congr rfl fun q h => by rw [wg q h]
    have first := eq (fun _ => 1)
    simp only [mul_one] at first
    rw [first,eq]
  have debit := totalDebit_sound a Z g w increment eta hp (fun q h => by have := hq q h; omega)
  rw [congrPrice] at debit
  have debitQ := div_le_div_of_nonneg_right debit (show (0:ℝ)≤4 by norm_num)
  have scalar : value (totalDebit a Z g w increment eta)/4 =
      (totalDebit a Z g w increment eta:ℝ)/(4*scale) := by
    unfold value
    rw [←unitEq,div_div,mul_comm (scale:ℝ)]
  rw [scalar] at debitQ
  rw [Nat.cast_sum] at main
  unfold groupWord groupCredit
  push_cast
  rw [sub_div]
  exact sub_le_sub main debitQ

#print axioms totalDebit_sound
#print axioms groupWord_sound

end
end OppermannP2.D8GroupedWordBudget
