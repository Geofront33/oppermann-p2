import OppermannP2.HalfTerminalQuadraticHardVerified
import OppermannP2.HalfTerminalQuadraticSquares
import OppermannP2.HalfJointRow

/-! The final terminal row calculation with the checked hard and square terms. -/

namespace OppermannP2.HalfTerminalQuadratic

open Finset LegendreP2 LegendreP2.FiniteSieve HalfJoint
open Greaves (score)
open LegendreP2.Joint (marked)
open HalfGreaves (peakWeight)
open HalfGreaves.Recurrence (multiples hardWeight)
open SievePointwise (halfSupport)
open private rough_support from OppermannP2.HalfJointFee
open scoped Classical

set_option maxRecDepth 60000
set_option maxHeartbeats 1500000
set_option exponentiation.threshold 41000

noncomputable def baseWord (lo : ℕ) : ℕ :=
  SimdWords.digit HardReplay.Through1600.output.b (33536-lo)

theorem finite_score_grid_cover {n start rowSize rows : ℕ} (nonempty : 0 < rows)
    (band : InFiniteScore start (start+rowSize*rows) n) :
    ∃ i : Fin rows, InFiniteScore (start+rowSize*i.val) (start+rowSize*(i.val+1)) n := by
  let reaches := fun i : ℕ => (n+1)^128 ≤ (2:ℕ)^(start+rowSize*(i+1))
  have final : reaches (rows-1) := by
    dsimp [reaches]
    rw [Nat.sub_add_cancel nonempty]
    exact band.2
  have existsEnd : ∃ i, reaches i := ⟨rows-1,final⟩
  have room := Nat.find_min' existsEnd final
  refine ⟨⟨Nat.find existsEnd,by omega⟩,?_,Nat.find_spec existsEnd⟩
  change 2^(start+rowSize*Nat.find existsEnd) ≤ (n+1)^128
  cases index : Nat.find existsEnd with
  | zero => simpa using band.1
  | succ i => exact le_of_lt (lt_of_not_ge (Nat.find_min existsEnd (index ▸ Nat.lt_succ_self i)))

private theorem base_readout {n A lo hi : ℕ} (large : 2^60 ≤ n) (fit : lo ≤ 33536)
    (row : InFiniteScore lo hi n) :
    (baseWord lo:ℝ) ≤ (Grid.Q:ℝ)/width n*∑ m∈halfSupport n A 5793,peakWeight n A m := by
  have cell : TerminalCell lo ((5793:ℕ).primesBelow) 1 (33536-lo) :=
    ⟨by decide, (Nat.sub_le _ _).trans (by decide),le_rfl,by simp,fun p _ => Nat.coprime_one_left p⟩
  have h := (HardReplay.physical_hard (A:=A) large fit row cell).2
  have shape : hardMass Grid.Q n A 1 ((5793:ℕ).primesBelow) =
      (Grid.Q:ℝ)/width n*∑ m∈halfSupport n A 5793,peakWeight n A m := by
    rw [show (5793:ℝ)=((5793:ℕ):ℝ) by norm_num,rough_support,sum_filter]
    simp [hardMass,signed,sign,multiples,hardWeight,div_eq_mul_inv]
  simpa only [baseWord,shape,neg_le_neg_iff,Int.cast_natCast] using h

/-- A terminal-row reserve gives a lower bound on the number of P2 witnesses
in either half tent. The width factor restores the physical scale. -/
theorem count_of_terminal_mark_with_square_trim {n lo hi trim cost squareCost reserve : ℕ}
    (lower : 29504 ≤ lo) (order : lo ≤ hi) (fit : lo ≤ 33536) (trimCap : trim≤512)
    (row : InFiniteScore lo hi n)
    (squareBound : 511≤n →
      let T := (2:ℕ)^HalfGreaves.cubeExponent hi
      let H := 2*halfRadius n
      let Y := hi-trim
      n^2+2*n < (T+1)^3 ∧
        (Grid.Q:ℝ)/H*(2*H*squareSum 5793 (2*hi:ℕ) Y T+4*(3*(Y:ℝ)-(2*hi:ℕ))*T)/Y ≤ squareCost)
    (debit : ∀ A, A=n^2 ∨ A=n*(n+1) →
      (Grid.Q:ℝ)/width n*(∑ m∈halfSupport n A 5793,peakWeight n A m*
        marked (2*hi:ℕ) (hi-trim:ℕ) m)/(hi-trim:ℕ) ≤ cost)
    (room : cost+squareCost+reserve ≤ grossWord (baseWord lo) hi (hi-trim))
    {A : ℕ} (side : A=n^2 ∨ A=n*(n+1)) :
    reserve*(2*halfRadius n) ≤ 2*Grid.Q*((halfSupport n A 5793).filter IsP2).card := by
  have large : (2:ℕ)^60 ≤ n := by
    by_contra! tooSmall
    have h := Nat.pow_le_pow_left (Nat.succ_le_of_lt tooSmall) 128
    rw [←pow_mul] at h
    exact (lt_irrefl _) ((Nat.pow_lt_pow_right (by decide) (show 60*128<lo by omega)).trans_le
      (row.1.trans h))
  have basic : 511≤n := (by decide : 511≤2^60).trans large
  let T := (2:ℕ)^HalfGreaves.cubeExponent hi
  let Y := hi-trim
  let J := 2*hi
  let normal := (Grid.Q:ℝ)/width n/Y
  let base := grossWord (baseWord lo) hi Y
  have ypos : 0 < (Y:ℝ) := by exact_mod_cast (show 0<Y by dsimp [Y]; omega)
  have rebate : (J:ℝ)-2*Y=2*(trim:ℝ) := by
    unfold J Y
    rw [Nat.cast_mul,Nat.cast_sub (by omega : trim≤hi)]
    push_cast
    ring
  have start : (J:ℝ)-2*Y ≤ score 5793 := by
    rw [rebate]
    have h := Greaves.score_mono (x:=(2:ℝ)^8) (by positivity) (by norm_num : (2:ℝ)^8≤5793)
    rw [HalfGreaves.score_pow_two] at h
    norm_num at h
    have trimReal : (trim:ℝ)≤512 := by exact_mod_cast trimCap
    exact (show 2*(trim:ℝ)≤1024 by linarith).trans h
  have nonneg : 0 ≤ 3*(Y:ℝ)-J := by
    have room : J ≤ 3*Y := by dsimp [J,Y]; omega
    exact sub_nonneg.mpr (by exact_mod_cast room)
  have height : score (n^2+2*n:ℕ) ≤ (J:ℝ) := by
    apply (HalfGreaves.score_le_iff_pow_le (by omega : 0<n^2+2*n)).mpr
    calc
      _ ≤ ((n+1)^2)^128 := Nat.pow_le_pow_left (by nlinarith) _
      _ = ((n+1)^128)^2 := by rw [←pow_mul,←pow_mul]
      _ ≤ ((2:ℕ)^hi)^2 := Nat.pow_le_pow_left row.2 _
      _ = 2^J := by unfold J; rw [←pow_mul,Nat.mul_comm hi]
  have squares := squareBound basic
  have realMargin : (cost:ℝ)+(squareCost:ℝ)+reserve ≤ base := by exact_mod_cast room
  have inside (m : ℕ) (hm : m ∈ halfSupport n A 5793) : n^2 < m ∧ m < (n+1)^2 := by
    have live := (halfTent_pos_iff (by omega : 2 ≤ n)).mpr (SievePointwise.mem_halfSupport.mp hm).1
    rcases side with rfl | rfl
    · obtain ⟨left,right⟩ := lower_halfTent_support (by omega) live
      exact ⟨left,right.trans (nested_endpoints n).2⟩
    · obtain ⟨left,right⟩ := upper_halfTent_support (by omega) live
      exact ⟨lt_of_le_of_lt (nested_endpoints n).1 left,right⟩
  have baseBound : (base:ℝ) ≤ normal*((3*(Y:ℝ)-J)*
      (∑ m ∈ halfSupport n A 5793,peakWeight n A m)) := by
    have h := base_readout (A:=A) large fit row
    have whole : J≤3*Y := by dsimp [J,Y]; omega
    have rounding : (base:ℝ)*Y ≤ (baseWord lo:ℝ)*(3*Y-J) := by
      have h := Nat.div_mul_le_self (baseWord lo*(3*Y-J)) Y
      change (base:ℕ)*Y≤baseWord lo*(3*Y-J) at h
      have cast : (base:ℝ)*Y ≤ ((baseWord lo*(3*Y-J):ℕ):ℝ) := by exact_mod_cast h
      rw [Nat.cast_mul,Nat.cast_sub whole] at cast
      simpa only [Nat.cast_mul,Nat.cast_ofNat] using cast
    have physical := mul_le_mul_of_nonneg_right h (div_nonneg nonneg ypos.le)
    calc
      _ ≤ (baseWord lo:ℝ)*(3*Y-J)/Y := (le_div_iff₀ ypos).mpr rounding
      _ = (baseWord lo:ℝ)*((3*Y-J)/Y) := mul_div_assoc ..
      _ ≤ _ := physical
      _ = _ := by dsimp [normal]; ring
  have counted := p2_count_of_debits (T:=T) (normalization:=normal)
    (B:=base) (D:=cost) (C:=squareCost) (reserve:=(reserve:ℝ))
    (by omega) (by norm_num : (0:ℝ)<5793) squares.1 ypos.le nonneg start height
    (by unfold normal width; positivity) inside baseBound
    ((le_of_eq (by unfold normal J Y; ring)).trans (debit A side))
    ((le_of_eq (by unfold normal width J; ring)).trans squares.2) realMargin
  have widthPos : (0:ℝ) < width n := by
    exact_mod_cast (show 0 < 2*halfRadius n by unfold halfRadius; omega)
  let count := ((halfSupport n A 5793).filter IsP2).card
  have fraction : (3*(Y:ℝ)-J)/Y ≤ 1 := by
    apply (div_le_one ypos).mpr
    have : (2*Y:ℕ) ≤ J := by unfold J Y; omega
    have h : 2*(Y:ℝ) ≤ J := by exact_mod_cast this
    linarith
  have perWidth : (reserve:ℝ) ≤ 2*(Grid.Q:ℝ)*count/width n := by
    refine counted.trans ?_
    change normal*(2*(3*(Y:ℝ)-J)*count) ≤ _
    calc
      _ = (2*(Grid.Q:ℝ)*count/width n)*((3*(Y:ℝ)-J)/Y) := by unfold normal; ring
      _ ≤ (2*(Grid.Q:ℝ)*count/width n)*1 := mul_le_mul_of_nonneg_left fraction (by positivity)
      _ = _ := mul_one _
  exact_mod_cast (le_div_iff₀ widthPos).mp perWidth

theorem holdsAt_of_terminal_mark_with_square_trim {n lo hi trim cost squareCost : ℕ}
    (lower : 29504 ≤ lo) (order : lo ≤ hi) (fit : lo ≤ 33536) (trimCap : trim≤512)
    (row : InFiniteScore lo hi n)
    (squareBound : 511≤n →
      let T := (2:ℕ)^HalfGreaves.cubeExponent hi
      let H := 2*halfRadius n
      let Y := hi-trim
      n^2+2*n < (T+1)^3 ∧
        (Grid.Q:ℝ)/H*(2*H*squareSum 5793 (2*hi:ℕ) Y T+4*(3*(Y:ℝ)-(2*hi:ℕ))*T)/Y ≤ squareCost)
    (debit : ∀ A, A=n^2 ∨ A=n*(n+1) →
      (Grid.Q:ℝ)/width n*(∑ m∈halfSupport n A 5793,peakWeight n A m*
        marked (2*hi:ℕ) (hi-trim:ℕ) m)/(hi-trim:ℕ) ≤ cost)
    (positive : cost+squareCost<grossWord (baseWord lo) hi (hi-trim)) : HoldsAt n := by
  have basic : 2 ≤ n := by
    by_contra! small
    have cap := Nat.pow_le_pow_left (show n+1 ≤ 2 by omega) 128
    exact ((Nat.pow_lt_pow_right (by decide : 1 < (2:ℕ)) (by omega : 128 < lo)).not_ge (row.1.trans cap))
  have support (A : ℕ) (side : A=n^2 ∨ A=n*(n+1)) :
      ∃ m ∈ halfSupport n A 5793, IsP2 m := by
    have count := count_of_terminal_mark_with_square_trim lower order fit trimCap row squareBound debit
      (reserve:=1) (by omega) side
    have widthPos : 0 < 2*halfRadius n := by unfold halfRadius; omega
    have nonempty : ((halfSupport n A 5793).filter IsP2).Nonempty := by
      apply card_pos.mp
      by_contra! zero
      rw [Nat.eq_zero_of_le_zero zero, mul_zero, one_mul] at count
      omega
    obtain ⟨m, member⟩ := nonempty
    exact ⟨m,(mem_filter.mp member).1,(mem_filter.mp member).2⟩
  obtain ⟨p,hp,witnessLeft⟩ := support (n^2) (Or.inl rfl)
  obtain ⟨q,hq,witnessRight⟩ := support (n*(n+1)) (Or.inr rfl)
  have left := lower_halfTent_support basic ((halfTent_pos_iff basic).mpr (SievePointwise.mem_halfSupport.mp hp).1)
  have right := upper_halfTent_support basic ((halfTent_pos_iff basic).mpr (SievePointwise.mem_halfSupport.mp hq).1)
  exact ⟨⟨p,left.1,left.2,witnessLeft⟩,⟨q,right.1,right.2,witnessRight⟩⟩

theorem holdsAt_of_terminal_mark_with_square_at {n lo hi cost squareCost : ℕ}
    (lower : 29504 ≤ lo) (order : lo ≤ hi) (fit : lo ≤ 33536)
    (row : InFiniteScore lo hi n)
    (squareBound : 511≤n →
      let T := (2:ℕ)^HalfGreaves.cubeExponent hi
      let H := 2*halfRadius n
      let Y := hi-472
      n^2+2*n < (T+1)^3 ∧
        (Grid.Q:ℝ)/H*(2*H*squareSum 5793 (2*hi:ℕ) Y T+4*(3*(Y:ℝ)-(2*hi:ℕ))*T)/Y ≤ squareCost)
    (debit : ∀ A, A=n^2 ∨ A=n*(n+1) →
      (Grid.Q:ℝ)/width n*(∑ m∈halfSupport n A 5793,peakWeight n A m*
        marked (2*hi:ℕ) (hi-472:ℕ) m)/(hi-472:ℕ) ≤ cost)
    (positive : cost+squareCost<grossWord (baseWord lo) hi (hi-472)) : HoldsAt n :=
  holdsAt_of_terminal_mark_with_square_trim lower order fit (by decide) row squareBound debit positive

theorem holdsAt_of_terminal_mark_with_square {n lo hi cost squareCost : ℕ}
    (lower : 29504 ≤ lo) (order : lo ≤ hi) (upper : hi ≤ 31168)
    (row : InFiniteScore lo hi n)
    (squareBound : 511≤n →
      let T := (2:ℕ)^HalfGreaves.cubeExponent hi
      let H := 2*halfRadius n
      let Y := hi-472
      n^2+2*n < (T+1)^3 ∧
        (Grid.Q:ℝ)/H*(2*H*squareSum 5793 (2*hi:ℕ) Y T+4*(3*(Y:ℝ)-(2*hi:ℕ))*T)/Y ≤ squareCost)
    (debit : ∀ A, A=n^2 ∨ A=n*(n+1) →
      (Grid.Q:ℝ)/width n*(∑ m∈halfSupport n A 5793,peakWeight n A m*
        marked (2*hi:ℕ) (hi-472:ℕ) m)/(hi-472:ℕ) ≤ cost)
    (positive : cost+squareCost<grossWord (baseWord lo) hi (hi-472)) : HoldsAt n :=
  holdsAt_of_terminal_mark_with_square_at lower order (by omega) row squareBound debit positive

theorem holdsAt_of_sharp_terminal_mark {n lo hi cost : ℕ}
    (lower : 30812 ≤ lo) (order : lo ≤ hi) (upper : hi ≤ 31168)
    (row : InFiniteScore lo hi n)
    (debit : ∀ A, A=n^2 ∨ A=n*(n+1) →
      (Grid.Q:ℝ)/width n*(∑ m∈halfSupport n A 5793,peakWeight n A m*
        marked (2*hi:ℕ) (hi-472:ℕ) m)/(hi-472:ℕ) ≤ cost)
    (positive : cost+17200001<grossWord (baseWord lo) hi (hi-472)) : HoldsAt n :=
  holdsAt_of_terminal_mark_with_square (by omega) order upper row
    (fun large => by
      simpa only [Nat.cast_ofNat] using square_loss_sharp_first89 large lower order upper row)
    debit positive

theorem holdsAt_of_terminal_mark {n lo hi cost : ℕ}
    (lower : 30812 ≤ lo) (order : lo ≤ hi) (upper : hi ≤ 31168)
    (row : InFiniteScore lo hi n)
    (debit : ∀ A, A=n^2 ∨ A=n*(n+1) →
      (Grid.Q:ℝ)/width n*(∑ m∈halfSupport n A 5793,peakWeight n A m*
        marked (2*hi:ℕ) (hi-472:ℕ) m)/(hi-472:ℕ) ≤ cost)
    (positive : cost+50000001<grossWord (baseWord lo) hi (hi-472)) : HoldsAt n :=
  holdsAt_of_sharp_terminal_mark lower order upper row debit (by omega)

#print axioms holdsAt_of_sharp_terminal_mark
#print axioms holdsAt_of_terminal_mark_with_square
#print axioms holdsAt_of_terminal_mark_with_square_at
#print axioms finite_score_grid_cover
#print axioms holdsAt_of_terminal_mark

end OppermannP2.HalfTerminalQuadratic
