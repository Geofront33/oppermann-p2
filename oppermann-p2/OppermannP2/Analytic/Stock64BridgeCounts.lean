import OppermannP2.Analytic.VerifiedStock64Target
import OppermannP2.HalfTerminalQuadraticWheelConclusion

/-! Extract uniform counts of primes or products of distinct primes from the 99-row finite bridge. -/

namespace OppermannP2.HalfTerminalQuadratic.ExtendedCover.Stock64

open Finset LegendreP2 LegendreP2.FiniteSieve
open HalfGreaves (peakWeight)
open LegendreP2.Joint (marked)
open SievePointwise (halfSupport)
open DoubleWheel (wheelWord count_of_terminal_mark_with_wheel)
open private up_eq_ceil from OppermannP2.HalfTerminalQuadraticHeadBlockDebit
open scoped Classical

set_option Elab.async false

private theorem wheel_saving {hi : ℕ} (lower : 400 < hi) (upper : hi ≤ 31296) :
    wheelWord hi + 5374685 ≤ squareWord hi := by
  let y := hi - 400
  have live : 0 < y := by omega
  have newDen : 0 < 9098382475*y := Nat.mul_pos (by decide) live
  have oldDen : 0 < 10000*y := Nat.mul_pos (by decide) live
  have limit : (y : ℝ) ≤ 30896 := by exact_mod_cast (show y ≤ 30896 by dsimp [y]; omega)
  have comparison : ((2^44*88807424:ℕ):ℝ)/(9098382475*y:ℕ)+(5374685:ℕ) ≤
      ((2^44*192:ℕ):ℝ)/(10000*y:ℕ) := by
    have pos : 0 < (y:ℝ) := Nat.cast_pos.mpr live
    push_cast
    rw [← div_div, ← div_div]
    apply (le_div_iff₀ pos).mpr
    rw [add_mul, div_mul_cancel₀ _ pos.ne']
    have scaled := mul_le_mul_of_nonneg_right limit (by norm_num : (0:ℝ) ≤ 5374685)
    norm_num at scaled ⊢
    linarith only [scaled]
  have rounded := Int.ceil_mono comparison
  rw [Int.ceil_add_natCast] at rounded
  let newer := Elementary.up (2^44*88807424) (9098382475*y)
  let older := Elementary.up (2^44*192) (10000*y)
  have signed : (newer:ℤ)+5374685 ≤ older := by
    dsimp only [newer, older]
    rw [up_eq_ceil _ newDen, up_eq_ceil _ oldDen]
    exact rounded
  have natural : newer + 5374685 ≤ older := by exact_mod_cast signed
  change newer+1+5374685 ≤ older+1
  omega

theorem bridge_wheel_count_of_archived_prefix_charge
    (oldHead : ∀ i, prefixSubtotal i ≤ archivedPrefixAllowance i)
    {n : ℕ} (band : InFiniteScore 29504 31296 n) :
    6501992*(2*halfRadius n) ≤ 2*Grid.Q*(((Ioo (n^2) (n*(n+1))).filter IsP2).card) ∧
    6501992*(2*halfRadius n) ≤ 2*Grid.Q*(((Ioo (n*(n+1)) ((n+1)^2)).filter IsP2).card) := by
  obtain ⟨i,inside⟩ := rowAt_cover band
  let r := rowAt i
  let cost := fusedHeadCap i+14000+tailCap i
  obtain ⟨lower,order,upper,_,_⟩ := rowAt_bounds i
  have fit : r.lo ≤ 33536 := (order.le.trans upper).trans (by decide)
  have live : 3200 ≤ r.hi-400 := by dsimp only [r]; omega
  have room : cost+wheelWord r.hi+6501992 ≤ HalfJoint.grossWord (baseWord r.lo) r.hi (r.hi-400) := by
    have reserve := fusedReserve i
    have saving := wheel_saving (show 400 < r.hi by omega) upper
    dsimp only [cost,r] at reserve saving ⊢
    omega
  have markingCharge : sharpenedMarkingWord (r.hi-400) (feesWith middleFee i) ≤ cost := by
    apply markingWord_of_head_bound i (head_budget_of_archived_prefix_charge i (oldHead i))
    intro k late _
    have outside : ¬k < 5633 := by unfold tailStart at late; omega
    simp only [feesWith,ite_eq_right outside,ite_eq_right (Nat.not_lt.mpr late)]
  have debit A (side : A=n^2 ∨ A=n*(n+1)) :
      (Grid.Q:ℝ)/HalfJoint.width n*(∑ m∈halfSupport n A 5793,
        peakWeight n A m*marked (2*r.hi:ℕ) (r.hi-400:ℕ) m)/(r.hi-400:ℕ) ≤ (cost:ℝ) := by
    apply marked_readout_of_fee_total (feesWith middleFee i)
      ((sharpened_bank_fee_total live _).trans (by exact_mod_cast markingCharge))
      (fun m hm => (Nat.zero_le A).trans_lt (SievePointwise.mem_halfSupport.mp hm).1.1)
    exact fun p prime rough last => quotes_of_stock_bands middle_quotes
      (tail_quotes_of_prefix_and_hard stock64_prefixStageAnchor stockTailHardReadoutsPlateau)
      i inside side prime rough last
  have count {A} (side : A=n^2 ∨ A=n*(n+1)) :=
    count_of_terminal_mark_with_wheel lower order.le fit upper inside debit room side
  have nlarge : 2 ≤ n := (by decide : 2 ≤ 2^60).trans (Rebate800WideRows.wide_inputs lower inside)
  have left : (halfSupport n (n^2) 5793).filter IsP2 ⊆ (Ioo (n^2) (n*(n+1))).filter IsP2 := by
    intro m used
    obtain ⟨support,p2⟩ := mem_filter.mp used
    exact mem_filter.mpr ⟨mem_Ioo.mpr (lower_halfTent_support nlarge
      ((halfTent_pos_iff nlarge).mpr (SievePointwise.mem_halfSupport.mp support).1)),p2⟩
  have right : (halfSupport n (n*(n+1)) 5793).filter IsP2 ⊆ (Ioo (n*(n+1)) ((n+1)^2)).filter IsP2 := by
    intro m used
    obtain ⟨support,p2⟩ := mem_filter.mp used
    exact mem_filter.mpr ⟨mem_Ioo.mpr (upper_halfTent_support nlarge
      ((halfTent_pos_iff nlarge).mpr (SievePointwise.mem_halfSupport.mp support).1)),p2⟩
  exact ⟨(count (Or.inl rfl)).trans (Nat.mul_le_mul_left _ (card_le_card left)),
    (count (Or.inr rfl)).trans (Nat.mul_le_mul_left _ (card_le_card right))⟩

theorem bridge_count_of_archived_prefix_charge
    (oldHead : ∀ i, prefixSubtotal i ≤ archivedPrefixAllowance i)
    {n : ℕ} (band : InFiniteScore 29504 31296 n) :
    1127307*(2*halfRadius n) ≤ 2*Grid.Q*(((Ioo (n^2) (n*(n+1))).filter IsP2).card) ∧
    1127307*(2*halfRadius n) ≤ 2*Grid.Q*(((Ioo (n*(n+1)) ((n+1)^2)).filter IsP2).card) := by
  obtain ⟨left,right⟩ := bridge_wheel_count_of_archived_prefix_charge oldHead band
  have weaker := Nat.mul_le_mul_right (2*halfRadius n) (by decide : 1127307 ≤ 6501992)
  exact ⟨weaker.trans left,weaker.trans right⟩

#print axioms bridge_wheel_count_of_archived_prefix_charge

end OppermannP2.HalfTerminalQuadratic.ExtendedCover.Stock64

namespace OppermannP2

open Finset LegendreP2
open scoped Classical

/-- The two coarse-sieve restrictions on repeated factors strengthen the uniform count. -/
theorem stock64_bridge_wheel_count {n : ℕ} (band : InFiniteScore 29504 31296 n) :
    6501992*(2*halfRadius n) ≤ 2*Grid.Q*(((Ioo (n^2) (n*(n+1))).filter IsP2).card) ∧
    6501992*(2*halfRadius n) ≤ 2*Grid.Q*(((Ioo (n*(n+1)) ((n+1)^2)).filter IsP2).card) :=
  HalfTerminalQuadratic.ExtendedCover.Stock64.bridge_wheel_count_of_archived_prefix_charge
    HalfTerminalQuadratic.ExtendedCover.Stock64.archived_prefix_budget band

/-- The 99-row bridge gives a uniform P2 count in each open half. -/
theorem stock64_bridge_p2_count {n : ℕ} (band : InFiniteScore 29504 31296 n) :
    1127307*(2*halfRadius n) ≤ 2*Grid.Q*(((Ioo (n^2) (n*(n+1))).filter IsP2).card) ∧
    1127307*(2*halfRadius n) ≤ 2*Grid.Q*(((Ioo (n*(n+1)) ((n+1)^2)).filter IsP2).card) :=
  HalfTerminalQuadratic.ExtendedCover.Stock64.bridge_count_of_archived_prefix_charge
    HalfTerminalQuadratic.ExtendedCover.Stock64.archived_prefix_budget band

#print axioms stock64_bridge_p2_count
#print axioms stock64_bridge_wheel_count

end OppermannP2
