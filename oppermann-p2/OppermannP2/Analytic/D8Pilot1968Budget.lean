import OppermannP2.Analytic.D8Pilot1968Off
import OppermannP2.Analytic.D8SameBitWords

/-! Assemble the two physical refund families into one integer inequality
at each of the four scores. -/

namespace OppermannP2.D8Pilot1968

open Finset LegendreP2 BrunBudget
open HalfTable (halfTableVolume quarterPrefix scale)
open D8SameBitWords (diagonalWord)
open AdaptiveD9CompactRows.All (pairBank)
open AdaptiveD9VariableOrders.Pair (orders)
open private event charge from OppermannP2.Analytic.D8MixedRefund
open scoped Classical

noncomputable section

set_option Elab.async false
set_option maxHeartbeats 900000

def sameBits : Finset ℕ := Icc 49 58

def sameLevel (k : Fin 4) (p : ℕ) : ℕ := min 624 (8*((1971/2-(6*p+slack (even k)))/8))

def sameRawError (k : Fin 4) (p : ℕ) : ℕ := D8StockInputs.errorWord pairBank true (p-1) (sameLevel k p)

def sameError (k : Fin 4) (p : ℕ) : ℕ := min scale (sameRawError k p)

def sameDensity (k : Fin 4) (p j : ℕ) : ℕ := D8StockInputs.laneWord pairBank true (p-1) (sameLevel k p) j

def sameWord (k : Fin 4) (p : ℕ) : ℤ :=
  diagonalWord 192 (localHeight k) (J k) (trim k) p (p+sameLevel k p/4) (sameError k p) (sameDensity k p)

def wordRefund (k : Fin 4) : ℤ := wordTotal k + ∑ p ∈ sameBits, sameWord k p

private theorem sameFacts (k : Fin 4) {p : ℕ} (hp : p∈sameBits) :
    48 ≤ p-1 ∧ p-1 ≤ 66 ∧ 32*p+96 ≤ localHeight k ∧ trim k+8*(p+1) ≤ J k ∧
      48 ≤ sameLevel k p/4 ∧ sameLevel k p < 625 ∧ sameLevel k p%8=0 := by
  obtain ⟨lo,hi⟩ := mem_Icc.mp hp
  have index := k.isLt
  refine ⟨by omega,by omega,by unfold localHeight; omega,by unfold trim J localHeight; omega,?_,?_,?_⟩
  · unfold sameLevel slack
    split_ifs <;> omega
  · unfold sameLevel
    omega
  · unfold sameLevel
    rcases le_total 624 (8*((1971/2-(6*p+slack (even k)))/8)) with h | h
    · rw [min_eq_left h]
    · rw [min_eq_right h]
      omega

theorem same_word_sound {n A : ℕ} (hn : 40001 ≤ n) (hA : A=n^2 ∨ A=n*(n+1))
    (k : Fin 4) (height : 2^(localHeight k) ≤ (n^2+2*n)^4) {p : ℕ} (hp : p∈sameBits) :
    ((sameWord k p:ℝ)/(4*scale))*halfTableVolume n 192 ≤
      ∑ m ∈ SieveMass.halfInterval n A, if event p m then halfTent n A m*charge (J k) (trim k) p else 0 := by
  have sp : 0 < (scale:ℝ) := by norm_num [scale]
  have Vn : 0 ≤ halfTableVolume n 192 := by
    unfold halfTableVolume
    exact mul_nonneg (Nat.cast_nonneg _) (BlockSieve.V_pos fun _ h => (HalfTable.mem_quarterPrefix.mp h).1).le
  obtain ⟨lo,hi,room,gap,big,fit,mult⟩ := sameFacts k hp
  obtain ⟨minP,maxP⟩ := mem_Icc.mp hp
  have cut : AdaptivePairHarmonic.cut (p-1)=4*p := by unfold AdaptivePairHarmonic.cut; omega
  have comparison := D8SameBitWords.diagonalWord_sound 192 (localHeight k) (J k) (trim k) p
    (p+sameLevel k p/4) (sameError k p) (sameDensity k p) (by omega) (min_le_left ..)
  have efit : (sameError k p:ℝ)/scale ≤ 1 := (div_le_one sp).mpr (Nat.cast_le.mpr (min_le_left ..))
  apply (mul_le_mul_of_nonneg_right comparison Vn).trans
  by_cases live : sameRawError k p ≤ scale
  · have relative := D8StockInputs.relative pairBank true lo hi (j:=sameLevel k p) fit
    have bracket : AdaptiveSupport.Brackets (quarterPrefix (AdaptivePairHarmonic.cut (p-1)))
        (AdaptiveReplay.rows (orders true) (AdaptivePairHarmonic.cut (p-1))) :=
      AdaptiveD9CompactPairBanks.brackets true lo hi
    rw [cut] at bracket relative
    have errorEq : sameError k p = sameRawError k p := min_eq_right live
    have scaleEq : (scale:ℝ)=(unit:ℝ) := rfl
    change _ ≤ _*value (sameRawError k p) at relative
    rw [←errorEq] at relative
    have lower : BlockSieve.V (quarterPrefix (4*p))*(1-(sameError k p:ℝ)/scale) ≤
        AdaptiveSupport.harmonic (AdaptiveReplay.rows (orders true) (4*p) false (sameLevel k p)) := by
      unfold AdaptiveBracket.direction value at relative
      rw [←scaleEq] at relative
      simp only [Bool.false_eq_true, ite_false] at relative
      linarith only [relative]
    have counts (j : ℕ) (hj : j∈Icc 1 15) := D8StockInputs.count pairBank true lo hi fit big mult
      (mem_Icc.mp hj).1 (mem_Icc.mp hj).2
    refine D8SameBitBudget.diagonal_sound CompactThetaCount.theta4
      (SchoenfeldUpstream.quarterVolumeRatio_schoenfeld TailPrimeInputsRH.rh) hn hA height room (by decide)
      (by omega) (by omega) (by omega) gap (by omega) mult bracket efit lower _ ?_
    intro j hj
    have bill := counts j hj
    rw [cut] at bill
    exact bill
  · have errorEq : sameError k p=scale := min_eq_left (by omega)
    apply le_trans (b:=0) _ (sum_nonneg fun m _ => by
      split_ifs
      · exact mul_nonneg (show 0 ≤ halfTent n A m from le_max_left ..) (le_max_left ..)
      · exact le_rfl)
    apply mul_nonpos_of_nonpos_of_nonneg _ Vn
    unfold D8SameBitBudget.diagonalPrice
    rw [errorEq,div_self sp.ne',sub_self,mul_zero,zero_sub]
    have neg := D8GroupedSpatial.boxPrice_nonneg 192 (localHeight k) p p (p+sameLevel k p/4)
      (fun j => value (sameDensity k p j))
    have triple : 0 ≤ (19:ℝ)/15*((192:ℝ)/(4*p))*D8SameBitBudget.upperMass p^3 := by
      unfold D8SameBitBudget.upperMass
      positivity
    refine mul_nonpos_of_nonneg_of_nonpos (Nat.cast_nonneg _) ?_
    linarith only [neg,triple, show (0:ℝ) ≤ 1/(2:ℝ)^43 by positivity]

theorem refund_sound {n A : ℕ} (hn : 2^48 ≤ n) (hA : A=n^2 ∨ A=n*(n+1))
    (k : Fin 4) (height : 2^(localHeight k) ≤ (n^2+2*n)^4) :
    ((wordRefund k:ℝ)/(4*scale))*halfTableVolume n 192 ≤
      ∑ m ∈ SievePointwise.halfSupport n A (DyadicPrimeMass.boundary 192),
        halfTent n A m*SievePointwise.refund (J k:ℕ) (trim k) m := by
  have hn' : 40001 ≤ n := (by decide : 40001 ≤ 2^48).trans hn
  unfold wordRefund
  push_cast
  rw [add_div,sum_div]
  apply off_credit (by omega) hA k height sameBits
  · intro p hp
    have bound : 48 ≤ p := (by decide : 48 ≤ 49).trans (mem_Icc.mp hp).1
    have eq : DyadicPrimeMass.boundary 192 = (((2:ℕ)^48:ℕ):ℝ) := by
      unfold DyadicPrimeMass.boundary
      rw [show ((192:ℕ):ℝ)/4 = ((48:ℕ):ℝ) by norm_num, Real.rpow_natCast]
      norm_num
    rw [eq]
    exact_mod_cast pow_le_pow_right₀ (by decide : (1:ℕ)≤2) bound
  · exact fun p hp => same_word_sound hn' hA k height hp

/-- The remaining certificate consists of four directed integer sums. -/
theorem refund_certificate (numeric : ∀ k : Fin 4, 4*(pilotCredit k:ℤ)*trim k ≤ wordRefund k)
    (k : Fin 4) (n A : ℕ) (hn : 2^48 ≤ n) (height : 2^(localHeight k) ≤ (n^2+2*n)^4)
    (hA : A=n^2 ∨ A=n*(n+1)) :
    (pilotCredit k:ℝ)*trim k*halfTableVolume n 192 ≤ (scale:ℝ)*
      ∑ m ∈ SievePointwise.halfSupport n A (DyadicPrimeMass.boundary 192),
        halfTent n A m*SievePointwise.refund (J k:ℕ) (trim k) m := by
  have check : 4*(pilotCredit k:ℝ)*trim k ≤ wordRefund k := by exact_mod_cast numeric k
  have diff : (pilotCredit k:ℝ)*trim k ≤ (scale:ℝ)*((wordRefund k:ℝ)/(4*scale)) := by
    have nonzero : (scale:ℝ)≠0 := by norm_num [scale]
    rw [show (scale:ℝ)*((wordRefund k:ℝ)/(4*scale))=(wordRefund k:ℝ)/4 by field_simp [nonzero]]
    linarith only [check]
  have Vn : 0 ≤ halfTableVolume n 192 := by
    unfold halfTableVolume
    exact mul_nonneg (Nat.cast_nonneg _) (BlockSieve.V_pos fun _ h => (HalfTable.mem_quarterPrefix.mp h).1).le
  have tail := mul_le_mul_of_nonneg_left (refund_sound hn hA k height) (by positivity : (0:ℝ) ≤ scale)
  rw [←mul_assoc] at tail
  exact (mul_le_mul_of_nonneg_right diff Vn).trans tail

/-- Complete mathematical reduction of the pilot to its two integral
replays, covering both halves with the same refund arithmetic. -/
theorem holdsAt_of_checks (power : ℤ → ℕ) (certified : ∀ m, PowerWord m 32 (power m))
    (numeric : ∀ k : Fin 4, 4*(pilotCredit k:ℤ)*trim k ≤ wordRefund k)
    (markers : ∀ k : Fin 4, ∑ i ∈ Icc 48 ((trim k-1)/4),
      min (markedFor power k i) (FineD9.markedBitWords (tables k 192) 0 192 (trim k) i) ≤ pilotMark k)
    {n : ℕ} (lo : 2^1968 ≤ (n^2+2*n)^4) (hi : (n^2+2*n)^4 < 2^1972) : HoldsAt n :=
  holdsAt_pilot power certified (refund_certificate numeric) markers lo hi

#print axioms refund_certificate
#print axioms holdsAt_of_checks

end
end OppermannP2.D8Pilot1968
