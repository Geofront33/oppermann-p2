import OppermannP2.Analytic.D8Pilot1968Plan
import OppermannP2.Analytic.D8GroupedWordBudget
import OppermannP2.Analytic.D8StockInputs
import OppermannP2.Analytic.AdaptiveD9CompactRows.All

/-! The first pilot reads the already shared ordinary sieve banks and
charges one set of common moments per group. -/

namespace OppermannP2.D8Pilot1968

open Finset LegendreP2 D8GroupedRefund
open AdaptivePairHarmonic (cut)
open AdaptiveD9CompactRows.All (pairBank)
open HalfTable (halfTableVolume scale)
open BrunBudget (value)
open D8GroupedWordBudget (gain groupWord)
open D8EnvelopeBox (harmonicCredit)
open private event charge from OppermannP2.Analytic.D8MixedRefund
open scoped Classical

noncomputable section

set_option Elab.async false
set_option maxHeartbeats 800000

def stockLevel (k : Fin 4) (g : Group) (q : ℕ) : ℕ := level (even k) g.left q

def rawStockError (k : Fin 4) (g : Group) (q : ℕ) : ℕ := D8StockInputs.errorWord pairBank true g.left (stockLevel k g q)

def stockError (k : Fin 4) (g : Group) (q : ℕ) : ℕ := min scale (rawStockError k g q)

def stockDensity (k : Fin 4) (g : Group) (q j : ℕ) : ℕ :=
  D8StockInputs.laneWord pairBank true g.left (stockLevel k g q) j

def stockWord (k : Fin 4) (g : Group) : ℤ :=
  groupWord (localHeight k) 192 (J k) (trim k) g (startWeight g.left) (increase k) (stockDensity k g) (stockError k g)

def wordTotal (k : Fin 4) : ℤ := ∑ g ∈ groups (even k), stockWord k g

private theorem scale_eq : (scale:ℝ)=(BrunBudget.unit:ℝ) := rfl

theorem off_credit {n A : ℕ} (hn : 1999 ≤ n) (hA : A=n^2 ∨ A=n*(n+1))
    (k : Fin 4) (height : 2^(localHeight k) ≤ (n^2+2*n)^4)
    (I : Finset ℕ) (cutFit : ∀ p ∈ I, DyadicPrimeMass.boundary 192 ≤ ((2:ℕ)^p:ℕ))
    (diagonal : ℕ → ℝ)
    (sameSound : ∀ p ∈ I, diagonal p*halfTableVolume n 192 ≤
      ∑ m ∈ SieveMass.halfInterval n A, if event p m then halfTent n A m*charge (J k) (trim k) p else 0) :
    ((wordTotal k:ℝ)/(4*scale)+∑ p ∈ I, diagonal p)*halfTableVolume n 192 ≤
      ∑ m ∈ SievePointwise.halfSupport n A (DyadicPrimeMass.boundary 192),
        halfTent n A m*SievePointwise.refund (J k:ℕ) (trim k) m := by
  let G := groups (even k)
  let g (r : Group) (q : ℕ) : ℝ := gain (J k) (trim k) r.left q
  let h (r : Group) (q : ℕ) := harmonicCredit 192 (J k) (trim k) r.left q (value (stockError k r q))
  let e (r : Group) (q j : ℕ) := value (stockDensity k r q j)
  have sp : 0 < (scale:ℝ) := by norm_num [scale]
  have Vn : 0 ≤ halfTableVolume n 192 := by
    unfold halfTableVolume
    exact mul_nonneg (Nat.cast_nonneg _) (BlockSieve.V_pos fun _ h => (HalfTable.mem_quarterPrefix.mp h).1).le
  have facts {r : Group} (hr : r∈G) {q : ℕ} (hq : q∈r.columns) := mask_facts (group_fields hr hq).1
  have offSound (r : Group) (hr : r∈G) (q : ℕ) (hq : q∈r.columns) :
      (h r q-(g r q+15/2)*D8GroupedSpatial.boxPrice 192 (localHeight k) r.left q
        (q+stockLevel k r q/4) (e r q))*halfTableVolume n 192 ≤
          ∑ u ∈ FineD9.ledgerPairs 192 (J k) (trim k) with FineD9.primePairBit u = (r.left,q),
            SieveMass.pairRefundMass n A (J k) (trim k) u := by
    by_cases live : rawStockError k r q ≤ scale
    · obtain ⟨lo,hi,pq,zfit,_,big,fit,mult⟩ := facts hr hq
      have levelPos : 48 ≤ stockLevel k r q/4 := by unfold stockLevel; omega
      have relative := D8StockInputs.relative pairBank true lo hi (j:=stockLevel k r q) fit
      have clip : stockError k r q = rawStockError k r q := min_eq_right live
      change _ ≤ _*value (rawStockError k r q) at relative
      rw [←clip] at relative
      have ef : value (stockError k r q) ≤ 1 := by
        have le : (stockError k r q:ℝ) ≤ scale := Nat.cast_le.mpr (min_le_left ..)
        unfold value
        rw [←scale_eq]
        exact (div_le_one sp).mpr le
      have weights (j : ℕ) (hj : j∈Icc 1 15) := D8StockInputs.count pairBank true lo hi fit levelPos mult
        (mem_Icc.mp hj).1 (mem_Icc.mp hj).2
      exact D8EnvelopeBox.box_sound CompactThetaCount.theta4
        (SchoenfeldUpstream.quarterVolumeRatio_schoenfeld TailPrimeInputsRH.rh) true
        hn hA height (by decide : 190 ≤ 192) zfit lo (by omega) pq (group_gap hr hq)
        mult levelPos (e r q) weights ef relative
    · have clip : stockError k r q=scale := min_eq_left (by omega)
      have done : value scale=1 := by unfold value; rw [←scale_eq,div_self sp.ne']
      have zero : h r q=0 := by unfold h harmonicCredit; rw [clip,done,sub_self,mul_zero]
      rw [zero,zero_sub]
      have gn : 0 ≤ g r q+15/2 := by unfold g; positivity
      refine (mul_nonpos_of_nonpos_of_nonneg (neg_nonpos.mpr (mul_nonneg gn (D8GroupedSpatial.boxPrice_nonneg ..))) Vn).trans ?_
      exact sum_nonneg fun u _ => mul_nonneg (le_max_left ..) (SieveMass.cofactorMass_nonneg ..)
  have one : 1 ≤ A := by
    have nPos : 0 < n := by omega
    rcases hA with rfl | rfl <;> exact Nat.succ_le_of_lt (by positivity)
  have true_credit := D8GroupedRefund.grouped_refund (Z:=192) (J:=J k) (Y:=trim k)
    (a:=localHeight k) (n:=n) (A:=A) one
    G (groups_disjoint (even k)) (fun r hr q hq => (facts hr hq).2.2.1) I cutFit g h e
    (fun _ _ _ => by unfold g; positivity) (fun _ _ _ _ => by unfold e value; positivity) diagonal
    (fun r hr q hq => by
      rw [(group_fields hr hq).2]
      convert offSound r hr q hq using 1
      · rfl
      · apply sum_congr
        · ext u
          simp only [mem_filter]
        · intro _ _
          rfl) sameSound
  have wordBound : (wordTotal k:ℝ)/(4*scale) ≤ ∑ r∈G, groupCredit 192 (localHeight k) r (g r) (h r) (e r) := by
    unfold wordTotal G
    rw [Int.cast_sum,sum_div]
    exact sum_le_sum fun r hr => D8GroupedWordBudget.groupWord_sound _ _ _ _ _ _ _ _ _
      (group_left_pos hr)
      (fun q hq => by have f := facts hr hq; omega)
      (fun _ _ => min_le_left ..) (fun q hq => group_weight hr hq)
  exact (mul_le_mul_of_nonneg_right (add_le_add_left wordBound _) Vn).trans true_credit

#print axioms off_credit

end
end OppermannP2.D8Pilot1968
