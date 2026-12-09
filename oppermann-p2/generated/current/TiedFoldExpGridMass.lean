import TiedFoldExpGrid
import Mathlib.Data.Nat.Prime.Factorial
import Mathlib.Data.Nat.Sqrt

/-! Read the two finite reciprocal moments of all tied-charge primes below
2^16 from one outward grid. Overlapping integer intervals are allowed. -/

namespace OppermannP2.ScoreSieveCoprime.ExpGrid

open Finset EulerScoreLaw
open ScoreGroupedFourierArithmetic (roundUp)

private theorem wheel_dvd : wheel ∣ Nat.factorial 256 := by decide +kernel

private theorem scalePositive : (0:ℝ) < gridScale := by norm_num [gridScale]

private theorem prefixScore_above {p : ℕ} (large : 4001 ≤ p) : startIndex < prefixScore p := by
  have positive : (0:ℝ)<p := by exact_mod_cast (show 0<p by omega)
  have first : (startEdge.2:ℝ) < gridScale*p := by
    have comparison : startEdge.2 < gridScale*4001 := by decide
    exact_mod_cast comparison.trans_le (Nat.mul_le_mul_left gridScale large)
  have before : Real.exp ((startIndex:ℝ)/2000) < p :=
    lt_of_mul_lt_mul_left (startEdge_sound.2.trans_lt first) scalePositive.le
  have logBefore := (Real.lt_log_iff_exp_lt positive).mpr before
  refine Nat.lt_ceil.mpr ?_
  unfold delta
  linarith only [logBefore]

set_option maxRecDepth 50000 in
set_option maxHeartbeats 0 in
theorem lastEdgeBeyond : gridScale*limit ≤ (edge bins).1 := by decide +kernel

private theorem prefixScore_below {p : ℕ} (positive : 0<p) (small : p<limit) : prefixScore p ≤ startIndex+bins := by
  have pp : (0:ℝ)<p := by exact_mod_cast positive
  have last : (gridScale:ℝ)*p ≤ (edge bins).1 := by
    exact_mod_cast (Nat.mul_le_mul_left gridScale small.le).trans lastEdgeBeyond
  have atMost := le_of_mul_le_mul_left (last.trans (edge_sound bins).1) scalePositive
  have logAtMost := (Real.log_le_iff_le_exp pp).mpr atMost
  refine Nat.ceil_le.mpr ?_
  unfold delta
  linarith only [logAtMost]

private noncomputable def chargeIndex (p : ℕ) : ℕ := prefixScore p-(startIndex+1)

private theorem scoreIndex {p : ℕ} (large : 4001 ≤ p) : prefixScore p = startIndex+chargeIndex p+1 := by
  have bound := prefixScore_above large
  unfold chargeIndex
  omega

private theorem indexLive {p : ℕ} (large : 4001 ≤ p) (small : p<limit) : chargeIndex p<bins := by
  have bound := prefixScore_below (show 0<p by omega) small
  rw [scoreIndex large] at bound
  omega

private theorem survives_of_bin {p i : ℕ} (prime : p.Prime) (large : 4001 ≤ p)
    (score : prefixScore p=startIndex+i+1) : p ∈ survivors (edge i) := by
  have pl : (0:ℝ)<p := by exact_mod_cast prime.pos
  have belowScore : startIndex+i < prefixScore p := by omega
  have aboveScore : prefixScore p ≤ startIndex+i+1 := score.le
  have belowLog := Nat.lt_ceil.mp belowScore
  have aboveLog := Nat.ceil_le.mp aboveScore
  change ((startIndex+i:ℕ):ℝ)<Real.log (p:ℝ)/delta at belowLog
  change Real.log (p:ℝ)/delta ≤ ((startIndex+i+1:ℕ):ℝ) at aboveLog
  have belowExp : Real.exp (((startIndex+i:ℕ):ℝ)/2000)<p := (Real.lt_log_iff_exp_lt pl).mp (by
    unfold delta at belowLog
    linarith only [belowLog])
  have aboveExp : (p:ℝ) ≤ Real.exp (((startIndex+i+1:ℕ):ℝ)/2000) := (Real.log_le_iff_le_exp pl).mp (by
    unfold delta at aboveLog
    linarith only [aboveLog])
  have left : (edge i).1 < p*gridScale := by
    have bound := (edge_sound i).1.trans_lt (mul_lt_mul_of_pos_left belowExp scalePositive)
    rw [mul_comm] at bound
    exact_mod_cast bound
  have right : p*gridScale ≤ (advance (edge i)).2 := by
    have limitBound := (mul_le_mul_of_nonneg_left aboveExp scalePositive.le).trans (edge_sound (i+1)).2
    rw [mul_comm] at limitBound
    exact_mod_cast limitBound
  have first : binFirst (edge i) ≤ p := by
    exact max_le large ((Nat.div_lt_iff_lt_mul (by decide : 0 < gridScale)).mpr left)
  have last : p ≤ binLast (edge i) := (Nat.le_div_iff_mul_le (by decide : 0 < gridScale)).mpr right
  unfold survivors
  apply List.mem_filter.mpr
  exact ⟨List.mem_range'_1.mpr ⟨first,by omega⟩,
    decide_eq_true ((prime.coprime_factorial_of_lt (by omega : 256<p)).coprime_dvd_right wheel_dvd)⟩

theorem tiedPrime_mem_paidBin {p : ℕ} (tied : TiedPrime p) (small : p<limit) :
    chargeIndex p < bins ∧ p ∈ paidBin (edge (chargeIndex p)) := by
  obtain ⟨large,prime,q,_,qPrime,qOdd,different,same⟩ := tied
  have qLarge := tied_charge_large qPrime prime qOdd (by omega) different same
  let i := chargeIndex p
  have score : prefixScore q=prefixScore p := by unfold charge at same; exact_mod_cast same
  have pLive := survives_of_bin prime large (scoreIndex large)
  have qLive := survives_of_bin qPrime qLarge (score.trans (scoreIndex large))
  have pair : ({p,q}:Finset ℕ) ⊆ (survivors (edge i)).toFinset := by
    intro u hu
    rcases mem_insert.mp hu with rfl | eq
    · exact List.mem_toFinset.mpr pLive
    · rw [mem_singleton] at eq
      exact List.mem_toFinset.mpr (eq ▸ qLive)
  have count : 2 ≤ (survivors (edge i)).length := by
    have bound := (Finset.card_le_card pair).trans (List.toFinset_card_le _)
    simpa only [card_pair (Ne.symm different)] using bound
  exact ⟨indexLive large small, by
    unfold paidBin
    rw [ite_eq_left count]
    exact List.mem_filter.mpr ⟨pLive,decide_eq_true small⟩⟩

private theorem paidBin_nodup (a : ℕ×ℕ) : (paidBin a).Nodup := by
  unfold paidBin
  split
  · unfold survivors
    have base : (List.range' (binFirst a) (binLast a+1-binFirst a)).Nodup := List.nodup_range'
    exact (base.filter _).filter _
  · exact List.nodup_nil

private theorem sumOverBins_read (price : ℕ→ℕ) (count first : ℕ) :
    sumOverBins price count (edge first) =
      ∑ j∈range count, (∑ p∈(paidBin (edge (first+j))).toFinset,price p) := by
  induction count generalizing first with
  | zero => simp [sumOverBins]
  | succ count ih =>
    rw [sumOverBins,sum_range_succ',show advance (edge first)=edge (first+1) by rfl,ih]
    rw [Nat.add_comm ((List.map price (paidBin (edge first))).sum)]
    apply congrArg₂ Nat.add
    · apply sum_congr rfl
      intro j _
      rw [show first+1+j=first+(j+1) by omega]
    · rw [Nat.add_zero,List.sum_toFinset _ (paidBin_nodup _)]


theorem finiteTied_ticks {S : Finset ℕ} (price : ℕ→ℕ) (support : ∀ p∈S, TiedPrime p ∧ p<limit) :
    (∑ p∈S,price p) ≤ sumOverBins price bins startEdge := by
  have covering : ∀ p∈S,chargeIndex p ∈ range bins := fun p hp =>
    mem_range.mpr (tiedPrime_mem_paidBin (support p hp).1 (support p hp).2).1
  have exactSum := sum_fiberwise_of_maps_to covering price
  rw [←exactSum,show startEdge=edge 0 by rfl,sumOverBins_read]
  apply sum_le_sum
  intro i _
  apply sum_le_sum_of_subset_of_nonneg
  · intro p hp
    obtain ⟨inside,index⟩ := mem_filter.mp hp
    have paid := (tiedPrime_mem_paidBin (support p inside).1 (support p inside).2).2
    rw [index] at paid
    simpa only [Nat.zero_add,List.mem_toFinset] using paid
  · exact fun _ _ _ => Nat.zero_le _

#print axioms tiedPrime_mem_paidBin
#print axioms finiteTied_ticks

end OppermannP2.ScoreSieveCoprime.ExpGrid
