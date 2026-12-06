import OppermannP2.Analytic.HeadTail.HeadTailExceptionalTransportAudit
import OppermannP2.Analytic.HeadTail.HeadTailKernelEnergyAudit
import OppermannP2.Analytic.HeadTail.HeadTailIdentityPriceAudit
import OppermannP2.Analytic.HeadTail.ScoreSieveOddReciprocalMomentExperiment

/-! All shifted singleton terms have the original numerical prices at their
occupied boxes, with one uniform coefficient on the long axis. -/
namespace OppermannP2.HeadTailExceptional

open Finset Real
open TentTailCount (reference logReference cutoff)
open LegendreP2.FullScore (Cell)
open EulerScoreLaw (law)
open ScoreSievePhysicalAxes (ordinarySet)
open ScoreSieveCoprime
open HeadTailActualBox (longCoordinates)
open HeadTailAddresses (addressSize)
open HeadTailBoxKernel (quotientPrice quotient_discrepancy headFee)
open ScoreSieveWordMasks (comparisonCost)
open PrefixCrossedMomentsAudit (dyad)
open HeadTailLowFootprint (height2)
open private height2_log from OppermannP2.Analytic.HeadTail.HeadTailLowFootprintAudit
open scoped Classical

noncomputable section

/-- Nonidentity divisors with both physical quotient axes occupied. -/
def headActiveFolds (n : ℕ) (terminal : ℕ → ℤ) (k : Cell) : Finset ℕ :=
  ((range (2*2^k.2+1)).filter eligible).filter (fun e => e≠1 ∧
    (dividedAxis (headShortCoordinates n terminal k) e).Nonempty ∧
    (dividedAxis (longCoordinates n terminal k) e).Nonempty)

theorem head_fold_wheel {n e : ℕ} {terminal : ℕ → ℤ} {k : Cell} (he : e∈headActiveFolds n terminal k) :
    4001 ≤ e := ((mem_filter.mp (mem_filter.mp he).1).2.resolve_left (mem_filter.mp he).2.1).1

theorem head_fold_limits {n e : ℕ} {terminal : ℕ → ℤ} {k : Cell} (large : 3 ≤ cutoff n)
    (he : e∈headActiveFolds n terminal k) : e ≤ 2*2^k.1 ∧ e ≤ 2*2^k.2 := by
  have ep : 0 < e := (by decide : 0<4001).trans_le (head_fold_wheel he)
  obtain ⟨a,ha⟩ := (mem_filter.mp he).2.2.1
  obtain ⟨b,hb⟩ := (mem_filter.mp he).2.2.2
  have rowBounds := head_row_valid large ((mem_dividedAxis ep).mp ha)
  have col := head_col_valid large ((mem_dividedAxis ep).mp hb)
  have ap : 0<a := Nat.pos_of_ne_zero (fun eq => by simpa [eq] using rowBounds.1.1)
  have bp : 0<b := Nat.pos_of_ne_zero (fun eq => by simpa [eq] using col.1.1)
  exact ⟨(Nat.le_mul_of_pos_right e bp).trans (mem_Ico.mp col.2.2.1).2.le,
    (Nat.le_mul_of_pos_right e ap).trans (mem_Ico.mp rowBounds.2.1).2.le⟩

def headFoldBoxes (n : ℕ) (terminal : ℕ → ℤ) (T : Finset Cell) (e : ℕ) : Finset Cell :=
  T.filter (fun k => e∈headActiveFolds n terminal k)

def headWheel (n : ℕ) (terminal : ℕ → ℤ) (T : Finset Cell) : Finset ℕ :=
  T.biUnion (headActiveFolds n terminal)

theorem head_fold_reindex (n : ℕ) (terminal : ℕ → ℤ) (T : Finset Cell) (f : ℕ → Cell → ℝ) :
    (∑ k∈T,∑ e∈headActiveFolds n terminal k, f e k) =
      ∑ e∈headWheel n terminal T,∑ k∈headFoldBoxes n terminal T e, f e k := by
  unfold headFoldBoxes
  simp_rw [sum_filter]
  rw [sum_comm]
  apply sum_congr rfl
  intro k hk
  rw [←sum_filter]
  congr 1
  ext e
  exact ⟨fun he => mem_filter.mpr ⟨mem_biUnion.mpr ⟨k,hk,he⟩,he⟩,fun he => (mem_filter.mp he).2⟩

private theorem head_axis_card {n e : ℕ} {terminal : ℕ → ℤ} {k : Cell}
    (large : 3 ≤ cutoff n) (ep : 0 < e) :
    ((dividedAxis (headShortCoordinates n terminal k) e).card:ℝ) ≤ (quotientBase (2^k.2) e:ℝ) := by
  have sub : headShortCoordinates n terminal k ⊆ Ico (2^k.2) (2*2^k.2) :=
    fun _ hm => (head_row_valid large hm).2.1
  have hc := card_le_card (dividedAxis_box ep sub)
  rw [Nat.card_Ico,two_mul,Nat.add_sub_cancel] at hc
  exact_mod_cast hc

private theorem head_degree {n : ℕ} {terminal : ℕ → ℤ} {k : Cell}
    (xp : 0<reference n) (height : 1000 ≤ logReference n)
    (choices : ∀ p∈ordinarySet (reference n),∃ w>0,(terminal p,w)∈law p)
    (hit : k∈HeadTailLowFootprint.boxes n 0 terminal) :
    log ((2^k.1:ℕ):ℝ)+log ((2^k.2:ℕ):ℝ) ≤ (11/20:ℝ)*logReference n := by
  have box := (HeadTailLowFootprint.box_bounds xp height choices hit).2.2
  push_cast
  rw [log_pow,log_pow,←add_mul]
  have degree := mul_le_mul_of_nonneg_right box (log_nonneg (by norm_num : (1:ℝ)≤2))
  rwa [mul_assoc,height2_log] at degree

private theorem head_raw_bound {n A B e : ℕ} {terminal : ℕ → ℤ} {k : Cell}
    (theta : LegendreP2.DyadicPrimeMass.Theta4) (hn : 2≤n) (ha : n^2≤A) (hab : A≤B) (hb : B≤n^2+2*n)
    (wide : 2≤B-A) (height : 1000≤logReference n) (cut : 3≤cutoff n) (xp : 0<reference n)
    (choices : ∀ p∈ordinarySet (reference n),∃ w>0,(terminal p,w)∈law p)
    (hit : k∈HeadTailLowFootprint.boxes n 0 terminal) (ep : 0<e) (C : HeadCuts n) {E : ℝ}
    (energy : (∑ c∈dividedAxis (longCoordinates n terminal k) e,1/(c:ℝ)^2) ≤ E) :
    |headFold n A B terminal k C e| ≤ 0.896*(headFee e (comparisonCost (addressSize n))*
      quotientPrice n A B e (2^k.1) (2^k.2) E 1) := by
  have density := head_axis_card (terminal:=terminal) (k:=k) cut ep
  have raw := quotient_discrepancy hn ha hab hb wide height ep
    (show 0<(2:ℕ)^k.1 by positivity) (show 0<(2:ℕ)^k.2 by positivity)
    (longCoordinates n terminal k) (headShortCoordinates n terminal k)
    (fun _ hc => (head_col_valid cut hc).2.2.1) (fun _ hm => (head_row_valid cut hm).2.1)
    (fun _ hc => (head_col_valid cut hc).2.2.2) (fun _ hm => (head_row_valid cut hm).2.2)
    (head_degree xp height choices hit) energy (by simpa only [one_mul] using density) (by norm_num : (0:ℝ)≤1)
  exact head_fold_bound theta height cut ep choices C (HeadTailBoxKernel.quotientPrice_nonneg n A B e (2^k.1) (2^k.2) E 1 (by norm_num)) raw

private theorem head_identity_energy {n : ℕ} {terminal : ℕ → ℤ} {k : Cell} (cut : 3≤cutoff n)
    (longIndex : 0<k.1) :
    (∑ c∈dividedAxis (longCoordinates n terminal k) 1,1/(c:ℝ)^2) ≤ 1/(4*((2^k.1:ℕ):ℝ)) := by
  obtain ⟨j,jEq⟩ := Nat.exists_eq_succ_of_ne_zero longIndex.ne'
  have even : Even (2^k.1:ℕ) := by
    refine ⟨2^j,?_⟩
    rw [jEq,pow_succ]
    omega
  have same : dividedAxis (longCoordinates n terminal k) 1 = longCoordinates n terminal k := by
    ext c
    rw [mem_dividedAxis Nat.one_pos,one_mul]
  rw [same]
  exact ScoreSieveOddReciprocalMomentExperiment.odd_square_reciprocal_sum _ (by positivity) even
    (fun c hc => ⟨(mem_Ico.mp (head_col_valid cut hc).2.2.1).1,
      (mem_Ico.mp (head_col_valid cut hc).2.2.1).2,(head_col_valid cut hc).2.2.2⟩)

theorem head_identity_point_price {n A B : ℕ} {terminal : ℕ → ℤ} {k : Cell}
    (theta : LegendreP2.DyadicPrimeMass.Theta4) (hn : 2≤n) (ha : n^2≤A) (hab : A≤B) (hb : B≤n^2+2*n)
    (wide : 2≤B-A) (height : 1000≤logReference n) (cut : 3≤cutoff n) (xp : 0<reference n)
    (choices : ∀ p∈ordinarySet (reference n),∃ w>0,(terminal p,w)∈law p)
    (hit : k∈HeadTailLowFootprint.boxes n 0 terminal) (longIndex : 0<k.1) (C : HeadCuts n) :
    |headFold n A B terminal k C 1| ≤ 0.896*(2*comparisonCost (addressSize n)+1)*
      HeadTailIdentityPrice.boxPrice n A B k 1 := by
  have raw := head_raw_bound theta hn ha hab hb wide height cut xp choices hit Nat.one_pos C
    (head_identity_energy cut longIndex)
  exact raw.trans_eq (by unfold HeadTailIdentityPrice.boxPrice; simp [headFee,mul_assoc])

theorem head_nonidentity_point_price {n A B e : ℕ} {terminal : ℕ → ℤ} {k : Cell}
    (theta : LegendreP2.DyadicPrimeMass.Theta4) (hn : 2≤n) (ha : n^2≤A) (hab : A≤B) (hb : B≤n^2+2*n)
    (wide : 2≤B-A) (height : 1000≤logReference n) (cut : 3≤cutoff n) (xp : 0<reference n)
    (choices : ∀ p∈ordinarySet (reference n),∃ w>0,(terminal p,w)∈law p)
    (hit : k∈HeadTailLowFootprint.boxes n 0 terminal) (he : e∈headActiveFolds n terminal k) (C : HeadCuts n) :
    |headFold n A B terminal k C e| ≤ 0.896*quotientPrice n A B e (2^k.1) (2^k.2) (1/quotientBase (2^k.1) e) 1 := by
  have ep : 0<e := (by decide : 0<4001).trans_le (head_fold_wheel he)
  have energy := HeadTailKernelEnergy.energy_le_quotient (show 0<(2:ℕ)^k.1 by positivity) ep
    (I:=longCoordinates n terminal k) (fun c hc => (head_col_valid cut hc).2.2.1)
  have raw := head_raw_bound theta hn ha hab hb wide height cut xp choices hit ep C energy
  have one := (mem_filter.mp he).2.1
  exact raw.trans_eq (by simp [headFee,one])

open ScoreSieveShiftedMass
open private mean_sum from OppermannP2.Analytic.HeadTail.PrefixAssemblyAudit

private theorem head_active_split {n A B s : ℕ} {terminal : ℕ → ℤ} {k : Cell} (cut : 3≤cutoff n)
    (choices : ∀ p∈ordinarySet (reference n),∃ w>0,(terminal p,w)∈law p) (C : HeadCuts n)
    (read : ∀ m∈headShortCoordinates n terminal k,∀ c∈longCoordinates n terminal k,
      HeadTailActualBox.coefficient n s terminal (m,c) = if m.Coprime c ∧ headTests n terminal C m c then
        HeadTailCoefficient.signedAxes n m c*(HeadTailFoldWheel.headOrderWeight n terminal m c).re else 0) :
    headContribution n A B s terminal k = headFold n A B terminal k C 1 +
      ∑ e∈headActiveFolds n terminal k, (ArithmeticFunction.moebius e:ℝ)*headFold n A B terminal k C e := by
  have full := head_eq_folded (A:=A) (B:=B) cut choices C read
  change headContribution n A B s terminal k =
    ∑ e∈(range (2*2^k.2+1)).filter eligible, (ArithmeticFunction.moebius e:ℝ)*headFold n A B terminal k C e at full
  rw [full]
  let S := (range (2*2^k.2+1)).filter eligible
  have inside : 1∈S := by
    apply mem_filter.mpr
    refine ⟨mem_range.mpr ?_,Or.inl rfl⟩
    have p : 0<(2:ℕ)^k.2 := by positivity
    omega
  have restrict :
      (∑ e∈headActiveFolds n terminal k, (ArithmeticFunction.moebius e:ℝ)*headFold n A B terminal k C e) =
      ∑ e∈S.erase 1, (ArithmeticFunction.moebius e:ℝ)*headFold n A B terminal k C e := by
    apply sum_subset
    · intro e he
      exact mem_erase.mpr ⟨(mem_filter.mp he).2.1,(mem_filter.mp he).1⟩
    · intro e he absent
      obtain ⟨one,inS⟩ := mem_erase.mp he
      by_cases shorter : (dividedAxis (headShortCoordinates n terminal k) e).Nonempty
      · have longer : ¬ (dividedAxis (longCoordinates n terminal k) e).Nonempty :=
          fun h => absent (mem_filter.mpr ⟨inS,one,shorter,h⟩)
        rw [headFold,not_nonempty_iff_eq_empty.mp longer]
        simp
      · rw [headFold,not_nonempty_iff_eq_empty.mp shorter]
        simp
  rw [restrict]
  change (∑ e∈S, (ArithmeticFunction.moebius e:ℝ)*headFold n A B terminal k C e) = _
  rw [←sum_erase_add _ _ inside,ArithmeticFunction.moebius_apply_one,Int.cast_one,one_mul,add_comm]

private theorem abs_head_avg {W : ℕ} {f : ℕ → ℝ} {P : ℝ} (W0 : 0<W) (bound : ∀ s,|f s|≤P) :
    |triangularMean W f|≤P := by
  refine abs_le.mpr ⟨?_,?_⟩
  · rw [←mean_const W0 (-P)]
    exact mean_mono (fun u _ v _ => (abs_le.mp (bound (u+v))).1)
  · rw [←mean_const W0 P]
    exact mean_mono (fun u _ v _ => (abs_le.mp (bound (u+v))).2)

private theorem abs_moebius_real (e : ℕ) : |(ArithmeticFunction.moebius e:ℝ)|≤1 := by
  exact_mod_cast (ArithmeticFunction.abs_moebius_le_one (n:=e))

/-- Do not price any box with no singleton row at shift zero. -/
def headOccupiedBoxes (n : ℕ) (terminal : ℕ → ℤ) : Finset Cell :=
  (fourierBoxes n terminal).filter (fun k => (headShortCoordinates n terminal k).Nonempty)

theorem head_average_support (n A B : ℕ) (terminal : ℕ → ℤ) :
    (∑ k∈fourierBoxes n terminal,|triangularMean (shiftWidth (logReference n))
      (fun s => headContribution n A B s terminal k)|) =
      ∑ k∈headOccupiedBoxes n terminal,|triangularMean (shiftWidth (logReference n))
        (fun s => headContribution n A B s terminal k)| := by
  symm
  apply sum_subset (filter_subset ..)
  intro k hk absent
  have empty : headShortCoordinates n terminal k = ∅ := not_nonempty_iff_eq_empty.mp
    (fun h => absent (mem_filter.mpr ⟨hk,h⟩))
  have vanish (s : ℕ) : headContribution n A B s terminal k=0 := by
    rw [head_on_projections,empty,sum_empty]
  simp [vanish,triangularMean]

/-- Collect all actual singleton terms on the fixed, zero-shift projections. -/
theorem head_average_price {n A B : ℕ} {terminal : ℕ → ℤ} (T : Finset Cell)
    (theta : LegendreP2.DyadicPrimeMass.Theta4) (hn : 2≤n) (ha : n^2≤A) (hab : A≤B) (hb : B≤n^2+2*n)
    (wide : 2≤B-A) (height : 1000≤logReference n) (cut : 3≤cutoff n) (xp : 0<reference n)
    (choices : ∀ p∈ordinarySet (reference n),∃ w>0,(terminal p,w)∈law p)
    (occupied : T⊆HeadTailLowFootprint.boxes n 0 terminal) (longIndex : ∀ k∈T,0<k.1) :
    let W := shiftWidth (logReference n)
    let J := comparisonCost (addressSize n)
    (∑ k∈T,|triangularMean W (fun s => headContribution n A B s terminal k)|) ≤
      0.896*(2*J+1)*(∑ k∈T,HeadTailIdentityPrice.boxPrice n A B k 1) +
      0.896*∑ e∈headWheel n terminal T,∑ k∈headFoldBoxes n terminal T e,
        quotientPrice n A B e (2^k.1) (2^k.2) (1/quotientBase (2^k.1) e) 1 := by
  intro W J
  have W0 : 0<W := by simp [W,shiftWidth]
  let P (k : Cell) := 0.896*(2*J+1)*HeadTailIdentityPrice.boxPrice n A B k 1
  let Q (e : ℕ) (k : Cell) := 0.896*quotientPrice n A B e (2^k.1) (2^k.2) (1/quotientBase (2^k.1) e) 1
  have byBox (k : Cell) (hk : k∈T) :
      |triangularMean W (fun s => headContribution n A B s terminal k)|≤
        P k+∑ e∈headActiveFolds n terminal k,Q e k := by
    choose chart read using (fun s : ℕ => head_uniform_cuts (s:=s) (k:=k) theta xp height cut choices)
    let term (e s : ℕ) := headFold n A B terminal k (chart s) e
    have split (s : ℕ) : headContribution n A B s terminal k =
        term 1 s+∑ e∈headActiveFolds n terminal k,(ArithmeticFunction.moebius e:ℝ)*term e s :=
      head_active_split cut choices (chart s) (read s)
    rw [funext split,mean_add,mean_sum]
    refine (abs_add_le ..).trans (add_le_add ?_ ((abs_sum_le_sum_abs ..).trans ?_))
    · exact abs_head_avg W0 (fun s => head_identity_point_price theta hn ha hab hb wide height cut xp
        choices (occupied hk) (longIndex k hk) (chart s))
    · apply sum_le_sum
      intro e he
      rw [mean_mul,abs_mul]
      exact (mul_le_mul (abs_moebius_real e) (abs_head_avg W0 (fun s => head_nonidentity_point_price
        theta hn ha hab hb wide height cut xp choices (occupied hk) he (chart s))) (abs_nonneg _) zero_le_one).trans_eq
        (one_mul _)
  refine (sum_le_sum byBox).trans_eq ?_
  rw [sum_add_distrib,head_fold_reindex]
  unfold P Q
  simp only [←mul_sum]

#print axioms head_active_split
#print axioms head_average_price
#print axioms head_average_support

#print axioms head_fold_reindex
#print axioms head_identity_point_price
#print axioms head_nonidentity_point_price

end
end OppermannP2.HeadTailExceptional
