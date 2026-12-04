import LegendreP2.JointBank26Groups
import OppermannP2.HalfTerminalQuadraticCubicMass

/-! Prime blocks for the rebate-800 schedule with cubic reciprocal-mass bounds. -/

namespace OppermannP2.HalfTerminalQuadratic.CoarseCubicSchedule

open Finset LegendreP2 LegendreP2.FiniteSieve
open LegendreP2.Cutpoints (cut edge target)
open LegendreP2.Greaves (GroupCertificate)
open LegendreP2.Joint.PrimeSegments (scoreAt recorded_sound bucket_eq)
open LegendreP2.MarkBuckets (bucket)

abbrev count : ℕ := 1952
abbrev extendedCount : ℕ := 2302
abbrev top : ℕ := 33536+511

def cutAt (j : ℕ) : ℕ :=
  if j ≤ 448 then 1600 + j
  else if j ≤ 832 then 2048 + 2 * (j - 448)
  else if j ≤ 1728 then 2816 + 4 * (j - 832)
  else if j ≤ 2138 then 6400 + 8 * (j - 1728)
  else 9680 + 32 * (j - 2138)

theorem cut_endpoints : cutAt 0 = 1600 ∧ cutAt count = 8192 := by decide

theorem extended_endpoints : cutAt 2138 = 9680 ∧ cutAt extendedCount = 14928 := by decide

theorem cut_step (j : ℕ) :
    cutAt (j+1) = cutAt j +
      (if j < 448 then 1 else if j < 832 then 2 else if j < 1728 then 4 else if j < 2138 then 8 else 32) := by
  unfold cutAt
  split_ifs <;> omega

theorem cutAt_mono : Monotone cutAt := by
  intro a b order
  unfold cutAt
  split_ifs <;> omega

private theorem middle_cuts {j : ℕ} (first : 832 ≤ j) (last : j ≤ 928) :
    cutAt j = scoreAt (j-832) := by
  unfold cutAt scoreAt
  split_ifs <;> omega

private theorem implicit_start {j : ℕ} (late : 928 ≤ j) : cutAt j = 3200 ∨ 3202 ≤ cutAt j := by
  unfold cutAt
  split_ifs <;> omega

def group (j : ℕ) : Group :=
  if j < 832 then (Greaves.First.cell (cutAt j) (cutAt (j+1))).group
  else if j < 928 then Joint.PrimeSegments.group (j-832)
  else Implicit.cubicGroup Grid.Q top (cutAt j) (cutAt (j+1))

noncomputable def block (j : ℕ) : Finset ℕ :=
  if j < 928 then bucket (cutAt j) (cutAt (j+1)) else Cutpoints.block (cutAt j) (cutAt (j+1))

theorem certified (bound : HalfJoint.ImplicitGroups.MassEdgeBound) (j : ℕ) :
    GroupCertificate Grid.Q top (block j) (group j) 1 := by
  by_cases early : j < 832
  · simp only [group,block,ite_eq_left early,ite_eq_left (show j < 928 by omega)]
    have possible : 0 < cutAt (j+1) ∧ cutAt (j+1) ≤ 2816 := by
      unfold cutAt
      split_ifs <;> omega
    exact Greaves.First.cell_certificate possible.1 possible.2
  by_cases middle : j < 928
  · simp only [group,block,ite_eq_right early,ite_eq_left middle]
    rw [middle_cuts (by omega : 832 ≤ j) middle.le,
      middle_cuts (j:=j+1) (by omega) (by omega), show j+1-832=j-832+1 by omega]
    exact Joint.PrimeSegments.group_certificate _ (by omega) _
  · simp only [group,block,ite_eq_right early,ite_eq_right middle]
    have gap := cut_step j
    simp only [ite_eq_right (show ¬ j < 448 by omega), ite_eq_right early] at gap
    have width : cutAt j+2 ≤ cutAt (j+1) := by split_ifs at gap <;> omega
    exact Implicit.cubicGroup_certified bound (by decide : 0 < Grid.Q) (implicit_start (by omega)) width

def level (j : ℕ) : ℕ :=
  if j = 0 then 0 else if j ≤ 928 then cutAt j else Implicit.label (cutAt j)

theorem group_score (j : ℕ) : (group j).score = level (j+1) := by
  unfold level
  rw [ite_eq_right (by omega : j+1 ≠ 0)]
  by_cases early : j < 832
  · simp only [group,ite_eq_left early,ite_eq_left (show j+1 ≤ 928 by omega)]
    rfl
  by_cases middle : j < 928
  · simp only [group,ite_eq_right early,ite_eq_left middle,ite_eq_left (show j+1 ≤ 928 by omega)]
    change scoreAt (j-832+1) = cutAt (j+1)
    rw [middle_cuts (j:=j+1) (by omega) (by omega),show j+1-832=j-832+1 by omega]
  · simp only [group,ite_eq_right early,ite_eq_right middle,ite_eq_right (show ¬j+1 ≤ 928 by omega)]
    rfl

theorem level_mono : Monotone level := by
  intro a b order
  have cuts := cutAt_mono order
  unfold level Implicit.label ImplicitBlock.pad
  split_ifs <;> omega

theorem level_bound {j : ℕ} (within : j ≤ count) : level j ≤ 8193 :=
  (level_mono within).trans (by decide)

set_option maxRecDepth 16000 in
theorem bank_size {j : ℕ} (bank : j < 928) : (block j).card = (group j).size := by
  by_cases early : j < 832
  · simp only [group,block,ite_eq_left bank,ite_eq_left early,Greaves.First.Descriptor.group,Greaves.First.cell]
    have cutoff : cutAt (j+1) ≤ 2816 := by unfold cutAt; split_ifs <;> omega
    exact (congrArg Prod.fst (Greaves.Bank.numbers_eq (a:=cutAt j) cutoff)).symm
  · simp only [group,block,ite_eq_left bank,ite_eq_right early]
    rw [middle_cuts (by omega : 832 ≤ j) bank.le,
      middle_cuts (j:=j+1) (by omega) (by omega),show j+1-832=j-832+1 by omega,
      bucket_eq (j-832) (by omega)]
    simp only [Joint.PrimeSegments.group]
    exact (recorded_sound (j-832) (by omega)).size.symm

private noncomputable def implicitCut (u : ℕ) : ℕ := cut (2^25) (target u)

noncomputable def priorAt (j : ℕ) : Finset ℕ :=
  if j < 928 then Greaves.First.prior (cutAt j) else (implicitCut (cutAt j)+1).primesBelow

private theorem priorAt_exact {j : ℕ} (within : j ≤ 928) : priorAt j = Greaves.First.prior (cutAt j) := by
  by_cases early : j < 928
  · simp only [priorAt,ite_eq_left early]
  · have atSeam : j = 928 := by omega
    subst j
    have cutSeam : implicitCut (cutAt 928) = 2^25 := by
      norm_num [cutAt,implicitCut,target]
    have edgeSeam : edge (cutAt 928:ℕ) = ((2^25:ℕ):ℝ) := by
      norm_num [cutAt,edge,show (3200:ℝ)/128=(25:ℕ) by norm_num,Real.rpow_natCast]
    simp only [priorAt,ite_eq_right (by decide : ¬ (928:ℕ)<928), Greaves.First.prior, cutSeam, edgeSeam, Nat.ceil_natCast]
    ext p
    simp only [Nat.mem_primesBelow]
    constructor
    · rintro ⟨less,prime⟩
      refine ⟨lt_of_le_of_ne (by omega) ?_,prime⟩
      intro eq
      exact Nat.Prime.not_prime_pow (by decide : 2≤25) (eq ▸ prime)
    · exact fun ⟨less,prime⟩ => ⟨less.trans (Nat.lt_succ_self _),prime⟩

theorem priorAt_union (j : ℕ) : priorAt j ∪ block j = priorAt (j+1) := by
  by_cases early : j < 928
  · simp only [block,ite_eq_left early,priorAt_exact early.le,priorAt_exact (show j+1 ≤ 928 by omega)]
    exact Greaves.First.prior_union (cutAt_mono (Nat.le_succ j))
  · simp only [block,priorAt,ite_eq_right early,ite_eq_right (show ¬j+1 < 928 by omega)]
    have positive : 0 < cutAt j := by unfold cutAt; split_ifs <;> omega
    have ordered : implicitCut (cutAt j) ≤ implicitCut (cutAt (j+1)) := by
      unfold implicitCut target
      apply Cutpoints.cut_mono _
      apply Real.log_le_log (by positivity)
      apply div_le_div_of_nonneg_right _ (by norm_num)
      exact_mod_cast cutAt_mono (Nat.le_succ j)
    ext p
    simp only [mem_union,Nat.mem_primesBelow,Cutpoints.block,mem_filter,mem_Ioc]
    change (p < implicitCut (cutAt j)+1 ∧ p.Prime) ∨
      (implicitCut (cutAt j) < p ∧ p ≤ implicitCut (cutAt (j+1))) ∧ p.Prime ↔
      p < implicitCut (cutAt (j+1))+1 ∧ p.Prime
    constructor
    · rintro (⟨small,prime⟩|⟨⟨_,upper⟩,prime⟩) <;> exact ⟨by omega,prime⟩
    · rintro ⟨upper,prime⟩
      by_cases before : p ≤ implicitCut (cutAt j)
      · exact Or.inl ⟨by omega,prime⟩
      · exact Or.inr ⟨⟨by omega,by omega⟩,prime⟩

theorem priorAt_disjoint (j : ℕ) : Disjoint (priorAt j) (block j) := by
  by_cases early : j < 928
  · simp only [block,ite_eq_left early,priorAt_exact early.le]
    exact Greaves.First.bucket_disjoint.symm
  · simp only [block,priorAt,ite_eq_right early]
    refine disjoint_left.mpr fun p earlier later => ?_
    have before := (Nat.mem_primesBelow.mp earlier).1
    have beyond := (mem_Ioc.mp (mem_filter.mp later).1).1
    change implicitCut (cutAt j) < p at beyond
    omega

#print axioms certified
#print axioms priorAt_union

end OppermannP2.HalfTerminalQuadratic.CoarseCubicSchedule
