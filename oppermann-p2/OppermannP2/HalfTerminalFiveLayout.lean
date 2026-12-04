import OppermannP2.HalfTerminalQuadraticImplicit
import OppermannP2.HalfTerminalQuadraticStage
import LegendreP2.JointFamilyGeometry
import LegendreP2.JointBank26Groups
import LegendreP2.BuchstabFineStages

/-! Ordinary prime buckets and reciprocal cutpoints for the five-column recurrence. -/

namespace OppermannP2.HalfTerminalFive.Layout

open Finset LegendreP2 FiniteSieve MarkBuckets Cutpoints
open Greaves (GroupCertificate)
open LegendreP2.Joint.Packed (bucket_mem)
open LegendreP2.Joint.Packed.Family (band in_band)
open HalfTerminalQuadratic (terminalHigh)
open HalfTerminalQuadratic
open HalfJoint.ImplicitGroups (MassEdgeBound)

set_option maxRecDepth 20000
set_option Elab.async false

def nominal (i : ℕ) : ℕ := 3200+4*(i-1248)

def level (i : ℕ) : ℕ :=
  if i≤1152 then 1664+i else if i≤1248 then 2816+4*(i-1152) else Implicit.label (nominal i)

noncomputable def endpoint (i : ℕ) : ℕ :=
  if i≤1248 then ⌈edge (level i:ℕ)⌉₊ else cut (2^25) (target (nominal i))+1

def group (i : ℕ) : Group :=
  if i<1152 then (Greaves.First.cell (level i) (level (i+1))).group
  else if i<1248 then Joint.PrimeSegments.group (i-1152)
  else Implicit.group Grid.Q terminalHigh (nominal i) (nominal (i+1))

noncomputable def prior (i : ℕ) := (endpoint i).primesBelow
noncomputable def block (i : ℕ) := band (endpoint i) (endpoint (i+1))

theorem level_grow (i : ℕ) : level i ≤ level (i+1) := by
  unfold level Implicit.label nominal ImplicitBlock.pad
  split_ifs <;> omega

theorem level_mono : Monotone level := monotone_nat_of_le_succ level_grow

theorem group_score (i : ℕ) : (group i).score = level (i+1) := by
  unfold group
  split_ifs with early exactBank
  · rfl
  · change 2816+4*((i-1152)+1)=level (i+1)
    unfold level
    split_ifs <;> omega
  · simp only [Implicit.group,level,ite_eq_right (by omega : ¬i+1≤1152),
      ite_eq_right (by omega : ¬i+1≤1248)]

private theorem edge_mono {a b : ℕ} (ordered : a ≤ b) : edge a ≤ edge b :=
  Real.rpow_le_rpow_of_exponent_le (by norm_num)
    (div_le_div_of_nonneg_right (by exact_mod_cast ordered) (by norm_num))

private theorem target_mono {a b : ℕ} (lo : 3200 ≤ a) (ordered : a ≤ b) : target a ≤ target b :=
  Real.log_le_log (div_pos (by exact_mod_cast (by omega : 0 < a)) (by norm_num))
    (div_le_div_of_nonneg_right (by exact_mod_cast ordered) (by norm_num))

theorem endpoint_zero : endpoint 0 = 8192 := by
  change ⌈edge (128*13:ℕ)⌉₊=2^13
  exact BuchstabTwoCut.Fine.cut_bit 13

theorem endpoint_start : endpoint 1248 = 2^25 := by
  change ⌈edge (128*25:ℕ)⌉₊=2^25
  exact BuchstabTwoCut.Fine.cut_bit 25

theorem endpoint_grow (i : ℕ) : endpoint i ≤ endpoint (i+1) := by
  by_cases exactBank : i<1248
  · simp only [endpoint,ite_eq_left (by omega : i≤1248),ite_eq_left (by omega : i+1≤1248)]
    exact Nat.ceil_mono (edge_mono (level_grow i))
  by_cases first : i=1248
  · subst i
    rw [endpoint_start,endpoint,ite_eq_right (by decide : ¬1248+1≤1248)]
    have t := cut_mono (2^25) (target_mono (a:=3200) (b:=nominal (1248+1)) (by decide) (by decide))
    rw [show target (3200:ℕ)=0 by norm_num [target],cut_zero] at t
    exact t.trans (Nat.le_succ _)
  · simp only [endpoint,ite_eq_right (by omega : ¬i≤1248),ite_eq_right (by omega : ¬i+1≤1248)]
    apply Nat.succ_le_succ
    exact cut_mono _ (target_mono (by unfold nominal; omega) (by unfold nominal; omega))

theorem endpoint_mono : Monotone endpoint := monotone_nat_of_le_succ endpoint_grow

private theorem early_block {i : ℕ} (hi : i<1248) : block i=bucket (level i) (level (i+1)) := by
  ext p
  rw [block,in_band,bucket_mem,endpoint,ite_eq_left (by omega : i≤1248),endpoint,
    ite_eq_left (by omega : i+1≤1248),Nat.ceil_le,Nat.lt_ceil]
  tauto

theorem implicit_block {i : ℕ} (later : 1248 ≤ i) :
    block i = Cutpoints.block (nominal i) (nominal (i+1)) := by
  ext p
  rw [block,in_band]
  simp only [Cutpoints.block,mem_filter,mem_Ioc]
  rw [show endpoint (i+1)=cut (2^25) (target (nominal (i+1)))+1 by
    simp only [endpoint,ite_eq_right (by omega : ¬i+1≤1248)]]
  by_cases first : i=1248
  · subst i
    have cut0 : cut (2^25) (target (nominal 1248))=2^25 := by
      change cut (2^25) (target 3200)=2^25
      rw [show target (3200:ℝ)=0 by norm_num [target],cut_zero]
    rw [endpoint_start,cut0]
    have composite : ¬Nat.Prime (2^25) := by norm_num
    by_cases pp : p.Prime
    · have neq : p≠2^25 := fun same => composite (same ▸ pp)
      simp [pp]
      omega
    · simp [pp]
  · rw [show endpoint i=cut (2^25) (target (nominal i))+1 by
      simp only [endpoint,ite_eq_right (by omega : ¬i≤1248)]]
    rw [Nat.lt_succ_iff,←Nat.succ_le_iff]
    tauto

theorem group_certificate (bound : MassEdgeBound) (i : ℕ) :
    GroupCertificate Grid.Q terminalHigh (block i) (group i) 1 := by
  unfold group
  split_ifs with early exactBank
  · rw [early_block (by omega)]
    apply Greaves.First.cell_certificate <;> unfold level <;> split_ifs <;> omega
  · rw [early_block exactBank]
    have lowEq : Joint.PrimeSegments.scoreAt (i-1152)=level i := by
      unfold Joint.PrimeSegments.scoreAt level
      split_ifs <;> omega
    have highEq : Joint.PrimeSegments.scoreAt (i-1152+1)=level (i+1) := by
      unfold Joint.PrimeSegments.scoreAt level
      split_ifs <;> omega
    simpa only [lowEq,highEq] using Joint.PrimeSegments.group_certificate (i-1152) (by omega) terminalHigh
  · rw [implicit_block (i:=i) (by omega)]
    have first : nominal i=3200 ∨ 3202 ≤ nominal i := by unfold nominal; omega
    have gap : nominal i+2 ≤ nominal (i+1) := by unfold nominal; omega
    exact Implicit.certified bound (by decide) first gap

theorem prior_disjoint (i : ℕ) : Disjoint (prior i) (block i) := by
  apply disjoint_left.mpr
  intro p old added
  exact ((in_band.mp added).1.not_gt (Nat.mem_primesBelow.mp old).1)

theorem prior_union (i : ℕ) : prior i ∪ block i = prior (i+1) := by
  ext p
  simp only [prior,block,mem_union,Nat.mem_primesBelow,in_band]
  have step := endpoint_grow i
  constructor
  · rintro (⟨lo,prime⟩|⟨_,hi,prime⟩)
    · exact ⟨lo.trans_le step,prime⟩
    · exact ⟨hi,prime⟩
  · intro ⟨lo,prime⟩
    by_cases earlier : p<endpoint i
    · exact Or.inl ⟨earlier,prime⟩
    · exact Or.inr ⟨le_of_not_gt earlier,lo,prime⟩

#print axioms group_certificate
#print axioms prior_union

end OppermannP2.HalfTerminalFive.Layout
