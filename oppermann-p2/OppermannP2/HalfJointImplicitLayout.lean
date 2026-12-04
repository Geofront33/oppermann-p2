import OppermannP2.HalfJointImplicitGroups
import LegendreP2.JointFamilyGeometry
import LegendreP2.JointBank26Groups
import LegendreP2.BuchstabFineStages

/-! The exact prime interval and its rounded descriptor at each stage of
the rough-15 joint sieve. The first implicit block begins at `2^25`. -/

namespace OppermannP2.HalfJoint.ImplicitJoint

open Finset LegendreP2 FiniteSieve MarkBuckets Cutpoints
open Greaves (GroupCertificate score)
open LegendreP2.Joint.Packed (bucket_mem)
open LegendreP2.Joint.Packed.Family (band in_band)
open ExplicitPrimeEstimates (ThetaRoot)
open JointDusart (TailTheta mass_edge_of_theta)
open ImplicitGroups (MassEdgeBound)

set_option maxRecDepth 20000
set_option Elab.async false

def nominal (i : ℕ) : ℕ := 3200+8*(i-320)

def level (i : ℕ) : ℕ :=
  if i≤320 then 1920+4*i else ImplicitGroups.label (nominal i)

noncomputable def endpoint (i : ℕ) : ℕ :=
  if i≤320 then ⌈edge (level i:ℕ)⌉₊ else cut (2^25) (target (nominal i))+1

def group (i : ℕ) : Group :=
  if i<224 then (Greaves.First.cell (level i) (level (i+1))).group
  else if i<320 then Joint.PrimeSegments.group (i-224)
  else ImplicitGroups.group Grid.Q 30639 (nominal i) (nominal (i+1))

def base := (2^15:ℕ).primesBelow
noncomputable def prior (i : ℕ) := (endpoint i).primesBelow
noncomputable def medium (i : ℕ) := band (2^15) (endpoint i)
noncomputable def block (i : ℕ) := band (endpoint i) (endpoint (i+1))

theorem level_grow (i : ℕ) : level i ≤ level (i+1) := by
  unfold level ImplicitGroups.label nominal ImplicitBlock.pad
  split_ifs <;> omega

theorem level_mono : Monotone level := monotone_nat_of_le_succ level_grow

theorem level_aligned (i : ℕ) : 4 ∣ level i := by
  unfold level ImplicitGroups.label
  split_ifs <;> omega

theorem level_min (i : ℕ) : 1920 ≤ level i := by
  exact level_mono (Nat.zero_le i)

theorem group_score (i : ℕ) : (group i).score = level (i+1) := by
  unfold group
  split_ifs with early exactBank
  · rfl
  · change 2816+4*((i-224)+1)=level (i+1)
    unfold level
    split_ifs <;> omega
  · simp only [ImplicitGroups.group,level,ite_eq_right (by omega : ¬i+1≤320)]

private theorem edge_mono {a b : ℕ} (ordered : a≤b) : edge a ≤ edge b :=
  Real.rpow_le_rpow_of_exponent_le (by norm_num)
    (div_le_div_of_nonneg_right (by exact_mod_cast ordered) (by norm_num))

private theorem target_mono {a b : ℕ} (lo : 3200≤a) (ordered : a≤b) : target a ≤ target b :=
  Real.log_le_log (div_pos (by exact_mod_cast (by omega : 0<a)) (by norm_num))
    (div_le_div_of_nonneg_right (by exact_mod_cast ordered) (by norm_num))

theorem endpoint_zero : endpoint 0 = 2^15 := by
  change ⌈edge (128*15:ℕ)⌉₊=2^15
  exact BuchstabTwoCut.Fine.cut_bit 15

theorem endpoint_start : endpoint 320 = 2^25 := by
  change ⌈edge (128*25:ℕ)⌉₊=2^25
  exact BuchstabTwoCut.Fine.cut_bit 25

theorem endpoint_grow (i : ℕ) : endpoint i ≤ endpoint (i+1) := by
  by_cases exactBank : i<320
  · simp only [endpoint,ite_eq_left (by omega : i≤320),ite_eq_left (by omega : i+1≤320)]
    exact Nat.ceil_mono (edge_mono (level_grow i))
  by_cases first : i=320
  · subst i
    rw [endpoint_start,endpoint,ite_eq_right (by decide : ¬320+1≤320)]
    have t := cut_mono (2^25) (target_mono (a:=3200) (b:=nominal (320+1)) (by decide) (by decide))
    rw [show target (3200:ℕ)=0 by norm_num [target],cut_zero] at t
    exact t.trans (Nat.le_succ _)
  · simp only [endpoint,ite_eq_right (by omega : ¬i≤320),ite_eq_right (by omega : ¬i+1≤320)]
    apply Nat.succ_le_succ
    exact cut_mono _ (target_mono (by unfold nominal; omega) (by unfold nominal; omega))

theorem endpoint_mono : Monotone endpoint := monotone_nat_of_le_succ endpoint_grow

theorem known_of_mass (bound : MassEdgeBound) {i p : ℕ} (hp : p∈prior i) :
    (p:ℝ)<edge (level i) := by
  have lt := (Nat.mem_primesBelow.mp hp).1
  change p<endpoint i at lt
  by_cases exactBank : i≤320
  · rw [endpoint,ite_eq_left exactBank] at lt
    exact Nat.lt_ceil.mp lt
  · rw [endpoint,ite_eq_right exactBank] at lt
    rw [level,ite_eq_right exactBank]
    exact (Nat.cast_le.mpr (Nat.le_of_lt_succ lt)).trans_lt
      (ImplicitGroups.located_of_mass bound (by unfold nominal; omega))

theorem actual_score_of_mass (bound : MassEdgeBound) {i p : ℕ} (hp : p∈prior i) :
    score p < level i := by
  have pp := (Nat.mem_primesBelow.mp hp).2
  have v := (Real.logb_lt_iff_lt_rpow (by norm_num : (1:ℝ)<2) (Nat.cast_pos.mpr pp.pos)).mpr
    (known_of_mass bound hp)
  unfold score
  linarith

private theorem early_block {i : ℕ} (hi : i<320) : block i=bucket (level i) (level (i+1)) := by
  ext p
  rw [block,in_band,bucket_mem,endpoint,ite_eq_left (by omega : i≤320),endpoint,
    ite_eq_left (by omega : i+1≤320),Nat.ceil_le,Nat.lt_ceil]
  tauto

theorem implicit_block {i : ℕ} (later : 320 ≤ i) :
    block i = Cutpoints.block (nominal i) (nominal (i+1)) := by
  ext p
  rw [block,in_band]
  simp only [Cutpoints.block,mem_filter,mem_Ioc]
  rw [show endpoint (i+1)=cut (2^25) (target (nominal (i+1)))+1 by
    simp only [endpoint,ite_eq_right (by omega : ¬i+1≤320)]]
  by_cases first : i=320
  · subst i
    have cut0 : cut (2^25) (target (nominal 320))=2^25 := by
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
      simp only [endpoint,ite_eq_right (by omega : ¬i≤320)]]
    rw [Nat.lt_succ_iff,←Nat.succ_le_iff]
    tauto

theorem group_certificate_of_mass (bound : MassEdgeBound) {top : ℕ}
    (room : top≤30639) (i : ℕ) : GroupCertificate Grid.Q top (block i) (group i) 1 := by
  unfold group
  split_ifs with early exactBank
  · rw [early_block (by omega)]
    apply Greaves.First.cell_certificate <;> unfold level <;> split_ifs <;> omega
  · rw [early_block exactBank]
    have lowEq : Joint.PrimeSegments.scoreAt (i-224)=level i := by
      unfold Joint.PrimeSegments.scoreAt level
      split_ifs <;> omega
    have highEq : Joint.PrimeSegments.scoreAt (i-224+1)=level (i+1) := by
      unfold Joint.PrimeSegments.scoreAt level
      split_ifs <;> omega
    simpa only [lowEq,highEq] using Joint.PrimeSegments.group_certificate (i-224) (by omega) top
  · rw [implicit_block (i:=i) (by omega)]
    have first : nominal i=3200 ∨ 3204≤nominal i := by unfold nominal; omega
    have gap : nominal i+4≤nominal (i+1) := by unfold nominal; omega
    have cert := ImplicitGroups.certified_of_mass bound (top:=30639) (by decide : 0<Grid.Q) first gap
    exact ⟨cert.score_pos,fun h=>cert.full (h.trans room),cert.primes,cert.scored,
      fun j hj=>cert.enclosure j (hj.trans room)⟩

theorem known (root : ThetaRoot) (tail : TailTheta) {i p : ℕ} (hp : p∈prior i) :
    (p:ℝ)<edge (level i) := known_of_mass (mass_edge_of_theta root tail) hp

theorem actual_score (root : ThetaRoot) (tail : TailTheta) {i p : ℕ} (hp : p∈prior i) :
    score p < level i := actual_score_of_mass (mass_edge_of_theta root tail) hp

theorem group_certificate (root : ThetaRoot) (tail : TailTheta) {top : ℕ}
    (room : top≤30639) (i : ℕ) : GroupCertificate Grid.Q top (block i) (group i) 1 :=
  group_certificate_of_mass (mass_edge_of_theta root tail) room i

theorem joined (i : ℕ) : base ∪ medium i = prior i := by
  ext p
  have lower : 2^15≤endpoint i := endpoint_zero ▸ endpoint_mono (Nat.zero_le i)
  simp only [base,medium,prior,mem_union,in_band,Nat.mem_primesBelow]
  by_cases pp : p.Prime
  · simp only [pp,and_true]; omega
  · simp [pp]

theorem medium_zero : medium 0=∅ := by
  ext p
  simp [medium,endpoint_zero,band]

theorem medium_succ (i : ℕ) : medium i ∪ block i = medium (i+1) := by
  ext p
  have lower : 2^15≤endpoint i := endpoint_zero ▸ endpoint_mono (Nat.zero_le i)
  have grow := endpoint_grow i
  simp only [medium,block,mem_union,in_band]
  by_cases pp : p.Prime
  · simp only [pp,and_true]; omega
  · simp [pp]

theorem prior_disjoint (i : ℕ) : Disjoint (prior i) (block i) := by
  apply Finset.disjoint_left.mpr
  intro p hp hb
  exact (Nat.mem_primesBelow.mp hp).1.not_ge (in_band.mp hb).1

#print axioms group_certificate
#print axioms actual_score

end OppermannP2.HalfJoint.ImplicitJoint
