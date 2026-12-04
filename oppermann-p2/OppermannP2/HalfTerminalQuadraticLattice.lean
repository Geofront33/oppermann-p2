import OppermannP2.HalfTerminalQuadraticMarkCheck

/-! Sparse lattice checkpoints completed by physical fallback bounds. -/

namespace OppermannP2.HalfTerminalQuadratic

open Finset LegendreP2 LegendreP2.FiniteSieve HalfJoint
open Greaves (GroupCertificate)
open HalfGreaves.Recurrence (hardWeight hardWeight_nonneg multiples)
open SieveMass (halfInterval)

def coarseHard (baseWords : Table) : Table := ⟨baseWords.pos,fun _=>0⟩

def latticeFill (baseWords : Table) (saved : TerminalWords) (stepSize cap : ℕ) : TerminalWords :=
  ⟨⟨fun s => if stepSize∣s then saved.hard.pos s else baseWords.pos s,
    fun s => if stepSize∣s then saved.hard.neg s else 0⟩,
   fun m s up => if stepSize∣s then saved.marks m s up else fallbackAt baseWords (coarseHard baseWords) s m cap up⟩

/-- Keep the checked words at the selected addresses and use physical fallbacks elsewhere. -/
def selectedFill (baseWords : Table) (saved : TerminalWords) (select : ℕ → Prop)
    [DecidablePred select] (cap : ℕ) : TerminalWords :=
  ⟨⟨fun s => if select s then saved.hard.pos s else baseWords.pos s,
    fun s => if select s then saved.hard.neg s else 0⟩,
    fun m s up => if select s then saved.marks m s up else fallbackAt baseWords (coarseHard baseWords) s m cap up⟩

private theorem physical_hard_bounds (Q n A d : ℕ) (base P : Finset ℕ) :
    0 ≤ hardMass Q n A d (base∪P) ∧ hardMass Q n A d (base∪P) ≤ hardMass Q n A d base := by
  unfold hardMass signed
  simp only [sign,ite_true,one_mul]
  have scale : (0:ℝ) ≤ Q*((d:ℝ)/width n) := by positivity
  constructor
  · apply mul_nonneg scale
    unfold multiples
    exact sum_nonneg (fun m _=>ite_nonneg (hardWeight_nonneg n A (base∪P) m) le_rfl)
  · apply mul_le_mul_of_nonneg_left _ scale
    unfold multiples
    apply sum_le_sum
    intro m _
    split_ifs with active
    · rw [hard_union]
      split_ifs
      · simp
      · simpa using hardWeight_nonneg n A base m
    · exact le_rfl

/-- A partial checkpoint can be used as a physical state with explicit fallback bounds. -/
theorem TerminalWords.Sound.transfer_selected {Q n A lower level cap : ℕ} {initial : Bool}
    {base P : Finset ℕ} {w : ℕ → ℝ} {expected saved : TerminalWords} {baseWords : Table}
    {select : ℕ → Prop} [DecidablePred select]
    (actual : expected.Sound Q n A lower level initial base P w)
    (words : ∀ s ≤ terminalHigh,select s → CoversAt expected saved initial level s)
    (weights : ∀ p∈P,0≤w p ∧ w p≤cap)
    (base_bound : ∀ {d s},TerminalCell lower base d s → hardMass Q n A d base ≤ baseWords.pos s) :
    (selectedFill baseWords saved select cap).Sound Q n A lower level initial base P w := by
  constructor
  · intro d s cell
    by_cases fits : select s
    · obtain ⟨a,b⟩ := actual.hard cell
      obtain ⟨p,m,_⟩ := words s cell.live fits
      have result : hardMass Q n A d (base∪P) ≤ saved.hard.pos s ∧
          -hardMass Q n A d (base∪P) ≤ saved.hard.neg s :=
        ⟨a.trans (by exact_mod_cast p),b.trans (by exact_mod_cast m)⟩
      simpa only [selectedFill,ite_eq_left fits] using result
    · obtain ⟨nonnegative,coarse⟩ := physical_hard_bounds Q n A d base P
      have result : hardMass Q n A d (base∪P) ≤ baseWords.pos s ∧ -hardMass Q n A d (base∪P) ≤ 0 :=
        ⟨coarse.trans (base_bound cell.previous),neg_nonpos.mpr nonnegative⟩
      simpa only [selectedFill,ite_eq_right fits,Int.cast_zero] using result
  · intro d s m cell channel live up
    by_cases fits : select s
    · have result := actual.marked cell channel live up
      obtain ⟨p,m'⟩ := (words s cell.live fits).2.2 ⟨m,channel⟩ live
      have joint : signed Q n A d (jointWeight n A base P w (channelResidual s m)) up ≤ saved.marks m s up := by
        cases up
        · exact result.trans (by exact_mod_cast m')
        · exact result.trans (by exact_mod_cast p)
      simpa only [selectedFill,ite_eq_left fits] using joint
    · have source := base_bound cell.previous
      obtain ⟨nonnegative,coarse⟩ := physical_hard_bounds Q n A d base P
      have result := fallbackAt_sound (up:=up) (m:=m) w baseWords (coarseHard baseWords) weights
        source (coarse.trans source) (by simpa [coarseHard] using neg_nonpos.mpr nonnegative)
      simpa only [selectedFill,ite_eq_right fits] using result

/-- Only the addresses that a rounded group can read need numerical words. -/
theorem TerminalWords.Sound.transfer_lattice {Q n A lower level stepSize cap : ℕ} {initial : Bool}
    {base P : Finset ℕ} {w : ℕ → ℝ} {expected saved : TerminalWords} {baseWords : Table}
    (actual : expected.Sound Q n A lower level initial base P w)
    (words : ∀ s ≤ terminalHigh,stepSize∣s → CoversAt expected saved initial level s)
    (weights : ∀ p∈P,0≤w p ∧ w p≤cap)
    (base_bound : ∀ {d s},TerminalCell lower base d s → hardMass Q n A d base ≤ baseWords.pos s) :
    (latticeFill baseWords saved stepSize cap).Sound Q n A lower level initial base P w :=
  actual.transfer_selected (select:=fun s=>stepSize∣s) words weights base_bound

def roundGroup (stepSize : ℕ) (g : Group) : Group :=
  {g with score:=LegendreP2.Elementary.up g.score stepSize*stepSize}

theorem roundGroup_score {k : ℕ} (pos : 0<k) (g : Group) : g.score ≤ (roundGroup k g).score := by
  change g.score ≤ (g.score ⌈/⌉ k)*k
  rw [Nat.mul_comm]
  exact (ceilDiv_le_iff_le_mul pos).mp le_rfl

theorem roundGroup_cert {Q top k : ℕ} {B : Finset ℕ} {g : Group} (pos : 0<k)
    (cert : GroupCertificate Q top B g 1) : GroupCertificate Q top B (roundGroup k g) 1 := by
  have le := roundGroup_score pos g
  refine ⟨cert.score_pos.trans_le le,?_ ,cert.primes,?_ ,?_⟩
  · intro h
    exact cert.full ((Nat.mul_le_mul_left _ le).trans h)
  · intro p hp
    exact (cert.scored p hp).trans (Nat.pow_le_pow_right (by decide) le)
  · intro i h
    exact cert.enclosure i ((Nat.mul_le_mul_left _ le).trans h)

def checkStrideWindow (expected saved : TerminalWords) (initial : Bool) (level stepSize start count : ℕ) : Bool :=
  (List.range count).all (fun j=>decide (CoversAt expected saved initial level (stepSize*(start+j))))

theorem covers_of_stride_check {expected saved : TerminalWords} {initial : Bool} {level stepSize start count i : ℕ}
    (checked : checkStrideWindow expected saved initial level stepSize start count=true)
    (lo : start ≤ i) (hi : i < start+count) : CoversAt expected saved initial level (stepSize*i) := by
  unfold checkStrideWindow at checked
  have mem : i-start∈List.range count := List.mem_range.mpr (by omega)
  have here := of_decide_eq_true (List.all_eq_true.mp checked _ mem)
  rwa [Nat.add_sub_of_le lo] at here

theorem checkStride_append {expected saved : TerminalWords} {initial : Bool}
    {level stepSize start first second : ℕ}
    (left : checkStrideWindow expected saved initial level stepSize start first=true)
    (right : checkStrideWindow expected saved initial level stepSize (start+first) second=true) :
    checkStrideWindow expected saved initial level stepSize start (first+second)=true := by
  simp only [checkStrideWindow,List.range_add,List.all_append,List.all_map,Function.comp_def] at *
  rw [left]
  simpa only [←Nat.add_assoc,Bool.true_and] using right

theorem even_prefix_blocks_cover {expected saved : TerminalWords} {initial : Bool} {level blocks s : ℕ}
    (checked : ∀ i : Fin blocks,checkStrideWindow expected saved initial level 2 (128*i.val) 128=true)
    (live : s < 256*blocks) (even : 2∣s) : CoversAt expected saved initial level s := by
  obtain ⟨v,rfl⟩ := even
  refine covers_of_stride_check (checked ⟨v/128,by omega⟩) ?_ ?_
  · change 128*(v/128) ≤ v
    omega
  · change v < 128*(v/128)+128
    omega

theorem even_blocks_cover {expected saved : TerminalWords} {initial : Bool} {level s : ℕ}
    (checked : ∀ i : Fin 133,checkStrideWindow expected saved initial level 2 (128*i.val) 128=true)
    (live : s ≤ terminalHigh) (even : 2∣s) : CoversAt expected saved initial level s :=
  even_prefix_blocks_cover checked (by unfold terminalHigh at live; omega) even

#print axioms TerminalWords.Sound.transfer_selected
#print axioms TerminalWords.Sound.transfer_lattice
#print axioms roundGroup_cert
#print axioms even_blocks_cover

end OppermannP2.HalfTerminalQuadratic
