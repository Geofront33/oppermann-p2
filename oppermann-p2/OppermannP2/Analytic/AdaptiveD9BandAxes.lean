import Mathlib.Analysis.Convex.Function
import Mathlib.Basic.Real.Basic
import Mathlib.Tactic.Positivity

/-! The two parity axes of a quarter-height band and their common chord test. -/

namespace OppermannP2.AdaptiveD9BandAxes

def axisLength (span : ℕ) (p : Fin 2) : ℕ := (span+1-p.val)/2

def lift {span : ℕ} (p : Fin 2) (j : Fin (axisLength span p)) : Fin span :=
  ⟨p.val+2*j.val, by
    have hp := p.isLt
    have hj := j.isLt
    unfold axisLength at hj
    omega⟩

def phase {span : ℕ} (k : Fin span) : Fin 2 := ⟨k.val%2, Nat.mod_lt _ (by decide)⟩

def ordinal {span : ℕ} (k : Fin span) : Fin (axisLength span (phase k)) :=
  ⟨k.val/2, by have fit := k.isLt; dsimp [axisLength,phase]; omega⟩

theorem lift_ordinal {span : ℕ} (k : Fin span) : lift (phase k) (ordinal k) = k := by
  apply Fin.ext
  dsimp [lift,phase,ordinal]
  omega

theorem coordinates {span : ℕ} (anchor trim : ℕ) (p : Fin 2)
    (j : Fin (axisLength span p)) :
    anchor+(lift p j).val=anchor+p.val+2*j.val ∧
      trim+(lift p j).val/2=trim+j.val := by
  have hp := p.isLt
  dsimp [lift]
  omega

theorem phase_lift {span : ℕ} (p : Fin 2) (j : Fin (axisLength span p)) :
    phase (lift p j) = p := by
  have hp := p.isLt
  apply Fin.ext
  dsimp [phase,lift]
  omega

theorem ordinal_val_lift {span : ℕ} (p : Fin 2) (j : Fin (axisLength span p)) :
    (ordinal (lift p j)).val = j.val := by
  have hp := p.isLt
  dsimp [ordinal,lift]
  omega

def first {span : ℕ} (enough : 4 ≤ span) (p : Fin 2) : Fin (axisLength span p) :=
  ⟨0, by have hp := p.isLt; unfold axisLength; omega⟩

def last {span : ℕ} (enough : 4 ≤ span) (p : Fin 2) : Fin (axisLength span p) :=
  ⟨axisLength span p-1, by have hp := p.isLt; unfold axisLength; omega⟩

noncomputable def chord {span : ℕ} (enough : 4 ≤ span) (left right : Fin 2→ℝ)
    (p : Fin 2) (j : Fin (axisLength span p)) : ℝ :=
  let t := (j.val:ℝ)/(last enough p).val
  (1-t)*left p+t*right p

noncomputable def bandChord {span : ℕ} (enough : 4 ≤ span) (left right : Fin 2→ℝ)
    (k : Fin span) : ℝ :=
  chord enough left right (phase k) (ordinal k)

theorem bandChord_lift {span : ℕ} (enough : 4 ≤ span) (left right : Fin 2→ℝ)
    (p : Fin 2) (j : Fin (axisLength span p)) :
    bandChord enough left right (lift p j) = chord enough left right p j := by
  have period := phase_lift p j
  have position := ordinal_val_lift p j
  have final : (last enough (phase (lift p j))).val = (last enough p).val :=
    congrArg (fun q => (last enough q).val) period
  simp only [bandChord,chord,position,final,period]

theorem convex_le_chord {span : ℕ} (enough : 4 ≤ span) (model : Fin 2→ℝ→ℝ)
    (left right : Fin 2→ℝ)
    (convex : ∀ p, ConvexOn ℝ (Set.Ici 0) (model p))
    (firstBound : ∀ p, model p 0 ≤ left p)
    (lastBound : ∀ p, model p (2*(last enough p).val) ≤ right p)
    (p : Fin 2) (j : Fin (axisLength span p)) :
    model p (2*j.val) ≤ chord enough left right p j := by
  let finish := (last enough p).val
  let t := (j.val:ℝ)/finish
  have hp := p.isLt
  have hj := j.isLt
  have finish_pos : 0 < finish := by dsimp [finish,last,axisLength]; omega
  have before : j.val ≤ finish := by dsimp [finish,last]; omega
  have finish_real : 0 < (finish:ℝ) := by exact_mod_cast finish_pos
  have before_real : (j.val:ℝ) ≤ finish := by exact_mod_cast before
  have t_pos : 0 ≤ t := by dsimp [t]; positivity
  have t_sub : 0 ≤ 1-t := sub_nonneg.mpr ((div_le_one₀ finish_real).mpr before_real)
  have total : (1-t)+t=1 := by ring
  have address : (1-t)*(0:ℝ)+t*(2*finish)=2*j.val := by
    dsimp [t]
    field_simp [finish_real.ne']
    ring
  have test := (convex p).2 (show (0:ℝ) ∈ Set.Ici 0 by simp)
    (show (2*finish:ℝ) ∈ Set.Ici 0 by apply Set.mem_Ici.mpr; positivity) t_sub t_pos total
  simp only [smul_eq_mul,address] at test
  exact test.trans (add_le_add (mul_le_mul_of_nonneg_left (firstBound p) t_sub)
    (mul_le_mul_of_nonneg_left (lastBound p) t_pos))

#print axioms lift_ordinal
#print axioms coordinates
#print axioms convex_le_chord

end OppermannP2.AdaptiveD9BandAxes
