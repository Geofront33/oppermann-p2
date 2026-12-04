import Mathlib.Tactic

/-! Group a centered sum into groups of four equal fees. -/

namespace OppermannP2.CenteredQuartets

set_option Elab.async false

def scoreTerm (step : ℕ → ℕ → ℕ → ℕ) (size : ℕ) (fees : ℕ → ℕ) (i : ℕ) : ℕ :=
  let word := fun j => if j<size then fees ((3200+j)/4) else 0
  step (3200+i) (word i) (word (i+1))

def scorePart (step : ℕ → ℕ → ℕ → ℕ) (size : ℕ) (fees : ℕ → ℕ) (first count : ℕ) : ℕ :=
  ((List.range' first count).map (scoreTerm step size fees)).sum

def fourTerm (step : ℕ → ℕ → ℕ → ℕ) (diagonal : ℕ → ℕ → ℕ) (blocks : ℕ)
    (fees : ℕ → ℕ) (i : ℕ) : ℕ :=
  let k := 3200 + 4*i
  let fee := fees (800+i)
  let following := if i+1 < blocks then fees (800+i+1) else 0
  diagonal k fee + diagonal (k+1) fee + diagonal (k+2) fee +
    step (k+3) fee following

def fourPart (step : ℕ → ℕ → ℕ → ℕ) (diagonal : ℕ → ℕ → ℕ) (blocks : ℕ)
    (fees : ℕ → ℕ) (first count : ℕ) : ℕ :=
  ((List.range' first count).map (fourTerm step diagonal blocks fees)).sum

private theorem four_cost {step : ℕ → ℕ → ℕ → ℕ} {diagonal : ℕ → ℕ → ℕ} {blocks i : ℕ}
    (same : ∀ k p, step k p p = diagonal k p) (fees : ℕ → ℕ) (live : i<blocks) :
    scorePart step (4*blocks) fees (4*i) 4 = fourTerm step diagonal blocks fees i := by
  have args : scorePart step (4*blocks) fees (4*i) 4 =
    scoreTerm step (4*blocks) fees (4*i) +
    (scoreTerm step (4*blocks) fees (4*i+1) +
     (scoreTerm step (4*blocks) fees (4*i+2) +
      (scoreTerm step (4*blocks) fees (4*i+3) + 0))) := by
    simp [scorePart,List.range'_succ,Nat.add_assoc]
  rw [args]
  have front (j : ℕ) (h : j<4) :
      (if 4*i+j<4*blocks then fees ((3200+(4*i+j))/4) else 0) = fees (800+i) := by
    rw [if_pos (by omega), show (3200+(4*i+j))/4=800+i by omega]
  have d0 := front 0 (by decide)
  have d1 := front 1 (by decide)
  have d2 := front 2 (by decide)
  have d3 := front 3 (by decide)
  have last : (if (4*i+3)+1<4*blocks then fees ((3200+((4*i+3)+1))/4) else 0) =
      if i+1<blocks then fees (800+i+1) else 0 := by
    rw [show (3200+((4*i+3)+1))/4=800+i+1 by omega]
    by_cases continues : i+1<blocks
    · simp only [if_pos continues,if_pos (by omega : (4*i+3)+1<4*blocks)]
    · simp only [if_neg continues,if_neg (by omega : ¬ ((4*i+3)+1<4*blocks))]
  unfold scoreTerm fourTerm
  dsimp only
  simp only [Nat.add_assoc,Nat.add_zero,Nat.reduceAdd] at d0 d1 d2 d3 last ⊢
  rw [d0,d1,d2,d3,last]
  rw [same,same,same]

theorem scorePart_eq_fourPart {step : ℕ → ℕ → ℕ → ℕ} {diagonal : ℕ → ℕ → ℕ} {blocks first count : ℕ}
    (same : ∀ k p, step k p p = diagonal k p) (fees : ℕ → ℕ) (fit : first+count ≤ blocks) :
    scorePart step (4*blocks) fees (4*first) (4*count) =
      fourPart step diagonal blocks fees first count := by
  induction count with
  | zero => rfl
  | succ count ih =>
    have len : 4*(count+1)=4*count+4 := by omega
    have index : 4*first+4*count=4*(first+count) := by omega
    unfold scorePart fourPart at *
    rw [len,←List.range'_append_1 (m:=4*count) (n:=4),List.map_append,List.sum_append,
      ←List.range'_append_1 (m:=count) (n:=1),List.map_append,List.sum_append,
      ih (by omega),index]
    rw [show ((List.range' (first+count) 1).map (fourTerm step diagonal blocks fees)).sum =
      fourTerm step diagonal blocks fees (first+count) by simp [List.range'_succ]]
    apply congrArg (_ + ·)
    exact four_cost same fees (by omega : first+count<blocks)

#print axioms scorePart_eq_fourPart

end OppermannP2.CenteredQuartets
