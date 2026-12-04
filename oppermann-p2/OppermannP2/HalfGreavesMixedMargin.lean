import OppermannP2.HalfGreavesMixedWords
import OppermannP2.HalfGreavesReducedArithmetic

/-! Width-eight fee caps are constant on eight consecutive scores. Reusing
the cap leaves each of the eight separately rounded reciprocal fees intact. -/

namespace OppermannP2.HalfGreaves.MixedPhysical

open LegendreP2
open Reduced (Z highAcc)
open SubpacketBound (slot Precision)
open FullExact (Row start)
open private high_add from OppermannP2.HalfGreavesReducedArithmetic

noncomputable section

def feeBand (price a : ℕ) : ℕ → ℕ
  | 0 => 0
  | n+1 => feeBand price (a+1) n + Elementary.up price (2816+a)

theorem highAcc_constant {f : ℕ → ℕ} {a n price : ℕ} {state : ℕ×ℕ}
    (same : ∀ i < n, f (2816+a+i) = price) :
    let maximum := if n = 0 then state.1 else max price state.1
    highAcc f a n state = (maximum, state.2+feeBand maximum a n) := by
  induction n generalizing a with
  | zero => simp [highAcc, feeBand]
  | succ n ih =>
    have tail : ∀ j < n, f (2816+(a+1)+j) = price := by
      intro j hj
      rw [show 2816+(a+1)+j = 2816+a+(j+1) by omega]
      exact same (j+1) (Nat.succ_lt_succ hj)
    have head : f (2816+a) = price := by simpa using same 0 (Nat.succ_pos n)
    rw [highAcc, ih (a:=a+1) tail, head]
    cases n <;> simp [feeBand, Nat.add_assoc]

def highAccOctets (f : ℕ→ℕ) (a : ℕ) : ℕ → (ℕ×ℕ) → ℕ×ℕ
  | 0, state => state
  | n+1, state =>
    let tail := highAccOctets f (a+1) n state
    let maximum := max (f (2816+a*8)) tail.1
    (maximum, tail.2+feeBand maximum (a*8) 8)

theorem highAccOctets_eq {f : ℕ→ℕ} {a n : ℕ} {state : ℕ×ℕ}
    (constant : ∀ block j, j < 8 → f (2816+block*8+j) = f (2816+block*8)) :
    highAcc f (a*8) (n*8) state = highAccOctets f a n state := by
  induction n generalizing a with
  | zero => rfl
  | succ n ih =>
    rw [show (n+1)*8 = 8+n*8 by omega, high_add]
    rw [show a*8+8 = (a+1)*8 by omega, ih, highAcc_constant (constant a)]
    rfl

theorem width8_cost_constant {r : Row} (start1536 : Z r = 1536)
    (bounds : ℕ→ℕ→ℕ) (a i : ℕ) (i_lt : i < 8) :
    cost r .eight bounds (2816+a*8+i) = cost r .eight bounds (2816+a*8) := by
  simp only [cost, slot, start, start1536, Precision.width]
  rw [show (2816+a*8+i-1536)/32 = (2816+a*8-1536)/32 by omega]
  congr 1
  omega

theorem highAccWidth8_readout {r : Row} {bounds : ℕ→ℕ→ℕ} {a n : ℕ} {state result : ℕ×ℕ}
    (start1536 : Z r = 1536)
    (checked : highAccOctets (cost r .eight bounds) a n state = result) :
    highAcc (cost r .eight bounds) (a*8) (n*8) state = result :=
  (highAccOctets_eq (width8_cost_constant start1536 bounds)).trans checked

end

end OppermannP2.HalfGreaves.MixedPhysical
