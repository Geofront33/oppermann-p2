import OppermannP2.Analytic.HighMarkedHarmonic
import OppermannP2.Analytic.BrunLedger

/-! Integer mode checks for the 1386 selected Rosser levels at height 3592. -/

namespace OppermannP2.HighMarkedModes

open Finset BrunBudget HighMarkedHarmonic

set_option maxRecDepth 60000
set_option maxHeartbeats 0

def first (i : ℕ) : ℕ := 1774-i
def last (i : ℕ) : ℕ := (level i+3)/4-3

def shift (p t : ℕ) : ℕ :=
  max 1 (max (2*(p+t)+76-3592) (5*p+4*t+152-8980))

def D6 (p t : ℕ) : Prop :=
  diagonalNumerator p t p 14368 ≤ -280 ∧ positiveNumerator p t p 14368 ≤ -1216 ∧
    negativeNumerator p t p 14368 ≤ -1216

instance (p t : ℕ) : Decidable (D6 p t) := by
  unfold D6
  infer_instance

def D7 (p t limit : ℕ) : Prop :=
  let b := shift p t
  b ≤ p ∧ b ≤ limit ∧ diagonalNumerator p t b 14368 ≤ -304 ∧
    positiveNumerator p t b 14368 ≤ -1216 ∧ negativeNumerator p t b 14368 ≤ -1216

instance (p t limit : ℕ) : Decidable (D7 p t limit) := by
  unfold D7
  infer_instance

private def readyWith (i j : ℕ) : Prop :=
  let r := (j+3)/4-3
  9 ≤ j ∧ first i ≤ r ∧
    (D6 i r ∨ D6 r i ∨ D7 i r i ∨ D7 r i (first i))

private instance (i j : ℕ) : Decidable (readyWith i j) := by
  unfold readyWith
  infer_instance

def ready (i : ℕ) : Prop := readyWith i (level i)

private theorem checked_modes :
    (choices.toList.zipIdx 359).all (fun (j,i) => decide (readyWith i j)) = true := by decide +kernel

private theorem choices_size : choices.size = 1386 := by decide +kernel

theorem row {i : ℕ} (hi : i ∈ Ico 359 1745) : ready i := by
  have hlo := (mem_Ico.mp hi).1
  have hlt : i-359 < choices.size := by rw [choices_size]; have := (mem_Ico.mp hi).2; omega
  have picked : choices[i-359]? = some (level i) := by
    unfold level
    rw [Array.getElem?_eq_getElem hlt]
    rfl
  have mem : (level i,i) ∈ choices.toList.zipIdx 359 := by
    apply List.mem_zipIdx_iff_le_and_getElem?_sub.mpr
    exact ⟨hlo, by simpa only [Array.getElem?_toList] using picked⟩
  change readyWith i (level i)
  exact of_decide_eq_true (List.all_eq_true.mp checked_modes (level i,i) mem)

theorem row_data {i : ℕ} (hi : i ∈ Ico 359 1745) :
    9 ≤ level i ∧ first i ≤ last i ∧
       (D6 i (last i) ∨ D6 (last i) i ∨ D7 i (last i) i ∨ D7 (last i) i (first i)) := row hi

theorem first_cap {i : ℕ} (hi : i ∈ Ico 359 1745) : first i ≤ 1416 := by
  obtain ⟨hlo,_⟩ := mem_Ico.mp hi
  unfold first
  omega

theorem early {i r : ℕ} (h : r < first i) : 43+2*(r+i)+2 ≤ 3592 := by
  unfold first at h
  omega

theorem uniform_bill :
    (∑ _i ∈ Ico 359 1745, (12210264:ℕ)) = 16923425904 := by
  simp [Nat.card_Ico]

end OppermannP2.HighMarkedModes
