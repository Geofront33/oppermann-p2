module

public import Mathlib.Data.Real.Basic
public import Mathlib.Tactic.Linarith
public import Mathlib.Tactic.FieldSimp
public import Mathlib.Tactic.Ring

@[expose] public section

namespace LegendreP2.Rosser

noncomputable section

structure Band where
  lower : ℕ → ℝ
  upper : ℕ → ℝ

def trivialBand : Band := ⟨fun _ ↦ 1, fun _ ↦ 1⟩

structure SieveStep where
  prime : ℕ
  score : ℕ
  clearLower : ℕ → Bool

/-- Insert the next prime with divisor indicator (or independent mass) t.
    The upper sieve checks the first layer. The lower one always admits it.
    Subtraction of natural scores saturates at zero as in the verifier. -/
def insert (s : SieveStep) (t : ℝ) (b : Band) : Band where
  lower j := if s.clearLower j then 0 else b.lower j - t * b.upper (j - s.score)
  upper j := if 3 * s.score < j then b.upper j - t * b.lower (j - s.score)
             else b.upper j

def Brackets (b : Band) (v : ℝ) : Prop := ∀ j, b.lower j ≤ v ∧ v ≤ b.upper j

theorem insert_brackets (s : SieveStep) {t v : ℝ} {b : Band}
    (h : Brackets b v) (hv : 0 ≤ v) (ht : 0 ≤ t) (ht' : t ≤ 1) :
    Brackets (insert s t b) ((1 - t) * v) := by
  intro j
  obtain ⟨lj, uj⟩ := h j
  obtain ⟨ls, us⟩ := h (j - s.score)
  have a := mul_le_mul_of_nonneg_left us ht
  have c := mul_le_mul_of_nonneg_left ls ht
  constructor
  · simp only [insert]
    split_ifs
    · exact mul_nonneg (sub_nonneg.mpr ht') hv
    · linarith
  · simp only [insert]
    split_ifs
    · linarith
    · have := mul_nonneg ht hv
      linarith

def evaluate (t : SieveStep → ℝ) : List SieveStep → Band
  | [] => trivialBand
  | s :: ss => insert s (t s) (evaluate t ss)

def density (t : SieveStep → ℝ) : List SieveStep → ℝ
  | [] => 1
  | s :: ss => (1 - t s) * density t ss

theorem sieve_brackets (t : SieveStep → ℝ) (ss : List SieveStep)
    (ht : ∀ s ∈ ss, 0 ≤ t s ∧ t s ≤ 1) :
    0 ≤ density t ss ∧ Brackets (evaluate t ss) (density t ss) := by
  induction ss with
  | nil => exact ⟨zero_le_one, fun _ ↦ ⟨le_rfl, le_rfl⟩⟩
  | cons s ss ih =>
    obtain ⟨h0,h1⟩ := ht s List.mem_cons_self
    obtain ⟨hv,hb⟩ := ih (fun p hp ↦ ht p (List.mem_cons_of_mem _ hp))
    exact ⟨mul_nonneg (sub_nonneg.mpr h1) hv, insert_brackets s hb hv h0 h1⟩

def dividesIndicator (m : ℕ) (s : SieveStep) : ℝ := if s.prime ∣ m then 1 else 0

theorem pointwise_brackets (ss : List SieveStep) (m : ℕ) :
    Brackets (evaluate (dividesIndicator m) ss)
      (if ∀ s ∈ ss, ¬s.prime ∣ m then 1 else 0) := by
  classical
  have he : density (dividesIndicator m) ss = (if ∀ s ∈ ss, ¬s.prime ∣ m then 1 else 0) := by
    induction ss with
    | nil => simp [density]
    | cons s ss ih =>
      by_cases h1 : s.prime ∣ m <;> simp [density, dividesIndicator, h1, ih]
  have h := (sieve_brackets (dividesIndicator m) ss (by
    intro s _; unfold dividesIndicator; split <;> norm_num)).2
  rwa [he] at h

def errLower (b : Band) (v : ℝ) (j : ℕ) := (v - b.lower j) / v
def errUpper (b : Band) (v : ℝ) (j : ℕ) := (b.upper j - v) / v

/-- The two normalized one-prime model recurrences, including a cleared
    lower state and the stopped first upper layer. -/
theorem relative_errors (s : SieveStep) (j : ℕ) (b : Band) {v t : ℝ}
    (hv : v ≠ 0) (ht : t ≠ 1) :
    errLower (insert s t b) ((1 - t) * v) j =
      (if s.clearLower j then 1 else
        (errLower b v j + t * errUpper b v (j - s.score)) / (1 - t)) ∧
    errUpper (insert s t b) ((1 - t) * v) j =
      (errUpper b v j + t * (if 3 * s.score < j then errLower b v (j - s.score) else 1)) /
        (1 - t) := by
  have hn : 1 - t ≠ 0 := sub_ne_zero.mpr (Ne.symm ht)
  constructor <;> simp only [errLower, errUpper, insert] <;> split_ifs <;>
    field_simp [hv, hn] <;> ring

end

end LegendreP2.Rosser
