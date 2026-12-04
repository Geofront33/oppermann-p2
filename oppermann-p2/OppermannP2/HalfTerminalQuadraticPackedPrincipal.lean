import Mathlib.Tactic

/-! Pack coefficient sums for all rows in one integer and distribute each interval at once. -/

namespace OppermannP2.HalfTerminalQuadratic.PackedPrincipal

open Finset

set_option Elab.async false

def radix : ℕ := 2^256

private theorem radix_large : 1 < radix := by decide

def pack (n : ℕ) (f : ℕ → ℕ) : ℕ := ∑ i ∈ range n, f i * radix^i

def digit (word i : ℕ) : ℕ := (word / radix^i) % radix

private theorem pack_succ (n : ℕ) (f : ℕ → ℕ) :
    pack (n+1) f = f 0 + radix * pack n (fun i => f (i+1)) := by
  rw [pack, Finset.sum_range_succ', pack, Finset.mul_sum]
  simp only [pow_succ, pow_zero, mul_one, Nat.mul_left_comm, Nat.mul_assoc, Nat.mul_comm, Nat.add_comm]

theorem digit_pack {n i : ℕ} {f : ℕ → ℕ} (live : i < n) (bounded : ∀ j < n, f j < radix) :
    digit (pack n f) i = f i := by
  induction n generalizing i f with
  | zero => omega
  | succ n ih =>
    rw [pack_succ]
    have head := bounded 0 (Nat.zero_lt_succ n)
    cases i with
    | zero => simp [digit, Nat.add_mul_mod_self_left, Nat.mod_eq_of_lt head]
    | succ i =>
      have h : digit (f 0 + radix * pack n (fun j => f (j+1))) (i+1) =
          digit (pack n (fun j => f (j+1))) i := by
        simp only [digit, pow_succ', ← Nat.div_div_eq_div_mul,
          Nat.add_mul_div_left _ _ (Nat.zero_lt_one.trans radix_large), Nat.div_eq_of_lt head, zero_add]
      exact h.trans (ih (by omega) (fun j hj => bounded (j+1) (by omega)))

theorem pack_add (n : ℕ) (f g : ℕ → ℕ) :
    pack n (fun i => f i + g i) = pack n f + pack n g := by
  simp only [pack, add_mul, Finset.sum_add_distrib]

theorem pack_scale (n c : ℕ) (f : ℕ → ℕ) : pack n (fun i => c * f i) = c * pack n f := by
  simp only [pack, Finset.mul_sum, Nat.mul_assoc]

theorem pack_sum {α : Type*} (items : Finset α) (n : ℕ) (f : α → ℕ → ℕ) :
    pack n (fun i => ∑ j ∈ items, f j i) = ∑ j ∈ items, pack n (f j) := by
  simp only [pack, Finset.sum_mul]
  exact Finset.sum_comm

private def ones (n : ℕ) : ℕ := (radix^n-1)/(radix-1)

private theorem ones_eq (n : ℕ) : ones n = ∑ j ∈ range n, radix^j := by
  have geom (len : ℕ) : (∑ j ∈ range len, radix^j) * (radix-1) + 1 = radix^len := by
    induction len with
    | zero => simp
    | succ k ih =>
      rw [Finset.sum_range_succ, add_mul, pow_succ]
      have scale := congrArg (radix^k * ·) (Nat.sub_add_cancel radix_large.le)
      linarith only [ih, scale]
  have numerator : radix^n-1 = (∑ j ∈ range n, radix^j) * (radix-1) := by have := geom n; omega
  rw [ones, numerator, Nat.mul_div_cancel _ (by have := radix_large; omega)]

def interval (first stop coeff : ℕ) : ℕ := coeff * (ones stop - ones first)

theorem pack_interval {first stop n : ℕ} (ordered : first ≤ stop) (fits : stop ≤ n) (coeff : ℕ) :
    pack n (fun i => if first ≤ i ∧ i < stop then coeff else 0) = interval first stop coeff := by
  simp only [pack, ite_mul, zero_mul, ← Finset.sum_filter, ← Finset.mul_sum, interval, ones_eq]
  have set_eq : (range n).filter (fun i => first ≤ i ∧ i < stop) = range stop \ range first := by
    ext i
    simp only [mem_filter, mem_range, mem_sdiff]
    omega
  rw [set_eq]
  have sums := Finset.sum_sdiff (f := fun i => radix^i) (range_mono ordered)
  congr 1
  omega

def packRows : ℕ → (ℕ → ℕ) → ℕ
  | 0, _ => 0
  | n+1, f => f 0 + radix * packRows n (fun i => f (i+1))

theorem packRows_eq (n : ℕ) (f : ℕ → ℕ) : packRows n f = pack n f := by
  induction n generalizing f with
  | zero => simp [packRows, pack]
  | succ n ih => rw [packRows, pack_succ, ih]

def packRuns {α : Type*} (stop : α → ℕ) (coeff : α → ℕ) : ℕ → List α → ℕ
  | _, [] => 0
  | first, head::tail => interval first (stop head) (coeff head) + packRuns stop coeff (stop head) tail

def valueAt {α : Type*} (stop : α → ℕ) (value : α → ℕ) (i : ℕ) : List α → ℕ
  | [] => 0
  | head::tail => if i < stop head then value head else valueAt stop value i tail

def RunBounds {α : Type*} (stop : α → ℕ) (n : ℕ) : ℕ → List α → Prop
  | first, [] => first = n
  | first, head::tail => first ≤ stop head ∧ stop head ≤ n ∧ RunBounds stop n (stop head) tail

theorem packRuns_eq {α : Type*} {stop : α → ℕ} (coeff : α → ℕ) {n first : ℕ} {runs : List α}
    (ordered : RunBounds stop n first runs) :
    packRuns stop coeff first runs = pack n fun i => if first ≤ i then valueAt stop coeff i runs else 0 := by
  induction runs generalizing first with
  | nil => simp [packRuns, pack, valueAt]
  | cons a rest ih =>
    obtain ⟨begins, within, tail⟩ := ordered
    rw [packRuns, ih tail, ← pack_interval begins within, ← pack_add]
    congr 1
    ext i
    simp only [valueAt]
    by_cases h : i < stop a
    · by_cases h' : first ≤ i <;> simp [h, h', show ¬stop a ≤ i by omega]
    · have endBefore := Nat.le_of_not_gt h
      simp [h, endBefore, begins.trans endBefore]

/-- Remove a uniform signed bias from one row after a no-carry weighted sum. -/
theorem digit_weighted_signed {n m i word limit : ℕ} {bias : ℤ} {weight : ℕ → ℕ}
    {coeff : ℕ → ℕ → ℤ} (live : i < n)
    (bounded : ∀ q < n, ∀ j < m, (coeff q j+bias).toNat ≤ limit)
    (nonnegative : ∀ j < m, 0 ≤ coeff i j+bias)
    (room : limit*(∑ j ∈ range m, weight j) < radix)
    (packed : word = pack n (fun q => ∑ j ∈ range m, weight j * (coeff q j+bias).toNat)) :
    (digit word i:ℤ)-bias*(∑ j ∈ range m, (weight j:ℤ)) = ∑ j ∈ range m, coeff i j*(weight j:ℤ) := by
  let values := fun q => ∑ j ∈ range m, weight j * (coeff q j+bias).toNat
  have fits (q : ℕ) (rowUsed : q < n) : values q < radix := by
    apply lt_of_le_of_lt _ room
    calc
      values q ≤ ∑ j ∈ range m, weight j*limit :=
        sum_le_sum (fun j hj => Nat.mul_le_mul_left _ (bounded q rowUsed j (mem_range.mp hj)))
      _ = limit*(∑ j ∈ range m, weight j) := by rw [← sum_mul, mul_comm]
  have digits : digit word i = values i := by rw [packed, digit_pack live fits]
  have casts : (values i:ℤ) = ∑ j ∈ range m, (coeff i j+bias)*(weight j:ℤ) := by
    simp only [values, Nat.cast_sum, Nat.cast_mul]
    apply sum_congr rfl
    intro j used
    rw [Int.toNat_of_nonneg (nonnegative j (mem_range.mp used)), mul_comm]
  rw [digits, casts]
  simp only [add_mul, sum_add_distrib, ← mul_sum, add_sub_cancel_right]

#print axioms digit_pack
#print axioms pack_interval

end OppermannP2.HalfTerminalQuadratic.PackedPrincipal
