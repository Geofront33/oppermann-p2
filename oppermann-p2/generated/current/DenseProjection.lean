import WordKernel

namespace OppermannP2.CoupledLattice.Packed

open LegendreP2.FiniteSieve
open SimdWords Simd.Cache

private def take (count word : ℕ) : ℕ :=
  word &&& ((1 <<< (width*count))-1)

private theorem digit_take {count i word : ℕ} (hi : i<count) :
    digit (take count word) i = digit word i := by
  rw [take, Nat.shiftLeft_eq, one_mul, Nat.and_two_pow_sub_one_eq_mod,
    ← show radix^count = (2:ℕ)^(width*count) by simp [radix, pow_mul]]
  rw [digit_div,digit_div,←pow_mul_pow_sub radix hi.le,Nat.mod_mul_right_div_self]
  apply Nat.mod_mod_of_dvd
  simpa using (pow_dvd_pow radix (by omega : 1 ≤ count-i))

private theorem digit_shift (count word i : ℕ) :
    digit (word <<< (width*count)) (count+i) = digit word i := by
  rw [←digit_drop]
  simp only [drop, Nat.shiftLeft_shiftRight]

/-- Balanced decimation. The low word is cut before recursing, so the
recursion never repeatedly scans the unrelated high limb region. -/
def gather (stride : ℕ) : ℕ → ℕ → ℕ
  | 0, word => digit word 0
  | height+1, word =>
    if word = 0 then 0 else
      let half := 2^height
      let split := stride*half
      let low := gather stride height (take split word)
      let high := gather stride height (drop word split)
      blend half low (high <<< (width*half))

theorem gather_digit {stride height word i : ℕ} (pos : 0<stride) (hi : i<2^height) :
    digit (gather stride height word) i = digit word (stride*i) := by
  induction height generalizing word i with
  | zero =>
    have zero : i=0 := by omega
    rw [zero, gather, digit_zero, Nat.mod_eq_of_lt (digit_lt _ _), Nat.mul_zero]
  | succ height ih =>
    rw [gather]
    by_cases empty : word=0
    · simp [empty, digit]
    rw [ite_eq_right empty, blend_eq, mix_get]
    by_cases low : i<2^height
    · rw [ite_eq_left low, ih low, digit_take (Nat.mul_lt_mul_of_pos_left low pos)]
    · have left : 2^height ≤ i := Nat.le_of_not_gt low
      have right : i-2^height < 2^height := by rw [pow_succ] at hi; omega
      rw [ite_eq_right low, show i=2^height+(i-2^height) by omega, digit_shift, ih right, digit_drop]
      congr 1
      rw [Nat.mul_add]

def regularCount : ℕ := 1064
def terminalAddress : ℕ := 34047

def latticeAddress (i : ℕ) : ℕ :=
  if i<regularCount then 32*i else terminalAddress

/-- Read compact words for kept lattice addresses after an arbitrary
child shift. At the last lane, keep the exceptional terminal address. -/
def project32 (offset dense : ℕ) : ℕ :=
  blend regularCount (gather 32 11 (drop dense offset))
    (digit dense (offset+terminalAddress) <<< (width*regularCount))

theorem project32_digit {offset dense i : ℕ} (hi : i<regularCount+1) :
    digit (project32 offset dense) i = digit dense (offset+latticeAddress i) := by
  by_cases regular : i<regularCount
  · have small : i<2^11 := regular.trans (by decide)
    rw [project32, blend_eq, mix_get, ite_eq_left regular, latticeAddress, ite_eq_left regular,
      gather_digit (by decide : 0<32) small, digit_drop]
  · have edge : i=regularCount := by omega
    subst i
    simp only [project32, blend_eq, mix_get, lt_irrefl, ite_false, latticeAddress]
    change digit (digit dense (offset+terminalAddress) <<< (width*regularCount)) (regularCount+0) = _
    rw [digit_shift, digit_zero, Nat.mod_eq_of_lt (digit_lt _ _)]

def projectHard (offset : ℕ) (dense : Words) : Words :=
  ⟨project32 offset dense.up, project32 offset dense.neg⟩

theorem projectHard_get {offset i : ℕ} {dense : Words} (hi : i<regularCount+1) :
    digit (projectHard offset dense).up i = digit dense.up (offset+latticeAddress i) ∧
    digit (projectHard offset dense).neg i = digit dense.neg (offset+latticeAddress i) :=
  ⟨project32_digit hi, project32_digit hi⟩

/-- Fill the actual hard and cap projections. The caller provides only the
group scalars, live prefixes, and bit planes for the residual coefficients. -/
def attachDense (score tel nextTel : ℕ) (hard nextHard : Words) (control : StepInput) : StepInput :=
  let first := projectHard score hard
  let second := projectHard (2*score) hard
  {control with
    nextHard := projectHard 0 nextHard
    nextTel := project32 0 nextTel
    linear := {control.linear with hard := first, telescope := project32 score tel}
    subtract := {control.subtract with hard := first, telescope := 0}
    quadratic := {control.quadratic with hard := second, telescope := project32 (2*score) tel}}

end OppermannP2.CoupledLattice.Packed
