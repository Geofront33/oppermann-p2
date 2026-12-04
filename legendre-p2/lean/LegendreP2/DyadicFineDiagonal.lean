module

public import LegendreP2.DyadicFineRead

@[expose] public section

namespace LegendreP2.DyadicBlockMachine.Fine
open Finset BlockSieve DoubleMark
open FiniteSieve.SimdWords (digit)

theorem pair_lower (theta : DyadicPrimeMass.Theta4) {n v s p q : ℕ} {w : Pair}
    (hn : 0<n) (hv : 212≤v) (pn : 0<p) (qn : 0<q) (bound : (p*q)^16≤2^s) (live : s<4241)
    (physical : Word 16 n 4241 (prefixPrimes v) w) :
    (balance (digit (lane w false) s):ℝ)/S*((rDen:ℝ)/rNum v)*firstScale n*
      ((p:ℝ)⁻¹*(q:ℝ)⁻¹) ≤ raw n (p*q) (prefixPrimes v) := by
  let l:=digit (lane w false) s
  have state:=(physical (p*q) s (Nat.mul_pos pn qn) bound live).1
  let P:=prefixPrimes v
  let Vz:=V (prefixPrimes 212)
  have vp := V_pos (B:=P) (fun j h=>(mem_prefix.mp h).1)
  have npos : 0<(n:ℝ) := Nat.cast_pos.mpr hn
  have ppos : 0<(p:ℝ) := Nat.cast_pos.mpr pn
  have qpos : 0<(q:ℝ) := Nat.cast_pos.mpr qn
  have s0 : 0<(S:ℝ) := by norm_num [S]
  have rn : 0<(rNum v:ℝ) := by dsimp [rNum]; push_cast; positivity
  have rd : 0<(rDen:ℝ) := by norm_num [rDen]
  have ratio := ratio_first theta hv
  have RV : (rDen:ℝ)/rNum v*Vz ≤ V P := by
    apply (le_of_mul_le_mul_right (a:=(rNum v:ℝ)/rDen) _ (div_pos rn rd))
    calc
      _ = Vz := by field_simp
      _ ≤ _ := by simpa [mul_comm,P,Vz] using ratio
  have net : (balance l:ℝ)/S*V P≤T n (p*q) P := by
    by_cases hl : l≤S
    · simp only [balance,Nat.cast_sub hl,sub_div,div_self s0.ne']
      apply (le_div_iff₀ vp).mp
      change -((l:ℝ)/S)≤T n (p*q) P/V P-1 at state
      linarith
    · simp [balance,Nat.sub_eq_zero_of_le (le_of_not_ge hl)]
      exact mul_nonneg (by positivity) (by apply sum_nonneg;intro m _;split_ifs;exact div_nonneg (le_max_left ..) (Nat.cast_nonneg _);rfl)
  have price : (balance l:ℝ)/S*((rDen:ℝ)/rNum v)*Vz≤T n (p*q) P := by
    rw [mul_assoc]; exact (mul_le_mul_of_nonneg_left RV (by positivity)).trans net
  simp only [T,Nat.cast_mul] at price
  change (balance l:ℝ)/S*((rDen:ℝ)/rNum v)*((n:ℝ)*Vz)*((p:ℝ)⁻¹*(q:ℝ)⁻¹) ≤ _
  calc
    _ = ((balance l:ℝ)/S*((rDen:ℝ)/rNum v)*Vz)*((n:ℝ)/(p*q)) := by ring
    _ ≤ ((p*q:ℝ)/n*raw n (p*q) P)*((n:ℝ)/(p*q)) :=
      mul_le_mul_of_nonneg_right price (by positivity)
    _ = _ := by field_simp; rfl


/-- With nonnegative weights and a pointwise cap the loss from omitting equal
primes in the square of a reciprocal sum costs at most the cap times its sum. -/
theorem ordered_mass (B : Finset ℕ) (f : ℕ→ℝ) {m c : ℝ}
    (non : ∀p∈B,0≤f p) (cap : ∀p∈B,f p≤c) (lower : m≤∑p∈B,f p) (hm : 0≤m) :
    m*max 0 (m-c)/2 ≤ ∑r∈(B×ˢB).filter (fun r=>r.1<r.2),f r.1*f r.2 := by
  let m' := max 0 (m-c)
  have no (p : ℕ) (hp : p∈B) : m'≤∑q∈B.erase p,f q := by
    apply max_le (sum_nonneg (fun i hi=>non i (mem_of_mem_erase hi)))
    have s:=sum_erase_add B f hp
    linarith only [s,lower,cap p hp]
  have cross := mul_le_mul_of_nonneg_right lower (le_max_left 0 (m-c))
  have ub : m*m'≤∑p∈B,∑q∈B,if p≠q then f p*f q else 0 := by
    apply cross.trans
    rw [sum_mul]
    apply sum_le_sum;intro p hp
    have h:=mul_le_mul_of_nonneg_left (no p hp) (non p hp)
    rw [mul_sum] at h
    convert h using 1
    rw [←sum_filter]
    congr 1
    ext q
    simp [ne_comm,and_comm]
  let a (p q : ℕ) := if p<q then f p*f q else 0
  have symm : (∑p∈B,∑q∈B,a q p) = ∑p∈B,∑q∈B,a p q := sum_comm
  have split (p q : ℕ) : (if p≠q then f p*f q else 0) = a p q+a q p := by
    rcases lt_trichotomy p q with h|rfl|h
    · simp [a,h,h.ne,not_lt.mpr h.le]
    · simp [a]
    · simp [a,h,h.ne',not_lt.mpr h.le,mul_comm]
  simp_rw [split,sum_add_distrib] at ub
  rw [symm] at ub
  rw [sum_filter,sum_product]
  change m*m'/2≤∑p∈B,∑q∈B,a p q
  linarith only [ub]

end LegendreP2.DyadicBlockMachine.Fine
