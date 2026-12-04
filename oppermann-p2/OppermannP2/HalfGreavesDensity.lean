import OppermannP2.HalfGreavesSquare
import Mathlib.Algebra.Order.Field.GeomSum

/-! Repeated-prime weight at the actual cutoffs (2^b), with the dyadic
tails and mod-30030 constants used in greaves-half.patch. The closed
interval count uses the sibling archive's exact finite wheel check. -/

namespace OppermannP2.HalfGreaves

open Finset
open LegendreP2.PrimeSquareDensity
open private cell bounded cell_prime prefix_sum from LegendreP2.PrimeSquareDensity.Wheel

noncomputable section

/-- A closed interval with lower endpoint above 13 uses the same wheel. -/
theorem wheel_count (S : Finset ℕ) {z t : ℝ} (hz : 13 < z) (ht : z ≤ t)
    (pr : ∀ p ∈ S, p.Prime) (bot : ∀ p ∈ S, z ≤ (p : ℝ)) :
    ((S.filter (fun p : ℕ => (p : ℝ) ≤ t)).card : ℝ) ≤ 192/1001*(t-z)+64 := by
  let a := ⌈z⌉₊
  let b := ⌊t⌋₊+1
  have za : z ≤ (a:ℝ) := Nat.le_ceil _
  have tb : t < (b:ℝ) := by exact_mod_cast Nat.lt_floor_add_one t
  have bt : (b:ℝ) ≤ t+1 := by
    dsimp [b]
    push_cast
    linarith [Nat.floor_le (by linarith : 0 ≤ t)]
  have ab : a ≤ b := Nat.ceil_le.mpr (ht.trans tb.le)
  let F := S.filter (fun p : ℕ => (p:ℝ) ≤ t)
  have sub : F ⊆ Ico a b := by
    intro p hp
    obtain ⟨mem, up⟩ := mem_filter.mp hp
    exact mem_Ico.mpr ⟨Nat.ceil_le.mpr (bot p mem), Nat.lt_succ_of_le (Nat.le_floor up)⟩
  have unit : ∀ p ∈ F, cell p = 1 := by
    intro p hp
    have mem := (mem_filter.mp hp).1
    exact cell_prime (pr p mem) (by exact_mod_cast hz.trans_le (bot p mem))
  have count : F.card ≤ ∑ k ∈ Ico a b, cell k := calc
    F.card = ∑ p ∈ F, cell p := by simp [sum_congr rfl unit]
    _ ≤ _ := sum_le_sum_of_subset_of_nonneg sub fun _ _ _ => Nat.zero_le _
  have total := sum_range_add_sum_Ico cell ab
  rw [prefix_sum, prefix_sum] at total
  have low := (bounded a).2
  have high := (bounded b).1
  have arith : 1001*F.card+192*a ≤ 192*b+8000 := by omega
  have arith' : (1001:ℝ)*F.card+192*a ≤ 192*b+8000 := by exact_mod_cast arith
  change (F.card:ℝ) ≤ _
  linarith only [arith', za, bt]

def reciprocalTail (z : ℝ) : ℝ := (192/1001)/z + 64/z^2

theorem reciprocal_square_bound (S : Finset ℕ) {z : ℝ} (hz : 13 < z)
    (pr : ∀ p ∈ S, p.Prime) (lo : ∀ p ∈ S, z ≤ (p:ℝ)) :
    (∑ p ∈ S, 1/(p:ℝ)^2) ≤ reciprocalTail z :=
  finite_bound S (by linarith) lo (fun _ ht => wheel_count S hz ht pr lo)

private def binDebit (p : ℕ) : ℝ := 128 * ((p.log2 : ℝ) + 1) - 256

private theorem squareDebit_le_bin {Y : ℝ} {b p : ℕ} (hb : 4 ≤ b) (hp : p.Prime)
    (lo : 2^b ≤ p) :
    squareDebit Y (LegendreP2.Greaves.score p) ≤ binDebit p := by
  have hlog : b ≤ p.log2 := (Nat.le_log2 hp.ne_zero).mpr lo
  have hlog' : (4:ℝ) ≤ (p.log2:ℝ) := by exact_mod_cast hb.trans hlog
  have hup : p ≤ 2^(p.log2+1) := by
    by_contra! h
    have := (Nat.le_log2 hp.ne_zero).mpr h.le
    omega
  have su := LegendreP2.Greaves.score_mono (x := (p:ℝ)) (by exact_mod_cast hp.pos)
    (show (p:ℝ) ≤ (2:ℝ)^(p.log2+1) by exact_mod_cast hup)
  rw [score_pow_two] at su
  push_cast at su
  unfold squareDebit binDebit
  exact max_le (by linarith) ((min_le_right _ _).trans (by linarith))

private theorem geometric_one {b K : ℕ} :
    (∑ j ∈ Ico (b+1) K, 1/(2:ℝ)^j) ≤ 1/(2:ℝ)^b := by
  calc
    _ = ∑ j ∈ Ico (b+1) K, ((2:ℝ)⁻¹)^j := by simp only [one_div, inv_pow]
    _ ≤ ((2:ℝ)⁻¹)^(b+1) / (1 - (2:ℝ)⁻¹) :=
      geom_sum_Ico_le_of_lt_one (by norm_num) (by norm_num)
    _ = _ := by rw [pow_succ, inv_pow]; ring

private theorem geometric_two {b K : ℕ} :
    (∑ j ∈ Ico (b+1) K, 1/((2:ℝ)^j)^2) ≤ 1/(3*((2:ℝ)^b)^2) := by
  have pp (j : ℕ) : ((2:ℝ)^j)^2 = (4:ℝ)^j := by
    rw [← pow_mul, mul_comm j 2, pow_mul]
    norm_num
  calc
    _ = ∑ j ∈ Ico (b+1) K, ((4:ℝ)⁻¹)^j := by simp only [pp, one_div, inv_pow]
    _ ≤ ((4:ℝ)⁻¹)^(b+1) / (1 - (4:ℝ)⁻¹) :=
      geom_sum_Ico_le_of_lt_one (by norm_num) (by norm_num)
    _ = _ := by rw [pow_succ, inv_pow, pp]; ring

/-- The exact two constants from the replay's weighted reciprocal-square
deduction. Both come from summing upper dyadic bins against the prime wheel. -/
theorem weighted_reciprocal_square {Y : ℝ} {b : ℕ} (hb : 4 ≤ b) (S : Finset ℕ)
    (pr : ∀ p ∈ S, p.Prime) (lo : ∀ p ∈ S, 2^b ≤ p) :
    (∑ p ∈ S, squareDebit Y (LegendreP2.Greaves.score p)/(p:ℝ)^2) ≤
      (192/1001)*(128*b)/(2:ℝ)^b + 64*(128*b-256+512/3)/((2:ℝ)^b)^2 := by
  classical
  let K := max (b+1) (S.sup Nat.log2 + 1)
  let inds := Ico (b+1) K
  let P (j : ℕ) := S.filter fun p => 2^j ≤ p
  let v (p : ℕ) := 1/(p:ℝ)^2
  let A : ℝ := 128*((b:ℝ)+1)-256
  have hA : 0 ≤ A := by
    have hb' : (4:ℝ) ≤ b := by exact_mod_cast hb
    dsimp [A]; linarith
  have eqn (p : ℕ) (hp : p ∈ S) :
      binDebit p = A+128*∑ j ∈ inds, if 2^j ≤ p then (1:ℝ) else 0 := by
    have nz := (pr p hp).ne_zero
    have high : p.log2+1 ≤ K :=
      (Nat.succ_le_succ (le_sup (f:=Nat.log2) hp)).trans (le_max_right ..)
    have low := (Nat.le_log2 nz).mpr (lo p hp)
    have filt : inds.filter (fun j => 2^j ≤ p) = Ico (b+1) (p.log2+1) := by
      ext j
      simp only [inds, mem_filter, mem_Ico, ← Nat.le_log2 nz]
      omega
    rw [← sum_filter, filt, sum_const, nsmul_eq_mul, Nat.card_Ico, Nat.cast_sub (by omega)]
    unfold binDebit A
    push_cast
    ring
  have expand : (∑ p ∈ S, binDebit p/(p:ℝ)^2) =
      A * (∑ p ∈ S, v p) + 128 * ∑ j ∈ inds, ∑ p ∈ P j, v p := by
    have swap : (∑ j ∈ inds, ∑ p ∈ P j, v p) =
        ∑ p ∈ S, ∑ j ∈ inds, if 2^j ≤ p then v p else 0 := by
      simp only [P, sum_filter]; rw [sum_comm]
    rw [swap, mul_sum, mul_sum, ← sum_add_distrib]
    apply sum_congr rfl
    intro p hp
    rw [eqn p hp, div_eq_mul_inv, add_mul, mul_assoc, Finset.sum_mul]
    simp only [v, one_div]
    congr 2
    apply sum_congr rfl
    intro j _
    split <;> simp_all only [one_mul, zero_mul, v]
  have enough (j : ℕ) (hj : b ≤ j) : (13:ℝ) < (2:ℝ)^j := by
    have h := pow_le_pow_right₀ (by norm_num : (1:ℝ) ≤ 2) (hb.trans hj)
    norm_num at h
    linarith
  have base := reciprocal_square_bound S (enough b le_rfl) pr
    (fun p hp => by exact_mod_cast lo p hp)
  have terms (j : ℕ) (hj : j ∈ inds) : ∑ p ∈ P j, v p ≤ reciprocalTail ((2:ℝ)^j) :=
    reciprocal_square_bound _ (enough j (by have := (mem_Ico.mp hj).1; omega))
      (fun p hp => pr p (mem_filter.mp hp).1) (fun p hp => by exact_mod_cast (mem_filter.mp hp).2)
  have termSum : (∑ j ∈ inds, reciprocalTail ((2:ℝ)^j)) ≤
      (192/1001)/(2:ℝ)^b + 64/(3*((2:ℝ)^b)^2) := by
    have g1 := mul_le_mul_of_nonneg_left (geometric_one (b := b) (K := K))
      (by norm_num : (0:ℝ) ≤ 192/1001)
    have g2 := mul_le_mul_of_nonneg_left (geometric_two (b := b) (K := K))
      (by norm_num : (0:ℝ) ≤ 64)
    simpa only [inds, reciprocalTail, div_eq_mul_inv, sum_add_distrib, ← mul_sum, one_mul] using
      add_le_add g1 g2
  calc
    _ ≤ ∑ p ∈ S, binDebit p/(p:ℝ)^2 := by
      apply sum_le_sum
      intro p hp
      exact div_le_div_of_nonneg_right (squareDebit_le_bin hb (pr p hp) (lo p hp)) (by positivity)
    _ = _ := expand
    _ ≤ A * reciprocalTail ((2:ℝ)^b) +
        128 * ((192/1001)/(2:ℝ)^b + 64/(3*((2:ℝ)^b)^2)) :=
      add_le_add (mul_le_mul_of_nonneg_left base hA)
        (mul_le_mul_of_nonneg_left ((sum_le_sum terms).trans termSum) (by norm_num))
    _ = _ := by unfold A reciprocalTail; ring

theorem physical_square_sum_bound {Y : ℝ} {b T : ℕ} (hb : 4 ≤ b) :
    squareSum ((2:ℝ)^b) Y T ≤
      (192/1001)*(128*b)/(2:ℝ)^b + 64*(128*b-256+512/3)/((2:ℝ)^b)^2 := by
  apply weighted_reciprocal_square hb
  · intro p hp
    exact (mem_filter.mp hp).2.1
  · intro p hp
    exact_mod_cast (mem_filter.mp hp).2.2

/-- The two integers computed as `sq_prime` and the endpoint debit in the
archived patch. All inputs are natural numbers as in the replay. -/
def cubeExponent (hi : ℕ) := LegendreP2.Elementary.up (2*hi) 384

def primeSquareWord (bits Y Q : ℕ) :=
  let z : ℕ := 2 ^ bits
  let Z := 128 * bits
  LegendreP2.Elementary.up
    (2*Q*(3*192*z*Z + 64*1001*(3*(Z-256)+512))) (3*1001*z^2*Y)

def squareWords (lo hi bits Q : ℕ) :=
  primeSquareWord bits (hi-128) Q +
    LegendreP2.Elementary.up (4*Q) (2^min 50 ((lo-1)/128-cubeExponent hi))

theorem cube_bounds {n lo hi : ℕ} (h : InFiniteScore lo hi n) :
    n^2+2*n ≤ ((2:ℕ)^cubeExponent hi)^3 := by
  have x : n^2+2*n ≤ (n+1)^2 := by nlinarith
  have hp := Nat.pow_le_pow_left x 128
  have hh := Nat.pow_le_pow_left h.2 2
  rw [← pow_mul] at hp
  rw [← pow_mul, ← pow_mul, mul_comm 128 2, mul_comm hi 2] at hh
  have he : 2*hi ≤ 384*cubeExponent hi :=
    (ceilDiv_le_iff_le_mul (by decide : 0 < 384)).mp (le_refl _)
  have ceil := Nat.pow_le_pow_right (by decide : 0 < 2) he
  apply (Nat.pow_le_pow_iff_left (by decide : 128 ≠ 0)).mp
  rw [← pow_mul, ← pow_mul, mul_comm (cubeExponent hi) (3*128)]
  exact hp.trans (hh.trans ceil)

private theorem width_floor {n lo hi : ℕ} (hn : 511 ≤ n) (hlo : 1 ≤ lo)
    (h : InFiniteScore lo hi n) :
    (2:ℕ)^((lo-1)/128) ≤ 2 * halfRadius n := by
  apply (Nat.pow_le_pow_iff_left (by decide : 128 ≠ 0)).mp
  rw [← pow_mul]
  have hd := Nat.div_mul_le_self (lo-1) 128
  exact (Nat.pow_le_pow_right (by decide : 0 < 2) hd).trans (half_length_score hn hlo h.1)

theorem cubeExponent_le_floor_of_score {lo hi : ℕ} (hlo : 513 ≤ lo) (hhi : hi ≤ lo+128) :
    cubeExponent hi ≤ (lo-1)/128 := by
  apply (ceilDiv_le_iff_le_mul (by decide : 0 < (384:ℕ))).mpr
  omega

theorem cubeExponent_le_floor {lo hi : ℕ} (hlo : 7040 ≤ lo) (hhi : hi ≤ lo+128) :
    cubeExponent hi ≤ (lo-1)/128 :=
  cubeExponent_le_floor_of_score (by omega) hhi

private theorem primeSquareWord_bound {bits Y Q T : ℕ} (hb : 4 ≤ bits) (hY : 0 < Y) :
    (2*(Q:ℝ)/Y) * squareSum ((2:ℝ)^bits) Y T ≤ primeSquareWord bits Y Q := by
  let z := (2:ℝ)^bits
  let Z := 128 * bits
  have hZ : 256 ≤ Z := by dsimp [Z]; omega
  have rz : 0 < z := by dsimp [z]; positivity
  have rY : 0 < (Y:ℝ) := by exact_mod_cast hY
  have fin := physical_square_sum_bound (Y := (Y:ℝ)) (T := T) hb
  have c := mul_le_mul_of_nonneg_left fin (by positivity : 0 ≤ 2*(Q:ℝ)/Y)
  refine c.trans ?_
  unfold primeSquareWord
  have ceil := LegendreP2.FiniteTriangle.up_real
    (2*Q*(3*192*(2:ℕ)^bits*(128*bits) + 64*1001*(3*(128*bits-256)+512)))
    (3*1001*((2:ℕ)^bits)^2*Y) (by positivity)
  refine (le_of_eq ?_).trans ceil
  have hzsub : ((128*bits-256 : ℕ) : ℝ) = 128*(bits:ℝ)-256 := by
    rw [Nat.cast_sub hZ, Nat.cast_ofNat]
    dsimp only [Z]
    push_cast
    rfl
  push_cast [hzsub]
  dsimp [z] at rz
  field_simp [rz.ne', rY.ne']
  ring

/-- The replay's exact square word bounds the normalized finite loss on
either translation. The proof uses only row-score inequalities and the
mod-30030 bound already checked in this module. -/
theorem squareWords_sound_of_score {n lo hi bits Q : ℕ}
    (hn : 511 ≤ n) (hlo : 513 ≤ lo) (hhi : hi ≤ lo+128) (hhi' : 384 ≤ hi) (hb : 4 ≤ bits)
    (row : InFiniteScore lo hi n) :
    let T := (2:ℕ)^cubeExponent hi
    let H := 2 * halfRadius n
    let Y := hi-128
    n^2+2*n < (T+1)^3 ∧
      (Q:ℝ) / H * (2 * H * squareSum ((2:ℝ)^bits) Y T + 4 * ((Y:ℝ)-256) * T) / Y ≤
        squareWords lo hi bits Q := by
  intro T H Y
  have c := cube_bounds row
  have hT : n^2+2*n < (T+1)^3 := c.trans_lt
    (Nat.pow_lt_pow_left (Nat.lt_succ_self T) (by decide))
  have len := width_floor hn (by omega : 1 ≤ lo) row
  have limit := cubeExponent_le_floor_of_score hlo hhi
  let saving := min 50 ((lo-1)/128-cubeExponent hi)
  have pow_lower : T * 2^saving ≤ H := by
    dsimp [T]
    rw [← pow_add]
    have hs := min_le_right 50 ((lo-1)/128-cubeExponent hi)
    exact (Nat.pow_le_pow_right (by decide : 0 < 2) (by omega :
      cubeExponent hi + saving ≤ (lo-1)/128)).trans len
  have Y0 : 0 < Y := by dsimp [Y]; omega
  have Yr : 0 < (Y:ℝ) := by exact_mod_cast Y0
  have hH : 0 < H := (by positivity : 0 < (2:ℕ)^((lo-1)/128)).trans_le len
  have Hr : 0 < (H:ℝ) := by exact_mod_cast hH
  have hTs : (T:ℝ) * (2:ℝ)^saving ≤ H := by exact_mod_cast pow_lower
  have endpoint : (Q:ℝ)/H*(4*((Y:ℝ)-256)*T)/Y ≤
      LegendreP2.Elementary.up (4*Q) (2^saving) := by
    have hsave : 0 < (2:ℝ)^saving := by positivity
    have hb' : (T:ℝ)/(H:ℝ) ≤ 1/(2:ℝ)^saving := by
      apply (le_div_iff₀ hsave).mpr
      rw [div_mul_eq_mul_div]
      apply (div_le_iff₀ Hr).mpr
      simpa using hTs
    have hl : ((Y:ℝ)-256)/Y ≤ 1 := (div_le_one Yr).mpr (by linarith)
    have base := (mul_le_mul_of_nonneg_right hl (by positivity :
      0 ≤ 4*(Q:ℝ)*((T:ℝ)/H))).trans_eq (one_mul _)
    have more := mul_le_mul_of_nonneg_left hb'
      (by positivity : 0 ≤ 4*(Q:ℝ))
    have final := LegendreP2.FiniteTriangle.up_real (4*Q) (2^saving) (by positivity)
    push_cast at final
    calc
      _ = (((Y:ℝ)-256)/Y) * (4*(Q:ℝ)*((T:ℝ)/H)) := by ring
      _ ≤ 4*(Q:ℝ)*((T:ℝ)/H) := base
      _ ≤ 4*(Q:ℝ)/(2:ℝ)^saving := more.trans_eq (by ring)
      _ ≤ _ := final
  refine ⟨hT, ?_⟩
  have main := primeSquareWord_bound (T := T) (Q := Q) hb Y0
  have norm :
      (Q:ℝ) / H * (2 * H * squareSum ((2:ℝ)^bits) Y T + 4 * ((Y:ℝ)-256) * T) / Y =
        (2*(Q:ℝ)/Y)*squareSum ((2:ℝ)^bits) Y T + (Q:ℝ)/H*(4*((Y:ℝ)-256)*T)/Y := by
    field_simp [Hr.ne', Yr.ne']
  rw [norm, squareWords, Nat.cast_add]
  exact add_le_add main endpoint

theorem squareWords_sound {n lo hi bits Q : ℕ}
    (hn : 511 ≤ n) (hlo : 7040 ≤ lo) (hhi : hi ≤ lo+128) (hhi' : 384 ≤ hi) (hb : 4 ≤ bits)
    (row : InFiniteScore lo hi n) :
    let T := (2:ℕ)^cubeExponent hi
    let H := 2 * halfRadius n
    let Y := hi-128
    n^2+2*n < (T+1)^3 ∧
      (Q:ℝ) / H * (2 * H * squareSum ((2:ℝ)^bits) Y T + 4 * ((Y:ℝ)-256) * T) / Y ≤
        squareWords lo hi bits Q :=
  squareWords_sound_of_score hn (by omega) hhi hhi' hb row

end

end OppermannP2.HalfGreaves
