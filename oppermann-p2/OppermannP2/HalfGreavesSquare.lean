import OppermannP2.HalfGreaves
import OppermannP2.Finite
import LegendreP2.PrimeSquareDensity.Loss

/-! The prime-square allowance for the actual half-window Greaves weight.
The least-prime argument and the separation by cube-root cofactor are
adapted from LegendreP2's Apache-2.0 proofs. -/

namespace OppermannP2.HalfGreaves

open Finset SievePointwise
open LegendreP2.Greaves (charge deductions)
open LegendreP2.PrimeSquareDensity (allowance allowance_nonneg smallPrimes largeSquares large_card)
open scoped Classical

noncomputable section

/-- With `V=256`, the row's initial weight is `Y-256`. -/
def squareDebit (Y t : ℝ) := max 0 (min (Y - 256) (t - 256))

theorem squareDebit_bounds {Y t : ℝ} (hY : 256 ≤ Y) :
    0 ≤ squareDebit Y t ∧ squareDebit Y t ≤ Y - 256 :=
  ⟨le_max_left _ _, max_le (by linarith) (min_le_left _ _)⟩

private theorem refund_of_prime {m q : ℕ} {Y : ℝ} (hq : q ∈ m.primeFactors)
    (rough : ∀ p ∈ m.primeFactors, (256 : ℝ) ≤ LegendreP2.Greaves.score p) :
    Y - 256 - deductions 256 Y m ≤ squareDebit Y (LegendreP2.Greaves.score q) := by
  let P := m.primeFactors
  let a := P.min' ⟨q, hq⟩
  have ha : a ∈ P := min'_mem _ _
  have least (p : ℕ) (hp : p ∈ P) : a ≤ p := min'_le P p hp
  have prev : P.filter (· < a) = ∅ :=
    filter_eq_empty_iff.mpr fun p hp => (least p hp).not_gt
  let f := charge P (fun p => LegendreP2.Greaves.score p) 256 Y
  have paid : Y - LegendreP2.Greaves.score a ≤ f a := by
    unfold f charge
    by_cases below : LegendreP2.Greaves.score a < Y
    · rw [ite_eq_left below, prev, prod_empty, mul_one]
    · rw [ite_eq_right below]; linarith
  have earlier : LegendreP2.Greaves.score a ≤ LegendreP2.Greaves.score q :=
    LegendreP2.Greaves.score_mono (by exact_mod_cast (Nat.prime_of_mem_primeFactors ha).pos)
      (by exact_mod_cast least q hq)
  have f_nn (p : ℕ) (_ : p ∈ P) : 0 ≤ f p :=
    LegendreP2.Greaves.charge_nonneg rough p
  have sum : f a ≤ deductions 256 Y m := single_le_sum f_nn ha
  have nn : 0 ≤ deductions 256 Y m := sum_nonneg f_nn
  exact (le_min (by linarith) (by linarith)).trans (le_max_right _ _)

theorem peak_le_two (n a m : ℕ) : peakWeight n a m ≤ 2 := by
  unfold peakWeight halfTent
  have h : 0 ≤ |(m : ℝ) - (a + halfRadius n : ℕ)| / (halfRadius n : ℝ) := by positivity
  have hmax := max_le (by norm_num : (0 : ℝ) ≤ 1) (sub_le_self (1 : ℝ) h)
  linarith

/-- Only the leading reciprocal-square term needs to use the physical
support length. The two endpoint terms still total at most `2*M*T`. -/
theorem allowance_sum_short {n a H T : ℕ} (cube : n^2+2*n < (T+1)^3) (S : Finset ℕ)
    (inside : ∀ m ∈ S, n^2 < m ∧ m < (n+1)^2)
    (window : ∀ m ∈ S, a < m ∧ m ≤ a + H)
    (z : ℝ) (w : ℕ → ℝ) {M : ℝ}
    (hM : 0 ≤ M) (hw : ∀ p ∈ smallPrimes z T, 0 ≤ w p ∧ w p ≤ M) :
    ∑ m ∈ S, allowance S z T w M m ≤
      (H:ℝ) * (∑ p ∈ smallPrimes z T, w p / (p:ℝ)^2) + 2 * M * T := by
  let P := smallPrimes z T
  let L := largeSquares S T
  have fil : S.filter (· ∈ L) = L := by ext m; simp [L, largeSquares]
  have large : (∑ m ∈ S, if m ∈ L then M else 0) ≤ M * T := by
    rw [← sum_filter, fil, sum_const, nsmul_eq_mul, mul_comm]
    exact mul_le_mul_of_nonneg_left (by exact_mod_cast large_card cube S inside) hM
  have weights : ∑ p ∈ P, w p ≤ M * T := by
    have lim : P.card ≤ T := (card_le_card (filter_subset _ _)).trans_eq (by simp)
    calc
      _ ≤ ∑ _ ∈ P, M := sum_le_sum fun p hp => (hw p hp).2
      _ = M * P.card := by simp [mul_comm]
      _ ≤ _ := mul_le_mul_of_nonneg_left (by exact_mod_cast lim) hM
  have small : (∑ m ∈ S, ∑ p ∈ P, if p^2 ∣ m then w p else 0) ≤
      (H:ℝ) * (∑ p ∈ P, w p / (p:ℝ)^2) + M * T := by
    rw [sum_comm]
    calc
      _ ≤ ∑ p ∈ P, w p * ((H:ℝ) / (p:ℝ)^2 + 1) := by
        apply sum_le_sum
        intro p hp
        have pp : p.Prime := (mem_filter.mp hp).2.1
        rw [← sum_filter, sum_const, nsmul_eq_mul, mul_comm]
        apply mul_le_mul_of_nonneg_left _ (hw p hp).1
        simpa only [Nat.cast_pow] using
          OppermannP2.SieveSquareLoss.multiples_bound (pow_pos pp.pos 2) S window
      _ = (H:ℝ) * (∑ p ∈ P, w p / (p:ℝ)^2) + ∑ p ∈ P, w p := by
        rw [mul_sum, ← sum_add_distrib]
        exact sum_congr rfl fun p _ => by ring
      _ ≤ _ := add_le_add (le_refl _) weights
  unfold allowance
  rw [sum_add_distrib]
  change (∑ m ∈ S, if m ∈ L then M else 0) +
    (∑ m ∈ S, ∑ p ∈ P, if p^2 ∣ m then w p else 0) ≤ _
  dsimp only [P] at small
  linarith only [large, small]

def squareSum (z Y : ℝ) (T : ℕ) : ℝ :=
  ∑ p ∈ smallPrimes z T, squareDebit Y (LegendreP2.Greaves.score p) / (p:ℝ)^2

def netMass (n a : ℕ) (z Y : ℝ) : ℝ :=
  (Y - 256) * (∑ m ∈ halfSupport n a z, peakWeight n a m) -
    ∑ p ∈ markedPrimes n a z Y, fee n a p z Y

/-- The Greaves product-weight criterion with the sharper repeated-factor
allowance, evaluated on a translated half tent of radius `n/2`. -/
theorem witness_of_net {n a T : ℕ} {z Y : ℝ} (hn : 2 ≤ n) (hz : 0 < z)
    (cube : n^2+2*n < (T+1)^3) (hY : 256 ≤ Y)
    (start : (256 : ℝ) ≤ LegendreP2.Greaves.score z)
    (height : LegendreP2.Greaves.score (n^2+2*n : ℕ) ≤ 2 * Y + 256)
    (inside : ∀ m ∈ halfSupport n a z, n^2 < m ∧ m < (n+1)^2)
    (net : 2 * (2 * halfRadius n : ℕ) * squareSum z Y T + 4 * (Y - 256) * T <
      netMass n a z Y) :
    ∃ m ∈ halfSupport n a z, IsP2 m := by
  let S := halfSupport n a z
  let w := fun p : ℕ => 2 * squareDebit Y (LegendreP2.Greaves.score p)
  let M := 2 * (Y - 256)
  let P := smallPrimes z T
  have hM : 0 ≤ M := by dsimp [M]; linarith
  have ww (p : ℕ) : 0 ≤ w p ∧ w p ≤ M := by
    rcases squareDebit_bounds (t := LegendreP2.Greaves.score p) hY with ⟨hl, hu⟩
    dsimp only [w, M]
    constructor <;> linarith
  have rough (m : ℕ) (hm : m ∈ S) (p : ℕ) (hp : p ∈ m.primeFactors) :
      (256 : ℝ) ≤ LegendreP2.Greaves.score p :=
    start.trans (LegendreP2.Greaves.score_mono hz
      ((mem_halfSupport.mp hm).2 p (Nat.prime_of_mem_primeFactors hp) (Nat.dvd_of_mem_primeFactors hp)))
  by_contra he
  have point (m : ℕ) (hm : m ∈ S) :
      (Y - 256) * peakWeight n a m - peakWeight n a m * deductions 256 Y m ≤
        allowance S z T w M m := by
    have pm := Nat.zero_lt_of_lt (inside m hm).1
    have g₀ := peak_nonneg n a m
    have g₂ := peak_le_two n a m
    have nonneg : ∀ q ∈ P, (0 : ℝ) ≤ if q^2 ∣ m then w q else 0 :=
      fun q _ => ite_nonneg (ww q).1 le_rfl
    by_cases sf : Squarefree m
    · have m1 : 1 < m := (Nat.one_le_pow 2 n (by omega)).trans_lt (inside m hm).1
      have three : 3 ≤ m.primeFactorsList.length := by
        by_contra! hh
        exact he ⟨m, hm, squarefree_isP2_of_length m1 sf (by omega)⟩
      have up : m ≤ n^2+2*n := by nlinarith [(inside m hm).2]
      have sh := (LegendreP2.Greaves.score_mono (x := (m:ℝ)) (by exact_mod_cast pm)
        (by exact_mod_cast up)).trans height
      have hv : (2 * Y + 256 : ℝ) - 2 * Y = 256 := by ring
      have paid := LegendreP2.Greaves.squarefree_deductions sf (by linarith : 0 ≤ Y)
        three sh (by simpa only [hv] using rough m hm)
      rw [hv] at paid
      have pp := mul_le_mul_of_nonneg_right paid g₀
      have ann := allowance_nonneg S z T w hM (fun p _ => (ww p).1) m
      linarith only [pp, ann]
    · rw [Nat.squarefree_iff_prime_squarefree] at sf
      push Not at sf
      obtain ⟨p, pr, dv⟩ := sf
      have sq : p^2 ∣ m := by simpa only [pow_two] using dv
      by_cases big : T < p
      · have inc : m ∈ largeSquares S T := mem_filter.mpr ⟨hm, p, big, sq⟩
        have mk : 0 ≤ deductions 256 Y m := sum_nonneg fun q _ =>
          LegendreP2.Greaves.charge_nonneg (rough m hm) q
        have sg := mul_nonneg g₀ mk
        have bg := mul_le_mul_of_nonneg_left g₂ (sub_nonneg.mpr hY)
        have sn := sum_nonneg nonneg
        unfold allowance
        rw [ite_eq_left inc]
        change 0 ≤ ∑ p ∈ smallPrimes z T, if p^2 ∣ m then w p else 0 at sn
        dsimp only [M]
        linarith only [sg, bg, sn]
      · have pf := pr.mem_primeFactors ((dvd_mul_right p p).trans dv) pm.ne'
        have hp : p ∈ P := mem_filter.mpr ⟨mem_Icc.mpr ⟨pr.pos, by omega⟩, pr,
          (mem_halfSupport.mp hm).2 p pr (Nat.dvd_of_mem_primeFactors pf)⟩
        have one := single_le_sum nonneg hp
        rw [ite_eq_left sq] at one
        have g1 := mul_le_mul_of_nonneg_right (refund_of_prime (Y := Y) pf (rough m hm)) g₀
        have g2 := mul_le_mul_of_nonneg_left g₂
          (squareDebit_bounds (t := LegendreP2.Greaves.score p) hY).1
        have refund : (Y - 256) * peakWeight n a m -
            peakWeight n a m * deductions 256 Y m ≤ w p := by
          dsimp only [w]
          linarith only [g1, g2]
        exact refund.trans (one.trans (le_add_of_nonneg_left (ite_nonneg hM le_rfl)))
  have total := sum_le_sum point
  have upper := allowance_sum_short (H := 2 * halfRadius n) cube S inside
    (fun _ hm => ⟨(mem_halfSupport.mp hm).1.1, (mem_halfSupport.mp hm).1.2.le⟩)
    z w hM (fun p _ => ww p)
  have twice : (∑ p ∈ smallPrimes z T, w p / (p:ℝ)^2) = 2 * squareSum z Y T := by
    unfold squareSum
    rw [mul_sum]
    exact sum_congr rfl fun p _ => by dsimp [w]; ring
  rw [twice] at upper
  rw [sum_sub_distrib, ← mul_sum, sum_fee] at total
  dsimp only [S, M] at total upper
  unfold netMass at net
  linarith only [total, upper, net]

/-- The same physical allowance, checked separately at the two translations,
gives the two requested open-half witnesses. -/
theorem holds_of_net {n T : ℕ} {z Y : ℝ} (hn : 2 ≤ n) (hz : 0 < z)
    (cube : n^2+2*n < (T+1)^3) (hY : 256 ≤ Y)
    (start : (256 : ℝ) ≤ LegendreP2.Greaves.score z)
    (height : LegendreP2.Greaves.score (n^2+2*n : ℕ) ≤ 2 * Y + 256)
    (leftNet : 2 * (2 * halfRadius n : ℕ) * squareSum z Y T + 4 * (Y - 256) * T <
      netMass n (n^2) z Y)
    (rightNet : 2 * (2 * halfRadius n : ℕ) * squareSum z Y T + 4 * (Y - 256) * T <
      netMass n (n * (n+1)) z Y) : HoldsAt n := by
  have left (m : ℕ) (hm : m ∈ halfSupport n (n^2) z) :=
    lower_halfTent_support hn ((halfTent_pos_iff hn).mpr (mem_halfSupport.mp hm).1)
  have right (m : ℕ) (hm : m ∈ halfSupport n (n * (n+1)) z) :=
    upper_halfTent_support hn ((halfTent_pos_iff hn).mpr (mem_halfSupport.mp hm).1)
  obtain ⟨l, hl, pl⟩ := witness_of_net hn hz cube hY start height
    (fun m hm => ⟨(left m hm).1, (left m hm).2.trans (nested_endpoints n).2⟩) leftNet
  obtain ⟨r, hr, pr⟩ := witness_of_net hn hz cube hY start height
    (fun m hm => ⟨lt_of_le_of_lt (nested_endpoints n).1 (right m hm).1, (right m hm).2⟩) rightNet
  exact ⟨⟨l, (left l hl).1, (left l hl).2, pl⟩, ⟨r, (right r hr).1, (right r hr).2, pr⟩⟩

/-- Upper row score controls the true physical endpoint, which may be
one below a power of two. -/
theorem row_height {n lo hi : ℕ} (hn : 2 ≤ n) (hrow : InFiniteScore lo hi n) (hhi : 128 ≤ hi) :
    LegendreP2.Greaves.score (n^2+2*n : ℕ) ≤ 2 * ((hi-128 : ℕ) : ℝ) + 256 := by
  have hx : n^2+2*n ≤ (n+1)^2 := by nlinarith
  have xp := Nat.pow_le_pow_left hx 128
  have row := Nat.pow_le_pow_left hrow.2 2
  rw [← pow_mul, ← pow_mul, mul_comm 128 2, mul_comm hi 2] at row
  rw [← pow_mul] at xp
  have pos : 0 < n^2+2*n := by positivity
  have hs := (score_le_iff_pow_le (v := 2 * hi) pos).mpr (xp.trans row)
  push_cast [Nat.cast_sub hhi]
  push_cast at hs
  linarith

theorem score_pow_two (b : ℕ) : LegendreP2.Greaves.score ((2:ℝ)^b) = 128 * b := by
  simp [LegendreP2.Greaves.score, Real.logb_pow]

/-- A row is proved once the two translations admit the directed integer
base and mark words and the common square-loss word. -/
theorem row_of_words {n lo hi bits T Q B D C : ℕ}
    (hn : 2 ≤ n) (hrow : InFiniteScore lo hi n)
    (hhi : 384 ≤ hi) (bitsMin : 2 ≤ bits) (hQ : 0 < Q)
    (cube : n^2+2*n < (T+1)^3)
    (base : ∀ a ∈ ({n^2, n*(n+1)} : Finset ℕ), (B:ℝ) ≤
      (Q:ℝ) / (2 * halfRadius n : ℕ) *
        ∑ m ∈ halfSupport n a ((2:ℝ)^bits), peakWeight n a m)
    (marks : ∀ a ∈ ({n^2, n*(n+1)} : Finset ℕ),
      (Q:ℝ) / (2 * halfRadius n : ℕ) *
        (∑ p ∈ markedPrimes n a ((2:ℝ)^bits) (hi-128 : ℕ),
          fee n a p ((2:ℝ)^bits) (hi-128 : ℕ)) / (hi-128 : ℕ) ≤ D)
    (squares : (Q:ℝ) / (2 * halfRadius n : ℕ) *
      (2 * (2 * halfRadius n : ℕ) * squareSum ((2:ℝ)^bits) (hi-128 : ℕ) T +
        4 * (((hi-128 : ℕ) : ℝ) - 256) * T) / (hi-128 : ℕ) ≤ C)
    (margin : (0:ℤ) < ((B*(hi-128-256)/(hi-128) : ℕ):ℤ) - D - C) :
    HoldsAt n := by
  let Y := hi-128
  let H := 2 * halfRadius n
  let z := (2:ℝ)^bits
  have hY : 256 ≤ Y := by dsimp [Y]; omega
  have hYr : (256:ℝ) ≤ Y := by exact_mod_cast hY
  have hy : (0:ℝ) < Y := by linarith
  have hm : 0 ≤ (Q:ℝ) / H / Y := by positivity
  have start : (256:ℝ) ≤ LegendreP2.Greaves.score z := by
    rw [score_pow_two]
    exact_mod_cast (show 256 ≤ 128*bits by omega)
  have gross : ((B*(Y-256)/Y : ℕ):ℝ) ≤ (B:ℝ)*((Y:ℝ)-256)/Y := by
    apply (le_div_iff₀ hy).mpr
    have sy : ((Y-256 : ℕ) : ℝ) = (Y:ℝ)-256 := by rw [Nat.cast_sub hY, Nat.cast_ofNat]
    calc
      _ ≤ ((B*(Y-256) : ℕ) : ℝ) := by exact_mod_cast Nat.div_mul_le_self (B*(Y-256)) Y
      _ = _ := by rw [Nat.cast_mul, sy]
  have positive : (0:ℝ) < ((B*(Y-256)/Y : ℕ):ℝ) - D - C := by
    exact_mod_cast margin
  have net (a : ℕ) (ha : a ∈ ({n^2, n*(n+1)} : Finset ℕ)) :
      2 * H * squareSum z Y T + 4 * ((Y:ℝ)-256) * T < netMass n a z Y := by
    apply lt_of_mul_lt_mul_left (a := (Q:ℝ) / H / Y) _ hm
    have gb := (mul_le_mul_of_nonneg_right (base a ha) (sub_nonneg.mpr hYr))
    have gross' := gross.trans (div_le_div_of_nonneg_right gb hy.le)
    have md := marks a ha
    have gap :
        ((Q:ℝ) / H / Y) * (2 * H * squareSum z Y T + 4 * ((Y:ℝ)-256) * T) ≤ C := by
      convert squares using 1 <;> ring
    unfold netMass
    rw [mul_sub]
    convert lt_of_le_of_lt gap (show (C:ℝ) <
      (Q:ℝ) / H * (∑ m ∈ halfSupport n a z, peakWeight n a m) * ((Y:ℝ)-256) / Y -
      (Q:ℝ) / H * (∑ p ∈ markedPrimes n a z Y, fee n a p z Y) / Y by
        dsimp only [Y, H, z] at gross' md positive ⊢
        linarith only [gross', md, positive]) using 1 <;> ring
  exact holds_of_net hn (by dsimp [z]; positivity) cube hYr start
    (row_height hn hrow (by omega)) (net _ (by simp)) (net _ (by simp))

end

end OppermannP2.HalfGreaves
