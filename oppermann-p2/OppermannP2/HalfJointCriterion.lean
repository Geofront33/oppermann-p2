import OppermannP2.HalfJointOddEndpoints
import LegendreP2.JointWeightedSquare

/-! The joint-weight criterion on the two translated half tents. -/

namespace OppermannP2.HalfJoint

open Finset
open SievePointwise (halfSupport mem_halfSupport squarefree_isP2_of_length)
open HalfGreaves (allowance_sum_short peakWeight peak_nonneg peak_le_two)
open LegendreP2.Greaves (score score_mono)
open LegendreP2.Joint (marked mark_nonneg squareWeight refund_of_prime squarefree_marks)
open LegendreP2.PrimeSquareDensity (allowance allowance_nonneg smallPrimes largeSquares)
open scoped Classical

noncomputable section

def squareSum (z J Y : ℝ) (T : ℕ) : ℝ :=
  ∑ p ∈ smallPrimes z T, squareWeight J Y (score p)/(p:ℝ)^2

def netMass (n a : ℕ) (z J Y : ℝ) : ℝ :=
  (3*Y-J)*(∑ m ∈ halfSupport n a z, peakWeight n a m) -
    ∑ m ∈ halfSupport n a z, peakWeight n a m*marked J Y m

def p2TentMass (n a : ℕ) (z : ℝ) : ℝ :=
  ∑ m ∈ (halfSupport n a z).filter IsP2, peakWeight n a m

/-- The exact allowance charged pointwise on the rough support. -/
def squareAllowance (n a T : ℕ) (z J Y : ℝ) : ℝ :=
  let S := halfSupport n a z
  ∑ m ∈ S, allowance S z T (fun p => 2*squareWeight J Y (score p)) (2*(3*Y-J)) m

private theorem squareAllowanceWeight_bounds {J Y : ℝ} (lam : 0 ≤ 3*Y-J) (p : ℕ) :
    0 ≤ 2*squareWeight J Y (score p) ∧
    2*squareWeight J Y (score p) ≤ 2*(3*Y-J) := by
  have up := max_le lam (min_le_left (3*Y-J) (2*Y-J+score p))
  have nn := le_max_left 0 (min (3*Y-J) (2*Y-J+score p))
  unfold squareWeight
  exact ⟨by linarith only [nn], by linarith only [up]⟩

private theorem squareAllowance_prime_scale (z J Y : ℝ) (T : ℕ) :
    (∑ p ∈ smallPrimes z T, 2*squareWeight J Y (score p)/(p:ℝ)^2) =
      2*squareSum z J Y T := by
  unfold squareSum
  rw [mul_sum]
  exact sum_congr rfl (fun _ _ => by ring)

theorem squareAllowance_le {n a T : ℕ} {z J Y : ℝ}
    (cube : n^2+2*n < (T+1)^3) (lam : 0 ≤ 3*Y-J)
    (inside : ∀ m ∈ halfSupport n a z, n^2 < m ∧ m < (n+1)^2) :
    squareAllowance n a T z J Y ≤
      2*(2*halfRadius n:ℕ)*squareSum z J Y T + 4*(3*Y-J)*T := by
  have bound := allowance_sum_short (H := 2*halfRadius n) cube (halfSupport n a z) inside
    (fun _ hm => ⟨(mem_halfSupport.mp hm).1.1, (mem_halfSupport.mp hm).1.2.le⟩)
    z (fun p => 2*squareWeight J Y (score p)) (mul_nonneg (by norm_num) lam)
    (fun p _ => squareAllowanceWeight_bounds lam p)
  rw [squareAllowance_prime_scale] at bound
  unfold squareAllowance
  linarith only [bound]

theorem squareAllowance_odd_le {n a T : ℕ} {z J Y : ℝ} (zGT : 2 < z)
    (cube : n^2+2*n < (T+1)^3) (even : Even T) (lam : 0 ≤ 3*Y-J)
    (inside : ∀ m ∈ halfSupport n a z, n^2 < m ∧ m < (n+1)^2) :
    squareAllowance n a T z J Y ≤
      (2*halfRadius n:ℕ)*squareSum z J Y T + 2*(3*Y-J)*T := by
  have bound := HalfGreaves.OddEndpoints.allowance_sum_short_odd_even_reciprocal
    (H := 2*halfRadius n) cube (halfSupport n a z) inside
    (fun _ hm => ⟨(mem_halfSupport.mp hm).1.1, (mem_halfSupport.mp hm).1.2.le⟩)
    zGT (fun _ hm => HalfGreaves.OddEndpoints.halfSupport_mod_two zGT hm) even
    (fun p => 2*squareWeight J Y (score p)) (mul_nonneg (by norm_num) lam)
    (fun p _ => squareAllowanceWeight_bounds lam p)
  rw [squareAllowance_prime_scale] at bound
  unfold squareAllowance
  linarith only [bound]

/-- The pointwise argument uses the exact allowance. Estimates for that
allowance can use the physical support of the row. -/
theorem net_le_allowance_add_p2_mass {n a T : ℕ} {z J Y : ℝ} (hn : 2 ≤ n) (hz : 0 < z)
    (hy : 0 ≤ Y) (lam : 0 ≤ 3*Y-J)
    (start : J-2*Y ≤ score z) (height : score (n^2+2*n:ℕ) ≤ J)
    (inside : ∀ m ∈ halfSupport n a z, n^2 < m ∧ m < (n+1)^2) :
    netMass n a z J Y ≤ squareAllowance n a T z J Y + (3*Y-J)*p2TentMass n a z := by
  let S := halfSupport n a z
  let w := fun p : ℕ => 2*squareWeight J Y (score p)
  let M := 2*(3*Y-J)
  have hM : 0 ≤ M := mul_nonneg (by norm_num) lam
  have weightBounds (p : ℕ) : 0 ≤ w p ∧ w p ≤ M := squareAllowanceWeight_bounds lam p
  have rough (m : ℕ) (hm : m ∈ S) (p : ℕ) (hp : p ∈ m.primeFactors) : J-2*Y ≤ score p :=
    start.trans (score_mono hz ((mem_halfSupport.mp hm).2 p
      (Nat.prime_of_mem_primeFactors hp) (Nat.dvd_of_mem_primeFactors hp)))
  have withoutP2 (m : ℕ) (hm : m ∈ S) (absent : ¬ IsP2 m) :
      (3*Y-J)*peakWeight n a m - peakWeight n a m*marked J Y m ≤ allowance S z T w M m := by
    have pm := Nat.zero_lt_of_lt (inside m hm).1
    have g₀ := peak_nonneg n a m
    have g₂ := peak_le_two n a m
    have nn (q : ℕ) (_ : q ∈ smallPrimes z T) : 0 ≤ if q^2 ∣ m then w q else 0 :=
      ite_nonneg (weightBounds q).1 le_rfl
    by_cases sf : Squarefree m
    · have m1 : 1 < m := (Nat.one_le_pow 2 n (by omega)).trans_lt (inside m hm).1
      have three : 3 ≤ m.primeFactorsList.length := by
        by_contra! missing
        exact absent (squarefree_isP2_of_length m1 sf (by omega))
      have up : m ≤ n^2+2*n := by nlinarith [(inside m hm).2]
      have upper : (m:ℝ) ≤ ((n^2+2*n:ℕ):ℝ) := by exact_mod_cast up
      have sh := (score_mono (by exact_mod_cast pm) upper).trans height
      have debit := mul_le_mul_of_nonneg_left (squarefree_marks sf hy three sh (rough m hm)) g₀
      have ann := allowance_nonneg S z T w hM (fun p _ => (weightBounds p).1) m
      linarith only [debit, ann]
    · rw [Nat.squarefree_iff_prime_squarefree] at sf
      push Not at sf
      obtain ⟨p, pr, dv⟩ := sf
      have sq : p^2 ∣ m := by simpa only [pow_two] using dv
      by_cases big : T < p
      · have inc : m ∈ largeSquares S T := mem_filter.mpr ⟨hm, p, big, sq⟩
        have paid : 0 ≤ marked J Y m := sum_nonneg (fun _ _ => mark_nonneg (rough m hm) _)
        have left := mul_nonneg g₀ paid
        have right := mul_le_mul_of_nonneg_left g₂ lam
        have rest := sum_nonneg nn
        unfold allowance
        rw [ite_eq_left inc]
        dsimp only [M]
        linarith only [left, right, rest]
      · have pf := pr.mem_primeFactors ((dvd_mul_right p p).trans dv) pm.ne'
        have hp : p ∈ smallPrimes z T := mem_filter.mpr ⟨mem_Icc.mpr ⟨pr.pos, by omega⟩, pr,
          (mem_halfSupport.mp hm).2 p pr (Nat.dvd_of_mem_primeFactors pf)⟩
        have one := single_le_sum nn hp
        rw [ite_eq_left sq] at one
        have paid := mul_le_mul_of_nonneg_left (refund_of_prime pf (rough m hm)) g₀
        have loss : (3*Y-J)*peakWeight n a m - peakWeight n a m*marked J Y m ≤ w p := by
          calc
            _ = peakWeight n a m*(3*Y-J-marked J Y m) := by ring
            _ ≤ peakWeight n a m*squareWeight J Y (score p) := paid
            _ ≤ w p := mul_le_mul_of_nonneg_right g₂
              (le_max_left 0 (min (3*Y-J) (2*Y-J+score p)))
        unfold allowance
        exact loss.trans (one.trans (le_add_of_nonneg_left (ite_nonneg hM le_rfl)))
  have point (m : ℕ) (hm : m ∈ S) :
      (3*Y-J)*peakWeight n a m - peakWeight n a m*marked J Y m ≤
        allowance S z T w M m + if IsP2 m then (3*Y-J)*peakWeight n a m else 0 := by
    by_cases h : IsP2 m
    · rw [if_pos h]
      have paid : 0 ≤ marked J Y m := sum_nonneg (fun _ _ => mark_nonneg (rough m hm) _)
      have loss := mul_nonneg (peak_nonneg n a m) paid
      have ann := allowance_nonneg S z T w hM (fun p _ => (weightBounds p).1) m
      linarith only [loss, ann]
    · simpa only [if_neg h, add_zero] using withoutP2 m hm h
  have total := sum_le_sum point
  have p2_sum : (∑ m ∈ S, if IsP2 m then (3*Y-J)*peakWeight n a m else 0) =
      (3*Y-J)*p2TentMass n a z := by
    unfold p2TentMass
    rw [← sum_filter,mul_sum]
  rw [sum_sub_distrib, ← mul_sum, sum_add_distrib, p2_sum] at total
  exact total

/-- After the repeated-factor allowance, the net sieve mass is bounded by
the actual tent mass of primes and products of two distinct primes. -/
theorem net_le_square_add_p2_mass {n a T : ℕ} {z J Y : ℝ} (hn : 2 ≤ n) (hz : 0 < z)
    (cube : n^2+2*n < (T+1)^3) (hy : 0 ≤ Y) (lam : 0 ≤ 3*Y-J)
    (start : J-2*Y ≤ score z) (height : score (n^2+2*n:ℕ) ≤ J)
    (inside : ∀ m ∈ halfSupport n a z, n^2 < m ∧ m < (n+1)^2) :
    netMass n a z J Y ≤
      2*(2*halfRadius n:ℕ)*squareSum z J Y T + 4*(3*Y-J)*T + (3*Y-J)*p2TentMass n a z :=
  (net_le_allowance_add_p2_mass hn hz hy lam start height inside).trans
    (add_le_add (squareAllowance_le cube lam inside) le_rfl)

/-- The net of a half tent gives a bound on the number of distinct P2 witnesses. -/
theorem net_le_square_add_p2_count {n a T : ℕ} {z J Y : ℝ} (hn : 2 ≤ n) (hz : 0 < z)
    (cube : n^2+2*n < (T+1)^3) (hy : 0 ≤ Y) (lam : 0 ≤ 3*Y-J)
    (start : J-2*Y ≤ score z) (height : score (n^2+2*n:ℕ) ≤ J)
    (inside : ∀ m ∈ halfSupport n a z, n^2 < m ∧ m < (n+1)^2) :
    netMass n a z J Y ≤ 2*(2*halfRadius n:ℕ)*squareSum z J Y T + 4*(3*Y-J)*T +
      2*(3*Y-J)*(((halfSupport n a z).filter IsP2).card:ℝ) := by
  have mass := net_le_square_add_p2_mass hn hz cube hy lam start height inside
  have count : p2TentMass n a z ≤ 2*(((halfSupport n a z).filter IsP2).card:ℝ) := by
    unfold p2TentMass
    calc
      _ ≤ ∑ _ ∈ (halfSupport n a z).filter IsP2, (2:ℝ) := sum_le_sum (fun m _ => peak_le_two n a m)
      _ = _ := by simp [sum_const,nsmul_eq_mul,mul_comm]
  have paid := mul_le_mul_of_nonneg_left count lam
  linarith only [mass,paid]

private theorem witness_of_net_allowance {n a T : ℕ} {z J Y : ℝ}
    (hn : 2 ≤ n) (hz : 0 < z) (hy : 0 ≤ Y) (lam : 0 ≤ 3*Y-J)
    (start : J-2*Y ≤ score z) (height : score (n^2+2*n:ℕ) ≤ J)
    (inside : ∀ m ∈ halfSupport n a z, n^2 < m ∧ m < (n+1)^2)
    (net : squareAllowance n a T z J Y < netMass n a z J Y) :
    ∃ m ∈ halfSupport n a z, IsP2 m := by
  have mass := net_le_allowance_add_p2_mass (T:=T) hn hz hy lam start height inside
  by_contra absent
  have empty : (halfSupport n a z).filter IsP2 = ∅ :=
    eq_empty_iff_forall_notMem.mpr fun m h => absent ⟨m,(mem_filter.mp h).1,(mem_filter.mp h).2⟩
  unfold p2TentMass at mass
  rw [empty,sum_empty,mul_zero,add_zero] at mass
  exact (not_le_of_gt net) mass

/-- Strict positive net after the square allowance yields a witness. -/
theorem witness_of_net {n a T : ℕ} {z J Y : ℝ} (hn : 2 ≤ n) (hz : 0 < z)
    (cube : n^2+2*n < (T+1)^3) (hy : 0 ≤ Y) (lam : 0 ≤ 3*Y-J)
    (start : J-2*Y ≤ score z) (height : score (n^2+2*n:ℕ) ≤ J)
    (inside : ∀ m ∈ halfSupport n a z, n^2 < m ∧ m < (n+1)^2)
    (net : 2*(2*halfRadius n:ℕ)*squareSum z J Y T + 4*(3*Y-J)*T < netMass n a z J Y) :
    ∃ m ∈ halfSupport n a z, IsP2 m :=
  witness_of_net_allowance hn hz hy lam start height inside
    ((squareAllowance_le cube lam inside).trans_lt net)

private theorem holdsAt_of_net_with_loss {n T : ℕ} {z J Y loss : ℝ}
    (hn : 2 ≤ n) (hz : 0 < z) (hy : 0 ≤ Y) (lam : 0 ≤ 3*Y-J)
    (start : J-2*Y ≤ score z) (height : score (n^2+2*n:ℕ) ≤ J)
    (bound : ∀ a, (∀ m ∈ halfSupport n a z, n^2 < m ∧ m < (n+1)^2) →
      squareAllowance n a T z J Y ≤ loss)
    (net : ∀ a, a = n^2 ∨ a = n*(n+1) → loss < netMass n a z J Y) : HoldsAt n := by
  have left (m : ℕ) (hm : m ∈ halfSupport n (n^2) z) :=
    lower_halfTent_support hn ((halfTent_pos_iff hn).mpr (mem_halfSupport.mp hm).1)
  have right (m : ℕ) (hm : m ∈ halfSupport n (n*(n+1)) z) :=
    upper_halfTent_support hn ((halfTent_pos_iff hn).mpr (mem_halfSupport.mp hm).1)
  have leftInside (m : ℕ) (hm : m ∈ halfSupport n (n^2) z) :
      n^2 < m ∧ m < (n+1)^2 :=
    ⟨(left m hm).1, (left m hm).2.trans (nested_endpoints n).2⟩
  have rightInside (m : ℕ) (hm : m ∈ halfSupport n (n*(n+1)) z) :
      n^2 < m ∧ m < (n+1)^2 :=
    ⟨lt_of_le_of_lt (nested_endpoints n).1 (right m hm).1, (right m hm).2⟩
  obtain ⟨l, hl, pl⟩ := witness_of_net_allowance hn hz hy lam start height leftInside
    ((bound _ leftInside).trans_lt (net _ (Or.inl rfl)))
  obtain ⟨r, hr, pr⟩ := witness_of_net_allowance hn hz hy lam start height rightInside
    ((bound _ rightInside).trans_lt (net _ (Or.inr rfl)))
  exact ⟨⟨l, (left l hl).1, (left l hl).2, pl⟩, ⟨r, (right r hr).1, (right r hr).2, pr⟩⟩

/-- The same joint row is sufficient at both translated half tents. -/
theorem holdsAt_of_net {n T : ℕ} {z J Y : ℝ} (hn : 2 ≤ n) (hz : 0 < z)
    (cube : n^2+2*n < (T+1)^3) (hy : 0 ≤ Y) (lam : 0 ≤ 3*Y-J)
    (start : J-2*Y ≤ score z) (height : score (n^2+2*n:ℕ) ≤ J)
    (net : ∀ a, a = n^2 ∨ a = n*(n+1) →
      2*(2*halfRadius n:ℕ)*squareSum z J Y T + 4*(3*Y-J)*T < netMass n a z J Y) : HoldsAt n :=
  holdsAt_of_net_with_loss hn hz hy lam start height
    (fun _ inside => squareAllowance_le cube lam inside) net

/-- Compare rounded components using any estimate of the exact square allowance. -/
theorem holdsAt_of_debits_with_loss {n T : ℕ} {z J Y normalization B D C loss : ℝ}
    (hn : 2 ≤ n) (hz : 0 < z)
    (hy : 0 ≤ Y) (lam : 0 ≤ 3*Y-J) (start : J-2*Y ≤ score z)
    (height : score (n^2+2*n:ℕ) ≤ J) (normal : 0 ≤ normalization)
    (bound : ∀ a, (∀ m ∈ halfSupport n a z, n^2 < m ∧ m < (n+1)^2) →
      squareAllowance n a T z J Y ≤ loss)
    (base : ∀ a, a = n^2 ∨ a = n*(n+1) → B ≤
      normalization*((3*Y-J)*(∑ m ∈ halfSupport n a z, peakWeight n a m)))
    (marks : ∀ a, a = n^2 ∨ a = n*(n+1) →
      normalization*(∑ m ∈ halfSupport n a z, peakWeight n a m*marked J Y m) ≤ D)
    (square : normalization*loss ≤ C)
    (positive : D+C < B) : HoldsAt n := by
  apply holdsAt_of_net_with_loss hn hz hy lam start height bound
  intro a ha
  apply lt_of_mul_lt_mul_left (a:=normalization) _ normal
  unfold netMass
  rw [mul_sub normalization]
  have positive' : C+D < B := by simpa only [add_comm] using positive
  exact lt_sub_iff_add_lt.mpr
    ((add_le_add square (marks a ha)).trans_lt (positive'.trans_le (base a ha)))

/-- Compare separately rounded base, mark and square bounds in a common
normalization, then transfer the margin to the actual half tents. -/
theorem holdsAt_of_debits {n T : ℕ} {z J Y normalization B D C : ℝ}
    (hn : 2 ≤ n) (hz : 0 < z) (cube : n^2+2*n < (T+1)^3)
    (hy : 0 ≤ Y) (lam : 0 ≤ 3*Y-J) (start : J-2*Y ≤ score z)
    (height : score (n^2+2*n:ℕ) ≤ J) (normal : 0 ≤ normalization)
    (base : ∀ a, a = n^2 ∨ a = n*(n+1) → B ≤
      normalization*((3*Y-J)*(∑ m ∈ halfSupport n a z, peakWeight n a m)))
    (marks : ∀ a, a = n^2 ∨ a = n*(n+1) →
      normalization*(∑ m ∈ halfSupport n a z, peakWeight n a m*marked J Y m) ≤ D)
    (square : normalization*(2*(2*halfRadius n:ℕ)*squareSum z J Y T+4*(3*Y-J)*T) ≤ C)
    (positive : D+C < B) : HoldsAt n :=
  holdsAt_of_debits_with_loss hn hz hy lam start height normal
    (fun _ inside => squareAllowance_le cube lam inside) base marks square positive

theorem p2_count_of_debits {n a T : ℕ} {z J Y normalization B D C reserve : ℝ}
    (hn : 2 ≤ n) (hz : 0 < z) (cube : n^2+2*n < (T+1)^3)
    (hy : 0 ≤ Y) (lam : 0 ≤ 3*Y-J) (start : J-2*Y ≤ score z)
    (height : score (n^2+2*n:ℕ) ≤ J) (normal : 0 ≤ normalization)
    (inside : ∀ m ∈ halfSupport n a z, n^2 < m ∧ m < (n+1)^2)
    (base : B ≤ normalization*((3*Y-J)*(∑ m ∈ halfSupport n a z, peakWeight n a m)))
    (marks : normalization*(∑ m ∈ halfSupport n a z, peakWeight n a m*marked J Y m) ≤ D)
    (square : normalization*(2*(2*halfRadius n:ℕ)*squareSum z J Y T+4*(3*Y-J)*T) ≤ C)
    (room : D+C+reserve ≤ B) :
    reserve ≤ normalization*(2*(3*Y-J)*(((halfSupport n a z).filter IsP2).card:ℝ)) := by
  have paid := mul_le_mul_of_nonneg_left
    (net_le_square_add_p2_count hn hz cube hy lam start height inside) normal
  unfold netMass at paid
  rw [mul_sub, mul_add normalization] at paid
  linarith only [base, marks, square, room, paid]

#print axioms holdsAt_of_net
#print axioms holdsAt_of_debits
#print axioms net_le_square_add_p2_count
#print axioms p2_count_of_debits

end

end OppermannP2.HalfJoint
