import OppermannP2.Analytic.ScoreSieveLevels

/-! Both coordinates of a positive-mass score key are monotone on
the primes. Their sum is therefore an order-preserving integer code
on the actual keys, with no finite sorting or rank enumeration. -/

namespace OppermannP2.ScoreSieveKeyCode

open Finset Real EulerScoreLaw ScoreSieveFirstLayer TentTailCount
open Volume (sievePrimes sieveVolume mem_sievePrimes sieveVolume_pos)

noncomputable section

def code (terminal : ℕ → ℤ) (p : ℕ) : ℕ := (charge p+terminal p).toNat

private theorem code_cast {terminal : ℕ → ℤ} {p : ℕ} {w : ℝ}
    (mem : (terminal p,w) ∈ law p) :
    (code terminal p:ℤ) = charge p+terminal p := by
  have chargeNN : 0 ≤ charge p := Int.natCast_nonneg _
  exact Int.toNat_of_nonneg (add_nonneg chargeNN (law_entry mem).1)

private theorem left_ge_cutoff {p : ℕ} {z : ℝ} (prime : p.Prime) (below : (p:ℝ) < z) :
    sieveVolume z ≤ left p := by
  rw [← right_succ prime]
  by_cases hi : ((p+1:ℕ):ℝ) ≤ z
  · exact EulerVolumeUpper.volume_antitone hi
  have equal : sievePrimes z = sievePrimes ((p+1:ℕ):ℝ) := by
    ext q
    simp only [mem_sievePrimes, Nat.cast_lt]
    constructor
    · rintro ⟨qp,ql⟩
      exact ⟨qp,by exact_mod_cast ql.trans_le (le_of_not_ge hi)⟩
    · rintro ⟨qp,ql⟩
      have qP : (q:ℝ) ≤ p := by exact_mod_cast Nat.lt_succ_iff.mp ql
      exact ⟨qp,qP.trans_lt below⟩
  simp only [right,sieveVolume,equal,le_refl]

private theorem key_monotone {terminal : ℕ → ℤ} {p q : ℕ} {v w : ℝ} (pPrime : p.Prime)
    (order : p ≤ q) (pMem : (terminal p,v) ∈ law p) (qMem : (terminal q,w) ∈ law q)
    (vp : 0 < v) (wp : 0 < w) :
    charge p ≤ charge q ∧ terminal p ≤ terminal q := by
  refine ⟨charge_mono order, ?_⟩
  rcases order.lt_or_eq with h | rfl
  · exact terminal_order pPrime h pMem qMem vp wp
  · exact le_rfl

/-- The order and equality comparisons between actual keys are those
between their bounded integer codes. -/
theorem code_comparison {terminal : ℕ → ℤ} {p q : ℕ} {v w : ℝ}
    (pPrime : p.Prime) (qPrime : q.Prime)
    (pMem : (terminal p,v) ∈ law p) (qMem : (terminal q,w) ∈ law q)
    (vp : 0 < v) (wp : 0 < w) :
    (code terminal p = code terminal q ↔ charge p = charge q ∧ terminal p = terminal q) ∧
    (code terminal p < code terminal q ↔
      charge p < charge q ∨ charge p = charge q ∧ terminal p < terminal q) := by
  have pc := code_cast pMem
  have qc := code_cast qMem
  rcases le_total p q with pq | qp
  · obtain ⟨a,b⟩ := key_monotone pPrime pq pMem qMem vp wp
    omega
  · obtain ⟨a,b⟩ := key_monotone qPrime qp qMem pMem wp vp
    omega

theorem code_lt_padding_at_1000 {n : ℕ} (theta : LegendreP2.DyadicPrimeMass.Theta4)
    (height : 1000 ≤ logReference n) {terminal : ℕ → ℤ} {p : ℕ} {w : ℝ}
    (prime : p.Prime) (large : 3 ≤ p) (below : (p:ℝ) < cutoff n)
    (mem : (terminal p,w) ∈ law p) (pos : 0 < w) :
    code terminal p < ⌈1104 * logReference n⌉₊ := by
  let L := logReference n
  let V := sieveVolume (cutoff n)
  have lp : 0 < L := by linarith only [height]
  have vp : 0 < V := sieveVolume_pos _
  have vpLe := left_ge_cutoff prime below
  have vr : V ≤ right p := vpLe.trans (left_lt_right prime.pos).le
  have bBound : (charge p:ℝ) ≤ constant/delta/V := charge_le_euler_point large vp vr
  have cBound : (terminal p:ℝ) < scale/V := (terminal_upper prime.one_lt mem pos).trans_le
    (div_le_div_of_nonneg_left (by norm_num) vp vpLe)
  have total : (charge p:ℝ)+(terminal p:ℝ) < (4*constant/delta)/V := by
    have h := add_lt_add_of_le_of_lt bBound cBound
    unfold scale at h
    exact h.trans_eq (by ring)
  have lower := volume_lower_at_1000 theta height
  have compare : (4*constant/delta)/V ≤ 1104*L := by
    apply (div_le_iff₀ vp).mpr
    have k : (4*constant/delta:ℝ) ≤ (1104/(31/250))*(14/25) := by norm_num
    apply k.trans
    calc
      _ ≤ (1104/(31/250))*(V*((31/250)*L)) :=
        mul_le_mul_of_nonneg_left lower.le (by norm_num)
      _ = _ := by ring
  have coord : ((code terminal p:ℕ):ℝ) < 1104*L := by
    have eq := congrArg (fun k : ℤ => (k:ℝ)) (code_cast mem)
    push_cast at eq
    rw [eq]
    exact total.trans_le compare
  exact Nat.lt_ceil.mpr coord

theorem code_lt_padding {n : ℕ} (theta : LegendreP2.DyadicPrimeMass.Theta4)
    (height : 1430 ≤ logReference n) {terminal : ℕ → ℤ} {p : ℕ} {w : ℝ}
    (prime : p.Prime) (large : 3 ≤ p) (below : (p:ℝ) < cutoff n)
    (mem : (terminal p,w) ∈ law p) (pos : 0 < w) :
    code terminal p < ⌈1104 * logReference n⌉₊ :=
  code_lt_padding_at_1000 theta (by linarith only [height]) prime large below mem pos

def clamped (padding : ℕ) (x : ℤ) : ℕ := min (padding-1) x.toNat

/-- Remaining levels may be negative. A nonnegative requirement can use
the same comparison domain even when it exceeds the highest level. -/
theorem clamped_lt_iff {padding : ℕ} {required level : ℤ}
    (need : 0 ≤ required) (maxLevel : level ≤ (padding-1:ℕ)) :
    clamped padding required < clamped padding level ↔ required < level := by
  unfold clamped
  rw [min_eq_right (by omega : level.toNat ≤ padding-1)]
  omega

#print axioms code_comparison
#print axioms code_lt_padding
#print axioms clamped_lt_iff

end
end OppermannP2.ScoreSieveKeyCode
