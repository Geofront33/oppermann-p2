module

public import LegendreP2.FiniteReadout
public import LegendreP2.MarkBuckets

@[expose] public section

namespace LegendreP2.FiniteSieve
open Finset FiniteTriangle Cutpoints

def cap (t : Table) (s : ℕ) := (t.pos s).toNat

/-- Upper bound on one truncated Richert charge from a lower logarithmic
score. It applies to all p above the lower edge, including p beyond y. -/
theorem unitCharge_le {Y k p : ℕ} (hY : 0<Y) (hk : k≤Y) (hp : edge k ≤ (p:ℝ)) :
    Richert.unitCharge (edge Y) p ≤ (Y-k:ℕ)/ (Y:ℝ) := by
  have yr : 0<(Y:ℝ) := by exact_mod_cast hY
  have logE (j : ℕ) : Real.log (edge j) = (j:ℝ)/128*Real.log 2 := Real.log_rpow (by norm_num) _
  have lr : 0<Real.log 2 := Real.log_pos (by norm_num)
  have yl : 0 < Real.log (edge Y) := by rw [logE]; positivity
  have hl := Real.log_le_log (by unfold edge; positivity : 0<edge k) hp
  rw [Richert.unitCharge, max_le_iff, Nat.cast_sub hk]
  constructor
  · exact div_nonneg (sub_nonneg.mpr (by exact_mod_cast hk)) yr.le
  · have r : (k:ℝ)/Y ≤ Real.log p/Real.log (edge Y) := by
      apply (div_le_div_iff₀ yr yl).mpr
      rw [logE]; rw [logE] at hl
      calc
        _ = ((k:ℝ)/128*Real.log 2)*Y := by ring
        _ ≤ _ := mul_le_mul_of_nonneg_right hl yr.le
    rw [sub_div,div_self yr.ne']
    linarith

private theorem roughMultiples_nonneg (n z p : ℕ) : 0 ≤ roughMultiples n z p := by
  unfold roughMultiples
  apply Finset.sum_nonneg
  intro m _
  split_ifs
  · exact div_nonneg (mul_nonneg (by norm_num) (le_max_left ..)) (radius_pos n).le
  · rfl

/-- Scaled charge before dividing by p. Its multiplier is the *true*
normalized weight at the prime modulus, so summing charge/p recovers the mark. -/
noncomputable def primeCharge (Q n z Y p : ℕ) : ℝ :=
  Richert.unitCharge (edge Y) p * ((Q:ℝ)/H n*roughMultiples n z p*(p:ℝ))

theorem charge_le {Q n top z Y p s k : ℕ} {t : Table} (old : Sound Q n top z.primesBelow t)
    (prime : p.Prime) (hz : z≤p) (smax : s≤top) (score : p^128≤2^s)
    (hY : 0<Y) (hk : k≤Y) (hl : edge k≤(p:ℝ)) :
    primeCharge Q n z Y p ≤ (cap t s:ℝ)*(Y-k:ℕ)/(Y:ℝ) := by
  have hr : (0:ℝ)<p := by exact_mod_cast prime.pos
  have h0 := prime_readout old prime hz smax score
  rw [le_div_iff₀ hr] at h0
  have hpos : (0:ℝ)≤(Q:ℝ)/H n*roughMultiples n z p*(p:ℝ) :=
    mul_nonneg (mul_nonneg (div_nonneg (Nat.cast_nonneg _) (by unfold H; positivity))
      (roughMultiples_nonneg ..)) hr.le
  have cap' : (t.pos s:ℝ) ≤ (cap t s:ℝ) := by exact_mod_cast Int.self_le_toNat _
  unfold primeCharge
  calc
    _ ≤ ((Y-k:ℕ)/(Y:ℝ))*(cap t s:ℝ) := mul_le_mul (unitCharge_le hY hk hl)
      (h0.trans cap') hpos (by positivity)
    _ = _ := by ring

def directCost (t : Table) (Y p s k : ℕ) := Elementary.up (cap t s*(Y-k)) (Y*p)
def bucketCost (t : Table) (Y k : ℕ) := Elementary.up (cap t (k+1)*(Y-k)) Y

theorem directCost_sound {Q n top z Y p s k : ℕ} {t : Table} (old : Sound Q n top z.primesBelow t)
    (prime : p.Prime) (hz : z≤p) (smax : s≤top) (score : p^128≤2^s)
    (hY : 0<Y) (hk : k≤Y) (hl : edge k≤(p:ℝ)) :
    primeCharge Q n z Y p/p ≤ directCost t Y p s k := by
  have h := div_le_div_of_nonneg_right (charge_le old prime hz smax score hY hk hl) (Nat.cast_nonneg p)
  refine h.trans ?_
  have b := up_real (cap t s*(Y-k)) (Y*p) (Nat.mul_pos hY prime.pos)
  push_cast only [Nat.cast_mul] at b
  rw [div_div]; exact b

theorem bucket_charge {Q n top z K : ℕ} {t : Table} (old : Sound Q n top z.primesBelow t)
    (hz : z≤2^22) (hs : 2816+K≤top) {k p : ℕ} (hk : k<K)
    (hp : p∈MarkBuckets.bucket (2816+k) (2816+(k+1))) :
    primeCharge Q n z (2816+K) p ≤ bucketCost t (2816+K) (2816+k) := by
  rcases Finset.mem_filter.mp hp with ⟨_,prime,lo,hi⟩
  have e : edge (2816:ℕ) = (2:ℝ)^22 := by
    norm_num [edge, show (2816:ℝ)/128=(22:ℕ) by norm_num,Real.rpow_natCast]
  have el : edge (2816:ℕ) ≤ edge (2816+k:ℕ) :=
    Real.rpow_le_rpow_of_exponent_le (by norm_num) (div_le_div_of_nonneg_right
      (by exact_mod_cast Nat.le_add_right 2816 k) (by norm_num))
  rw [e] at el
  have lower : z≤p := hz.trans (by exact_mod_cast el.trans lo)
  have h := charge_le old prime lower (show 2816+(k+1) ≤ top by omega)
    ((scored_iff p _).mpr hi.le) (by omega : 0<2816+K) (show 2816+k≤2816+K by omega) lo
  refine h.trans ?_
  have b := up_real (cap t (2816+k+1) * (2816+K-(2816+k))) (2816+K) (by omega)
  push_cast only [Nat.cast_mul] at b
  exact b

theorem largeCharges_sound {Q n top z K : ℕ} {t : Table} {C : ℝ}
    (hd : Dusart56 C) (old : Sound Q n top z.primesBelow t)
    (hz : z ≤ 2^22) (hs : 2816+K≤top) :
    (∑ k ∈ range K, ∑ p ∈ MarkBuckets.bucket (2816+k) (2816+(k+1)),
        primeCharge Q n z (2816+K) p/p) ≤
      MarkBuckets.total K (fun k => bucketCost t (2816+K) (2816+k)) := by
  apply MarkBuckets.total_sound hd _ _ (fun _ p => primeCharge Q n z (2816+K) p)
  intro k hk p hp
  exact bucket_charge old hz hs hk hp

end LegendreP2.FiniteSieve
