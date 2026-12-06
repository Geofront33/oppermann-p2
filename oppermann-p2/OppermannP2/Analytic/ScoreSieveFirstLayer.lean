import OppermannP2.Analytic.EulerScoreLaw
import OppermannP2.Analytic.ScoreSieveFailureLayers
import Mathlib.Data.Finset.Sort

/-! Clipped Euler-product lengths telescope over the first failure layer. -/

namespace OppermannP2.ScoreSieveFirstLayer

open Finset EulerScoreLaw ScoreSieveAverage
open Volume (sievePrimes sieveVolume mem_sievePrimes sieveVolume_pos)

noncomputable section

/-- The selected primes are precisely the odd primes below the cutoff, in descending order. -/
structure PrimeList (z : ℝ) (ps : List ℕ) : Prop where
  descending : ps.Pairwise (· > ·)
  complete : ∀ p : ℕ, p ∈ ps ↔ p.Prime ∧ 3 ≤ p ∧ (p:ℝ) < z

def primesBelow (z : ℝ) : List ℕ :=
  ((sievePrimes z).filter fun p => 3 ≤ p).sort (· ≥ ·)

theorem primesBelow_spec (z : ℝ) : PrimeList z (primesBelow z) := by
  refine ⟨(sortedGT_sort _).pairwise,fun p => ?_⟩
  simp only [primesBelow, mem_sort, mem_filter, mem_sievePrimes]
  tauto

theorem PrimeList.headSpec {z : ℝ} {p : ℕ} {ps : List ℕ} (h : PrimeList z (p::ps)) :
    p.Prime ∧ 3 ≤ p ∧ (p:ℝ) < z :=
  (h.complete p).mp List.mem_cons_self

theorem PrimeList.rest {z : ℝ} {p : ℕ} {ps : List ℕ} (h : PrimeList z (p::ps)) : PrimeList p ps := by
  obtain ⟨before,ordered⟩ := List.pairwise_cons.mp h.descending
  refine ⟨ordered,fun q => ?_⟩
  constructor
  · intro mem
    obtain ⟨prime,small,_⟩ := (h.complete q).mp (List.mem_cons_of_mem p mem)
    exact ⟨prime,small,by exact_mod_cast before q mem⟩
  · rintro ⟨prime,small,order⟩
    have mem := (h.complete q).mpr ⟨prime,small,order.trans h.headSpec.2.2⟩
    rcases List.mem_cons.mp mem with eq | found
    · subst q
      exact False.elim (lt_irrefl _ order)
    · exact found

theorem PrimeList.nodup {z : ℝ} {ps : List ℕ} (h : PrimeList z ps) : ps.Nodup :=
  h.descending.sortedGT.nodup

theorem PrimeList.normalized {z : ℝ} {ps : List ℕ} (h : PrimeList z ps) : NormalizedOn law ps :=
  EulerScoreLaw.normalized fun p hp => ((h.complete p).mp hp).2.1

private theorem volume_three : sieveVolume 3 = 1/2 := by
  have set : sievePrimes 3 = {2} := by
    ext p
    simp only [mem_sievePrimes, mem_singleton]
    constructor
    · rintro ⟨prime,before⟩
      have lo := prime.two_le
      have hi : p < 3 := by exact_mod_cast before
      omega
    · rintro rfl
      exact ⟨Nat.prime_two,by norm_num⟩
  norm_num [sieveVolume, LegendreP2.BlockSieve.V, set]

theorem PrimeList.nil_volume {z : ℝ} (hz : 3 ≤ z) (h : PrimeList z []) : sieveVolume z = sieveVolume 3 := by
  have eq : sievePrimes z = sievePrimes 3 := by
    ext p
    simp only [mem_sievePrimes]
    constructor
    · rintro ⟨prime,pz⟩
      refine ⟨prime,?_⟩
      by_contra! large
      exact List.not_mem_nil ((h.complete p).mpr ⟨prime,by exact_mod_cast large,pz⟩)
    · rintro ⟨prime,before⟩
      exact ⟨prime,before.trans_le hz⟩
  simp only [sieveVolume,eq]

theorem PrimeList.head_volume {z : ℝ} {p : ℕ} {ps : List ℕ} (h : PrimeList z (p::ps)) :
    sieveVolume z = left p := by
  have same : sievePrimes z = sievePrimes ((p+1:ℕ):ℝ) := by
    ext q
    simp only [mem_sievePrimes]
    constructor
    · rintro ⟨prime,before⟩
      refine ⟨prime,?_⟩
      have qle : q ≤ p := by
        by_contra! greater
        have large : 3 ≤ q := h.headSpec.2.1.trans greater.le
        have mem := (h.complete q).mpr ⟨prime,large,before⟩
        rcases List.mem_cons.mp mem with eq | tail
        · exact (ne_of_gt greater) eq
        · exact (asymm greater) ((List.pairwise_cons.mp h.descending).1 q tail)
      exact_mod_cast Nat.lt_succ_iff.mpr qle
    · rintro ⟨prime,before⟩
      have qle : q ≤ p := Nat.lt_succ_iff.mp (by exact_mod_cast before)
      exact ⟨prime,(show (q:ℝ)≤p by exact_mod_cast qle).trans_lt h.headSpec.2.2⟩
  calc
    sieveVolume z = right (p+1) := by simp only [right,sieveVolume,same]
    _ = left p := right_succ h.headSpec.1

def weight (p : ℕ) : ℝ := (p:ℝ)⁻¹

/-- The factor one half restores the prime 2 that the odd list omits. -/
theorem density_eq_volume {ps : List ℕ} {z : ℝ} (hz : 3 ≤ z) (h : PrimeList z ps) :
    (1/2:ℝ) * density weight ps = sieveVolume z := by
  induction ps generalizing z with
  | nil => rw [h.nil_volume hz,volume_three]; simp [density]
  | cons p ps ih =>
    have hp : (3:ℝ) ≤ p := by exact_mod_cast h.headSpec.2.1
    have tail := ih hp h.rest
    calc
      _ = ((1/2:ℝ)*density weight ps)*(1-weight p) := by simp only [density,List.map_cons,List.prod_cons]; ring
      _ = left p := by rw [tail]; rfl
      _ = _ := h.head_volume.symm

def clippedLength (threshold : ℝ) (p : ℕ) : ℝ :=
  min (right p) threshold - min (left p) threshold

theorem clippedLength_nonneg {p : ℕ} (hp : 0 < p) (threshold : ℝ) : 0 ≤ clippedLength threshold p :=
  sub_nonneg.mpr (min_le_min_right _ (left_lt_right hp).le)

private theorem clip_eq {lo hi : ℝ} (order : lo ≤ hi) (c : ℝ) :
    max lo (min hi c)-lo = min hi c-min lo c := by
  rcases le_total c lo with before | beyond
  · rw [min_eq_right (before.trans order),max_eq_left before,min_eq_right before]
    simp only [sub_self]
  · have lower : lo ≤ min hi c := le_min order beyond
    rw [max_eq_right lower,min_eq_left beyond]

theorem clipped_sum {ps : List ℕ} {z : ℝ} (hz : 3 ≤ z) (h : PrimeList z ps) (threshold : ℝ) :
    (ps.map (clippedLength threshold)).sum = min (sieveVolume 3) threshold - min (sieveVolume z) threshold := by
  induction ps generalizing z with
  | nil => rw [h.nil_volume hz]; simp
  | cons p ps ih =>
    have hp : (3:ℝ) ≤ p := by exact_mod_cast h.headSpec.2.1
    simp only [List.map_cons,List.sum_cons,ih hp h.rest,clippedLength,h.head_volume,right]
    ring

theorem failure_measure_eq_clipped {p cap : ℕ} (hp : 1 < p) (positive : 0 < cap) :
    (right p-left p)*(1-passProbability law cap true p) = clippedLength (scale/(cap:ℝ)) p := by
  rw [EulerScoreLaw.failure_measure hp positive,clip_eq (left_lt_right (by omega)).le]
  rfl

theorem pass_measure_eq_clipped_compl {p cap : ℕ} (hp : 1 < p) (positive : 0 < cap) :
    (right p-left p)*passProbability law cap true p =
      (right p-min (right p) (scale/(cap:ℝ)))-(left p-min (left p) (scale/(cap:ℝ))) := by
  calc
    _ = (right p-left p) - (right p-left p)*(1-passProbability law cap true p) := by ring
    _ = _ := by rw [failure_measure_eq_clipped hp positive]; unfold clippedLength; ring

theorem failure_measures_sum {ps : List ℕ} {z : ℝ} (hz : 3 ≤ z) (h : PrimeList z ps)
    {cap : ℕ} (positive : 0 < cap) :
    (ps.map fun p => (right p-left p)*(1-passProbability law cap true p)).sum =
      min (1/2:ℝ) (scale/(cap:ℝ))-min (sieveVolume z) (scale/(cap:ℝ)) := by
  rw [←volume_three,←clipped_sum hz h]
  apply congrArg List.sum
  apply List.map_congr_left
  intro p mem
  exact failure_measure_eq_clipped (by have := ((h.complete p).mp mem).2.1; omega) positive

theorem first_layer_sum {ps : List ℕ} {z : ℝ} (h : PrimeList z ps) {cap : ℕ} (positive : 0 < cap) :
    (1/2:ℝ)*failureLayer law charge weight cap true ps 0 =
      (ps.map (clippedLength (scale/(cap:ℝ)))).sum := by
  induction ps generalizing z with
  | nil => simp [failureLayer]
  | cons p ps ih =>
    have hp : (3:ℝ) ≤ p := by exact_mod_cast h.headSpec.2.1
    have hlarge : 1 < p := by have := h.headSpec.2.1; omega
    have d := density_eq_volume hp h.rest
    have uniform := failure_measure_eq_clipped hlarge positive
    simp only [failureLayer,List.map_cons,List.sum_cons]
    rw [mul_add,ih h.rest,←uniform,interval_length]
    unfold weight
    rw [div_eq_mul_inv,←show (1/2:ℝ)*density (fun p : ℕ => (p:ℝ)⁻¹) ps = right p from d]
    ring

theorem first_layer_exact {ps : List ℕ} {z : ℝ} (hz : 3 ≤ z) (h : PrimeList z ps)
    {cap : ℕ} (positive : 0 < cap) :
    (1/2:ℝ)*failureLayer law charge weight cap true ps 0 =
      min (1/2:ℝ) (scale/(cap:ℝ))-min (sieveVolume z) (scale/(cap:ℝ)) := by
  rw [first_layer_sum h positive,clipped_sum hz h,volume_three]

theorem first_layer_clip_bound {ps : List ℕ} {z : ℝ} (hz : 3 ≤ z) (h : PrimeList z ps)
    {cap : ℕ} (positive : 0 < cap) :
    (1/2:ℝ)*failureLayer law charge weight cap true ps 0 ≤
      max 0 (scale/(cap:ℝ)-sieveVolume z) := by
  rw [first_layer_exact hz h positive]
  let t := scale/(cap:ℝ)
  change min (1/2:ℝ) t - min (sieveVolume z) t ≤ max 0 (t-sieveVolume z)
  rcases le_total t (sieveVolume z) with before | beyond
  · rw [min_eq_right before,max_eq_left (sub_nonpos.mpr before)]
    exact sub_nonpos.mpr (min_le_right _ _)
  · rw [min_eq_left beyond,max_eq_right (sub_nonneg.mpr beyond)]
    exact sub_le_sub_right (min_le_right _ _) _

def scoreParam (z : ℝ) (cap : ℕ) : ℝ := ((cap:ℝ)*delta)*sieveVolume z/constant

theorem normalized_first_layer {ps : List ℕ} {z : ℝ} (hz : 3 ≤ z) (h : PrimeList z ps)
    {cap : ℕ} (positive : 0 < cap) :
    failureLayer law charge weight cap true ps 0 / density weight ps ≤ max 0 (3/scoreParam z cap-1) := by
  have v := sieveVolume_pos z
  have d := density_eq_volume hz h
  have dpos : 0 < density weight ps := by linarith only [v,d]
  have scaled := div_le_div_of_nonneg_right (first_layer_clip_bound hz h positive) v.le
  have leftEq : ((1/2:ℝ)*failureLayer law charge weight cap true ps 0)/sieveVolume z =
      failureLayer law charge weight cap true ps 0 / density weight ps := by
    rw [←d]
    field_simp
  have rightEq : max 0 (scale/(cap:ℝ)-sieveVolume z)/sieveVolume z = max 0 (3/scoreParam z cap-1) := by
    rw [←max_div_div_right v.le,zero_div,sub_div,div_self v.ne']
    congr 2
    unfold scoreParam scale
    have cp : (0:ℝ)<cap := by exact_mod_cast positive
    field_simp
  rwa [leftEq,rightEq] at scaled

#print axioms clipped_sum
#print axioms density_eq_volume
#print axioms first_layer_exact
#print axioms normalized_first_layer

end
end OppermannP2.ScoreSieveFirstLayer
