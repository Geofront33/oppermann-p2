import OppermannP2.HalfJointCriterion
import OppermannP2.HalfGreavesMarks
import LegendreP2.BuchstabTwoCutSums
import Batteries.Tactic.OpenPrivate

/-! Price the joint marks through the same prime-score bins on a half tent. -/

namespace OppermannP2.HalfJoint

open Finset LegendreP2
open SievePointwise (halfSupport mem_halfSupport)
open HalfGreaves (peakWeight weightedMultiples)
open Greaves (score charge)
open Joint (marked mark)
open Cutpoints (edge)
open LegendreP2.DyadicPrimeMass (Theta4)
open ExplicitPrimeEstimates (ThetaRoot)
open FiniteSieve (smallScore smallSet)
open BuchstabTwoCut (smallFee highFee smallFee_actual highFee_eq score_lt_edge)
open private bucket_mem from LegendreP2.BuchstabTwoCutSums
open private lt_edge from LegendreP2.JointWindow

noncomputable section

private theorem score_buckets_of_prefix (prefixError : HalfGreaves.MarkPrefixBound)
    (base : ℕ) (hb : base ≤ 22) (K : ℕ) (F : ℕ → ℕ) :
    (∑ p ∈ (Nat.primesBelow ⌈edge (2816+K:ℕ)⌉₊).filter (2^base ≤ ·),
      (F (smallScore p):ℝ)/p) ≤ smallFee F (FiniteSieve.SimdReciprocal.bins base) + (highFee K F:ℝ) := by
  let S := (Nat.primesBelow ⌈edge (2816+K:ℕ)⌉₊).filter (2^base ≤ ·)
  let T := MarkBuckets.bucket 2816 (2816+K)
  have E : edge (2816:ℕ) = (2:ℝ)^22 := by
    norm_num [edge, show (2816:ℝ)/128=(22:ℕ) by norm_num,Real.rpow_natCast]
  have lo : edge 2816 ≤ edge (2816+K:ℕ) :=
    Real.rpow_le_rpow_of_exponent_le (by norm_num) (div_le_div_of_nonneg_right
      (by exact_mod_cast Nat.le_add_right 2816 K) (by norm_num))
  have un : S=smallSet (2^base) ∪ T := by
    ext p
    simp only [S,T,smallSet,Finset.mem_filter,Nat.mem_primesBelow,Nat.lt_ceil,Finset.mem_union,bucket_mem,E]
    by_cases hp : p<2^22
    · have hr : (p:ℝ)<(2:ℝ)^22 := by exact_mod_cast hp
      have hlt := hr.trans_le (E ▸ lo)
      simp only [hp,hr.not_ge,hlt]; tauto
    · have hr : (2:ℝ)^22 ≤ p := by exact_mod_cast le_of_not_gt hp
      have hzp : 2^base ≤ p := (Nat.pow_le_pow_right (by decide : 0<2) hb).trans (le_of_not_gt hp)
      simp only [hp,hr,hzp]; tauto
  have dis : Disjoint (smallSet (2^base)) T := by
    apply Finset.disjoint_left.mpr
    intro p hp hT
    have h₁ := (Nat.mem_primesBelow.mp (Finset.mem_filter.mp hp).1).1
    have h₂ := ((bucket_mem ..).mp hT).2.1
    rw [E] at h₂
    exact (not_le_of_gt h₁) (by exact_mod_cast h₂)
  change (∑ p∈S,_) ≤ _
  rw [un,Finset.sum_union dis,highFee_eq]
  apply add_le_add (smallFee_actual F base)
  let idx (p : ℕ) := smallScore p-2816
  have scoremem {p a b : ℕ} : p∈MarkBuckets.bucket a b ↔ p.Prime ∧ a ≤ smallScore p ∧ smallScore p<b := by
    rw [bucket_mem]
    constructor
    · rintro ⟨pr,low,high⟩
      exact ⟨pr,le_of_not_gt (mt (score_lt_edge pr).mp low.not_gt),(score_lt_edge pr).mpr high⟩
    · rintro ⟨pr,low,high⟩
      exact ⟨pr,le_of_not_gt (mt (score_lt_edge pr).mpr low.not_gt),(score_lt_edge pr).mp high⟩
  have cover : ∀ p∈T,idx p∈range K := by
    intro p hp
    obtain ⟨_,hl,hu⟩ := scoremem.mp hp
    simp only [idx,Finset.mem_range]; omega
  have fiber (k : ℕ) (hk : k∈range K) : T.filter (fun p=>idx p=k) =
      MarkBuckets.bucket (2816+k) (2816+(k+1)) := by
    ext p
    simp only [T,mem_filter,scoremem,idx]
    have bound := mem_range.mp hk
    constructor
    · rintro ⟨⟨pr,lo,hi⟩,eq⟩; exact ⟨pr,by omega,by omega⟩
    · rintro ⟨pr,lo,hi⟩; exact ⟨⟨pr,by omega,by omega⟩,by omega⟩
  rw [←Finset.sum_fiberwise_of_maps_to cover (fun p=>(F (smallScore p):ℝ)/p)]
  simp_rw [Finset.sum_congr rfl (fun k hk => congrArg (fun a:Finset ℕ=> ∑ p∈a,(F (smallScore p):ℝ)/p) (fiber k hk))]
  apply HalfGreaves.marked_suffix_of_prefix prefixError K _ (fun _ p=>(F (smallScore p):ℝ))
  intro k _ p hp
  obtain ⟨_,lo,hi⟩ := scoremem.mp hp
  rw [show smallScore p=2816+k by omega]

def localFee (n a p z : ℕ) (J Y : ℝ) : ℝ :=
  weightedMultiples n a p z (fun m => mark m.primeFactors (fun q => score q) J Y p)

theorem sum_localFee (n a z : ℕ) (J Y : ℝ) (inside : ∀ m ∈ halfSupport n a z, 0 < m) :
    (∑ m ∈ halfSupport n a z, peakWeight n a m*marked J Y m) =
      ∑ p ∈ (Nat.primesBelow ⌈edge Y⌉₊).filter (z ≤ ·), localFee n a p z J Y := by
  classical
  unfold localFee weightedMultiples
  rw [sum_comm]
  apply sum_congr rfl
  intro m hm
  have nz := (inside m hm).ne'
  have rough := (mem_halfSupport.mp hm).2
  let P := (Nat.primesBelow ⌈edge Y⌉₊).filter (z ≤ ·)
  have cut : m.primeFactors.filter (fun p : ℕ => score p<Y) = P.filter (·∣m) := by
    ext p
    simp only [P,mem_filter,Nat.mem_primesBelow,Nat.lt_ceil,Nat.mem_primeFactors]
    constructor
    · rintro ⟨⟨pp,hp,_⟩,lt⟩
      exact ⟨⟨⟨(lt_edge pp _).mp lt,pp⟩,Nat.cast_le.mp (rough p pp hp)⟩,hp⟩
    · rintro ⟨⟨⟨lt,pp⟩,_⟩,hp⟩
      exact ⟨⟨pp,hp,nz⟩,(lt_edge pp _).mpr lt⟩
  rw [marked,mul_sum]
  calc
    _ = ∑ p ∈ m.primeFactors.filter (fun p : ℕ => score p<Y),
        peakWeight n a m*mark m.primeFactors (fun q => score q) J Y p := by
      rw [sum_filter]
      apply sum_congr rfl
      intro p _
      by_cases lt : score p<Y
      · simp [lt]
      · simp [lt,mark,charge]
    _ = _ := by rw [cut,sum_filter]

def markWord (bits Y : ℕ) (cost : ℕ → ℕ) : ℕ :=
  smallFee cost (FiniteSieve.SimdReciprocal.bins bits)+highFee (Y-2816) cost

theorem marked_readout_of_prefix (prefixError : HalfGreaves.MarkPrefixBound) {n a bits J Y Q : ℕ}
    (bitsBound : bits ≤ 22) (live : 2816 ≤ Y) (inside : ∀ m ∈ halfSupport n a ((2^bits:ℕ):ℝ), 0 < m)
    (cost : ℕ → ℕ)
    (fee : ∀ p : ℕ, p.Prime → 2^bits ≤ p → (p:ℝ) < edge Y →
      (p:ℝ)*((Q:ℝ)/(2*halfRadius n:ℕ))*localFee n a p (2^bits) J Y / Y ≤ cost (smallScore p)) :
    (Q:ℝ)/(2*halfRadius n:ℕ)*(∑ m ∈ halfSupport n a ((2^bits:ℕ):ℝ), peakWeight n a m*marked J Y m)/Y ≤ 
      markWord bits Y cost := by
  have total := score_buckets_of_prefix prefixError bits bitsBound (Y-2816) cost
  rw [show 2816+(Y-2816)=Y by omega] at total
  rw [sum_localFee n a (2^bits) J Y inside, mul_sum, sum_div, markWord, Nat.cast_add]
  apply le_trans _ total
  apply sum_le_sum
  intro p hp
  obtain ⟨h,z⟩ := mem_filter.mp hp
  obtain ⟨upper,pr⟩ := Nat.mem_primesBelow.mp h
  apply (le_div_iff₀ (Nat.cast_pos.mpr pr.pos : (0:ℝ)<p)).mpr
  exact (le_of_eq (by ring :
    (Q:ℝ)/(2*halfRadius n:ℕ)*localFee n a p (2^bits) J Y/Y*(p:ℝ) = _)).trans
    (fee p pr z (Nat.lt_ceil.mp upper))

theorem marked_readout (theta : Theta4) (root : ThetaRoot) {n a bits J Y Q : ℕ}
    (bitsBound : bits ≤ 22) (live : 2816 ≤ Y) (inside : ∀ m ∈ halfSupport n a ((2^bits:ℕ):ℝ), 0 < m)
    (cost : ℕ → ℕ)
    (fee : ∀ p : ℕ, p.Prime → 2^bits ≤ p → (p:ℝ) < edge Y →
      (p:ℝ)*((Q:ℝ)/(2*halfRadius n:ℕ))*localFee n a p (2^bits) J Y / Y ≤ cost (smallScore p)) :
    (Q:ℝ)/(2*halfRadius n:ℕ)*(∑ m ∈ halfSupport n a ((2^bits:ℕ):ℝ), peakWeight n a m*marked J Y m)/Y ≤
      markWord bits Y cost :=
  marked_readout_of_prefix (HalfGreaves.mark_prefix_error theta root) bitsBound live inside cost fee

#print axioms marked_readout
#print axioms marked_readout_of_prefix

end

end OppermannP2.HalfJoint
