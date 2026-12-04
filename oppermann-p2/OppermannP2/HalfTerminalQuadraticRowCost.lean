import OppermannP2.HalfTerminalQuadraticConclusion
import OppermannP2.HalfTerminalQuadraticPrimeCost
import LegendreP2.GreavesBank

/-! Combine the normalized local prices with the reciprocal-mass words in a terminal row. -/

namespace OppermannP2.HalfTerminalQuadratic

open Finset LegendreP2 LegendreP2.FiniteSieve LegendreP2.Cutpoints LegendreP2.MarkBuckets
open LegendreP2.Elementary (up)
open LegendreP2.FiniteTriangle (up_real)
open HalfJoint (localFee sum_localFee width)
open HalfGreaves (peakWeight)
open SievePointwise (halfSupport)
open LegendreP2.Joint (marked)
open private bucket_mem from LegendreP2.BuchstabTwoCutSums

set_option maxRecDepth 30000
set_option maxHeartbeats 1600000

private theorem score_members {a b p : ℕ} :
    p ∈ MarkBuckets.bucket a b ↔ p.Prime ∧ a ≤ smallScore p ∧ smallScore p < b := by
  rw [bucket_mem]
  constructor
  · rintro ⟨pr,lo,hi⟩
    exact ⟨pr,le_of_not_gt (mt (BuchstabTwoCut.score_lt_edge pr).mp lo.not_gt),
      (BuchstabTwoCut.score_lt_edge pr).mpr hi⟩
  · rintro ⟨pr,lo,hi⟩
    exact ⟨pr,le_of_not_gt (mt (BuchstabTwoCut.score_lt_edge pr).mpr lo.not_gt),
      (BuchstabTwoCut.score_lt_edge pr).mp hi⟩

private theorem fee_buckets (a K : ℕ) (f : ℕ → ℕ) :
    (∑ p∈MarkBuckets.bucket a (a+K),(f (smallScore p):ℝ)/p) =
      ∑ k∈range K,(f (a+k):ℝ)*(∑ p∈MarkBuckets.bucket (a+k) (a+k+1),(1:ℝ)/p) := by
  let S := MarkBuckets.bucket a (a+K)
  let idx := fun p => smallScore p-a
  have maps : ∀ p∈S, idx p∈range K := by
    intro p hp
    obtain ⟨_,lo,hi⟩ := score_members.mp hp
    simp only [idx,mem_range]; omega
  rw [←sum_fiberwise_of_maps_to maps (fun p=>(f (smallScore p):ℝ)/p)]
  apply sum_congr rfl
  intro k hk
  have room := mem_range.mp hk
  have fiber : S.filter (fun p=>idx p=k) = MarkBuckets.bucket (a+k) (a+k+1) := by
    ext p
    simp only [mem_filter,S,score_members,idx]
    constructor
    · rintro ⟨⟨pr,lo,hi⟩,eq⟩
      exact ⟨pr,by omega,by omega⟩
    · rintro ⟨pr,lo,hi⟩
      exact ⟨⟨pr,by omega,by omega⟩,by omega⟩
  rw [fiber,mul_sum]
  apply sum_congr rfl
  intro p hp
  obtain ⟨_,lo,hi⟩ := score_members.mp hp
  rw [show smallScore p=a+k by omega,div_eq_mul_one_div]

def smallWord (f mass : ℕ → ℕ) : ℕ :=
  ∑ k∈range 1600,up (f (1600+k)*mass (1600+k)) (2^70)

def markingWord (Y : ℕ) (f mass : ℕ → ℕ) : ℕ := smallWord f mass+suffixWord (Y-3200) f

def SmallMassBound (mass : ℕ → ℕ) : Prop :=
  ∀ k, 1600 ≤ k → k < 3200 → (2:ℝ)^70*(∑ p ∈ MarkBuckets.bucket k (k+1),(1:ℝ)/p) ≤ mass k

theorem bank_mass_sound {k : ℕ} (hk : k < 2816) :
    (2:ℝ)^70*(∑ p∈MarkBuckets.bucket k (k+1),(1:ℝ)/p)≤(Greaves.Bank.numbers k (k+1)).2 := by
  rw [Greaves.Bank.numbers_eq (by omega : k+1 ≤ 2816),Nat.cast_sum,mul_sum]
  apply sum_le_sum
  intro p hp
  obtain ⟨prime,_,_⟩ := score_members.mp hp
  have h := up_real (2^70) p prime.pos
  simpa only [Nat.cast_pow,Nat.cast_ofNat,←div_eq_mul_one_div] using h

private theorem smallWord_sound (f mass : ℕ → ℕ) (bank : SmallMassBound mass) :
    (∑ k∈range 1600,(f (1600+k):ℝ)*(∑ p∈MarkBuckets.bucket (1600+k) (1600+k+1),(1:ℝ)/p)) ≤
      smallWord f mass := by
  unfold smallWord
  rw [Nat.cast_sum]
  apply sum_le_sum
  intro i hi
  let k := 1600+i
  have low : 1600≤k := by dsimp [k]; omega
  have high : k<3200 := by have := mem_range.mp hi; dsimp [k]; omega
  have mass_le : (∑ p∈MarkBuckets.bucket k (k+1),(1:ℝ)/p) ≤ (mass k:ℝ)/(2:ℝ)^70 :=
    (le_div_iff₀ (by norm_num)).mpr (by rw [mul_comm]; exact bank k low high)
  exact (mul_le_mul_of_nonneg_left mass_le (Nat.cast_nonneg (f k))).trans (by
    have h := up_real (f k*mass k) (2^70) (by decide)
    rw [Nat.cast_mul,show (((2:ℕ)^70:ℕ):ℝ)=(2:ℝ)^70 by norm_num,mul_div_assoc] at h
    exact h)

private theorem physical_bucket {Y : ℕ} :
    (Nat.primesBelow ⌈edge Y⌉₊).filter (fun p=>5793≤p) = MarkBuckets.bucket 1600 Y := by
  ext p
  rw [mem_filter,Nat.mem_primesBelow,Nat.lt_ceil,bucket_mem]
  by_cases pr : p.Prime
  · have limit : p < 5793 ↔ (p:ℝ) < edge (1600:ℕ) := by
      have h := congrArg (fun s : Finset ℕ => p∈s) HardReplay.cutoff_eq
      simpa only [Greaves.First.prior,Nat.mem_primesBelow,Nat.lt_ceil,pr,and_true] using Iff.of_eq h.symm
    have after : 5793 ≤ p ↔ edge (1600:ℕ) ≤ (p:ℝ) := by simpa only [not_lt] using not_congr limit
    simp only [pr,true_and,after,and_comm]
  · simp [pr]

private theorem fee_total (root : ExplicitPrimeEstimates.ThetaRoot) (tail : JointDusart.TailTheta)
    {Y : ℕ} (live : 3200≤Y) (f mass : ℕ → ℕ) (bank : SmallMassBound mass) :
    (∑ p∈(Nat.primesBelow ⌈edge Y⌉₊).filter (fun p=>5793≤p),(f (smallScore p):ℝ)/p) ≤
      markingWord Y f mass := by
  have split : MarkBuckets.bucket 1600 Y =
      MarkBuckets.bucket 1600 3200 ∪ MarkBuckets.bucket 3200 Y := by
    ext p
    simp only [mem_union,score_members]
    constructor
    · rintro ⟨pr,lo,hi⟩
      by_cases left : smallScore p<3200
      · exact Or.inl ⟨pr,lo,left⟩
      · exact Or.inr ⟨pr,by omega,hi⟩
    · rintro (⟨pr,lo,hi⟩|⟨pr,lo,hi⟩) <;> exact ⟨pr,by omega,by omega⟩
  have dis : Disjoint (MarkBuckets.bucket 1600 3200) (MarkBuckets.bucket 3200 Y) :=
    disjoint_left.mpr (fun _ left right => (score_members.mp left).2.2.not_ge (score_members.mp right).2.1)
  rw [physical_bucket,split,sum_union dis]
  have little := smallWord_sound f mass bank
  rw [←fee_buckets] at little
  rw [show (1600+1600:ℕ)=3200 by decide] at little
  have big := suffixWord_of_theta root tail (Y-3200) f
  rw [←fee_buckets] at big
  rw [show 3200+(Y-3200)=Y by omega] at big
  simpa only [markingWord,Nat.cast_add] using add_le_add little big

theorem marked_readout (root : ExplicitPrimeEstimates.ThetaRoot) (tail : JointDusart.TailTheta)
    {n A J Y Q : ℕ} (live : 3200≤Y) (f mass : ℕ → ℕ) (bank : SmallMassBound mass)
    (inside : ∀ m ∈ halfSupport n A 5793, 0 < m)
    (fee : ∀ p : ℕ,p.Prime → 5793 ≤ p → (p:ℝ) < edge Y →
      (p:ℝ)*((Q:ℝ)/width n)*localFee n A p 5793 J Y/Y ≤ f (smallScore p)) :
    (Q:ℝ)/width n*(∑ m∈halfSupport n A 5793,peakWeight n A m*marked J Y m)/Y ≤ markingWord Y f mass := by
  rw [show (5793:ℝ)=((5793:ℕ):ℝ) by norm_num] at inside ⊢
  rw [sum_localFee n A 5793 J Y inside,mul_sum,sum_div]
  apply le_trans _ (fee_total root tail live f mass bank)
  apply sum_le_sum
  intro p hp
  obtain ⟨below,prime⟩ := Nat.mem_primesBelow.mp (mem_filter.mp hp).1
  have h := fee p prime (mem_filter.mp hp).2 (Nat.lt_ceil.mp below)
  apply (le_div_iff₀ (by exact_mod_cast prime.pos : (0:ℝ)<p)).mpr
  convert h using 1
  ring

#print axioms bank_mass_sound
#print axioms marked_readout

end OppermannP2.HalfTerminalQuadratic
