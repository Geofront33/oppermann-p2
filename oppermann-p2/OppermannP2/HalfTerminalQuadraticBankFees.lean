import OppermannP2.HalfTerminalQuadraticRowCost
import LegendreP2.JointBank26Groups

/-! Use the checked prime bank below 2²² and recorded four-score masses up to 2²⁵. -/

namespace OppermannP2.HalfTerminalQuadratic

open Finset LegendreP2 LegendreP2.FiniteSieve LegendreP2.Cutpoints LegendreP2.MarkBuckets
open LegendreP2.Joint.PrimeSegments (recorded recorded_sound scoreAt)
open LegendreP2.Elementary (up)
open LegendreP2.FiniteTriangle (up_real)
open private score_members fee_buckets physical_bucket from OppermannP2.HalfTerminalQuadraticRowCost
open HalfJoint (localFee sum_localFee width)
open HalfGreaves (peakWeight)
open SievePointwise (halfSupport)
open LegendreP2.Joint (marked)

set_option maxRecDepth 35000
set_option maxHeartbeats 1800000
set_option exponentiation.threshold 35000

private def cut₁ : ℕ := 1600
private def cut₂ : ℕ := 2816
private def cut₃ : ℕ := 3200

def lowWord (f : ℕ → ℕ) : ℕ :=
  ∑ i ∈ range (cut₂-cut₁),
    up (f (cut₁+i)*(Greaves.Bank.numbers (cut₁+i) (cut₁+i+1)).2) (2^70)

def fourFees (f : ℕ → ℕ) (k : ℕ) : ℕ := max (max (f k) (f (k+1))) (max (f (k+2)) (f (k+3)))

def middleWord (f : ℕ → ℕ) : ℕ :=
  ∑ i ∈ range 96,up (fourFees f (scoreAt i)*(recorded i).upper) (2^70)

def markingWordBank (Y : ℕ) (f : ℕ → ℕ) : ℕ := lowWord f+middleWord f+suffixWord (Y-cut₃) f

private theorem scale {a b : ℕ} {c : ℝ} (mass : (2:ℝ)^70*c ≤ b) :
    (a:ℝ)*c ≤ up (a*b) (2^70) := by
  have total : c ≤ (b:ℝ)/(2:ℝ)^70 :=
    (le_div_iff₀ (by norm_num)).mpr (by rw [mul_comm]; exact mass)
  have rounded := up_real (a*b) (2^70) (by norm_num)
  rw [Nat.cast_mul,show (((2:ℕ)^70:ℕ):ℝ)=(2:ℝ)^70 by norm_num,mul_div_assoc] at rounded
  exact (mul_le_mul_of_nonneg_left total (Nat.cast_nonneg _)).trans rounded

private theorem complete_low (f : ℕ → ℕ) :
    (∑ p ∈ MarkBuckets.bucket cut₁ cut₂,(f (smallScore p):ℝ)/p) ≤ lowWord f := by
  rw [show cut₂=cut₁+(cut₂-cut₁) by decide,fee_buckets]
  unfold lowWord
  rw [Nat.cast_sum]
  exact sum_le_sum (fun i hi => scale (bank_mass_sound (by
    have room := mem_range.mp hi
    unfold cut₁ cut₂ at *
    omega)))

private theorem medium_mass {i : ℕ} (hi : i < 96) :
    (2:ℝ)^70*(∑ p ∈ MarkBuckets.bucket (scoreAt i) (scoreAt (i+1)),(1:ℝ)/p) ≤ (recorded i).upper := by
  rw [Joint.PrimeSegments.bucket_eq i (by omega),mul_sum]
  simpa only [←div_eq_mul_one_div] using (recorded_sound i (by omega)).upper

private theorem fourFees_of_mem {f : ℕ → ℕ} {p i : ℕ}
    (hp : p ∈ MarkBuckets.bucket (scoreAt i) (scoreAt (i+1))) : f (smallScore p) ≤ fourFees f (scoreAt i) := by
  obtain ⟨_,lo,hi⟩ := score_members.mp hp
  have gap : scoreAt (i+1) = scoreAt i+4 := by unfold scoreAt; omega
  rw [gap] at hi
  have choices : smallScore p = scoreAt i ∨ smallScore p = scoreAt i+1 ∨
      smallScore p = scoreAt i+2 ∨ smallScore p = scoreAt i+3 := by omega
  rcases choices with one|two|three|four
  · rw [one,fourFees]
    exact (le_max_left ..).trans (le_max_left ..)
  · rw [two,fourFees]
    exact (le_max_right ..).trans (le_max_left ..)
  · rw [three,fourFees]
    exact (le_max_left ..).trans (le_max_right ..)
  · rw [four,fourFees]
    exact (le_max_right ..).trans (le_max_right ..)

private theorem complete_middle (f : ℕ → ℕ) :
    (∑ p ∈ MarkBuckets.bucket cut₂ cut₃,(f (smallScore p):ℝ)/p) ≤ middleWord f := by
  let S := MarkBuckets.bucket cut₂ cut₃
  let idx := fun p => (smallScore p-cut₂)/4
  have maps : ∀ p ∈ S, idx p ∈ range 96 := by
    intro p hp
    obtain ⟨_,lo,hi⟩ := score_members.mp hp
    simp only [idx,mem_range,cut₂,cut₃] at *
    omega
  rw [←sum_fiberwise_of_maps_to maps (fun p=>(f (smallScore p):ℝ)/p)]
  unfold middleWord
  rw [Nat.cast_sum]
  apply sum_le_sum
  intro i hi
  have room := mem_range.mp hi
  have fiber : S.filter (fun p=>idx p=i) = MarkBuckets.bucket (scoreAt i) (scoreAt (i+1)) := by
    ext p
    rw [Finset.mem_filter]
    simp only [S,idx,score_members,scoreAt,cut₂,cut₃]
    constructor
    · rintro ⟨⟨pr,lo,hi⟩,eq⟩
      exact ⟨pr,by omega,by omega⟩
    · rintro ⟨pr,lo,hi⟩
      exact ⟨⟨pr,by omega,by omega⟩,by omega⟩
  rw [fiber]
  refine le_trans ?_ (scale (medium_mass room) (a:=fourFees f (scoreAt i)))
  rw [mul_sum]
  exact sum_le_sum (fun p hp => by
    rw [←div_eq_mul_one_div]
    exact div_le_div_of_nonneg_right (Nat.cast_le.mpr (fourFees_of_mem hp)) (Nat.cast_nonneg _))

private theorem split_bucket {a b c : ℕ} (ab : a ≤ b) (bc : b ≤ c) :
    MarkBuckets.bucket a c = MarkBuckets.bucket a b ∪ MarkBuckets.bucket b c := by
  ext p
  simp only [mem_union,score_members]
  constructor
  · rintro ⟨pr,lo,hi⟩
    by_cases left : smallScore p < b
    · exact Or.inl ⟨pr,lo,left⟩
    · exact Or.inr ⟨pr,by omega,hi⟩
  · rintro (⟨pr,lo,hi⟩|⟨pr,lo,hi⟩) <;> exact ⟨pr,by omega,by omega⟩

private theorem disjoint_bucket (a b c : ℕ) : Disjoint (MarkBuckets.bucket a b) (MarkBuckets.bucket b c) :=
  disjoint_left.mpr (fun _ left right => (score_members.mp left).2.2.not_ge (score_members.mp right).2.1)

theorem bank_fee_total_of_suffix {Y suffix : ℕ} (live : 3200 ≤ Y) (f : ℕ → ℕ)
    (high : (∑ k ∈ range (Y-3200),(f (3200+k):ℝ) *
      (∑ p ∈ MarkBuckets.bucket (3200+k) (3200+k+1),(1:ℝ)/p)) ≤ suffix) :
    (∑ p ∈ (Nat.primesBelow ⌈edge Y⌉₊).filter (fun p=>5793≤p),(f (smallScore p):ℝ)/p) ≤
      (lowWord f+middleWord f+suffix:ℕ) := by
  change (∑ k ∈ range (Y-cut₃),(f (cut₃+k):ℝ) *
    (∑ p ∈ MarkBuckets.bucket (cut₃+k) (cut₃+k+1),(1:ℝ)/p)) ≤ _ at high
  rw [←fee_buckets,show cut₃+(Y-cut₃)=Y by unfold cut₃; omega] at high
  rw [physical_bucket,show (1600:ℕ)=cut₁ by rfl,split_bucket (b:=cut₃) (by decide) live,
    sum_union (disjoint_bucket cut₁ cut₃ Y),split_bucket (a:=cut₁) (b:=cut₂) (c:=cut₃) (by decide) (by decide),
    sum_union (disjoint_bucket cut₁ cut₂ cut₃)]
  simpa only [Nat.cast_add] using add_le_add (add_le_add (complete_low f) (complete_middle f)) high

theorem bank_fee_total (root : ExplicitPrimeEstimates.ThetaRoot) (tail : JointDusart.TailTheta)
    {Y : ℕ} (live : 3200 ≤ Y) (f : ℕ → ℕ) :
    (∑ p ∈ (Nat.primesBelow ⌈edge Y⌉₊).filter (fun p=>5793≤p),(f (smallScore p):ℝ)/p) ≤
      markingWordBank Y f :=
  bank_fee_total_of_suffix live f (suffixWord_of_theta root tail (Y-cut₃) f)

theorem marked_readout_of_fee_total {n A J Y Q cost : ℕ} (f : ℕ → ℕ)
    (total : (∑ p ∈ (Nat.primesBelow ⌈edge Y⌉₊).filter (fun p=>5793≤p),(f (smallScore p):ℝ)/p) ≤ cost)
    (inside : ∀ m ∈ halfSupport n A 5793, 0 < m)
    (fee : ∀ p : ℕ,p.Prime → 5793 ≤ p → (p:ℝ) < edge Y →
      (p:ℝ)*((Q:ℝ)/width n)*localFee n A p 5793 J Y/Y ≤ f (smallScore p)) :
    (Q:ℝ)/width n*(∑ m ∈ halfSupport n A 5793,peakWeight n A m*marked J Y m)/Y ≤ cost := by
  rw [show (5793:ℝ)=((5793:ℕ):ℝ) by norm_num] at inside ⊢
  rw [sum_localFee n A 5793 J Y inside,mul_sum,sum_div]
  apply le_trans _ total
  apply sum_le_sum
  intro p hp
  obtain ⟨below,prime⟩ := Nat.mem_primesBelow.mp (mem_filter.mp hp).1
  have value := fee p prime (mem_filter.mp hp).2 (Nat.lt_ceil.mp below)
  apply (le_div_iff₀ (by exact_mod_cast prime.pos : (0:ℝ)<p)).mpr
  convert value using 1
  ring

theorem marked_readout_bank (root : ExplicitPrimeEstimates.ThetaRoot) (tail : JointDusart.TailTheta)
    {n A J Y Q : ℕ} (live : 3200 ≤ Y) (f : ℕ → ℕ)
    (inside : ∀ m ∈ halfSupport n A 5793, 0 < m)
    (fee : ∀ p : ℕ,p.Prime → 5793 ≤ p → (p:ℝ) < edge Y →
      (p:ℝ)*((Q:ℝ)/width n)*localFee n A p 5793 J Y/Y ≤ f (smallScore p)) :
    (Q:ℝ)/width n*(∑ m ∈ halfSupport n A 5793,peakWeight n A m*marked J Y m)/Y ≤ markingWordBank Y f :=
  marked_readout_of_fee_total f (bank_fee_total root tail live f) inside fee

/-- A row's pointwise price words and its checked integer comparison yield
both physical witnesses. The prime bank, the Abel error, and the square
allowance are all supplied by the preceding lemmas. -/
theorem holdsAt_of_bank_quotes (root : ExplicitPrimeEstimates.ThetaRoot) (tail : JointDusart.TailTheta)
    {n lo hi : ℕ} (lower : 30812 ≤ lo) (order : lo ≤ hi) (upper : hi ≤ 31168)
    (row : InFiniteScore lo hi n) (f : ℕ → ℕ)
    (quotes : ∀ A, A=n^2 ∨ A=n*(n+1) → ∀ p : ℕ, p.Prime → 5793 ≤ p → (p:ℝ) < edge ((hi-472:ℕ):ℝ) →
      (p:ℝ)*((Grid.Q:ℝ)/width n)*localFee n A p 5793 (2*hi:ℕ) (hi-472:ℕ)/(hi-472:ℕ) ≤ f (smallScore p))
    (positive : markingWordBank (hi-472) f+50000001 < HalfJoint.grossWord (baseWord lo) hi (hi-472)) : HoldsAt n := by
  apply holdsAt_of_terminal_mark lower order upper row _ positive
  intro A side
  exact marked_readout_bank root tail (by omega) f (fun m hm =>
    (Nat.zero_le A).trans_lt (SievePointwise.mem_halfSupport.mp hm).1.1) (quotes A side)

/-- The 89 width-four rows cover the interval up to the start of the dyadic proof. -/
theorem first89_cover {n : ℕ} (row : InFiniteScore 30812 31168 n) :
    ∃ i < 89, InFiniteScore (30812+4*i) (30812+4*(i+1)) n := by
  let P := fun i : ℕ => (n+1)^128 ≤ (2:ℕ)^(30812+4*(i+1))
  have final : P 88 := by exact row.2
  have inhabited : ∃ i, P i := ⟨88,final⟩
  have room := Nat.find_min' inhabited final
  refine ⟨Nat.find inhabited,by omega,?_,Nat.find_spec inhabited⟩
  cases e : Nat.find inhabited with
  | zero => exact row.1
  | succ i =>
    exact le_of_lt (lt_of_not_ge (Nat.find_min inhabited (e ▸ Nat.lt_succ_self i)))

#print axioms bank_fee_total
#print axioms bank_fee_total_of_suffix
#print axioms marked_readout_of_fee_total
#print axioms marked_readout_bank
#print axioms holdsAt_of_bank_quotes
#print axioms first89_cover

end OppermannP2.HalfTerminalQuadratic
