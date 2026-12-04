module

public import LegendreP2.NestedTotalError
public import LegendreP2.NestedBucketCounts
public import Mathlib.Algebra.Polynomial.BigOperators

@[expose] public section

namespace LegendreP2.ScorePolynomial
open Finset NestedAssembly NestedWeights
open scoped Polynomial Classical
noncomputable section

abbrev Poly := Polynomial ℕ
def totalScore (xs : List ℕ) := (xs.map NestedWeights.score).sum

def gen (ps : List ℕ) : Poly := (ps.map (fun p => 1+Polynomial.X^(NestedWeights.score p))).prod

private theorem sublists_gen (ps : List ℕ) : gen ps =
    (ps.sublists'.map (fun xs => (Polynomial.X:Poly)^(totalScore xs))).sum := by
  induction ps with
  | nil => simp [gen,totalScore]
  | cons p ps ih =>
    rw [List.sublists'_cons,List.map_append,List.sum_append,List.map_map]
    have e : (fun xs => (Polynomial.X:Poly)^(totalScore xs)) ∘ List.cons p =
        (fun xs => Polynomial.X^(NestedWeights.score p)*(Polynomial.X:Poly)^(totalScore xs)) := by
      funext xs; simp [totalScore,pow_add]
    rw [e,List.sum_map_mul_left,←ih]
    simp [gen,add_mul]

theorem support_score {n : ℕ} (b : Bool) {xs : List ℕ} (h : xs∈smallSupport n b) :
    totalScore xs≤432 := by
  obtain ⟨hs,ha⟩ := mem_filter.mp h
  have sub : List.Sublist xs (small n) := List.mem_sublists'.mp (List.mem_toFinset.mp hs)
  have ord := (Finset.pairwise_sort (r:=(· ≥ ·)) _).sublist sub
  have prime (p : ℕ) (hp : p∈xs) : p.Prime ∧ (p:ℝ)<Real.exp 15 := by
    obtain ⟨si,lt⟩ := mem_filter.mp ((Finset.mem_sort ..).mp (sub.subset hp))
    exact ⟨(Nat.mem_primesBelow.mp si).2,lt⟩
  have cap (p) (hp : p∈xs) : NestedWeights.score p<433 := by
    have ltp : (p:ℝ)<3269018 := (prime p hp).2.trans CompletePrimes.exp15_endpoint.2
    have np : p≤3269018 := by exact_mod_cast ltp.le
    have ub := Nat.pow_le_pow_left np 4
    apply Nat.lt_succ_of_le (Nat.size_le.mpr ?_)
    apply lt_of_le_of_lt (Nat.sub_le ..)
    exact ub.trans_lt (by decide +kernel)
  have bound := small_support ord (S:=0) (by decide) (fun p ps h _ => by simpa using cap p (by simp [h])) ha
  exact Nat.le_of_lt_succ (by simpa [totalScore] using bound)

theorem card_le_coefficients {n : ℕ} (b : Bool) : (smallSupport n b).card ≤
    ∑ k ∈ range 433,(gen (small n)).coeff k := by
  let P := NestedDivisors.terms (small n)
  have nd : (small n).Nodup := Finset.sort_nodup ..
  have ident : gen (small n) = ∑ xs ∈ P,(Polynomial.X:Poly)^(totalScore xs) := by
    rw [sublists_gen]
    exact (List.sum_toFinset _ (List.nodup_sublists'.mpr nd)).symm
  rw [ident]
  simp only [Polynomial.finsetSum_coeff,Polynomial.coeff_X_pow]
  rw [Finset.sum_comm]
  calc
    _ = ∑ _xs ∈ smallSupport n b, (1:ℕ) := by simp
    _ ≤ ∑ xs ∈ smallSupport n b, ∑ k ∈ range 433, if k=totalScore xs then 1 else (0:ℕ) := by
      apply sum_le_sum; intro xs h
      have bound := support_score b h
      simp [Finset.mem_range,show totalScore xs<433 by omega]
    _ ≤ _ := by
      apply sum_le_sum_of_subset_of_nonneg (Finset.filter_subset ..)
      intro; intros; exact Nat.zero_le _

def full : Poly := ∏ j ∈ range 87, (1+Polynomial.X^(j+1))^(NestedBucketCounts.sizes.getD j 0)

theorem small_set {n : ℕ} (hl : 8900≤NestedConclusion.L n) :
    (small n).toFinset = CompletePrimes.primeSet CompletePrimes.smallLimit := by
  ext p
  have z : Real.exp 15≤NestedConclusion.z n := Real.exp_le_exp.mpr (by
    norm_num [NestedModel.u]; linarith)
  have h := CompletePrimes.primeSet_spec (by decide +kernel : CompletePrimes.smallLimit≤CompletePrimes.limit) p
  simp only [List.mem_toFinset,small,mem_sort,mem_filter,NestedConclusion.sieving,Nat.mem_primesBelow,Nat.lt_ceil]
  rw [h]
  have cut : (p:ℝ)<Real.exp 15 ↔ p<CompletePrimes.smallLimit := by
    constructor
    · intro e; exact_mod_cast e.trans CompletePrimes.exp15_endpoint.2
    · intro e; exact (by exact_mod_cast (by change p<3269018 at e; omega : p≤3269017) : (p:ℝ)≤3269017).trans_lt CompletePrimes.exp15_endpoint.1
  constructor
  · rintro ⟨⟨_,pr⟩,lt⟩; exact ⟨cut.mp lt,pr⟩
  · rintro ⟨lt,pr⟩; exact ⟨⟨(cut.mpr lt).trans_le z,pr⟩,cut.mpr lt⟩

theorem full_eq {n : ℕ} (hl : 8900≤NestedConclusion.L n) : gen (small n) = full := by
  let P := CompletePrimes.primeSet CompletePrimes.smallLimit
  let s := CompletePrimes.score
  have nd : (small n).Nodup := Finset.sort_nodup ..
  rw [gen,←List.prod_toFinset _ nd,small_set hl]
  have hs (p : ℕ) (hp : p∈P) : 1≤s p ∧ s p≤87 := by
    obtain ⟨lt,pr⟩ := (CompletePrimes.primeSet_spec (by decide +kernel) p).mp hp
    change p < 3269018 at lt
    have up := Nat.pow_le_pow_left (Nat.le_of_lt lt) 4
    have down := Nat.pow_le_pow_left pr.two_le 4
    dsimp [s,CompletePrimes.score]
    constructor
    · apply Nat.lt_size.mpr; omega
    · apply Nat.size_le.mpr
      exact (Nat.sub_le ..).trans_lt (up.trans_lt (by decide +kernel))
  have maps : ∀ p∈P, s p-1∈range 87 := fun p hp => mem_range.mpr (by have := hs p hp; omega)
  rw [←Finset.prod_fiberwise_of_maps_to maps]
  apply prod_congr rfl; intro j hj
  have id : P.filter (fun p => s p-1=j)=CompletePrimes.bucket (j+1) := by
    ext q; simp only [P,CompletePrimes.bucket,mem_filter]
    apply and_congr_right; intro h; have hp := hs q h
    change s q-1=j ↔ s q=j+1; omega
  rw [id]
  have e := prod_congr (s₁:=CompletePrimes.bucket (j+1)) rfl (fun p hp =>
    (show (1+(Polynomial.X:Poly)^NestedWeights.score p)=1+Polynomial.X^(j+1) by
      rw [show NestedWeights.score p=j+1 from (mem_filter.mp hp).2]))
  rw [e,Finset.prod_const,NestedBucketCounts.verified j (mem_range.mp hj)]

end
end LegendreP2.ScorePolynomial
