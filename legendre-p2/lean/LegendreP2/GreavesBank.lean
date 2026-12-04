module

public import LegendreP2.SimdVerifiedBank
public import LegendreP2.GreavesMarkSum

@[expose] public section

namespace LegendreP2.Greaves.Bank
open Finset FiniteSieve MarkBuckets Cutpoints
noncomputable section

def span (a b : ℕ) : List ReciprocalBin → ℕ×ℕ
  | [] => (0,0)
  | h::bs =>
    let (c,v) := span a b bs
    if a≤h.score ∧ h.score<b then (c+h.count,v+h.mass) else (c,v)

private theorem insert_span (a b s r : ℕ) (bs : List ReciprocalBin) :
    span a b (addReciprocal s r bs) =
      let (c,v) := span a b bs
      if a≤s ∧ s<b then (c+1,v+r) else (c,v) := by
  cases bs with
  | nil => simp [addReciprocal,span]
  | cons h bs =>
    cases h with
    | mk score count mass =>
      by_cases eq : score=s
      · subst score; simp [addReciprocal,span];split <;> simp [Nat.add_assoc]
      · simp [addReciprocal,span,eq]

private def accepted (a b p : ℕ) : Bool := decide (a≤smallScore p ∧ smallScore p<b)

private theorem all_span (a b : ℕ) (ps : List ℕ) (pp : ∀p∈ps,0<p) :
    span a b (SimdReciprocal.bank ps) =
      ((ps.filter (accepted a b)).length,
        ((ps.filter (accepted a b)).map (Elementary.up (2^70))).sum) := by
  induction ps with
  | nil => rfl
  | cons p ps ih =>
    have hp := pp p (List.mem_cons_self ..)
    have prev := ih (fun q hq =>pp q (List.mem_cons_of_mem _ hq))
    change span a b (if 0≤p ∧ 0<p then addReciprocal _ _ (SimdReciprocal.bank ps) else _) = _
    rw [if_pos ⟨Nat.zero_le _,hp⟩,insert_span,prev]
    by_cases yes : a≤smallScore p ∧ smallScore p<b
    · simp [accepted,yes,Nat.add_comm]
    · simp [accepted,yes]

private theorem lower_pow (p k : ℕ) : 2^k≤p^128 ↔ edge k≤(p:ℝ) := by
  have eq : (edge k)^128=(2:ℝ)^k := by rw [edge,←Real.rpow_mul_natCast (by norm_num)];norm_num
  constructor
  · intro h
    apply le_of_pow_le_pow_left₀ (n:=128) (by decide) (Nat.cast_nonneg p)
    rw [eq];exact_mod_cast h
  · intro h
    have out := pow_le_pow_left₀ (show 0≤edge k by unfold edge; positivity) h 128
    rw [eq] at out;exact_mod_cast out

private theorem score_range {a b p : ℕ} (hp : 0<p) :
    a≤smallScore p ∧ smallScore p<b ↔ edge a≤p ∧ (p:ℝ)<edge b := by
  have pa : p^128≠0 := pow_ne_zero _ hp.ne'
  simp only [smallScore,Nat.le_log2 pa,←not_le (a:=b),Nat.le_log2 pa,lower_pow,not_le]

/-- Access the original verified Q=2^70 table by half-open score interval. -/
def numbers (a b : ℕ) := span a b SimdReciprocal.allBins

theorem numbers_eq {a b : ℕ} (hb : b≤2816) :
    numbers a b = ((bucket a b).card,∑p∈bucket a b,Elementary.up (2^70) p) := by
  let ps := CompletePrimes.primeList CompletePrimes.limit
  have hs : ∀p,p∈ps↔p<CompletePrimes.limit ∧ p.Prime := CompletePrimes.primeList_spec le_rfl
  have h := all_span a b ps (fun p hp=>(hs p |>.mp hp).2.pos)
  have bank : SimdReciprocal.bank ps=SimdReciprocal.allBins := by
    simpa only [SimdReciprocal.fromBits,SimdReciprocal.slice,Nat.shiftRight_zero,ps,CompletePrimes.primeList,CompletePrimes.limit] using SimdReciprocal.allBins_checked
  change span a b SimdReciprocal.allBins = _
  rw [←bank,h]
  let xs := ps.filter (accepted a b)
  have xmem (p : ℕ) : p∈xs ↔ p∈bucket a b := by
    simp only [xs,List.mem_filter,accepted,decide_eq_true_eq,hs,bucket,mem_filter,mem_range,Nat.lt_succ_iff]
    constructor
    · rintro ⟨⟨_,pr⟩,sc⟩
      have t := (score_range pr.pos).mp sc
      exact ⟨Nat.le_floor t.2.le,pr,t⟩
    · rintro ⟨_,pr,lo,hi⟩
      have e : edge b≤edge (2816:ℕ) := Real.rpow_le_rpow_of_exponent_le (by norm_num)
        (div_le_div_of_nonneg_right (by exact_mod_cast hb) (by norm_num))
      have bound : edge (2816:ℕ)=(2:ℝ)^22 := by
        norm_num [edge,show (2816:ℝ)/128=(22:ℕ) by norm_num,Real.rpow_natCast]
      rw [bound] at e
      refine ⟨⟨?_,pr⟩,(score_range pr.pos).mpr ⟨lo,hi⟩⟩
      exact_mod_cast hi.trans_le e
  have eq : xs.toFinset=bucket a b := by ext p;simp [xmem]
  have nd : xs.Nodup := ((CompletePrimes.primeList_sorted _).imp (fun h=>ne_of_lt h)).filter _
  rw [←eq,List.toFinset_card_of_nodup nd,List.sum_toFinset _ nd]

end
end LegendreP2.Greaves.Bank
