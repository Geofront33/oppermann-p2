module

public import LegendreP2.NestedModelChoices
public import LegendreP2.NestedSupportCount
public import LegendreP2.NestedElementary

@[expose] public section

namespace LegendreP2.NestedModelTransfer
open Finset CompletePrimes NestedBucketCounts NestedElementary NestedSupportCount

private theorem coeff_nonneg (B : Finset ℕ) (j : ℕ) : 0 ≤ BlockSieve.coeff B j :=
  sum_nonneg fun _ _ => inv_nonneg.mpr (Nat.cast_nonneg _)

/-- Separate the positive model mass by the cardinality of each actual subset. -/
private theorem compress (B : Finset ℕ) (q : ℕ) (hq : 0<q) (b : Bool) (s : ℕ) (f : ℕ → ℝ) :
    (∑ S ∈ B.powerset, if room b s q S.card then (∏ p ∈ S, (p:ℝ)⁻¹)*f S.card else 0) =
    ∑ j ∈ range (min B.card (432/q)+1), if room b s q j then BlockSieve.coeff B j*f j else 0 := by
  classical
  let summand (S : Finset ℕ) := if room b s q S.card then (∏ p ∈ S, (p:ℝ)⁻¹)*f S.card else 0
  have row (j : ℕ) : ∑ S ∈ B.powerset.filter (fun S => S.card=j), summand S =
      if room b s q j then BlockSieve.coeff B j*f j else 0 := by
    rw [←Finset.powersetCard_eq_filter]
    by_cases ok : room b s q j
    · rw [if_pos ok,Elementary.coeff_eq,Elementary.e,Finset.sum_mul]
      apply sum_congr rfl
      intro S h
      simp [summand,(mem_powersetCard.mp h).2,ok]
    · rw [if_neg ok]
      apply sum_eq_zero
      intro S h
      simp [summand,(mem_powersetCard.mp h).2,ok]
  calc
    _ = ∑ j ∈ range (B.card+1), ∑ S ∈ B.powerset.filter (fun S => S.card=j), summand S :=
      (sum_fiberwise_of_maps_to (fun S h => mem_range.mpr (Nat.lt_succ_of_le (card_le_card (mem_powerset.mp h)))) summand).symm
    _ = ∑ j ∈ range (B.card+1), if room b s q j then BlockSieve.coeff B j*f j else 0 :=
      sum_congr rfl (fun j _ => row j)
    _ = _ := by
      symm
      apply sum_subset (range_mono (Nat.succ_le_succ (min_le_left ..)))
      intro j hj hn
      have hl := mem_range.mp hj
      have hnot : ¬j < min B.card (432/q)+1 := hn ∘ mem_range.mpr
      have hb := (Nat.div_lt_iff_lt_mul hq).mp (by omega : 432/q<j)
      have no : ¬room b s q j := by unfold room; omega
      simp [no]

structure Table where
  lowerEven : Row
  lowerOdd : Row
  upperEven : Row
  upperOdd : Row

def getRow (t : Table) (up e : Bool) : Row :=
  if up then (if e then t.upperOdd else t.upperEven) else (if e then t.lowerOdd else t.lowerEven)

def atCell (t : Table) (up b e : Bool) (s : ℕ) := NestedSupportCount.atCell (getRow t up e) b s

def fits (q : ℕ) (t : Table) : Prop := ∀ b e s, s<433 →
  (atCell t false b e s:ℝ) ≤ Q*weighted q b e s ∧ Q*weighted q b e s ≤ (atCell t true b e s:ℝ)

def boundCell (q d : ℕ) (poly : Poly) (prev : Table) (up b e : Bool) (s : ℕ) :=
  sumTo (fun j => if room b s q j then
    NestedElementary.divide up (((if up then poly.2 else poly.1).getD j 0) *
      (atCell prev up (next b j) (next e j) (s+j*q))) Q else 0) (d+1)

private theorem check_sum (f : ℕ → ℕ) (n : ℕ) : sumTo f n=∑ j∈range n,f j := by
  induction n with
  | zero => simp [sumTo]
  | succ n ih => simp [sumTo,ih,sum_range_succ]

private theorem round_product {m : ℕ} (hm : 0<m) {l₁ l₂ h₁ h₂ : ℕ} {a b : ℝ} (ha : 0 ≤ a) (hb : 0 ≤ b)
    (al : l₁ ≤ (m:ℝ)*a) (au : (m:ℝ)*a ≤ h₁) (bl : l₂ ≤ (m:ℝ)*b) (bu : (m:ℝ)*b ≤ h₂) :
    (divide false (l₁*l₂) m:ℝ) ≤ (m:ℝ)*(a*b) ∧ (m:ℝ)*(a*b) ≤ (divide true (h₁*h₂) m:ℝ) := by
  have hp : (0:ℝ) < m := by exact_mod_cast hm
  have rearrange : (m:ℝ)*(a*b)*m = ((m:ℝ)*a)*(m*b) := by ring
  constructor
  · apply le_of_mul_le_mul_right (a:=(m:ℝ)) _ hp
    rw [rearrange]
    calc
      _ ≤ (l₁:ℝ)*l₂ := by exact_mod_cast Nat.div_mul_le_self (l₁*l₂) m
      _ ≤ _ := mul_le_mul al bl (Nat.cast_nonneg _) (mul_nonneg hp.le ha)
  · apply le_of_mul_le_mul_right (a:=(m:ℝ)) _ hp
    rw [rearrange]
    calc
      _ ≤ (h₁:ℝ)*h₂ := mul_le_mul au bu (mul_nonneg hp.le hb) (Nat.cast_nonneg _)
      _ ≤ _ := by
        have h : h₁*h₂ ≤ divide true (h₁*h₂) m*m := by
          rw [Nat.mul_comm (divide ..)]
          exact (ceilDiv_le_iff_le_mul hm).mp (le_refl ((h₁*h₂) ⌈/⌉ m))
        exact_mod_cast h

theorem step_sound (q d : ℕ) (prev : Table) (poly : Poly)
    (hd : min (bucket (q+1)).card (432/(q+1))=d) (he : encloses d (bucket (q+1)) poly)
    (ht : fits q prev) (b e : Bool) (s : ℕ) :
    (boundCell (q+1) d poly prev false b e s:ℝ) ≤ Q*weighted (q+1) b e s ∧
    Q*weighted (q+1) b e s ≤ (boundCell (q+1) d poly prev true b e s:ℝ) := by
  rw [weighted,compress _ _ (Nat.succ_pos _) _ _ (fun j => weighted q (next b j) (next e j) (s+j*(q+1))),hd,Finset.mul_sum]
  simp only [boundCell,check_sum,Nat.cast_sum]
  constructor
  all_goals apply sum_le_sum; intro j hj
  all_goals by_cases ok : room b s (q+1) j
  ·
    have hs : s+j*(q+1)<433 := by unfold room at ok; omega
    have cb := he.2.2 j (Nat.lt_succ_iff.mp (mem_range.mp hj))
    have mb := ht (next b j) (next e j) _ hs
    simpa only [if_pos ok, Bool.false_eq_true, if_false] using
      (round_product (m:=Q) (by decide +kernel) (coeff_nonneg _ _) (weighted_nonneg ..) cb.1 cb.2 mb.1 mb.2).1
  · simp [ok]
  ·
    have hs : s+j*(q+1)<433 := by unfold room at ok; omega
    have cb := he.2.2 j (Nat.lt_succ_iff.mp (mem_range.mp hj))
    have mb := ht (next b j) (next e j) _ hs
    simpa only [if_pos ok, if_true] using
      (round_product (m:=Q) (by decide +kernel) (coeff_nonneg _ _) (weighted_nonneg ..) cb.1 cb.2 mb.1 mb.2).2
  · simp [ok]

end LegendreP2.NestedModelTransfer
