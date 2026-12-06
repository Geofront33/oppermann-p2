import Mathlib.Analysis.SpecialFunctions.Exp
import Mathlib.Algebra.Order.Ring.Pow
import Mathlib.Data.Finset.Powerset
import Mathlib.Data.Nat.Factorial.Basic

/-! Weighted occupancy bounds for distinct prime factors. The same
factorial bound applies to plain and exponentially tilted weights. -/

namespace OppermannP2.DistinctProductMass

open Finset Real

noncomputable section

variable {α : Type*}

def mass (B : Finset α) (f : α → ℝ) (k : ℕ) : ℝ :=
  ∑ S ∈ B.powersetCard k, ∏ q ∈ S, f q

private theorem mass_insert [DecidableEq α] {B : Finset α} {q : α}
    (new : q ∉ B) (f : α → ℝ) (k : ℕ) :
    mass (insert q B) f (k+1) = mass B f (k+1)+f q*mass B f k := by
  have absent {S : Finset α} (h : S ∈ B.powersetCard k) : q ∉ S :=
    fun present => new ((mem_powersetCard.mp h).1 present)
  have sep : Disjoint (B.powersetCard (k+1)) ((B.powersetCard k).image (insert q)) := by
    apply disjoint_left.mpr
    intro S hs im
    obtain ⟨R, _, rfl⟩ := mem_image.mp im
    exact new ((mem_powersetCard.mp hs).1 (mem_insert_self ..))
  have injectiveOn : Set.InjOn (insert q) (B.powersetCard k : Set (Finset α)) := by
    intro S hs T ht eq
    have h := congrArg (fun X : Finset α => X.erase q) eq
    simpa only [erase_insert (absent hs), erase_insert (absent ht)] using h
  unfold mass
  rw [powersetCard_succ_insert new, sum_union sep, sum_image injectiveOn, mul_sum]
  congr 1
  exact sum_congr rfl (fun S hs => prod_insert (absent hs))

theorem factorial_mul_mass_le (B : Finset α) {f : α → ℝ}
    (nonnegative : ∀ q, 0 ≤ f q) (k : ℕ) :
    (k.factorial:ℝ)*mass B f k ≤ (∑ q ∈ B, f q)^k := by
  classical
  induction B using Finset.induction_on generalizing k with
  | empty =>
    cases k with
    | zero => simp [mass]
    | succ k =>
      have h : (∅ : Finset α).powersetCard (k+1) = ∅ := powersetCard_eq_empty.mpr (by simp)
      simp [mass, h, pow_succ]
  | @insert q B new ih =>
    cases k with
    | zero => simp [mass]
    | succ k =>
      let H := ∑ p ∈ B, f p
      have hH : 0 ≤ H := sum_nonneg (fun p _ => nonnegative p)
      have hq := nonnegative q
      have pair := mul_le_mul_of_nonneg_left (ih k) (mul_nonneg (Nat.cast_nonneg (k+1)) hq)
      rw [mass_insert new, sum_insert new]
      change ((k+1).factorial:ℝ) * (mass B f (k+1)+f q*mass B f k) ≤ (f q+H)^(k+1)
      calc
        _ ≤ H^(k+1) + (k+1:ℕ)*H^k*f q := by
          rw [mul_add, Nat.factorial_succ, Nat.cast_mul]
          have first := ih (k+1)
          rw [Nat.factorial_succ, Nat.cast_mul] at first
          linarith only [first, pair]
        _ ≤ _ := by
          simpa only [Nat.add_sub_cancel, add_comm H] using
            pow_add_mul_le_add_pow (a:=H) (b:=f q) hH (by positivity) (k+1)

/-- Distinct `k`-fold occupancy is charged once per unordered set. -/
theorem mass_le (B : Finset α) {f : α → ℝ} (nonnegative : ∀ q, 0 ≤ f q) (k : ℕ) :
    mass B f k ≤ (∑ q ∈ B, f q)^k / (k.factorial:ℝ) := by
  apply (le_div_iff₀ (by exact_mod_cast Nat.factorial_pos k)).mpr
  simpa only [mul_comm] using factorial_mul_mass_le B nonnegative k

private theorem mass_through [DecidableEq α] {B : Finset α} {q : α}
    (hq : q ∈ B) (f : α → ℝ) (k : ℕ) :
    (∑ S ∈ (B.powersetCard (k+1)).filter (fun S => q ∈ S), ∏ p ∈ S, f p) =
      f q * mass (B.erase q) f k := by
  let C := B.erase q
  have new : q ∉ C := by simp [C]
  have imageEq : (B.powersetCard (k+1)).filter (fun S => q ∈ S) =
      (C.powersetCard k).image (insert q) := by
    calc
      _ = ((insert q C).powersetCard (k+1)).filter (fun S => q ∈ S) := by rw [insert_erase hq]
      _ = _ := by
        rw [powersetCard_succ_insert new]
        ext S
        simp only [mem_filter, mem_union]
        constructor
        · rintro ⟨old | img, hit⟩
          · exact (new ((mem_powersetCard.mp old).1 hit)).elim
          · exact img
        · intro img
          refine ⟨Or.inr img, ?_⟩
          obtain ⟨T, _, rfl⟩ := mem_image.mp img
          exact mem_insert_self ..
  have absent {S : Finset α} (h : S ∈ C.powersetCard k) : q ∉ S :=
    fun hit => new ((mem_powersetCard.mp h).1 hit)
  have injectiveOn : Set.InjOn (insert q) (C.powersetCard k : Set (Finset α)) := by
    intro S hs T ht eq
    simpa only [erase_insert (absent hs), erase_insert (absent ht)] using
      congrArg (fun X : Finset α => X.erase q) eq
  rw [imageEq, sum_image injectiveOn, mass, mul_sum]
  exact sum_congr rfl (fun S hs => prod_insert (absent hs))

/-- If a `k+1`-factor subset must hit a distinguished band, charge one
band factor and a factorial bound for the other factors. -/
theorem mass_with_hit_le (B : Finset α) (hit : α → Prop) [DecidablePred hit]
    {f : α → ℝ} (nonnegative : ∀ q, 0 ≤ f q) (k : ℕ) :
    (∑ S ∈ (B.powersetCard (k+1)).filter (fun S => ∃ q ∈ S, hit q), ∏ q ∈ S, f q) ≤
      (∑ q ∈ B.filter hit, f q) * ((∑ q ∈ B, f q)^k / (k.factorial:ℝ)) := by
  classical
  let subsets := B.powersetCard (k+1)
  let big := B.filter hit
  let weight (S : Finset α) := ∏ q ∈ S, f q
  have nn (S : Finset α) : 0 ≤ weight S := prod_nonneg (fun q _ => nonnegative q)
  have pickNN (S : Finset α) (p : α) : 0 ≤ (if p ∈ S then weight S else 0) := by
    split_ifs <;> simp [nn]
  change (∑ S ∈ subsets.filter (fun S => ∃ q ∈ S, hit q), weight S) ≤ _
  rw [sum_filter]
  calc
    _ ≤ ∑ S ∈ subsets, ∑ q ∈ big, if q ∈ S then weight S else 0 := by
      apply sum_le_sum
      intro S hs
      by_cases h : ∃ q ∈ S, hit q
      · obtain ⟨q, hq, yes⟩ := h
        have inBig : q ∈ big := mem_filter.mpr ⟨(mem_powersetCard.mp hs).1 hq, yes⟩
        rw [ite_eq_left ⟨q, hq, yes⟩]
        simpa only [ite_eq_left hq] using
          (single_le_sum (fun p _ => pickNN S p) inBig :
            (if q ∈ S then weight S else 0) ≤ ∑ p ∈ big, if p ∈ S then weight S else 0)
      · rw [ite_eq_right h]
        exact sum_nonneg fun p _ => pickNN S p
    _ ≤ _ := by
      rw [sum_comm, sum_mul]
      apply sum_le_sum
      intro q hq
      rw [← sum_filter]
      change (∑ S ∈ (B.powersetCard (k+1)).filter (fun S => q ∈ S), ∏ p ∈ S, f p) ≤ _
      rw [mass_through (mem_filter.mp hq).1]
      refine mul_le_mul_of_nonneg_left ((mass_le _ nonnegative k).trans ?_) (nonnegative q)
      exact div_le_div_of_nonneg_right
        (pow_le_pow_left₀ (sum_nonneg fun p _ => nonnegative p)
          (sum_le_sum_of_subset_of_nonneg (erase_subset _ _) (fun p _ _ => nonnegative p)) k)
        (Nat.cast_nonneg _)

/-- A required amount of total charge is imposed before applying the
factorial bound. This keeps both the occupancy and the Rankin saving. -/
theorem mass_with_charge_le (B : Finset α) {f : α → ℝ} (nonnegative : ∀ q, 0 ≤ f q)
    (charge : α → ℝ) (k : ℕ) {tilt : ℝ} (ht : 0 ≤ tilt) (minimum : ℝ) :
    (∑ S ∈ (B.powersetCard k).filter (fun S => minimum ≤ ∑ q ∈ S, charge q), ∏ q ∈ S, f q) ≤
      exp (-tilt*minimum) * (∑ q ∈ B, f q*exp (tilt*charge q))^k / (k.factorial:ℝ) := by
  let tilted q := f q * exp (tilt * charge q)
  let price := exp (-tilt * minimum)
  have tilted_pos (q : α) : 0 ≤ tilted q := mul_nonneg (nonnegative q) (exp_pos _).le
  have chargeBound (S : Finset α) (h : minimum ≤ ∑ q ∈ S, charge q) :
      ∏ q ∈ S, f q ≤ price * ∏ q ∈ S, tilted q := by
    have gain : 1 ≤ exp (tilt * ((∑ q ∈ S, charge q) - minimum)) :=
      Real.one_le_exp (mul_nonneg ht (sub_nonneg.mpr h))
    have rearrange : price * ∏ q ∈ S, tilted q =
        (∏ q ∈ S, f q) * exp (tilt * ((∑ q ∈ S, charge q) - minimum)) := by
      dsimp [tilted, price]
      rw [prod_mul_distrib, ← Real.exp_sum, ← mul_sum, mul_left_comm, ← Real.exp_add]
      congr 2
      ring
    rw [rearrange]
    exact le_mul_of_one_le_right (prod_nonneg (fun q _ => nonnegative q)) gain
  calc
    _ ≤ ∑ S ∈ (B.powersetCard k).filter (fun S => minimum ≤ ∑ q ∈ S, charge q),
        price * ∏ q ∈ S, tilted q := sum_le_sum (fun S h => chargeBound S (mem_filter.mp h).2)
    _ ≤ ∑ S ∈ B.powersetCard k, price * ∏ q ∈ S, tilted q := by
      exact sum_le_sum_of_subset_of_nonneg (filter_subset _ _)
        (fun S _ _ => mul_nonneg (exp_pos _).le (prod_nonneg (fun q _ => tilted_pos q)))
    _ = price * mass B tilted k := by rw [mass, mul_sum]
    _ ≤ _ := by
      rw [mul_div_assoc]
      exact mul_le_mul_of_nonneg_left (mass_le B tilted_pos k) (exp_pos _).le

#print axioms mass_le
#print axioms mass_with_hit_le
#print axioms mass_with_charge_le

end
end OppermannP2.DistinctProductMass
