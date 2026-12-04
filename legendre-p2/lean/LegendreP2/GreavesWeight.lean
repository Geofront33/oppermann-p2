module

public import LegendreP2.FiniteRow

@[expose] public section

namespace LegendreP2.Greaves
open Finset Real FiniteTriangle
noncomputable section

/-- Original score, in units of one 128th of a binary logarithm. -/
def score (x : ℝ) := 128*Real.logb 2 x

/-- Unnormalized deduction for the mark p. V may be negative, as it is for
the y=502 rows in the printed certificate. -/
def charge (P : Finset ℕ) (τ : ℕ→ℝ) (V Y : ℝ) (p : ℕ) :=
  if τ p < Y then (Y-τ p)*∏ q ∈ P.filter (·<p), min 1 ((τ q-V)/(Y-τ p))
  else 0

def deductions (V Y : ℝ) (m : ℕ) := ∑ p ∈ m.primeFactors,
  charge m.primeFactors (fun q => score q) V Y p

theorem charge_nonneg {P : Finset ℕ} {τ : ℕ→ℝ} {V Y : ℝ}
    (hr : ∀ q∈P,V≤τ q) (p : ℕ) : 0≤charge P τ V Y p := by
  unfold charge
  split_ifs with h
  · apply mul_nonneg (by linarith)
    exact prod_nonneg fun q hq => le_min (by norm_num)
      (div_nonneg (sub_nonneg.mpr (hr q (mem_filter.mp hq).1)) (by linarith))
  · rfl

/-- For a squarefree integer with at least three prime factors, the least
two already pay the entire deduction if their score sum is below J−Y.
If that sum is larger, every multiplicative damping factor equals one. -/
theorem three_paid {P : Finset ℕ} {τ : ℕ→ℝ} {J Y : ℝ}
    (card : 3≤P.card) (hy : 0≤Y) (mono : MonotoneOn τ (P:Set ℕ))
    (rough : ∀ q∈P, J-2*Y≤τ q) (total : ∑ p∈P, τ p ≤ J) :
    3*Y-J ≤ ∑ p∈P, charge P τ (J-2*Y) Y p := by
  have ne : P.Nonempty := card_pos.mp (by omega)
  let a := P.min' ne
  have ha : a∈P := min'_mem P ne
  have least (u : ℕ) (hu : u∈P) : a≤u := min'_le P u hu
  have ec : (P.erase a).card = P.card-1 := card_erase_of_mem ha
  have ne' : (P.erase a).Nonempty := card_pos.mp (by omega)
  let b := (P.erase a).min' ne'
  have hb' : b∈P.erase a := min'_mem _ _
  obtain ⟨ba,hb⟩ := mem_erase.mp hb'
  have ab : a<b := lt_of_le_of_ne (least _ hb) ba.symm
  have next (u : ℕ) (hu : u∈P) (hne : u≠a) : b≤u := min'_le _ u (mem_erase.mpr ⟨hne,hu⟩)
  have sab := mono ha hb ab.le
  by_cases far : J-Y≤τ a+τ b
  · have full (p : ℕ) (hp : p∈P) : Y-τ p ≤ charge P τ (J-2*Y) Y p := by
      unfold charge
      split_ifs with marked
      · have fixed (q : ℕ) (hq : q∈P.filter (·<p)) :
            min 1 ((τ q-(J-2*Y))/(Y-τ p)) = 1 := by
          obtain ⟨hq,lt⟩ := mem_filter.mp hq
          have pp : p≠a := ne_of_gt ((least q hq).trans_lt lt)
          have e := mono ha hq (least q hq)
          have f := mono hb hp (next p hp pp)
          apply min_eq_left
          exact (one_le_div (by linarith)).mpr (by linarith)
        rw [prod_eq_one fixed, mul_one]
      · linarith
    have all := sum_le_sum full
    rw [sum_sub_distrib,sum_const,nsmul_eq_mul] at all
    have ct : (3:ℝ)≤P.card := by exact_mod_cast card
    linarith only [total,all,mul_le_mul_of_nonneg_right ct hy]
  · have bmark : τ b<Y := by linarith only [rough a ha,far]
    have amark := sab.trans_lt bmark
    have first : P.filter (·<a)=∅ := by
      apply filter_eq_empty_iff.mpr
      exact fun u hu h => (least u hu).not_gt h
    have second : P.filter (·<b)={a} := by
      ext u; simp only [mem_filter, mem_singleton]
      constructor
      · rintro ⟨hu,lt⟩
        by_contra neq
        exact (next u hu neq).not_gt lt
      · rintro rfl; exact ⟨ha, ab⟩
    have va : charge P τ (J-2*Y) Y a=Y-τ a := by simp [charge, amark, first]
    have vb : charge P τ (J-2*Y) Y b=τ a-(J-2*Y) := by
      simp only [charge, if_pos bmark, second, prod_singleton]
      rw [min_eq_right ((div_le_one (by linarith)).mpr (by linarith))]
      field_simp [show Y-τ b≠0 by linarith]
    have sub : ({a,b} : Finset ℕ)⊆P := by
      intro u hu
      simp only [mem_insert,mem_singleton] at hu
      rcases hu with rfl|rfl
      · exact ha
      · exact hb
    have two := sum_le_sum_of_subset_of_nonneg (f:=charge P τ (J-2*Y) Y) sub
      (fun u hu _ => charge_nonneg rough u)
    rw [sum_pair ab.ne,va,vb] at two
    linarith only [two]

theorem score_mono {x y : ℝ} (hx : 0<x) (hxy : x≤y) : score x ≤ score y :=
  mul_le_mul_of_nonneg_left (Real.logb_le_logb_of_le (by norm_num) hx hxy) (by norm_num)

theorem squarefree_deductions {m : ℕ} (hs : Squarefree m) {J Y : ℝ} (hy : 0≤Y)
    (ct : 3≤m.primeFactorsList.length) (limit : score m≤J)
    (rough : ∀ q∈m.primeFactors, J-2*Y≤score q) : 3*Y-J ≤ deductions (J-2*Y) Y m := by
  have hc : m.primeFactors.card=m.primeFactorsList.length := by
    exact List.toFinset_card_of_nodup hs.nodup_primeFactorsList
  apply three_paid (hc ▸ ct) hy _ rough
  · unfold score
    rw [←mul_sum,←Real.logb_prod m.primeFactors (fun p : ℕ => (p:ℝ))]
    · rw [←prod_natCast m.primeFactors (fun p : ℕ => p), Nat.prod_primeFactors_of_squarefree hs]
      exact limit
    · intro p hp; exact_mod_cast (Nat.prime_of_mem_primeFactors hp).ne_zero
  · intro a ha b _ hab
    exact score_mono (by exact_mod_cast (Nat.prime_of_mem_primeFactors ha).pos) (by exact_mod_cast hab)

private theorem tent_bounds (n m : ℕ) : 0≤g n m ∧ g n m≤2 := by
  rw [g_eq_manuscript]
  have v : 0≤2*|(m:ℝ)-center n|/H n := by unfold H; positivity
  constructor
  · positivity
  · have h := max_le (by norm_num : (0:ℝ) ≤ 1) (show 1-2*|(m:ℝ)-center n|/H n ≤ 1 by linarith)
    linarith

/-- The true peak-two tents and true prime-divisor product charges, including
the λ-dependent square-factor allowance actually used in the 502 rows. -/
theorem inSquare_of_deductions {n : ℕ} {z J Y : ℝ} (hn : 1≤n) (hz : 1<z)
    (hy : 0≤Y) (hl : 0≤3*Y-J) (hv : J-2*Y≤score z) (height : score (n^2+2*n:ℕ) ≤ J)
    (net : (3*Y-J)*2*(2*(n:ℝ)/(z-1)+2*((n^2+2*n:ℕ):ℝ)^(1/3:ℝ)) <
      (3*Y-J)*(∑ m∈Richert.rough n z,g n m) -
        ∑ m∈Richert.rough n z,g n m*deductions (J-2*Y) Y m) : InSquare n := by
  classical
  let S := Richert.rough n z
  let bad := S.filter (fun m => ¬Squarefree m)
  have inside {m : ℕ} (hm : m∈S) : n^2<m ∧ m<(n+1)^2 := mem_Ioo.mp (mem_filter.mp hm).1
  have rr {m : ℕ} (hm : m∈S) {p : ℕ} (hp : p∈m.primeFactors) : J-2*Y≤score p :=
    hv.trans (score_mono (by linarith) ((mem_filter.mp hm).2 p hp))
  have count := SquareLoss.rough_nonsquarefree_card hz bad
    (fun _ hm => inside (mem_filter.mp hm).1) (by
      intro m hm p pp pd
      have hi := (mem_filter.mp hm).1
      exact (mem_filter.mp hi).2 p (pp.mem_primeFactors pd (Nat.ne_zero_of_lt (inside hi).1)))
    (fun _ h => (mem_filter.mp h).2)
  apply inSquare_of_mass S (fun m => (3*Y-J)*g n m - g n m*deductions (J-2*Y) Y m)
    (fun m => if ¬Squarefree m then (3*Y-J)*2 else 0) (fun _ h => inside h) _ _ hn
  · intro m hm hm3
    by_cases sf : Squarefree m
    · rw [if_neg (not_not.mpr sf)]
      have hh : m≤n^2+2*n := by have := (inside hm).2; nlinarith
      have pos := Nat.zero_lt_of_lt (inside hm).1
      have paid := squarefree_deductions sf hy hm3
        ((score_mono (by exact_mod_cast pos) (by exact_mod_cast hh)).trans height) (fun p hp => rr hm hp)
      linarith only [mul_le_mul_of_nonneg_left paid (tent_bounds n m).1]
    · rw [if_pos sf]
      have cp : 0 ≤ deductions (J-2*Y) Y m := sum_nonneg fun _ _ => charge_nonneg (fun _ h => rr hm h) _
      linarith only [mul_nonneg (tent_bounds n m).1 cp,mul_le_mul_of_nonneg_left (tent_bounds n m).2 hl]
  · rw [←sum_filter,sum_const,nsmul_eq_mul,sum_sub_distrib,←mul_sum]
    apply lt_of_le_of_lt _ net
    have h := mul_le_mul_of_nonneg_right count (mul_nonneg hl (by norm_num : (0:ℝ)≤2))
    dsimp only [bad] at h
    linarith only [h]

end
end LegendreP2.Greaves
