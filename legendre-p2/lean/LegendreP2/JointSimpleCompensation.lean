module

public import LegendreP2.JointMarks

@[expose] public section

namespace LegendreP2.Joint
open Finset FiniteSieve
noncomputable section
open scoped Classical

private theorem residual_nonneg {P : Finset ℕ} (m : ℕ) (w : ℕ→ℝ) (hw : ∀ p∈P,0≤w p) (a : ℝ) :
    0≤actual P w m a+(if (hits P m).card=0 then 1 else 0)*max 0 (-a) := by
  let S:=hits P m
  change 0 ≤ ((if S.card=0 then 1 else 0)*a+
    (if S.card=1 then ∑ q∈S,w q else 0))+(if S.card=0 then 1 else 0)*max 0 (-a)
  by_cases hz : S.card=0
  · simp only [hz,if_true,one_mul,zero_ne_one,if_false,add_zero];linarith [le_max_right 0 (-a)]
  · simp only [if_neg hz,zero_mul,zero_add,add_zero]
    split_ifs
    · exact sum_nonneg fun p hp=>hw p (mem_filter.mp hp).1
    · rfl

/-- The old-block residual in the original joint sieve needs only its empty-state cost. -/
theorem signed_partial {P B : Finset ℕ} (dis : Disjoint P B) (m : ℕ) (w : ℕ→ℝ)
    (hw : ∀ p∈P,0≤w p) (a b : ℝ) (hb : 0≤b) (wc : ∀ p∈B,w p=b)
    (pr : ∀ p∈B,p.Prime) (j : ℕ) :
    (-1:ℝ)^j*actual (P∪B) w m a ≤
    (-1:ℝ)^j*(∑ i∈range (j+1),(-1:ℝ)^i*primeSubsetCount B m i*actual P w m (a-i*b))+
      (primeSubsetCount B m (j+1):ℝ)*max 0 ((j+1:ℕ)*b-a)*(if (hits P m).card=0 then 1 else 0) := by
  let M:=B.card+1
  have km : (hits B m).card≤M := (card_filter_le ..).trans (Nat.le_succ _)
  have h:=actual_compensated dis m w hw a b hb wc pr M j (Nat.succ_pos _) km
  dsimp only at h
  apply h.trans
  let r : ℝ:=((j+1:ℕ):ℝ)/M
  let u : ℝ:=if (hits P m).card=0 then 1 else 0
  let t:=a-((j+1:ℕ):ℝ)*b
  have nr : 0≤r:=by dsimp [r];positivity
  have h0 := mul_nonneg nr (residual_nonneg m w hw t)
  change 0≤r*(actual P w m t+u*max 0 (-t)) at h0
  apply add_le_add le_rfl
  change (primeSubsetCount B m (j+1):ℝ)*(-r*actual P w m t+(1-r)*max 0 (-t)*u) ≤ _
  have eq : ((j+1:ℕ):ℝ)*b-a= -t := by dsimp [t];ring
  have val : -r*actual P w m t+(1-r)*max 0 (-t)*u ≤ max 0 (-t)*u := by
    linear_combination h0
  calc
    _ ≤ (primeSubsetCount B m (j+1):ℝ)*(max 0 (-t)*u) :=
      mul_le_mul_of_nonneg_left val (Nat.cast_nonneg _)
    _ = _ := by rw [eq];change _= (primeSubsetCount B m (j+1):ℝ)*max 0 (-t)*u;ring

private theorem vanish (m : ℕ) {B : Finset ℕ} (pr : ∀ p∈B,p.Prime) {j : ℕ} (hj : B.card<j) :
    primeSubsetCount B m j=0 := by
  rw [primeSubsetCount_eq_choose _ _ _ pr]
  exact Nat.choose_eq_zero_of_lt ((card_filter_le ..).trans_lt hj)

private theorem flip_eq (u : Bool) (i : ℕ) : sign (flip u i)=sign u*(-1:ℝ)^i := by
  by_cases h : Even i
  · simp [FiniteSieve.flip,h,h.neg_one_pow]
  · cases u <;> simp [FiniteSieve.flip,sign,h,(Nat.not_even_iff_odd.mp h).neg_one_pow]

theorem old_legal {P B : Finset ℕ} (dis : Disjoint P B) (m : ℕ) (w : ℕ→ℝ)
    (hw : ∀ p∈P,0≤w p) (a b : ℝ) (hb : 0≤b) (wc : ∀ p∈B,w p=b)
    (pr : ∀ p∈B,p.Prime) (u : Bool) (j : ℕ) (hj : legal u j B.card) :
    sign u*actual (P∪B) w m a ≤
    (∑ i∈range (j+1),sign (flip u i)*primeSubsetCount B m i*actual P w m (a-i*b))+
      (primeSubsetCount B m (j+1):ℝ)*max 0 ((j+1:ℕ)*b-a)*(if (hits P m).card=0 then 1 else 0) := by
  simp_rw [flip_eq,mul_assoc,←Finset.mul_sum]
  by_cases eq : sign u=(-1:ℝ)^j
  · rw [eq];simpa only [mul_assoc] using signed_partial dis m w hw a b hb wc pr j
  have full : j=B.card := by
    rcases hj with h|h
    · subst u
      by_cases ev : Even j
      · simp [sign,ev,ev.neg_one_pow] at eq
      · simp [sign,ev,(Nat.not_even_iff_odd.mp ev).neg_one_pow] at eq
    · exact h
  have other : sign u=(-1:ℝ)^(j+1) := by
    rw [pow_succ]
    by_cases ev : Even j
    · rw [ev.neg_one_pow] at eq ⊢;cases u <;> simp_all [sign]
    · rw [(Nat.not_even_iff_odd.mp ev).neg_one_pow] at eq ⊢;cases u <;> simp_all [sign]
  have h:=signed_partial dis m w hw a b hb wc pr (j+1)
  rw [←other,Finset.sum_range_succ] at h
  have h1:=vanish m pr (j:=j+1) (by omega)
  have h2:=vanish m pr (j:=j+1+1) (by omega)
  simpa only [h1,h2,Nat.cast_zero,zero_mul,mul_zero,add_zero,mul_assoc] using h

end
end LegendreP2.Joint
