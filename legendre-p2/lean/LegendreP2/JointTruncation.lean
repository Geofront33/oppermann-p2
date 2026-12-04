module

public import LegendreP2.JointSimpleCompensation
public import LegendreP2.GreavesGroups

@[expose] public section

namespace LegendreP2.Joint
open Finset FiniteSieve BlockSieve
noncomputable section
open scoped Classical

def weighted (base P : Finset ℕ) (w : ℕ→ℝ) (n : ℕ) (a : ℝ) (m : ℕ) :=
  oldWeight n base m * actual P w m a

/-- Sign and cardinality transitions are applied to the *same* divisor and mark;
the correction involves only the zero-hit weight at the next subset size. -/
theorem mass_truncation {base P B : Finset ℕ} (dis : Disjoint P B) (w : ℕ→ℝ)
    (hw : ∀ q∈P,0≤w q) (a b : ℝ) (hb : 0≤b) (wc : ∀ q∈B,w q=b)
    (pr : ∀ q∈B,q.Prime) (n d : ℕ) (cop : ∀q∈B,d.Coprime q)
    (u : Bool) (j : ℕ) (hj : legal u j B.card) :
    sign u * JointMass.multiples n d (weighted base (P∪B) w n a) ≤
    (∑ i∈range (j+1),sign (FiniteSieve.flip u i)*JointMass.layer n d B i (weighted base P w n (a-i*b)))+
      max 0 ((j+1:ℕ)*b-a)*JointMass.layer n d B (j+1) (oldWeight n (base∪P)) := by
  classical
  simp only [JointMass.layer,←JointMass.subset_layer n d _ B _ cop]
  unfold JointMass.multiples
  simp only [mul_sum]
  rw [sum_comm,←sum_add_distrib]
  apply sum_le_sum
  intro m hm
  by_cases divides : d∣m
  · simp only [if_pos divides]
    have nn : 0≤oldWeight n base m := by
      unfold oldWeight
      split_ifs
      · exact div_nonneg (mul_nonneg (by norm_num) (le_max_left ..)) (FiniteTriangle.radius_pos n).le
      · rfl
    have hit : (hits P m).card=0 ↔ Rough P m := by simp [Rough,hits,filter_eq_empty_iff]
    have join : Rough (base∪P) m ↔ Rough base m ∧ Rough P m := by
      simp only [Rough,mem_union];aesop
    have empty : oldWeight n (base∪P) m=oldWeight n base m*(if (hits P m).card=0 then 1 else 0) := by
      by_cases l : Rough base m <;> by_cases r : Rough P m <;> simp [oldWeight,join,l,r,hit]
    have point:=mul_le_mul_of_nonneg_left (old_legal dis m w hw a b hb wc pr u j hj) nn
    rw [empty]
    simp only [mul_add,mul_sum] at point
    convert point using 1
    · unfold weighted;ring
    · apply congrArg₂ (·+·)
      · apply sum_congr rfl;intro i hi;unfold weighted;ring
      · ring
  · simp [divides]

/-- The residual mark is affine in its free parameter even when it is negative.
This permits several selected-factor counts to share a stored row. -/
theorem actual_translate (P : Finset ℕ) (w : ℕ→ℝ) (m : ℕ) (a t : ℝ) :
    actual P w m (a+t)=actual P w m a+
      t*(if (hits P m).card=0 then 1 else 0) := by
  let S:=hits P m
  change (if S.card=0 then 1 else 0)*(a+t)+_ =
    (if S.card=0 then 1 else 0)*a+_+t*(if S.card=0 then 1 else 0)
  ring

theorem actual_fallback {P : Finset ℕ} {w : ℕ→ℝ} {b : ℝ}
    (hw : ∀ q∈P,0≤w q ∧ w q≤b) (hb : 0≤b) (m : ℕ) (a : ℝ) :
    let z : ℝ:=if (hits P m).card=0 then 1 else 0
    actual P w m a ≤ b+(a-b)*z ∧ -actual P w m a ≤ -a*z := by
  let S:=hits P m
  change ((if S.card=0 then 1 else 0)*a+(if S.card=1 then ∑ q∈S,w q else 0)≤_) ∧ _
  rcases Nat.lt_trichotomy S.card 1 with hz|one|many
  · have t : S.card=0 := by omega
    change _ ∧ -((if S.card=0 then 1 else 0)*a+(if S.card=1 then ∑q∈S,w q else 0))≤_
    change _ ≤ b+(a-b)*(if S.card=0 then 1 else 0) ∧ _ ≤ -a*(if S.card=0 then 1 else 0)
    simp [t]
  · obtain ⟨q,eq⟩ := card_eq_one.mp one
    have mem : q∈hits P m := by change q∈S;simp [eq]
    obtain ⟨l,h⟩:=hw q (mem_filter.mp mem).1
    change _ ≤ b+(a-b)*(if S.card=0 then 1 else 0) ∧
      -((if S.card=0 then 1 else 0)*a+(if S.card=1 then ∑q∈S,w q else 0)) ≤ -a*(if S.card=0 then 1 else 0)
    simpa [eq] using And.intro h l
  · change _ ≤ b+(a-b)*(if S.card=0 then 1 else 0) ∧
      -((if S.card=0 then 1 else 0)*a+(if S.card=1 then ∑ q∈S,w q else 0)) ≤ -a*(if S.card=0 then 1 else 0)
    simp [show S.card≠0 by omega,show S.card≠1 by omega,hb]

end
end LegendreP2.Joint
