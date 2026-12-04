module

public import LegendreP2.JointCandidate

@[expose] public section

namespace LegendreP2.Joint
open Finset FiniteSieve FiniteTriangle BlockSieve
noncomputable section

def linear (c x y : ℤ) : ℤ := if 0≤c then c*x else -c*y

theorem linear_ge {u : ℝ} {x y c : ℤ} (px : u≤x) (ny : -u≤y) :
    (c:ℝ)*u ≤ linear c x y := by
  by_cases pos : 0≤c
  · simpa only [linear,if_pos pos,Int.cast_mul] using
      mul_le_mul_of_nonneg_left px (by exact_mod_cast pos : 0≤(c:ℝ))
  · have h:=mul_le_mul_of_nonneg_left ny (by exact_mod_cast neg_nonneg.mpr (le_of_not_ge pos) : 0≤(-(c:ℤ):ℝ))
    rw [linear,if_neg pos,Int.cast_mul,Int.cast_neg]
    push_cast at h;linarith only [h]

def emptyMass (Q n d : ℕ) (P : Finset ℕ) := signedMass Q n d (oldWeight n P) true
def jointMass (Q n d : ℕ) (A B : Finset ℕ) (w : ℕ→ℝ) (a : ℤ) :=
  signedMass Q n d (weighted A B w n a) true

theorem signed_eq (Q n d : ℕ) (f : ℕ→ℝ) (u : Bool) :
    signedMass Q n d f u=sign u*signedMass Q n d f true := by
  unfold signedMass
  cases u <;> simp [sign] <;> ring

theorem empty_union (base P : Finset ℕ) (n m : ℕ) :
    oldWeight n (base∪P) m=oldWeight n base m*(if (hits P m).card=0 then 1 else 0) := by
  classical
  have hit : (hits P m).card=0 ↔ Rough P m := by simp [Rough,hits,filter_eq_empty_iff]
  have join : Rough (base∪P) m ↔ Rough base m ∧ Rough P m := by simp only [Rough,mem_union];aesop
  by_cases l : Rough base m <;> by_cases r : Rough P m <;> simp [oldWeight,join,l,r,hit]

theorem joint_shift (Q n d : ℕ) (A P : Finset ℕ) (w : ℕ→ℝ) (a t : ℤ) :
    jointMass Q n d A P w (a+t)=jointMass Q n d A P w a+t*emptyMass Q n d (A∪P) := by
  have h : JointMass.multiples n d (weighted A P w n (a+t:ℤ))=
       JointMass.multiples n d (weighted A P w n a)+(t:ℝ)*JointMass.multiples n d (oldWeight n (A∪P)) := by
    unfold JointMass.multiples
    rw [mul_sum,←sum_add_distrib]
    apply sum_congr rfl
    intro m hm
    by_cases dv : d∣m
    · simp only [if_pos dv,weighted,Int.cast_add,actual_translate,empty_union]
      ring
    · simp [dv]
  unfold jointMass emptyMass signedMass
  rw [h];ring

theorem joint_start (Q n d : ℕ) (A : Finset ℕ) (w : ℕ→ℝ) (a : ℤ) :
    jointMass Q n d A ∅ w a=a*emptyMass Q n d A := by
  have h : JointMass.multiples n d (weighted A ∅ w n a)=(a:ℝ)*JointMass.multiples n d (oldWeight n A) := by
    unfold JointMass.multiples
    rw [mul_sum]
    apply sum_congr rfl
    intro m hm
    have e : actual ∅ w m a=a := by change (if (hits ∅ m).card=0 then 1 else 0)*(a:ℝ)+
        (if (hits ∅ m).card=1 then ∑ q∈hits ∅ m,w q else 0)=a;simp [hits]
    by_cases div : d∣m <;> simp [div,weighted,e,mul_comm]
  unfold jointMass emptyMass signedMass
  rw [h];ring

theorem fallback_mass {b : ℤ} (hb : 0≤b) {A P : Finset ℕ} (n Q d : ℕ)
    (w : ℕ→ℝ) (hw : ∀q∈P,0≤w q ∧ w q≤b) (a : ℤ) :
    jointMass Q n d A P w a ≤ b*emptyMass Q n d A+((a:ℝ)-b)*emptyMass Q n d (A∪P) ∧
    -jointMass Q n d A P w a ≤ -(a:ℝ)*emptyMass Q n d (A∪P) := by
  classical
  let t:=fun m=>oldWeight n A m
  have nn (m : ℕ) : 0≤t m := by
    unfold t oldWeight;split_ifs
    · exact div_nonneg (mul_nonneg (by norm_num) (le_max_left ..)) (radius_pos n).le
    · rfl
  let c:=(Q:ℝ)*((d:ℝ)/H n)
  have nc : 0≤c:=mul_nonneg (Nat.cast_nonneg _) (div_nonneg (Nat.cast_nonneg _) (by unfold H;positivity))
  have x : JointMass.multiples n d (weighted A P w n a) ≤
      (b:ℝ)*JointMass.multiples n d t+((a:ℝ)-b)*JointMass.multiples n d (oldWeight n (A∪P)) := by
    unfold JointMass.multiples;rw [mul_sum,mul_sum,←sum_add_distrib]
    apply sum_le_sum;intro m hm
    by_cases div : d∣m
    · simp only [if_pos div,weighted,empty_union]
      have h:=mul_le_mul_of_nonneg_left (actual_fallback hw (by exact_mod_cast hb) m a).1 (nn m)
      dsimp only [t] at h ⊢;linarith only [h]
    · simp [div]
  have y : -(JointMass.multiples n d (weighted A P w n a)) ≤
      -(a:ℝ)*JointMass.multiples n d (oldWeight n (A∪P)) := by
    unfold JointMass.multiples;rw [←sum_neg_distrib,mul_sum]
    apply sum_le_sum;intro m hm
    by_cases div : d∣m
    · simp only [if_pos div,weighted,empty_union]
      have h:=mul_le_mul_of_nonneg_left (actual_fallback hw (by exact_mod_cast hb) m a).2 (nn m)
      dsimp only [t] at h ⊢;linarith only [h]
    · simp [div]
  change c*(1*_) ≤ _*(c*(1*_))+_*(c*(1*_)) ∧ -(c*(1*_)) ≤ _*(c*(1*_))
  constructor
  · linarith only [mul_le_mul_of_nonneg_left x nc]
  · linarith only [mul_le_mul_of_nonneg_left y nc]

end
end LegendreP2.Joint
