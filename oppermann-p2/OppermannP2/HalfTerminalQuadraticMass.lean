import OppermannP2.HalfTerminalQuadratic
import OppermannP2.HalfJointChannelMass
import Mathlib.Algebra.BigOperators.Associated

/-! The quadratic terminal candidate on the two actual half-windows. -/

namespace OppermannP2.HalfTerminalQuadratic

open Finset LegendreP2 LegendreP2.Joint
open HalfJoint (jointWeight hard_union)
open HalfGreaves.Recurrence (hardWeight hardWeight_nonneg multiples layer subset_layer)
open SieveMass (halfInterval)
open private update from LegendreP2.Joint

private theorem oldWeight_actual (P : Finset ℕ) (w : ℕ→ℝ) (m : ℕ) (a : ℝ) :
    oldWeight (decide ((hits P m).card=0)) (singleWeight (hits P m) w) a = actual P w m a := by
  by_cases empty : (hits P m).card=0
  · simp [oldWeight,actual,emptyWeight,singleWeight,value,empty]
  · simp [oldWeight,actual,emptyWeight,value,empty]

private theorem newWeight_actual (P : Finset ℕ) (w : ℕ→ℝ) (m k : ℕ) (a b : ℝ) :
    newWeight (decide ((hits P m).card=0)) (singleWeight (hits P m) w) a b k =
      afterBlock (emptyWeight (hits P m)) (singleWeight (hits P m) w) a b k := by
  cases k with
  | zero => exact oldWeight_actual P w m a
  | succ k =>
    cases k with
    | zero => by_cases empty : (hits P m).card=0 <;> simp [newWeight,emptyWeight,afterBlock,empty]
    | succ k => simp [newWeight,afterBlock]

theorem actual_upper {P B : Finset ℕ} (dis : Disjoint P B) (w : ℕ→ℝ)
    (nonnegative : ∀ p∈P,0≤w p) {R a b M m : ℕ} (positive : 0<R) (fits : b≤a)
    (mark : ∀ p∈B,w p=b) (pr : ∀ p∈B,p.Prime) (count : (hits B m).card≤M) :
    actual (P∪B) w m a ≤ actual P w m a-
      alpha R*(primeSubsetCount B m 1)*actual P w m (firstResidual R a b)+
      beta R*(primeSubsetCount B m 2)*actual P w m (secondResidual R a (firstResidual R a b) M) := by
  have old_nonnegative : 0 ≤ singleWeight (hits P m) w := by
    unfold singleWeight
    split
    · exact Finset.sum_nonneg fun p hp => nonnegative p (mem_filter.mp hp).1
    · exact le_rfl
  have estimate := marked_upper_from_residuals (R:=R) (a:=a) (b:=b) positive count fits
    (decide ((hits P m).card=0)) old_nonnegative
  simp only [oldWeight_actual, newWeight_actual] at estimate
  rw [update dis m w a b mark]
  simpa only [primeSubsetCount_eq_choose B m _ pr,Nat.choose_one_right,hits] using estimate

private theorem layer_majorant {support B : Finset ℕ} {R d : ℕ} {g f₀ f₁ f₂ : ℕ→ℝ}
    (cop : ∀ p∈B,d.Coprime p)
    (point : ∀ m∈support, d∣m → g m ≤ f₀ m-alpha R*primeSubsetCount B m 1*f₁ m+
      beta R*primeSubsetCount B m 2*f₂ m) :
    multiples support d g ≤ multiples support d f₀-
      alpha R*layer support d B 1 f₁+beta R*layer support d B 2 f₂ := by
  classical
  simp only [layer]
  rw [←subset_layer support d 1 B _ cop, ←subset_layer support d 2 B _ cop]
  unfold multiples
  rw [mul_sum,mul_sum,←sum_sub_distrib,←sum_add_distrib]
  apply sum_le_sum
  intro m hm
  by_cases divides : d∣m
  · simp only [ite_eq_left divides]
    refine (point m hm divides).trans_eq ?_
    ring
  · simp [divides]

/-- The first and second moments become layers at actual prime-product moduli. -/
theorem mass_upper {base P B : Finset ℕ} (dis : Disjoint P B) (w : ℕ→ℝ)
    (nonnegative : ∀ p∈P,0≤w p) {R a b M n A d : ℕ} (positive : 0<R) (fits : b≤a)
    (mark : ∀ p∈B,w p=b) (pr : ∀ p∈B,p.Prime) (cop : ∀ p∈B,d.Coprime p)
    (count : ∀ m∈halfInterval n A, d∣m → (hits B m).card≤M) :
    multiples (halfInterval n A) d (jointWeight n A base (P∪B) w a) ≤
    multiples (halfInterval n A) d (jointWeight n A base P w a)-
      alpha R*layer (halfInterval n A) d B 1 (jointWeight n A base P w (firstResidual R a b))+
      beta R*layer (halfInterval n A) d B 2 (jointWeight n A base P w (secondResidual R a (firstResidual R a b) M)) :=
  layer_majorant cop (fun m hm divides => by
    unfold jointWeight
    have bound := mul_le_mul_of_nonneg_left (actual_upper dis w nonnegative positive fits mark pr
      (count m hm divides)) (hardWeight_nonneg n A base m)
    refine bound.trans_eq ?_
    ring)

theorem hard_mass_upper {P B : Finset ℕ} {R n A d : ℕ} (positive : 0<R)
    (pr : ∀ p∈B,p.Prime) (cop : ∀ p∈B,d.Coprime p) :
    multiples (halfInterval n A) d (hardWeight n A (P∪B)) ≤
      multiples (halfInterval n A) d (hardWeight n A P)-
      alpha R*layer (halfInterval n A) d B 1 (hardWeight n A P)+
      beta R*layer (halfInterval n A) d B 2 (hardWeight n A P) := by
  apply layer_majorant cop
  intro m _ _
  rw [hard_union,primeSubsetCount_eq_choose B m 1 pr,primeSubsetCount_eq_choose B m 2 pr,
    Nat.choose_one_right]
  have bound := mul_le_mul_of_nonneg_left (blockUpper_ge_empty positive (hits B m).card)
    (hardWeight_nonneg n A P m)
  unfold blockUpper hits at bound
  refine bound.trans_eq ?_
  ring

/-- Each hit uses a distinct dividing prime, so the score of their product
bounds how many times the current block can contribute. -/
theorem hit_count_bound {B : Finset ℕ} {m minimum extent : ℕ}
    (positive : 0 < minimum) (mpos : 0 < m) (size : m^128 ≤ 2^extent)
    (pr : ∀ p∈B,p.Prime) (low : ∀ p∈B,2^minimum ≤ p^128) :
    (hits B m).card ≤ min (extent/minimum) B.card := by
  apply le_min _ (card_le_card (filter_subset _ _))
  apply (Nat.le_div_iff_mul_le positive).mpr
  apply (Nat.pow_le_pow_iff_right (by decide : (1:ℕ)<2)).mp
  let P := hits B m
  have hp (p : ℕ) (hm : p∈P) := mem_filter.mp hm
  have divides : (∏ p ∈ P,p) ∣ m :=
    Finset.prod_primes_dvd m (fun p pm => (pr p (hp p pm).1).prime) (fun p pm => (hp p pm).2)
  calc
    (2:ℕ)^(P.card*minimum) = ∏ _p ∈ P, (2:ℕ)^minimum := by
      rw [prod_const, Nat.mul_comm P.card minimum, pow_mul]
    _ ≤ ∏ p ∈ P,p^128 := Finset.prod_le_prod' (fun p h => low p (hp p h).1)
    _ = (∏ p ∈ P,p)^128 := Finset.prod_pow P 128 id
    _ ≤ m^128 := Nat.pow_le_pow_left (Nat.le_of_dvd mpos divides) _
    _ ≤ _ := size

theorem half_hit_count {B : Finset ℕ} {n A m lower upper minimum : ℕ}
    (positive : 0 < minimum) (row : InFiniteScore lower upper n) (member : m∈halfInterval n A)
    (side : A=n^2 ∨ A=n*(n+1)) (pr : ∀ p∈B,p.Prime) (low : ∀ p∈B,2^minimum ≤ p^128) :
    (hits B m).card ≤ min ((2*upper)/minimum) B.card := by
  obtain ⟨lo,hi⟩ := mem_Ioo.mp member
  have half : 2*halfRadius n ≤ n := by unfold halfRadius; omega
  have right : A+n ≤ (n+1)^2 := by
    rcases side with rfl|rfl <;> nlinarith only [Nat.zero_le n]
  have bound : m ≤ (n+1)^2 := (hi.le.trans (Nat.add_le_add_left half _)).trans right
  have elevated := Nat.pow_le_pow_left bound 128
  rw [←pow_mul, Nat.mul_comm 2 128, pow_mul] at elevated
  have size : m^128≤2^(2*upper) := by
    rw [Nat.mul_comm 2 upper,pow_mul]
    exact elevated.trans (Nat.pow_le_pow_left row.2 2)
  exact hit_count_bound positive ((Nat.zero_le A).trans_lt lo) size pr low

#print axioms actual_upper
#print axioms mass_upper
#print axioms hard_mass_upper
#print axioms half_hit_count

end OppermannP2.HalfTerminalQuadratic
