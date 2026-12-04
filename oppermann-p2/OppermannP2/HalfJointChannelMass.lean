import OppermannP2.HalfJointHard
import LegendreP2.DirectJointCandidates

/-! Joint residuals on either actual half-window, with the same directed
integer channel prices as the finite joint sieve. -/

namespace OppermannP2.HalfJoint

open Finset LegendreP2 LegendreP2.FiniteSieve LegendreP2.Joint
open LegendreP2.BlockSieve (Rough coeff divisor)
open HalfGreaves.Recurrence (WeightedSound hardWeight hardWeight_nonneg multiples softMass layer subset_layer)
open SieveMass (halfInterval)

noncomputable section

abbrev width (n : ℕ) : ℝ := ((2*halfRadius n:ℕ):ℝ)

def jointWeight (n A : ℕ) (base P : Finset ℕ) (w : ℕ→ℝ) (r : ℝ) (m : ℕ) : ℝ :=
  hardWeight n A base m*actual P w m r

def signed (Q n A d : ℕ) (f : ℕ→ℝ) (u : Bool) : ℝ :=
  (Q:ℝ)*((d:ℝ)/width n)*(sign u*multiples (halfInterval n A) d f)

def hardMass (Q n A d : ℕ) (P : Finset ℕ) : ℝ := signed Q n A d (hardWeight n A P) true

theorem hard_union (n A : ℕ) (base P : Finset ℕ) (m : ℕ) :
    hardWeight n A (base∪P) m =
      hardWeight n A base m*(if (hits P m).card=0 then 1 else 0) := by
  classical
  have hit : (hits P m).card=0 ↔ Rough P m := by simp [Rough,hits,filter_eq_empty_iff]
  have joined : Rough (base∪P) m ↔ Rough base m ∧ Rough P m := by
    simp only [Rough,mem_union]
    aesop
  by_cases left : Rough base m <;> by_cases right : Rough P m <;>
    simp [hardWeight,joined,left,right,hit]

theorem signed_eq_hard (Q n A d : ℕ) (f : ℕ→ℝ) (u : Bool) :
    signed Q n A d f u=sign u*signed Q n A d f true := by
  unfold signed
  cases u <;> simp [sign]

theorem hardMass_bounds {Q n A top d s : ℕ} {P : Finset ℕ} {t : Table}
    (sound : WeightedSound Q (halfInterval n A) (width n) top P (hardWeight n A P) t)
    (pos : 0<d) (live : s≤top) (cap : d^128≤2^s) (cop : ∀q∈P,d.Coprime q) :
    hardMass Q n A d P ≤ t.pos s ∧ -hardMass Q n A d P ≤ t.neg s := by
  have upper := sound d s pos live cap cop true
  have lower := sound d s pos live cap cop false
  unfold hardMass signed
  simp only [sign,ite_true,one_mul]
  simp only [Table.atSign,sign,ite_true,softMass] at upper
  simp only [Table.atSign,sign,ite_false,Bool.false_eq_true,softMass] at lower
  constructor <;> linarith only [upper,lower]

theorem signed_empty (Q n A d : ℕ) (P : Finset ℕ) (w : ℕ→ℝ) (r : ℝ) :
    signed Q n A d (jointWeight n A P ∅ w r) true=r*hardMass Q n A d P := by
  have sum : multiples (halfInterval n A) d (jointWeight n A P ∅ w r) =
      r*multiples (halfInterval n A) d (hardWeight n A P) := by
    unfold multiples
    rw [mul_sum]
    apply sum_congr rfl
    intro m _
    have empty : actual ∅ w m r=r := by
      change (if (hits ∅ m).card=0 then 1 else 0)*r+
        (if (hits ∅ m).card=1 then ∑ q∈hits ∅ m,w q else 0)=r
      simp [hits]
    by_cases div : d∣m <;> simp [div,jointWeight,empty,mul_comm]
  unfold hardMass signed
  rw [sum]
  ring

/-- Shifting the residual parameter adds exactly its shift times the mass
where none of the already marked primes divides the integer. -/
theorem signed_translate (Q n A d : ℕ) (base P : Finset ℕ) (w : ℕ→ℝ)
    (r t : ℝ) (u : Bool) :
    signed Q n A d (jointWeight n A base P w (r+t)) u =
      signed Q n A d (jointWeight n A base P w r) u + sign u*t*hardMass Q n A d (base∪P) := by
  have sum : multiples (halfInterval n A) d (jointWeight n A base P w (r+t)) =
      multiples (halfInterval n A) d (jointWeight n A base P w r) +
        t*multiples (halfInterval n A) d (hardWeight n A (base∪P)) := by
    unfold multiples
    rw [mul_sum,←sum_add_distrib]
    apply sum_congr rfl
    intro m _
    by_cases div : d∣m
    · simp only [ite_eq_left div,jointWeight,actual_translate,hard_union]
      ring
    · simp [div]
  unfold hardMass signed
  simp only [sign,ite_true,one_mul]
  rw [sum]
  ring

theorem signed_translate_bound {Q n A d : ℕ} {base P : Finset ℕ} {w : ℕ→ℝ}
    {r : ℝ} {u : Bool} {increment price upper lower : ℤ}
    (atResidual : signed Q n A d (jointWeight n A base P w r) u ≤ price)
    (pos : hardMass Q n A d (base∪P) ≤ upper)
    (neg : -hardMass Q n A d (base∪P) ≤ lower) :
    signed Q n A d (jointWeight n A base P w (r+increment)) u ≤
      (price+linear (if u then increment else -increment) upper lower:ℤ) := by
  rw [signed_translate,Int.cast_add]
  apply add_le_add atResidual
  cases u
  · simpa only [sign,Bool.false_eq_true,ite_false,neg_one_mul,Int.cast_neg] using
      (linear_ge (c:=-increment) pos neg)
  · simpa only [sign,ite_true,one_mul] using
      (linear_ge (c:=increment) pos neg)

/-- The all-hit and zero-hit fallback inequalities before outward rounding. -/
theorem signed_fallback {b : ℝ} (hb : 0≤b) {base P : Finset ℕ} (Q n A d : ℕ)
    (w : ℕ→ℝ) (hw : ∀q∈P,0≤w q ∧ w q≤b) (r : ℝ) :
    signed Q n A d (jointWeight n A base P w r) true ≤
      b*hardMass Q n A d base+(r-b)*hardMass Q n A d (base∪P) ∧
    -signed Q n A d (jointWeight n A base P w r) true ≤ -r*hardMass Q n A d (base∪P) := by
  let c := (Q:ℝ)*((d:ℝ)/width n)
  have nonneg : 0≤c := by dsimp [c,width]; positivity
  have upper : multiples (halfInterval n A) d (jointWeight n A base P w r) ≤
      b*multiples (halfInterval n A) d (hardWeight n A base) +
      (r-b)*multiples (halfInterval n A) d (hardWeight n A (base∪P)) := by
    unfold multiples
    rw [mul_sum,mul_sum,←sum_add_distrib]
    apply sum_le_sum
    intro m _
    by_cases div : d∣m
    · simp only [ite_eq_left div,jointWeight,hard_union]
      have found := mul_le_mul_of_nonneg_left (actual_fallback hw hb m r).1
        (hardWeight_nonneg n A base m)
      linarith only [found]
    · simp [div]
  have lower : -multiples (halfInterval n A) d (jointWeight n A base P w r) ≤
      -r*multiples (halfInterval n A) d (hardWeight n A (base∪P)) := by
    unfold multiples
    rw [←sum_neg_distrib,mul_sum]
    apply sum_le_sum
    intro m _
    by_cases div : d∣m
    · simp only [ite_eq_left div,jointWeight,hard_union]
      have found := mul_le_mul_of_nonneg_left (actual_fallback hw hb m r).2
        (hardWeight_nonneg n A base m)
      linarith only [found]
    · simp [div]
  unfold hardMass signed
  simp only [sign,ite_true,one_mul]
  change c*_ ≤ _*(c*_)+_*(c*_) ∧ -(c*_) ≤ _*(c*_)
  exact ⟨by linarith only [mul_le_mul_of_nonneg_left upper nonneg],
    by linarith only [mul_le_mul_of_nonneg_left lower nonneg]⟩

/-- The residual truncation and next-layer correction at actual product moduli. -/
theorem channel_mass_truncation {base P B : Finset ℕ} (dis : Disjoint P B) (w : ℕ→ℝ)
    (hw : ∀ q∈P,0≤w q) (r b : ℝ) (hb : 0≤b) (wc : ∀ q∈B,w q=b)
    (pr : ∀ q∈B,q.Prime) (n A d : ℕ) (cop : ∀q∈B,d.Coprime q)
    (u : Bool) (j : ℕ) (hj : legal u j B.card) :
    sign u * multiples (halfInterval n A) d (jointWeight n A base (P∪B) w r) ≤
      (∑ i∈range (j+1),sign (flip u i)*layer (halfInterval n A) d B i
        (jointWeight n A base P w (r-i*b)))+
      max 0 ((j+1:ℕ)*b-r)*layer (halfInterval n A) d B (j+1) (hardWeight n A (base∪P)) := by
  classical
  simp only [layer,←subset_layer (halfInterval n A) d _ B _ cop]
  unfold multiples
  simp only [mul_sum]
  rw [sum_comm,←sum_add_distrib]
  apply sum_le_sum
  intro m _
  by_cases divides : d∣m
  · simp only [ite_eq_left divides]
    have point := mul_le_mul_of_nonneg_left (old_legal dis m w hw r b hb wc pr u j hj)
      (hardWeight_nonneg n A base m)
    rw [hard_union]
    simp only [mul_add,mul_sum] at point
    convert point using 1
    · unfold jointWeight
      ring
    · apply congrArg₂ (·+·)
      · apply sum_congr rfl
        intro i _
        unfold jointWeight
        ring
      · ring
  · simp [divides]

theorem signed_layer_cost {n A d Q i : ℕ} (B : Finset ℕ) (pr : ∀q∈B,q.Prime) (f : ℕ→ℝ)
    (u : Bool) (c : ℤ) (old : ∀ U∈B.powersetCard i,signed Q n A (d*divisor U) f u≤c) :
    (Q:ℝ)*((d:ℝ)/width n)*(sign u*layer (halfInterval n A) d B i f)≤coeff B i*c := by
  classical
  unfold layer coeff
  rw [sum_mul,mul_sum,mul_sum]
  apply sum_le_sum
  intro U hu
  have vp : 0<divisor U := prod_pos fun q hq => (pr q ((mem_powersetCard.mp hu).1 hq)).pos
  have hp : 0<(divisor U:ℝ) := by exact_mod_cast vp
  have step := old U hu
  unfold signed at step
  rw [Nat.cast_mul] at step
  rw [inv_mul_eq_div,le_div_iff₀ hp]
  change (Q:ℝ)*((d:ℝ)/width n)*(sign u*multiples (halfInterval n A) (d*divisor U) f)*
    (divisor U:ℝ)≤_
  convert step using 1
  ring

#print axioms signed_fallback
#print axioms signed_translate_bound
#print axioms channel_mass_truncation
#print axioms signed_layer_cost

end

end OppermannP2.HalfJoint
