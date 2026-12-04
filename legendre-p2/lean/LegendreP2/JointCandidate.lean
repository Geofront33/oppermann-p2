module

public import LegendreP2.JointTruncation
public import LegendreP2.GreavesGroups

@[expose] public section

namespace LegendreP2.Joint
open Finset FiniteSieve FiniteTriangle BlockSieve
noncomputable section

def signedMass (Q n d : ℕ) (f : ℕ→ℝ) (u : Bool) : ℝ :=
  (Q:ℝ)*((d:ℝ)/H n)*(sign u*JointMass.multiples n d f)

private theorem scale_nonneg (Q n d : ℕ) : 0≤(Q:ℝ)*((d:ℝ)/H n) :=
  mul_nonneg (Nat.cast_nonneg _) (div_nonneg (Nat.cast_nonneg _) (by unfold H;positivity))

theorem subset_cost {n d Q i : ℕ} (B : Finset ℕ) (pr : ∀q∈B,q.Prime) (f : ℕ→ℝ)
    (u : Bool) (c : ℤ) (old : ∀ U∈B.powersetCard i,signedMass Q n (d*divisor U) f u≤c) :
    (Q:ℝ)*((d:ℝ)/H n)*(sign u*JointMass.layer n d B i f)≤coeff B i*c := by
  classical
  unfold JointMass.layer coeff
  rw [sum_mul,mul_sum,mul_sum]
  apply sum_le_sum
  intro U hu
  have vp : 0<divisor U := prod_pos fun q hq=>(pr q ((mem_powersetCard.mp hu).1 hq)).pos
  have hv : 0<(divisor U:ℝ):=by exact_mod_cast vp
  have step:=old U hu
  unfold signedMass at step
  rw [Nat.cast_mul] at step
  rw [inv_mul_eq_div,le_div_iff₀ hv]
  change (Q:ℝ)*((d:ℝ)/H n)*(sign u*JointMass.multiples n (d*divisor U) f)*(divisor U:ℝ)≤_
  convert step using 1;ring

private theorem outward {Q top : ℕ} {B : Finset ℕ} {g : Group}
    (cert : Greaves.GroupCertificate Q top B g 1) (hQ : 0<Q) (z : ℤ) {i : ℕ}
    (hi : i*g.score≤top) : coeff B i*z ≤(addterm Q g z i:ℝ) := by
  obtain ⟨l,h⟩:=cert.enclosure i hi
  simp only [one_pow,one_mul] at l h
  apply le_trans _ (ceilZ_bound _ hQ)
  rw [le_div_iff₀ (by exact_mod_cast hQ)]
  by_cases hz : 0≤z
  · rw [if_pos hz];push_cast
    linarith only [mul_le_mul_of_nonneg_right h (by exact_mod_cast hz : (0:ℝ)≤z)]
  · rw [if_neg hz];push_cast
    linarith only [mul_le_mul_of_nonpos_right l (by exact_mod_cast le_of_not_ge hz : (z:ℝ)≤0)]

/-- A single joint Bonferroni candidate, evaluated in integer units before
division by the marking height. A zero correction consumes no further cell. -/
theorem candidate {Q n d top : ℕ} {base P B : Finset ℕ} {g : Group} (u : Bool) (j : ℕ)
    (dis : Disjoint P B) (w : ℕ→ℝ) (hw : ∀ q∈P,0≤w q) (a b : ℤ) (hb : 0≤b)
    (wc : ∀ q∈B,w q=b) (cert : Greaves.GroupCertificate Q top B g 1) (hQ : 0<Q)
    (cop : ∀q∈B,d.Coprime q) (hj : legal u j B.card) (lim : j*g.score≤top)
    (price : ℕ→ℤ) (zero : ℤ)
    (old : ∀ i≤j,∀ U∈B.powersetCard i,
       signedMass Q n (d*divisor U) (weighted base P w n ((a:ℝ)-i*b)) (FiniteSieve.flip u i)≤price i)
    (corr : (0 < ((j+1:ℕ):ℤ)*b-a) →
        (j+1)*g.score≤top ∧ ∀U∈B.powersetCard (j+1),signedMass Q n (d*divisor U) (oldWeight n (base∪P)) true≤zero) :
    signedMass Q n d (weighted base (P∪B) w n a) u ≤
      ((∑ i∈range (j+1),if i=0 then price i else addterm Q g (price i) i)+
       max 0 (((j+1:ℕ):ℤ)*b-a)*addterm Q g zero (j+1):ℤ) := by
  have p:=mass_truncation (base:=base) dis w hw a b (by exact_mod_cast hb) wc cert.primes n d cop u j hj
  apply (mul_le_mul_of_nonneg_left p (scale_nonneg Q n d)).trans
  rw [mul_add,mul_sum,Int.cast_add,Int.cast_sum]
  apply add_le_add
  · apply sum_le_sum
    intro i hi
    have ij:=Nat.lt_succ_iff.mp (mem_range.mp hi)
    have v:=subset_cost B cert.primes _ _ (price i) (old i ij)
    by_cases z : i=0
    · subst i;simp [coeff,divisor] at v ⊢;exact v
    · rw [if_neg z]
      exact v.trans (outward cert hQ _ ((Nat.mul_le_mul_right g.score ij).trans lim))
  · let coeffR : ℝ:=max 0 (((j+1:ℕ):ℝ)*b-a)
    let elem:=JointMass.layer n d B (j+1) (oldWeight n (base∪P))
    let hscale : ℝ := (Q:ℝ)*((d:ℝ)/H n)
    rw [Int.cast_mul,Int.cast_max,Int.cast_zero,Int.cast_sub,Int.cast_mul,Int.cast_natCast]
    by_cases active : 0<((j+1:ℕ):ℤ)*b-a
    · obtain ⟨bound,wit⟩:=corr active
      have v:=subset_cost B cert.primes (oldWeight n (base∪P)) true zero wit
      have raised :=v.trans (outward cert hQ _ bound)
      change hscale*(1*elem)≤_ at raised
      change hscale*(coeffR*elem)≤coeffR*_
      calc
        _ = coeffR*(hscale*(1*elem)) := by ring
        _ ≤ _ := mul_le_mul_of_nonneg_left raised (le_max_left ..)
    · have z : ((j+1:ℕ):ℝ)*b-a≤0 := by exact_mod_cast le_of_not_gt active
      change hscale*(coeffR*elem)≤coeffR*_
      have null : coeffR=0 := max_eq_left z
      rw [null];simp

end
end LegendreP2.Joint
