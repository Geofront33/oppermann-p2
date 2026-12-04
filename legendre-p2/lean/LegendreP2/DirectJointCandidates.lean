module

public import LegendreP2.JointLinear

@[expose] public section

namespace LegendreP2.Joint.Direct25

open Finset FiniteSieve FiniteTriangle BlockSieve
noncomputable section

/-- Multiply a signed bound by the scale used by each channel. -/
def charge (a p n : ℤ) (Y : ℕ) : ℤ := ceilZ (linear a p n) Y

theorem charge_bound {u : ℝ} {p n : ℤ} (hp : u ≤ p) (hn : -u ≤ n)
    (a : ℤ) {Y : ℕ} (hY : 0 < Y) :
    (a:ℝ)*u ≤ (Y:ℝ)*charge a p n Y := by
  have h := (div_le_iff₀ (Nat.cast_pos.mpr hY)).mp (ceilZ_bound (linear a p n) hY)
  exact (linear_ge hp hn).trans (by simpa only [charge,mul_comm] using h)

private theorem enclosure {Q top : ℕ} {B : Finset ℕ} {g : Group}
    (cert : Greaves.GroupCertificate Q top B g 1) (hQ : 0<Q)
    {j : ℕ} (hj : j*g.score ≤ top) (c : ℤ) :
    coeff B j*c ≤ (addterm Q g c j : ℝ) := by
  obtain ⟨lo,hi⟩ := cert.enclosure j hj
  simp only [one_pow,one_mul] at lo hi
  apply le_trans _ (ceilZ_bound _ hQ)
  rw [le_div_iff₀ (Nat.cast_pos.mpr hQ)]
  by_cases pos : 0≤c
  · rw [ite_eq_left pos]
    push_cast
    linarith only [mul_le_mul_of_nonneg_right hi (by exact_mod_cast pos : 0≤(c:ℝ))]
  · rw [ite_eq_right pos]
    push_cast
    linarith only [mul_le_mul_of_nonpos_right lo (by exact_mod_cast le_of_not_ge pos : (c:ℝ)≤0)]

/-- The signed integer fee for one term of the channel recurrence. -/
def term (Q : ℕ) (g : Group) (p : ℕ → ℤ) (i : ℕ) :=
  if i=0 then p 0 else addterm Q g (p i) i

/-- Each previous channel is already rounded in units 1/Y. Full enumeration
eliminates the correction, including when the next index lies off the grid. -/
theorem candidate {Q n d top Y : ℕ} {base P B : Finset ℕ} {g : Group}
    (u : Bool) (j : ℕ) (dis : Disjoint P B) (w : ℕ→ℝ) (hw : ∀ q∈P,0≤w q)
    (a b : ℤ) (hb : 0≤b) (wc : ∀ q∈B,w q=b)
    (cert : Greaves.GroupCertificate Q top B g 1) (hQ : 0<Q)
    (cop : ∀q∈B,d.Coprime q) (hj : legal u j B.card) (lim : j*g.score≤top)
    (price : ℕ→ℤ) (correction : ℤ) (nc : 0≤correction)
    (old : ∀ i≤j,∀ U∈B.powersetCard i,
      signedMass Q n (d*divisor U) (weighted base P w n ((a:ℝ)-i*b)) (flip u i)
        ≤ (Y:ℝ)*price i)
    (extra : j<B.card → 0<((j+1:ℕ):ℤ)*b-a →
      ∃ z : ℤ, (j+1)*g.score≤top ∧
        (∀U∈B.powersetCard (j+1),signedMass Q n (d*divisor U) (oldWeight n (base∪P)) true ≤ z) ∧
        (((j+1:ℕ):ℤ)*b-a)*addterm Q g z (j+1) ≤ (Y:ℤ)*correction) :
    signedMass Q n d (weighted base (P∪B) w n a) u ≤
      (Y:ℝ)*((∑ i∈range (j+1),term Q g price i)+correction : ℤ) := by
  let s := (Q:ℝ)*((d:ℝ)/H n)
  have ns : 0≤s := mul_nonneg (Nat.cast_nonneg _) (div_nonneg (Nat.cast_nonneg _) (by unfold H; positivity))
  have f := mass_truncation (base:=base) dis w hw a b (by exact_mod_cast hb) wc cert.primes n d cop u j hj
  apply (mul_le_mul_of_nonneg_left f ns).trans
  rw [mul_add,mul_sum,Int.cast_add,Int.cast_sum,mul_add,mul_sum]
  apply add_le_add
  · apply sum_le_sum
    intro i hi
    have ij := Nat.lt_succ_iff.mp (mem_range.mp hi)
    have v := subset_cost B cert.primes _ _ ((Y:ℤ)*price i) (fun U hU => by
      simpa only [Int.cast_mul,Int.cast_natCast] using old i ij U hU)
    change s*(sign _*JointMass.layer n d B i _) ≤ _
    apply v.trans
    rw [Int.cast_mul,Int.cast_natCast]
    by_cases zi : i=0
    · subst i
      simp [term,coeff,divisor]
    · rw [term,ite_eq_right zi]
      have e := mul_le_mul_of_nonneg_left
        (enclosure cert hQ ((Nat.mul_le_mul_right g.score ij).trans lim) (price i)) (Nat.cast_nonneg Y)
      linarith only [e]
  · have nonneg : 0 ≤ (Y:ℝ)*(correction:ℝ) := mul_nonneg (Nat.cast_nonneg _) (by exact_mod_cast nc)
    by_cases jless : j<B.card
    · by_cases active : 0 < ((j+1:ℕ):ℤ)*b-a
      · obtain ⟨z,lim',prev,up⟩ := extra jless active
        have bound := (subset_cost B cert.primes _ true z prev).trans (enclosure cert hQ lim' z)
        have pos : 0 < ((j+1:ℕ):ℝ)*b-a := by exact_mod_cast active
        rw [max_eq_right pos.le]
        have upper : (((j+1:ℕ):ℝ)*b-a)*(addterm Q g z (j+1):ℝ) ≤ (Y:ℝ)*correction := by exact_mod_cast up
        apply le_trans _ upper
        simpa only [s,sign,ite_true,one_mul,mul_left_comm] using mul_le_mul_of_nonneg_left bound pos.le
      · have neg : ((j+1:ℕ):ℝ)*b-a ≤ 0 := by exact_mod_cast le_of_not_gt active
        simpa only [max_eq_left neg,zero_mul,mul_zero] using nonneg
    · have e : B.powersetCard (j+1) = ∅ := powersetCard_eq_empty.mpr (by omega)
      simpa only [JointMass.layer,e,sum_empty,mul_zero] using nonneg

end
end LegendreP2.Joint.Direct25
