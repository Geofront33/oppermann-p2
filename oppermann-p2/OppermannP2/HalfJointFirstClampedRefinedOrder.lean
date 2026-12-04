import OppermannP2.HalfJointFirstClampedRefinedRule

namespace OppermannP2.HalfJoint.FirstClamped.Refined

open Finset LegendreP2 FiniteSieve
open LegendreP2.BlockSieve (divisor)
open LegendreP2.Joint.Packed (State amount view count env oldPrice)
open LegendreP2.Joint.Direct25 (term)
open LegendreP2.FiniteSieve.Packed (Pair)
open LegendreP2.FiniteSieve.SimdWords (digit)
open private half_candidate from OppermannP2.HalfJointChannels
open private clamped_amount_step hard_pos_nonneg addterm_nonneg from OppermannP2.HalfJointClamped
open private lift_modulus from LegendreP2.DirectJointStep

noncomputable section

set_option maxRecDepth 12000
set_option maxHeartbeats 1000000
set_option Elab.async false

/-- Each Bonferroni order represented by the packed rule bounds the
half-window mass with the same correction coefficient. -/
theorem order_bound {n left level d lane m j : ℕ} {A P B : Finset ℕ}
    {g : Group} {base after : Pair} {prior : Table} {state : State} {c₁ c₂ : ℕ} {w : ℕ → ℝ}
    (cert : Greaves.GroupCertificate Grid.Q top B g 1)
    (hb : 0 ≤ (g.score:ℤ)-672) (aligned : 4 ∣ g.score)
    (pr : ∀q∈A∪P, q.Prime) (dis : Disjoint (A∪P) B)
    (hw : ∀q∈P, 0 ≤ w q) (wb : ∀q∈B, w q=(g.score:ℤ)-672)
    (levels : level ≤ g.score)
    (old : ClampedBoundsOn (fun s => 4 ∣ s) Grid.Q n left top masterY (-672) A P w level
      (channels state)) (hard : HardBounds Grid.Q n left top (A∪P) prior)
    (read : ∀ k, 4*k ≤ top → prior.pos (4*k)=digit state.hard.a (3182+k) ∧
      prior.neg (4*k)= -(digit state.hard.b (3182+k):ℤ))
    (pd : 0 < d) (anchor : (m+1)*g.score ≤ 4*lane)
    (cap : d^128 ≤ 2^(4*lane)) (cop : ∀q∈A∪(P∪B), d.Coprime q)
    (hm : m ≤ 1) (hj : j ≤ 2) (up : Bool)
    (parity : up = decide (Even j)) (room : 4*lane+j*g.score ≤ top)
    (corr : 0 < ((j+1:ℕ):ℤ)*((g.score:ℤ)-672)-amount m (3182+lane) →
      4*lane+(j+1)*g.score ≤ top) :
    let b := (g.score:ℤ)-672
    let a := amount m (3182+lane)
    let fees := oldPrice (env base state after c₁ c₂) (3182+lane) m g.score up
    let z := prior.pos (4*lane+(j+1)*g.score)
    signed Grid.Q n left d (jointWeight n left A (P∪B) w a) up ≤
      ((∑ t∈range (j+1),term Grid.Q g fees t) + max 0 (((j+1:ℕ):ℤ)*b-a)*addterm Grid.Q g z (j+1) : ℤ) := by
  let a := amount m (3182+lane)
  let b := (g.score:ℤ)-672
  let z := prior.pos (4*lane+(j+1)*g.score)
  let fee := oldPrice (env base state after c₁ c₂) (3182+lane) m g.score up
  let c := ((j+1:ℕ):ℤ)*b-a
  have posQ : 0 < Grid.Q := by decide
  have wb' (q : ℕ) (hq : q ∈ B) : w q = (b:ℝ) := by
    rw [wb q hq]
    simp only [b,Int.cast_sub,Int.cast_natCast,Int.cast_ofNat]
  have nc : 0 ≤ max 0 c*addterm Grid.Q g z (j+1) := by
    by_cases h : 0 < c
    · exact mul_nonneg (le_max_left _ _) (addterm_nonneg posQ (hard_pos_nonneg hard (corr h)))
    · rw [max_eq_left (le_of_not_gt h),zero_mul]
  suffices result : signed Grid.Q n left d (jointWeight n left A (P∪B) w a) up ≤
      ((1:ℕ):ℝ)*((∑ t∈range (j+1),term Grid.Q g fee t)+max 0 c*addterm Grid.Q g z (j+1):ℤ) by
    simpa only [Nat.cast_one,one_mul] using result
  apply half_candidate (Y:=1) (base:=A) up j (dis.mono_left subset_union_right) w hw a b hb wb' cert posQ
    (fun p hp => cop p (mem_union_right _ (mem_union_right _ hp))) (Or.inl parity)
    (by omega) fee _ nc
  · intro t ht U sub
    obtain ⟨pd', cap', cop'⟩ := lift_modulus cert pr dis pd cap cop sub
    have tfits : 4*lane+t*g.score ≤ top :=
      (Nat.add_le_add_left (Nat.mul_le_mul_right _ ht) _).trans room
    have addr : (min (m+t) (clampedLast (-672))+1)*level ≤ 4*lane+t*g.score := calc
      _ ≤ (m+t+1)*level := Nat.mul_le_mul_right _ (by have := min_le_left (m+t) (clampedLast (-672)); omega)
      _ ≤ (m+t+1)*g.score := Nat.mul_le_mul_left _ levels
      _ = (m+1)*g.score+t*g.score := by ring
      _ ≤ _ := Nat.add_le_add_right anchor _
    have grid : 4 ∣ 4*lane+t*g.score :=
      Nat.dvd_add (dvd_mul_right _ _) (dvd_mul_of_dvd_right aligned _)
    have eq : 4*(lane+t*(g.score/4)) = 4*lane+t*g.score := by
      obtain ⟨v,hv⟩ := aligned
      rw [hv,Nat.mul_div_cancel_left _ (by decide)]
      ring
    have raw := read (lane+t*(g.score/4)) (eq.symm ▸ tfits)
    have raw' := And.intro ((congrArg prior.pos eq.symm).trans raw.1)
      ((congrArg prior.neg eq.symm).trans raw.2)
    have r := previous_eq (base:=base) (after:=after) (c₁:=c₁) (c₂:=c₂) (m:=m)
      (flip up t) hm (ht.trans hj) aligned tfits
      (by simpa only [Nat.add_assoc] using raw'.1) (by simpa only [Nat.add_assoc] using raw'.2)
    have age : (a:ℝ)-(t:ℝ)*b = clampedAmount masterY (-672) (m+t) (4*lane+t*g.score) := by
      have h := clamped_amount_step masterY m (4*lane) t g.score (-672)
      rw [affine_amount] at h
      change a-(t:ℤ)*((g.score:ℤ)+(-672)) = _ at h
      rw [show clampedRequested (-672) m t = m+t from rfl] at h
      exact_mod_cast h
    rw [age]
    have bound := clamped_read_sound_on old hard grid pd' tfits addr cap' cop' (flip up t)
    simpa only [Nat.cast_one,one_mul,fee,oldPrice,r] using bound
  · intro _ positive
    have fits : 4*lane+(j+1)*g.score ≤ top := corr positive
    refine ⟨z, by omega, ?_, ?_⟩
    · intro U sub
      obtain ⟨pd', cap', cop'⟩ := lift_modulus cert pr dis pd cap cop sub
      exact (hardMass_bounds hard pd' fits cap' cop').1
    · change c*addterm Grid.Q g z (j+1) ≤ (1:ℤ)*(max 0 c*addterm Grid.Q g z (j+1))
      rw [one_mul,max_eq_right positive.le]

end
end OppermannP2.HalfJoint.FirstClamped.Refined
