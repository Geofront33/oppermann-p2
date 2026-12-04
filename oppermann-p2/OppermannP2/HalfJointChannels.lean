import OppermannP2.HalfJointChannelMass
import LegendreP2.DirectJointUpdate
import Batteries.Tactic.OpenPrivate

/-! Directed joint-sieve channels on the physical half tents. -/

namespace OppermannP2.HalfJoint

open Finset LegendreP2 LegendreP2.FiniteSieve
open LegendreP2.BlockSieve (coeff divisor)
open HalfGreaves.Recurrence (hardWeight WeightedSound layer)
open SieveMass (halfInterval)
open LegendreP2.Joint.Direct25
open private enclosure from LegendreP2.DirectJointCandidates
open private lift_modulus from LegendreP2.DirectJointStep

noncomputable section

abbrev HardBounds (Q n left top : ℕ) (P : Finset ℕ) (table : Table) : Prop :=
  WeightedSound Q (halfInterval n left) (width n) top P (hardWeight n left P) table

/-- Only reachable modulus addresses and their corresponding parity are stored. -/
def ChannelBounds (Q n left top last Y : ℕ) (D : ℤ) (A P : Finset ℕ)
    (w : ℕ→ℝ) (level : ℕ) (table : Channels) : Prop :=
  ∀ d s m, 0<d → s ≤ top → m ≤ last → (m+1)*level ≤ s → d^128 ≤ 2^s →
    (∀q∈A∪P,d.Coprime q) → ∀ u, u=decide (Even m) →
    signed Q n left d (jointWeight n left A P w (amount Y D m s)) u ≤ (Y:ℝ)*table m s u

theorem channel_start {Q n left top last Y : ℕ} (hY : 0<Y) (D : ℤ)
    (A : Finset ℕ) (w : ℕ→ℝ) (level : ℕ) {base : Table}
    (sound : HardBounds Q n left top A base) :
    ChannelBounds Q n left top last Y D A ∅ w level (fun m s u =>
      charge (if u then amount Y D m s else -amount Y D m s) (base.pos s) (base.neg s) Y) := by
  intro d s m pd live _ _ cap cop u _
  have ⟨p,n'⟩ := hardMass_bounds sound pd live cap (by simpa using cop)
  rw [signed_eq_hard,signed_empty]
  cases u <;> simp only [sign,ite_true,ite_false,Bool.false_eq_true,one_mul,neg_one_mul,←neg_mul]
  · simpa only [Int.cast_neg] using charge_bound p n' (-(amount Y D m s)) hY
  · exact charge_bound p n' _ hY

private theorem half_fallback_sound {Q n left top Y d s : ℕ} {A P : Finset ℕ} {base next : Table}
    {w : ℕ→ℝ} {a b : ℤ} (hb : 0 ≤ b) (hY : 0<Y)
    (hw : ∀q∈P,0 ≤ w q ∧ w q ≤ b) (hard : HardBounds Q n left top A base)
    (after : HardBounds Q n left top (A∪P) next) (pd : 0<d) (live : s ≤ top)
    (cap : d^128 ≤ 2^s) (cop : ∀q∈A∪P,d.Coprime q) (up : Bool) :
    signed Q n left d (jointWeight n left A P w a) up ≤ (Y:ℝ)*fallback Y a b base next s up := by
  have ⟨p,q⟩ := hardMass_bounds hard pd live cap (fun v h => cop v (mem_union_left _ h))
  have ⟨r,t⟩ := hardMass_bounds after pd live cap cop
  have h := signed_fallback (by exact_mod_cast hb : (0:ℝ) ≤ b) (base:=A) Q n left d w hw a
  rw [signed_eq_hard]
  cases up
  · simp only [sign,Bool.false_eq_true,ite_false,neg_one_mul,fallback]
    exact h.2.trans (by simpa only [Int.cast_neg] using charge_bound r t (-a) hY)
  · simp only [sign,ite_true,one_mul,fallback,Int.cast_add,mul_add]
    exact h.1.trans (add_le_add (charge_bound p q b hY)
      (by simpa only [Int.cast_sub] using charge_bound r t (a-b) hY))


private theorem half_candidate {Q n left d top Y : ℕ} {base P B : Finset ℕ} {g : Group}
    (u : Bool) (j : ℕ) (dis : Disjoint P B) (w : ℕ→ℝ) (hw : ∀ q∈P,0 ≤ w q)
    (a b : ℤ) (hb : 0 ≤ b) (wc : ∀ q∈B,w q=b)
    (cert : Greaves.GroupCertificate Q top B g 1) (hQ : 0<Q)
    (cop : ∀q∈B,d.Coprime q) (hj : legal u j B.card) (lim : j*g.score ≤ top)
    (price : ℕ→ℤ) (correction : ℤ) (nc : 0 ≤ correction)
    (old : ∀ i ≤ j,∀ U∈B.powersetCard i,
      signed Q n left (d*divisor U) (jointWeight n left base P w ((a:ℝ)-i*b)) (flip u i)
 ≤ (Y:ℝ)*price i)
    (extra : j<B.card → 0<((j+1:ℕ):ℤ)*b-a →
      ∃ z : ℤ, (j+1)*g.score ≤ top ∧
        (∀U∈B.powersetCard (j+1),signed Q n left (d*divisor U) (hardWeight n left (base∪P)) true ≤ z) ∧
        (((j+1:ℕ):ℤ)*b-a)*addterm Q g z (j+1) ≤ (Y:ℤ)*correction) :
    signed Q n left d (jointWeight n left base (P∪B) w a) u ≤ 
      (Y:ℝ)*((∑ i∈range (j+1),term Q g price i)+correction : ℤ) := by
  let s := (Q:ℝ)*((d:ℝ)/width n)
  have ns : 0 ≤ s := mul_nonneg (Nat.cast_nonneg _) (div_nonneg (Nat.cast_nonneg _) (by dsimp [width]; positivity))
  have f := channel_mass_truncation (base:=base) dis w hw a b (by exact_mod_cast hb) wc cert.primes n left d cop u j hj
  apply (mul_le_mul_of_nonneg_left f ns).trans
  rw [mul_add,mul_sum,Int.cast_add,Int.cast_sum,mul_add,mul_sum]
  apply add_le_add
  · apply sum_le_sum
    intro i hi
    have ij := Nat.lt_succ_iff.mp (mem_range.mp hi)
    have v := signed_layer_cost B cert.primes _ _ ((Y:ℤ)*price i) (fun U hU => by
      simpa only [Int.cast_mul,Int.cast_natCast] using old i ij U hU)
    change s*(sign _*layer (halfInterval n left) d B i _) ≤ _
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
        have bound := (signed_layer_cost B cert.primes _ true z prev).trans (enclosure cert hQ lim' z)
        have pos : 0 < ((j+1:ℕ):ℝ)*b-a := by exact_mod_cast active
        rw [max_eq_right pos.le]
        have upper : (((j+1:ℕ):ℝ)*b-a)*(addterm Q g z (j+1):ℝ) ≤ (Y:ℝ)*correction := by exact_mod_cast up
        apply le_trans _ upper
        simpa only [s,sign,ite_true,one_mul,mul_left_comm] using mul_le_mul_of_nonneg_left bound pos.le
      · have neg : ((j+1:ℕ):ℝ)*b-a ≤ 0 := by exact_mod_cast le_of_not_gt active
        simpa only [max_eq_left neg,zero_mul,mul_zero] using nonneg
    · have e : B.powersetCard (j+1) = ∅ := powersetCard_eq_empty.mpr (by omega)
      simpa only [layer,e,sum_empty,mul_zero] using nonneg


theorem bonferroni_sound {Q n left top last Y d s m v : ℕ} {D : ℤ} {A P B : Finset ℕ}
    {g : Group} {before : Table} {old : Channels} {w : ℕ→ℝ}
    (cert : Greaves.GroupCertificate Q top B g 1) (hQ : 0<Q)
    (full : g.size*g.score ≤ top → B.card=g.size) (hY : 0<Y) (hb : 0 ≤ (g.score:ℤ)+D)
    (pr : ∀q∈A∪P,q.Prime) (dis : Disjoint (A∪P) B)
    (hw : ∀q∈P,0 ≤ w q) (wb : ∀q∈B,w q=((g.score:ℤ)+D:ℤ))
    (levels : v ≤ g.score) (bounds : ChannelBounds Q n left top last Y D A P w v old)
    (hard : HardBounds Q n left top (A∪P) before) (pd : 0<d) (anchor : (m+1)*g.score ≤ s)
    (cap : d^128 ≤ 2^s) (cop : ∀q∈A∪(P∪B),d.Coprime q) (up : Bool)
    (j : ℕ) (par : up=decide (Even m)) (ok : Admissible Y top last D g m s up j) :
    signed Q n left d (jointWeight n left A (P∪B) w (amount Y D m s)) up ≤ 
      (Y:ℝ)*bonferroni Q Y D g before old m s up j := by
  obtain ⟨_,channels,room,legal',extra'⟩ := ok
  let a := amount Y D m s
  let b := (g.score:ℤ)+D
  have zpos : 0 ≤ correction Q Y g a b s j before := by unfold correction;split <;> simp
  have parity : legal up j B.card := by
    rcases legal' with par|eq
    · exact Or.inl par
    · exact Or.inr (by rw [eq,full (by rw [←eq]; omega)])
  apply half_candidate up j (dis.mono_left subset_union_right) w hw a b hb wb cert hQ
    (fun p hp => cop p (mem_union_right _ (mem_union_right _ hp))) parity (by omega)
    (fun k => old (m+k) (s+k*g.score) (flip up k)) _ zpos
  · intro i ij U sub
    obtain ⟨pd',cap',cop'⟩ := lift_modulus cert pr dis pd cap cop sub
    have fit := Nat.mul_le_mul_right g.score ij
    have base := Nat.mul_le_mul_left (m+i+1) levels
    have idx : (m+i+1)*v ≤ s+i*g.score := by
      calc
        _ ≤ (m+i+1)*g.score := base
        _ = (m+1)*g.score+i*g.score := by ring
        _ ≤ _ := by omega
    have value := bounds _ _ _ pd' (by omega) (by omega) idx cap' cop' (flip up i) (par ▸ channel_flip m i)
    have same : (a:ℝ)-(i:ℝ)*b=amount Y D (m+i) (s+i*g.score) := by
      simp only [a,b,amount,Int.cast_natCast,Int.cast_add,Int.cast_sub,Int.cast_mul,
        Nat.cast_add,Nat.cast_mul,Int.cast_one]
      ring
    rwa [same]
  · intro fewer active
    have ne : j≠g.size := fun h => by
      have f := full (by rw [←h]; omega)
      omega
    have live : s+(j+1)*g.score ≤ top := by
      rcases extra' with h|h|h
      · exact (ne h).elim
      · exact (not_le.mpr (sub_pos.mp active) h).elim
      · exact h
    use before.pos (s+(j+1)*g.score)
    refine ⟨by omega,?_,?_⟩
    · intro U sub
      obtain ⟨pd',cap',cop'⟩ := lift_modulus cert pr dis pd cap cop sub
      exact (hardMass_bounds hard pd' live cap' cop').1
    · let z := (((j+1:ℕ):ℤ)*b-a)*addterm Q g (before.pos (s+(j+1)*g.score)) (j+1)
      have h := (div_le_iff₀ (Nat.cast_pos.mpr hY)).mp (ceilZ_bound z hY)
      have hh : z ≤ (Y:ℤ)*ceilZ z Y := by exact_mod_cast (mul_comm (ceilZ z Y:ℝ) (Y:ℝ)) ▸ h
      rw [correction,ite_eq_right (not_or.mpr ⟨ne,not_le.mpr (sub_pos.mp active)⟩)]
      exact hh.trans (mul_le_mul_of_nonneg_left (le_max_right ..) (Int.natCast_nonneg _))


section
variable {Q n left top last Y v : ℕ} {D : ℤ} {A P B : Finset ℕ} {g : Group}
    {base before after : Table} {old next : Channels} {w : ℕ→ℝ}

theorem update_sound (cert : Greaves.GroupCertificate Q top B g 1) (hQ : 0<Q)
    (full : g.size*g.score ≤ top → B.card=g.size) (hY : 0<Y) (hb : 0 ≤ (g.score:ℤ)+D)
    (pr : ∀q∈A∪P,q.Prime) (dis : Disjoint (A∪P) B)
    (hw : ∀q∈P,0 ≤ w q ∧ w q ≤ ((g.score:ℤ)+D:ℤ)) (wb : ∀q∈B,w q=((g.score:ℤ)+D:ℤ))
    (levels : v ≤ g.score) (bounds : ChannelBounds Q n left top last Y D A P w v old)
    (initial : HardBounds Q n left top A base) (prior : HardBounds Q n left top (A∪P) before)
    (newHard : HardBounds Q n left top (A∪(P∪B)) after)
    (check : ∀ m s, s ≤ top → m ≤ last → (m+1)*g.score ≤ s →
      let u := decide (Even m)
      updateAt Q Y top last D g base before after old m s u ≤ next m s u) :
    ChannelBounds Q n left top last Y D A (P∪B) w g.score next := by
  intro d s m pd live inside anchor cap cop u par
  have hnew (q : ℕ) (hq : q∈P∪B) : 0 ≤ w q ∧ w q ≤ ((g.score:ℤ)+D:ℤ) := by
    rcases mem_union.mp hq with h|h
    · exact hw q h
    · rw [wb q h]; exact ⟨by exact_mod_cast hb,le_rfl⟩
  let value := signed Q n left d (jointWeight n left A (P∪B) w (amount Y D m s)) u
  let initialFee := fallback Y (amount Y D m s) ((g.score:ℤ)+D) base after s u
  have one : value ≤ (Y:ℝ)*initialFee :=
    half_fallback_sound hb hY hnew initial newHard pd live cap cop u
  have step (j : ℕ) (ok : Admissible Y top last D g m s u j) :
      value ≤ (Y:ℝ)*bonferroni Q Y D g before old m s u j :=
    bonferroni_sound cert hQ full hY hb pr dis (fun q hq => (hw q hq).1)
      wb levels bounds prior pd anchor cap cop u j par ok
  let price (b : ℤ) (j : ℕ) := if Admissible Y top last D g m s u j then
    min b (bonferroni Q Y D g before old m s u j) else b
  have all (js : List ℕ) (z : ℤ) (hz : value ≤ (Y:ℝ)*z) :
      value ≤ (Y:ℝ)*(js.foldl price z) := by
    induction js generalizing z with
    | nil => exact hz
    | cons i rest ih =>
      apply ih
      dsimp only [price]
      split
      next ok =>
        rcases le_total z (bonferroni Q Y D g before old m s u i) with lo|hi
        · simpa [min_eq_left lo] using hz
        · simpa [min_eq_right hi] using step i ok
      next => exact hz
  have bound : value ≤ (Y:ℝ)*updateAt Q Y top last D g base before after old m s u :=
    all (List.range (min g.size (min (last-m) ((top-s)/g.score))+1)) initialFee one
  apply bound.trans
  apply mul_le_mul_of_nonneg_left _ (Nat.cast_nonneg Y)
  have h := check m s live inside anchor
  subst u
  exact_mod_cast h

end

#print axioms channel_start
#print axioms update_sound

end

end OppermannP2.HalfJoint
