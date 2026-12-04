module

public import LegendreP2.DirectJointCandidates

@[expose] public section
namespace LegendreP2.Joint.Direct25

open Finset FiniteSieve FiniteTriangle BlockSieve

abbrev Channels := ℕ → ℕ → Bool → ℤ

/-- Signed residual at the score of the modulus after selecting m medium primes. -/
def amount (Y : ℕ) (D : ℤ) (m s : ℕ) : ℤ := Y+1-(s:ℤ)-(m:ℤ)*D

def fallback (Y : ℕ) (a b : ℤ) (base next : Table) (s : ℕ) (up : Bool) : ℤ :=
  if up then charge b (base.pos s) (base.neg s) Y +
             charge (a-b) (next.pos s) (next.neg s) Y
  else charge (-a) (next.pos s) (next.neg s) Y

def correction (Q Y : ℕ) (g : Group) (a b : ℤ) (s j : ℕ) (before : Table) : ℤ :=
  if j=g.size ∨ ((j+1:ℕ):ℤ)*b≤a then 0 else
    max 0 (ceilZ ((((j+1:ℕ):ℤ)*b-a)*addterm Q g (before.pos (s+(j+1)*g.score)) (j+1)) Y)

def bonferroni (Q Y : ℕ) (D : ℤ) (g : Group) (before : Table)
    (old : Channels) (m s : ℕ) (up : Bool) (j : ℕ) : ℤ :=
  (∑ i∈range (j+1),term Q g (fun k => old (m+k) (s+k*g.score) (flip up k)) i) +
  correction Q Y g (amount Y D m s) ((g.score:ℤ)+D) s j before

/-- Room, parity and the availability of the next zero-hit term. -/
def Admissible (Y top last : ℕ) (D : ℤ) (g : Group) (m s : ℕ) (up : Bool) (j : ℕ) : Prop :=
  j ≤ g.size ∧ m+j ≤ last ∧ s+j*g.score ≤ top ∧ legal up j g.size ∧
    (j=g.size ∨ ((j+1:ℕ):ℤ)*((g.score:ℤ)+D) ≤ amount Y D m s ∨ s+(j+1)*g.score≤top)

instance (Y top last : ℕ) (D : ℤ) (g : Group) (m s : ℕ) (up : Bool) (j : ℕ) :
    Decidable (Admissible Y top last D g m s up j) := by unfold Admissible; infer_instance

noncomputable section

/-- Only the cells whose modulus and selected count fit in the original
triangular sieve are used as hypotheses at a subsequent stage. -/
def ChannelBounds (Q n top last Y : ℕ) (D : ℤ) (A P : Finset ℕ)
    (w : ℕ→ℝ) (level : ℕ) (table : Channels) : Prop :=
  ∀ d s m, 0<d → s≤top → m≤last → (m+1)*level≤s → d^128≤2^s →
    (∀q∈A∪P,d.Coprime q) → ∀ u, u=decide (Even m) →
    signedMass Q n d (weighted A P w n (amount Y D m s)) u ≤ (Y:ℝ)*table m s u

theorem empty_at {Q n top d s : ℕ} {A : Finset ℕ} {t : Table}
    (h : Sound Q n top A t) (pd : 0<d) (live : s≤top) (cap : d^128≤2^s)
    (cop : ∀q∈A,d.Coprime q) :
    emptyMass Q n d A ≤ t.pos s ∧ -emptyMass Q n d A ≤ t.neg s := by
  have plus := h d s pd live cap cop true
  have minus := h d s pd live cap cop false
  unfold emptyMass signedMass mass at *
  simp only [Table.atSign,sign,ite_true,Bool.false_eq_true,ite_false,one_mul,mul_one,
    mul_neg] at *
  constructor <;> linarith only [plus,minus]

theorem start {Q n top last Y : ℕ} (hY : 0<Y) (D : ℤ) (A : Finset ℕ) (w : ℕ→ℝ)
    (level : ℕ) {base : Table} (h : Sound Q n top A base) :
    ChannelBounds Q n top last Y D A ∅ w level (fun m s u =>
      charge (if u then amount Y D m s else -amount Y D m s) (base.pos s) (base.neg s) Y) := by
  intro d s m pd live _ _ cap cop u _
  have ⟨p,n'⟩ := empty_at h pd live cap (by simpa using cop)
  rw [signed_eq]
  change sign u*jointMass Q n d A ∅ w _ ≤ _
  rw [joint_start]
  cases u <;> simp only [sign,ite_true,ite_false,Bool.false_eq_true,one_mul,neg_one_mul,←neg_mul]
  · simpa only [Int.cast_neg] using charge_bound p n' (-(amount Y D m s)) hY
  · exact charge_bound p n' _ hY

private theorem lift_modulus {Q top d s : ℕ} {A P B U : Finset ℕ} {g : Group} {i : ℕ}
    (cert : Greaves.GroupCertificate Q top B g 1) (pr : ∀q∈A∪P,q.Prime)
    (dis : Disjoint (A∪P) B) (pd : 0<d) (cap : d^128≤2^s)
    (cop : ∀q∈A∪(P∪B),d.Coprime q) (sub : U∈B.powersetCard i) :
    0<d*divisor U ∧ (d*divisor U)^128≤2^(s+i*g.score) ∧
    ∀q∈A∪P,(d*divisor U).Coprime q := by
  obtain ⟨contained,sz⟩ := mem_powersetCard.mp sub
  have prod := (prod_le_prod (s:=U) (f:=fun p => p^128) (g:=fun _ => 2^g.score)
    (fun p hp => cert.scored p (contained hp)))
  refine ⟨Nat.mul_pos pd (prod_pos (fun p h => (cert.primes p (contained h)).pos)),?_,?_⟩
  · rw [mul_pow,pow_add]
    apply Nat.mul_le_mul cap
    simpa only [divisor,prod_pow,prod_const,sz,←pow_mul,Nat.mul_comm g.score] using prod
  · intro q h
    refine Nat.coprime_mul_iff_left.mpr ⟨cop q (by rw [←union_assoc];exact mem_union_left _ h),?_⟩
    apply Nat.coprime_prod_left_iff.mpr
    intro p hp
    exact (Nat.coprime_primes (cert.primes p (contained hp)) (pr q h)).mpr
      (fun eq => disjoint_left.mp dis h (eq ▸ contained hp))

theorem fallback_sound {Q n top Y d s : ℕ} {A P : Finset ℕ} {base next : Table}
    {w : ℕ→ℝ} {a b : ℤ} (hb : 0≤b) (hY : 0<Y)
    (hw : ∀q∈P,0≤w q ∧ w q≤b) (hard : Sound Q n top A base)
    (after : Sound Q n top (A∪P) next) (pd : 0<d) (live : s≤top)
    (cap : d^128≤2^s) (cop : ∀q∈A∪P,d.Coprime q) (up : Bool) :
    signedMass Q n d (weighted A P w n a) up ≤ (Y:ℝ)*fallback Y a b base next s up := by
  have ⟨p,q⟩ := empty_at hard pd live cap (fun v h => cop v (mem_union_left _ h))
  have ⟨r,t⟩ := empty_at after pd live cap cop
  have h := fallback_mass hb (A:=A) n Q d w hw a
  rw [signed_eq]
  change sign up*jointMass Q n d A P w a ≤ _
  cases up
  · simp only [sign,Bool.false_eq_true,ite_false,neg_one_mul,fallback]
    exact h.2.trans (by simpa only [Int.cast_neg] using charge_bound r t (-a) hY)
  · simp only [sign,ite_true,one_mul,fallback,Int.cast_add,mul_add]
    exact h.1.trans (add_le_add (charge_bound p q b hY)
      (by simpa only [Int.cast_sub] using charge_bound r t (a-b) hY))


/-- The root is positive. Every selected prime switches the sign, so one
signed column per selected count suffices throughout the recurrence. -/
theorem channel_flip (m i : ℕ) : flip (decide (Even m)) i = decide (Even (m+i)) := by
  by_cases hi : Even i <;> by_cases hm : Even m <;> simp [FiniteSieve.flip,hi,hm,Nat.even_add]

theorem bonferroni_sound {Q n top last Y d s m v : ℕ} {D : ℤ} {A P B : Finset ℕ}
    {g : Group} {before : Table} {old : Channels} {w : ℕ→ℝ}
    (cert : Greaves.GroupCertificate Q top B g 1) (hQ : 0<Q)
    (full : g.size*g.score≤top → B.card=g.size) (hY : 0<Y) (hb : 0≤(g.score:ℤ)+D)
    (pr : ∀q∈A∪P,q.Prime) (dis : Disjoint (A∪P) B)
    (hw : ∀q∈P,0≤w q) (wb : ∀q∈B,w q=((g.score:ℤ)+D:ℤ))
    (levels : v≤g.score) (bounds : ChannelBounds Q n top last Y D A P w v old)
    (hard : Sound Q n top (A∪P) before) (pd : 0<d) (anchor : (m+1)*g.score≤s)
    (cap : d^128≤2^s) (cop : ∀q∈A∪(P∪B),d.Coprime q) (up : Bool)
    (j : ℕ) (par : up=decide (Even m)) (ok : Admissible Y top last D g m s up j) :
    signedMass Q n d (weighted A (P∪B) w n (amount Y D m s)) up ≤
      (Y:ℝ)*bonferroni Q Y D g before old m s up j := by
  obtain ⟨_,channels,room,legal',extra'⟩ := ok
  let a := amount Y D m s
  let b := (g.score:ℤ)+D
  have zpos : 0 ≤ correction Q Y g a b s j before := by unfold correction;split <;> simp
  have parity : legal up j B.card := by
    rcases legal' with par|eq
    · exact Or.inl par
    · exact Or.inr (by rw [eq,full (by rw [←eq]; omega)])
  apply candidate up j (dis.mono_left subset_union_right) w hw a b hb wb cert hQ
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
    have live : s+(j+1)*g.score≤top := by
      rcases extra' with h|h|h
      · exact (ne h).elim
      · exact (not_le.mpr (sub_pos.mp active) h).elim
      · exact h
    use before.pos (s+(j+1)*g.score)
    refine ⟨by omega,?_,?_⟩
    · intro U sub
      obtain ⟨pd',cap',cop'⟩ := lift_modulus cert pr dis pd cap cop sub
      exact (empty_at hard pd' live cap' cop').1
    · let z := (((j+1:ℕ):ℤ)*b-a)*addterm Q g (before.pos (s+(j+1)*g.score)) (j+1)
      have h := (div_le_iff₀ (Nat.cast_pos.mpr hY)).mp (ceilZ_bound z hY)
      have hh : z ≤ (Y:ℤ)*ceilZ z Y := by exact_mod_cast (mul_comm (ceilZ z Y:ℝ) (Y:ℝ)) ▸ h
      rw [correction,ite_eq_right (not_or.mpr ⟨ne,not_le.mpr (sub_pos.mp active)⟩)]
      exact hh.trans (mul_le_mul_of_nonneg_left (le_max_right ..) (Int.natCast_nonneg _))

end
end LegendreP2.Joint.Direct25
