import OppermannP2.HalfJointChannels

/-! The marked recurrence in the half-window C++ joint sieve keeps both
signs at one or two selected-count addresses. Readouts and updates use
integer units, before the final division by the row's `Y`. -/

namespace OppermannP2.HalfJoint

open Finset LegendreP2 LegendreP2.FiniteSieve
open LegendreP2.Joint (linear linear_ge)
open LegendreP2.Joint.Direct25 (Channels charge fallback term)
open LegendreP2.BlockSieve (divisor)
open HalfGreaves.Recurrence (hardWeight hardWeight_nonneg multiples)
open SieveMass (halfInterval)
open private half_fallback_sound half_candidate from OppermannP2.HalfJointChannels
open private lift_modulus from LegendreP2.DirectJointStep

noncomputable section

def clampedLast (D : ℤ) : ℕ := if D = 0 then 0 else 1

def clampedAmount (Y : ℕ) (D : ℤ) (m s : ℕ) : ℤ :=
  (Y:ℤ)+4-(s:ℤ)-(m:ℤ)*D

def clampedRequested (D : ℤ) (m i : ℕ) : ℕ := if D = 0 then m else m+i

/-- At the sampled score retain the row for at most one selected prime,
then translate the still-free residual by the discarded count. -/
def clampedRead (D : ℤ) (hard : Table) (old : Channels) (wanted s : ℕ) (up : Bool) : ℤ :=
  let m := min wanted (clampedLast D)
  let shift := ((m:ℤ)-(wanted:ℤ))*D
  old m s up + linear (if up then shift else -shift) (hard.pos s) (hard.neg s)

def ClampedBounds (Q n left top Y : ℕ) (D : ℤ) (A P : Finset ℕ)
    (w : ℕ→ℝ) (level : ℕ) (table : Channels) : Prop :=
  ∀ d s m, 0 < d → s ≤ top → m ≤ clampedLast D → (m+1)*level ≤ s →
    d^128 ≤ 2^s → (∀q∈A∪P,d.Coprime q) → ∀ up : Bool,
      signed Q n left d (jointWeight n left A P w (clampedAmount Y D m s)) up ≤ table m s up

/-- A recurrence can retain only addresses on a grid closed under the
score translations of its groups. -/
def ClampedBoundsOn (grid : ℕ→Prop) (Q n left top Y : ℕ) (D : ℤ) (A P : Finset ℕ)
    (w : ℕ→ℝ) (level : ℕ) (table : Channels) : Prop :=
  ∀ d s m, grid s → 0 < d → s ≤ top → m ≤ clampedLast D → (m+1)*level ≤ s →
    d^128 ≤ 2^s → (∀q∈A∪P,d.Coprime q) → ∀ up : Bool,
      signed Q n left d (jointWeight n left A P w (clampedAmount Y D m s)) up ≤ table m s up

theorem ClampedBounds.on {grid : ℕ→Prop} {Q n left top Y level : ℕ} {D : ℤ} {A P : Finset ℕ}
    {w : ℕ→ℝ} {table : Channels}
    (h : ClampedBounds Q n left top Y D A P w level table) :
    ClampedBoundsOn grid Q n left top Y D A P w level table := fun d s m _ => h d s m

private theorem ClampedBoundsOn.unrestricted {Q n left top Y level : ℕ} {D : ℤ} {A P : Finset ℕ}
    {w : ℕ→ℝ} {table : Channels}
    (h : ClampedBoundsOn (fun _ => True) Q n left top Y D A P w level table) :
    ClampedBounds Q n left top Y D A P w level table := fun d s m => h d s m trivial

theorem clamped_start {Q n left top Y : ℕ} (D : ℤ) (A : Finset ℕ) (w : ℕ→ℝ) (level : ℕ)
    {base : Table} (sound : HardBounds Q n left top A base) :
    ClampedBounds Q n left top Y D A ∅ w level (fun m s up =>
      linear (if up then clampedAmount Y D m s else -clampedAmount Y D m s)
        (base.pos s) (base.neg s)) := by
  intro d s m pd live _ _ cap cop up
  have ⟨p, q⟩ := hardMass_bounds sound pd live cap (by simpa using cop)
  rw [signed_eq_hard,signed_empty]
  cases up
  · simpa only [sign,ite_false,Bool.false_eq_true,neg_one_mul,←neg_mul,Int.cast_neg] using
      (linear_ge (c:=-clampedAmount Y D m s) p q)
  · simpa only [sign,ite_true,one_mul] using (linear_ge (c:=clampedAmount Y D m s) p q)

/-- An out-of-range selected count has a checked signed readout through
the same old hard table used by the numerical recurrence. -/
theorem clamped_read_sound_on {grid : ℕ→Prop} {Q n left top Y d s wanted level : ℕ} {D : ℤ}
    {A P : Finset ℕ} {w : ℕ→ℝ} {hard : Table} {old : Channels}
    (bounds : ClampedBoundsOn grid Q n left top Y D A P w level old)
    (prior : HardBounds Q n left top (A∪P) hard) (onGrid : grid s) (pd : 0 < d) (live : s ≤ top)
    (address : (min wanted (clampedLast D)+1)*level ≤ s) (cap : d^128 ≤ 2^s)
    (cop : ∀ q∈A∪P,d.Coprime q) (up : Bool) :
    signed Q n left d (jointWeight n left A P w (clampedAmount Y D wanted s)) up ≤ 
      clampedRead D hard old wanted s up := by
  let m := min wanted (clampedLast D)
  let shift := ((m:ℤ)-(wanted:ℤ))*D
  have saved := bounds d s m onGrid pd live (min_le_right _ _) address cap cop up
  obtain ⟨p, q⟩ := hardMass_bounds prior pd live cap cop
  have same : (clampedAmount Y D m s:ℝ)+(shift:ℝ) = clampedAmount Y D wanted s := by
    unfold clampedAmount shift
    push_cast
    ring
  rw [← same]
  exact signed_translate_bound saved p q

theorem clamped_read_sound {Q n left top Y d s wanted level : ℕ} {D : ℤ}
    {A P : Finset ℕ} {w : ℕ→ℝ} {hard : Table} {old : Channels}
    (bounds : ClampedBounds Q n left top Y D A P w level old)
    (prior : HardBounds Q n left top (A∪P) hard) (pd : 0 < d) (live : s ≤ top)
    (address : (min wanted (clampedLast D)+1)*level ≤ s) (cap : d^128 ≤ 2^s)
    (cop : ∀ q∈A∪P,d.Coprime q) (up : Bool) :
    signed Q n left d (jointWeight n left A P w (clampedAmount Y D wanted s)) up ≤
      clampedRead D hard old wanted s up :=
  clamped_read_sound_on (grid:=fun _ => True) bounds.on prior trivial pd live address cap cop up

private theorem clamped_requested_le (D : ℤ) (m i : ℕ) : clampedRequested D m i ≤ m+i := by
  unfold clampedRequested
  split <;> omega

private theorem clamped_amount_step (Y m s i v : ℕ) (D : ℤ) :
    clampedAmount Y D m s-(i:ℤ)*((v:ℤ)+D) =
      clampedAmount Y D (clampedRequested D m i) (s+i*v) := by
  by_cases zero : D = 0
 <;> simp only [clampedAmount,clampedRequested,zero,ite_true,ite_false,Int.natCast_add,Int.natCast_mul]
 <;> ring

theorem charge_unit (a p n : ℤ) : charge a p n 1 = linear a p n := by
  simp [charge,ceilZ]

theorem clamped_read_current {D : ℤ} (hard : Table) (old : Channels) {m : ℕ}
    (hm : m ≤ clampedLast D) (s : ℕ) (up : Bool) :
    clampedRead D hard old m s up = old m s up := by
  simp [clampedRead,min_eq_left hm,linear]

def clampedOrder (top : ℕ) (g : Group) (s : ℕ) : ℕ :=
  min g.size (min ((top-s)/g.score) 2)

/-- The positive order-zero candidate is special in C++. The two later
orders use parity or full enumeration, with a next-layer correction
only when that layer is included in the permitted orders. -/
def clampedKeep (top : ℕ) (g : Group) (a b : ℤ) (s : ℕ) (up : Bool) (j : ℕ) : Prop :=
  (if j=0 then up=true else legal up j g.size) ∧
    ((j ≠ 0 ∧ j=g.size) ∨ ((j+1:ℕ):ℤ)*b ≤ a ∨
      (if j=0 then s+g.score ≤ top else j+1 ≤ clampedOrder top g s))

instance (top : ℕ) (g : Group) (a b : ℤ) (s : ℕ) (up : Bool) (j : ℕ) :
    Decidable (clampedKeep top g a b s up j) := by
  unfold clampedKeep
  by_cases z : j=0 <;> simp only [z,ite_true,ite_false] <;> infer_instance

def clampedCorrection (Q : ℕ) (g : Group) (a b : ℤ) (before : Table) (s j : ℕ) : ℤ :=
  if (j ≠ 0 ∧ j=g.size) ∨ ((j+1:ℕ):ℤ)*b ≤ a then 0
  else (((j+1:ℕ):ℤ)*b-a)*addterm Q g (before.pos (s+(j+1)*g.score)) (j+1)

def clampedCandidate (Q Y : ℕ) (D : ℤ) (g : Group) (before : Table)
    (old : Channels) (m s : ℕ) (up : Bool) (j : ℕ) : ℤ :=
  (∑ i∈range (j+1), term Q g (fun k =>
    clampedRead D before old (clampedRequested D m k) (s+k*g.score) (flip up k)) i) +
  clampedCorrection Q g (clampedAmount Y D m s) ((g.score:ℤ)+D) before s j

def clampedUpdateAt (Q Y top : ℕ) (D : ℤ) (g : Group) (base before after : Table)
    (old : Channels) (m s : ℕ) (up : Bool) : ℤ :=
  let a := clampedAmount Y D m s
  let b := (g.score:ℤ)+D
  (List.range (clampedOrder top g s+1)).foldl
    (fun z j => if clampedKeep top g a b s up j then
      min z (clampedCandidate Q Y D g before old m s up j) else z)
    (fallback 1 a b base after s up)

private theorem clamped_order_room {g : Group} {top s j : ℕ} (sp : 0 < g.score) (live : s ≤ top)
    (order : j ≤ clampedOrder top g s) : s+j*g.score ≤ top := by
  have part : j ≤ (top-s)/g.score :=
    order.trans ((min_le_right _ _).trans (min_le_left _ _))
  have fits := (Nat.le_div_iff_mul_le sp).mp part
  omega

private theorem clamped_keep_next {g : Group} {a b : ℤ} {top s j : ℕ} {up : Bool}
    (sp : 0 < g.score) (live : s ≤ top) (keep : clampedKeep top g a b s up j)
    (active : ¬ ((j ≠ 0 ∧ j=g.size) ∨ ((j+1:ℕ):ℤ)*b ≤ a)) :
    s+(j+1)*g.score ≤ top := by
  rcases keep.2 with full|enough|next
  · exact (active (Or.inl full)).elim
  · exact (active (Or.inr enough)).elim
  · by_cases zero : j=0
    · simpa [zero] using next
    · exact clamped_order_room sp live (by simpa [zero] using next)

private theorem hard_pos_nonneg {Q n left top s : ℕ} {P : Finset ℕ} {before : Table}
    (hard : HardBounds Q n left top P before) (live : s ≤ top) : 0 ≤ before.pos s := by
  have cap : (1:ℕ)^128 ≤ 2^s := by
    simp only [one_pow]
    exact Nat.one_le_iff_ne_zero.mpr (by positivity)
  have value := (hardMass_bounds hard (by decide : 0 < (1:ℕ)) live cap
    (by intro q _; simp)).1
  have total : 0 ≤ multiples (halfInterval n left) 1 (hardWeight n left P) := by
    unfold multiples
    apply sum_nonneg
    intro m _
    split
    · exact hardWeight_nonneg n left P m
    · exact le_rfl
  have nonneg : 0 ≤ hardMass Q n left 1 P := by
    unfold hardMass signed
    simp only [sign,ite_true,one_mul]
    exact mul_nonneg (by dsimp [width]; positivity) total
  exact_mod_cast nonneg.trans value

private theorem addterm_nonneg {Q i : ℕ} {g : Group} {z : ℤ} (hQ : 0 < Q) (hz : 0 ≤ z) :
    0 ≤ addterm Q g z i := by
  unfold addterm
  rw [ite_eq_left hz]
  have t := ceilZ_bound (z*(g.high i:ℤ)) hQ
  have nn : (0:ℝ) ≤ ((z*(g.high i:ℤ):ℤ):ℝ)/Q := by positivity
  exact_mod_cast nn.trans t

private theorem clamped_correction_nonneg {Q n left top s j : ℕ} {g : Group}
    {A : Finset ℕ} {before : Table} {a b : ℤ} {up : Bool}
    (hQ : 0 < Q) (sp : 0 < g.score) (hard : HardBounds Q n left top A before)
    (live : s ≤ top) (keep : clampedKeep top g a b s up j) :
    0 ≤ clampedCorrection Q g a b before s j := by
  unfold clampedCorrection
  split
  · exact le_rfl
  next inactive =>
    have target := clamped_keep_next sp live keep inactive
    have gap := sub_nonneg.mpr (le_of_not_ge (not_or.mp inactive).2)
    exact mul_nonneg gap (addterm_nonneg hQ (hard_pos_nonneg hard target))

theorem clamped_candidate_sound_on {grid : ℕ→Prop} {Q n left top Y d s m level : ℕ} {D : ℤ}
    {A P B : Finset ℕ} {g : Group} {before : Table} {old : Channels} {w : ℕ→ℝ}
    (cert : Greaves.GroupCertificate Q top B g 1) (hQ : 0 < Q)
    (full : g.size*g.score ≤ top → B.card=g.size) (hb : 0 ≤ (g.score:ℤ)+D)
    (pr : ∀q∈A∪P,q.Prime) (dis : Disjoint (A∪P) B)
    (hw : ∀q∈P,0 ≤ w q) (wb : ∀q∈B,w q=((g.score:ℤ)+D:ℤ))
    (levels : level ≤ g.score) (bounds : ClampedBoundsOn grid Q n left top Y D A P w level old)
    (hard : HardBounds Q n left top (A∪P) before) (pd : 0 < d) (live : s ≤ top)
    (anchor : (m+1)*g.score ≤ s) (cap : d^128 ≤ 2^s)
    (cop : ∀q∈A∪(P∪B),d.Coprime q) (onGrid : ∀ i, grid (s+i*g.score)) (up : Bool) (j : ℕ)
    (order : j ≤ clampedOrder top g s)
    (keep : clampedKeep top g (clampedAmount Y D m s) ((g.score:ℤ)+D) s up j) :
    signed Q n left d (jointWeight n left A (P∪B) w (clampedAmount Y D m s)) up ≤ 
      clampedCandidate Q Y D g before old m s up j := by
  let a := clampedAmount Y D m s
  let b := (g.score:ℤ)+D
  have jRoom := clamped_order_room cert.score_pos live order
  have jProduct : j*g.score ≤ top := by omega
  have par : legal up j g.size := by
    by_cases zero : j=0
    · left; simpa [zero] using keep.1
    · simpa [zero] using keep.1
  have physical : legal up j B.card := by
    rcases par with parity|whole
    · exact Or.inl parity
    · exact Or.inr (by rw [whole,full (by rw [←whole]; exact jProduct)])
  have corrected : 0 ≤ clampedCorrection Q g a b before s j :=
    clamped_correction_nonneg hQ cert.score_pos hard live keep
  suffices result : signed Q n left d (jointWeight n left A (P∪B) w a) up ≤ 
      ((1:ℕ):ℝ)*clampedCandidate Q Y D g before old m s up j by
    simpa only [Nat.cast_one,one_mul] using result
  unfold clampedCandidate
  apply half_candidate (Y:=1) (n:=n) (left:=left) (base:=A) up j (dis.mono_left subset_union_right) w hw a b hb wb cert hQ
    (fun p hp => cop p (mem_union_right _ (mem_union_right _ hp))) physical jProduct
    (fun i => clampedRead D before old (clampedRequested D m i) (s+i*g.score) (flip up i)) _ corrected
  · intro i ij U sub
    obtain ⟨pd',cap',cop'⟩ := lift_modulus cert pr dis pd cap cop sub
    have live' := clamped_order_room cert.score_pos live (ij.trans order)
    have mint : min (clampedRequested D m i) (clampedLast D) ≤ m+i :=
      (min_le_left _ _).trans (clamped_requested_le _ _ _)
    have address : (min (clampedRequested D m i) (clampedLast D)+1)*level ≤ s+i*g.score := calc
      _ ≤ (m+i+1)*level := Nat.mul_le_mul_right _ (by omega)
      _ ≤ (m+i+1)*g.score := Nat.mul_le_mul_left _ levels
      _ = (m+1)*g.score+i*g.score := by ring
      _ ≤ _ := Nat.add_le_add_right anchor _
    have same : (a:ℝ)-(i:ℝ)*b = clampedAmount Y D (clampedRequested D m i) (s+i*g.score) := by
      exact_mod_cast clamped_amount_step Y m s i g.score D
    rw [same]
    simpa only [Nat.cast_one,one_mul] using
      clamped_read_sound_on bounds hard (onGrid i) pd' live' address cap' cop' (flip up i)
  · intro fewer active
    have notFull : j ≠ g.size := by
      intro eq
      have card := full (by rw [←eq]; exact jProduct)
      omega
    have unresolved : ¬ ((j ≠ 0 ∧ j=g.size) ∨ ((j+1:ℕ):ℤ)*b ≤ a) :=
      not_or.mpr ⟨fun h => notFull h.2, not_le.mpr (sub_pos.mp active)⟩
    have live' := clamped_keep_next cert.score_pos live keep unresolved
    use before.pos (s+(j+1)*g.score)
    refine ⟨by omega, ?_, ?_⟩
    · intro U sub
      obtain ⟨pd',cap',cop'⟩ := lift_modulus cert pr dis pd cap cop sub
      exact (hardMass_bounds hard pd' live' cap' cop').1
    · rw [clampedCorrection,ite_eq_right unresolved]
      simp

theorem clamped_candidate_sound {Q n left top Y d s m level : ℕ} {D : ℤ}
    {A P B : Finset ℕ} {g : Group} {before : Table} {old : Channels} {w : ℕ→ℝ}
    (cert : Greaves.GroupCertificate Q top B g 1) (hQ : 0 < Q)
    (full : g.size*g.score ≤ top → B.card=g.size) (hb : 0 ≤ (g.score:ℤ)+D)
    (pr : ∀q∈A∪P,q.Prime) (dis : Disjoint (A∪P) B)
    (hw : ∀q∈P,0 ≤ w q) (wb : ∀q∈B,w q=((g.score:ℤ)+D:ℤ))
    (levels : level ≤ g.score) (bounds : ClampedBounds Q n left top Y D A P w level old)
    (hard : HardBounds Q n left top (A∪P) before) (pd : 0 < d) (live : s ≤ top)
    (anchor : (m+1)*g.score ≤ s) (cap : d^128 ≤ 2^s)
    (cop : ∀q∈A∪(P∪B),d.Coprime q) (up : Bool) (j : ℕ)
    (order : j ≤ clampedOrder top g s)
    (keep : clampedKeep top g (clampedAmount Y D m s) ((g.score:ℤ)+D) s up j) :
    signed Q n left d (jointWeight n left A (P∪B) w (clampedAmount Y D m s)) up ≤
      clampedCandidate Q Y D g before old m s up j :=
  clamped_candidate_sound_on (grid:=fun _ => True) cert hQ full hb pr dis hw wb levels
    bounds.on hard pd live anchor cap cop (fun _ => trivial) up j order keep

theorem clamped_update_sound_on {grid : ℕ→Prop} {Q n left top Y level : ℕ} {D : ℤ} {A P B : Finset ℕ}
    {g : Group} {base before after : Table} {old : Channels} {w : ℕ→ℝ}
    (cert : Greaves.GroupCertificate Q top B g 1) (hQ : 0 < Q)
    (full : g.size*g.score ≤ top → B.card=g.size) (hb : 0 ≤ (g.score:ℤ)+D)
    (pr : ∀q∈A∪P,q.Prime) (dis : Disjoint (A∪P) B)
    (hw : ∀q∈P,0 ≤ w q ∧ w q ≤ ((g.score:ℤ)+D:ℤ))
    (wb : ∀q∈B,w q=((g.score:ℤ)+D:ℤ))
    (levels : level ≤ g.score) (closed : ∀ s, grid s → ∀ i, grid (s+i*g.score))
    (bounds : ClampedBoundsOn grid Q n left top Y D A P w level old)
    (initial : HardBounds Q n left top A base) (prior : HardBounds Q n left top (A∪P) before)
    (newHard : HardBounds Q n left top (A∪(P∪B)) after) :
    ClampedBoundsOn grid Q n left top Y D A (P∪B) w g.score
      (clampedUpdateAt Q Y top D g base before after old) := by
  intro d s m onGrid pd live _ anchor cap cop up
  have hnew (q : ℕ) (hq : q∈P∪B) : 0 ≤ w q ∧ w q ≤ ((g.score:ℤ)+D:ℤ) := by
    rcases mem_union.mp hq with h|h
    · exact hw q h
    · rw [wb q h]
      exact ⟨by exact_mod_cast hb,le_rfl⟩
  let a := clampedAmount Y D m s
  let b := (g.score:ℤ)+D
  let value := signed Q n left d (jointWeight n left A (P∪B) w a) up
  let initialFee := fallback 1 a b base after s up
  have first : value ≤ initialFee := by
    simpa only [Nat.cast_one,one_mul] using
      half_fallback_sound hb (Nat.zero_lt_one) hnew initial newHard pd live cap cop up (a:=a)
  let price (z : ℤ) (j : ℕ) := if clampedKeep top g a b s up j then
    min z (clampedCandidate Q Y D g before old m s up j) else z
  have all (orders : List ℕ) (allowed : ∀ j∈orders,j ≤ clampedOrder top g s) (z : ℤ)
      (start : value ≤ z) : value ≤ (orders.foldl price z) := by
    induction orders generalizing z with
    | nil => exact start
    | cons j rest ih =>
      apply ih (fun k hk => allowed k (List.mem_cons_of_mem j hk))
      dsimp only [price]
      split
      next keep =>
        have next := clamped_candidate_sound_on cert hQ full hb pr dis (fun q hq => (hw q hq).1)
          wb levels bounds prior pd live anchor cap cop (closed s onGrid) up j (allowed j (by simp)) keep
        rcases le_total z (clampedCandidate Q Y D g before old m s up j) with lo|hi
        · simpa only [min_eq_left lo] using start
        · simpa only [min_eq_right hi] using next
      next => exact start
  exact all (List.range (clampedOrder top g s+1)) (fun _ h => Nat.lt_succ_iff.mp (List.mem_range.mp h))
    initialFee first

theorem clamped_update_sound {Q n left top Y level : ℕ} {D : ℤ} {A P B : Finset ℕ}
    {g : Group} {base before after : Table} {old : Channels} {w : ℕ→ℝ}
    (cert : Greaves.GroupCertificate Q top B g 1) (hQ : 0 < Q)
    (full : g.size*g.score ≤ top → B.card=g.size) (hb : 0 ≤ (g.score:ℤ)+D)
    (pr : ∀q∈A∪P,q.Prime) (dis : Disjoint (A∪P) B)
    (hw : ∀q∈P,0 ≤ w q ∧ w q ≤ ((g.score:ℤ)+D:ℤ))
    (wb : ∀q∈B,w q=((g.score:ℤ)+D:ℤ))
    (levels : level ≤ g.score) (bounds : ClampedBounds Q n left top Y D A P w level old)
    (initial : HardBounds Q n left top A base) (prior : HardBounds Q n left top (A∪P) before)
    (newHard : HardBounds Q n left top (A∪(P∪B)) after) :
    ClampedBounds Q n left top Y D A (P∪B) w g.score (clampedUpdateAt Q Y top D g base before after old) :=
  (clamped_update_sound_on (grid:=fun _ => True) cert hQ full hb pr dis hw wb levels
    (fun _ _ _ => trivial) bounds.on initial prior newHard).unrestricted

/-- Only addresses divisible by the stride are required if the group
score is divisible by the stride. -/
theorem clamped_update_sound_stride {stride Q n left top Y level : ℕ} {D : ℤ} {A P B : Finset ℕ}
    {g : Group} {base before after : Table} {old : Channels} {w : ℕ→ℝ}
    (aligned : stride ∣ g.score)
    (cert : Greaves.GroupCertificate Q top B g 1) (hQ : 0 < Q)
    (full : g.size*g.score ≤ top → B.card=g.size) (hb : 0 ≤ (g.score:ℤ)+D)
    (pr : ∀q∈A∪P,q.Prime) (dis : Disjoint (A∪P) B)
    (hw : ∀q∈P,0 ≤ w q ∧ w q ≤ ((g.score:ℤ)+D:ℤ))
    (wb : ∀q∈B,w q=((g.score:ℤ)+D:ℤ)) (levels : level ≤ g.score)
    (bounds : ClampedBoundsOn (stride ∣ ·) Q n left top Y D A P w level old)
    (initial : HardBounds Q n left top A base) (prior : HardBounds Q n left top (A∪P) before)
    (newHard : HardBounds Q n left top (A∪(P∪B)) after) :
    ClampedBoundsOn (stride ∣ ·) Q n left top Y D A (P∪B) w g.score
      (clampedUpdateAt Q Y top D g base before after old) :=
  clamped_update_sound_on cert hQ full hb pr dis hw wb levels
    (fun _ onGrid i => Nat.dvd_add onGrid (dvd_mul_of_dvd_right aligned i)) bounds initial prior newHard

/-- Outward integer rounding can be supplied by a separately replayed
numerical table on the reachable rows. -/
theorem ClampedBounds.mono {Q n left top Y level : ℕ} {D : ℤ} {A P : Finset ℕ}
    {w : ℕ→ℝ} {table next : Channels}
    (sound : ClampedBounds Q n left top Y D A P w level table)
    (checked : ∀ m s, s ≤ top → m ≤ clampedLast D → (m+1)*level ≤ s →
      ∀ up, table m s up ≤ next m s up) :
    ClampedBounds Q n left top Y D A P w level next := by
  intro d s m pd live count score cap cop up
  exact (sound d s m pd live count score cap cop up).trans (by
    exact_mod_cast checked m s live count score up)

theorem ClampedBoundsOn.mono {grid : ℕ→Prop} {Q n left top Y level : ℕ} {D : ℤ}
    {A P : Finset ℕ} {w : ℕ→ℝ} {table next : Channels}
    (sound : ClampedBoundsOn grid Q n left top Y D A P w level table)
    (checked : ∀ m s, grid s → s ≤ top → m ≤ clampedLast D → (m+1)*level ≤ s →
      ∀ up, table m s up ≤ next m s up) :
    ClampedBoundsOn grid Q n left top Y D A P w level next := by
  intro d s m onGrid pd live count score cap cop up
  exact (sound d s m onGrid pd live count score cap cop up).trans (by
    exact_mod_cast checked m s onGrid live count score up)

end

end OppermannP2.HalfJoint
