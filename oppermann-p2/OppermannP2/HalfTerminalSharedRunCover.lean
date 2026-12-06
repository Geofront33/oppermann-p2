import OppermannP2.HalfTerminalSharedSparse

/-! A sparse stage only needs a witness where its demand mask has a bit.
Consecutive offers contribute their whole interval to the coverage mask. -/

namespace OppermannP2.HalfTerminalQuadratic.Shared.RunCover

open LegendreP2.FiniteSieve

def interval (first count : ℕ) : ℕ := (2^count-1) <<< first

theorem interval_at (first count s : ℕ) :
    (interval first count).testBit s=true ↔ first ≤ s ∧ s < first + count := by
  simp only [interval,Nat.testBit_shiftLeft,Nat.testBit_two_pow_sub_one,Bool.and_eq_true,
    decide_eq_true_eq]
  omega

def contains (need available : ℕ) : Bool := (need &&& available)==need

theorem contains_at {need available s : ℕ} (covered : contains need available=true)
    (demanded : need.testBit s=true) : available.testBit s=true := by
  have subset := beq_iff_eq.mp covered
  simpa only [Nat.testBit_and,demanded,Bool.true_and] using congrArg (·.testBit s) subset

def present (need first count : ℕ) : Bool := contains (interval first count) need

theorem present_at {need first count i : ℕ} (live : i<count) (checked : present need first count=true) :
    need.testBit (first+i)=true :=
  contains_at checked ((interval_at ..).mpr ⟨Nat.le_add_right .., by omega⟩)

structure Span where
  lane : ℕ
  up : Bool
  first : ℕ
  count : ℕ

def Span.Inside (r : Span) (m s : ℕ) (up : Bool) : Prop :=
  m=r.lane ∧ up=r.up ∧ r.first ≤ s ∧ s < r.first + r.count

def Span.mask (r : Span) (m : ℕ) (up : Bool) : ℕ :=
  if m=r.lane ∧ up=r.up then interval r.first r.count else 0

theorem Span.mask_at (r : Span) (m s : ℕ) (up : Bool) :
    (r.mask m up).testBit s=true ↔ r.Inside m s up := by
  unfold Span.mask Span.Inside
  by_cases h : m=r.lane ∧ up=r.up
  · simp [h,interval_at]
  · rw [ite_eq_right h]
    constructor
    · intro impossible
      simp at impossible
    · intro hit
      exact (h ⟨hit.1,hit.2.1⟩).elim

def spanMask (m : ℕ) (up : Bool) : List Span → ℕ
  | [] => 0
  | r::rs => r.mask m up ||| spanMask m up rs

theorem spanMask_at (m s : ℕ) (up : Bool) (spans : List Span) :
    (spanMask m up spans).testBit s=true ↔ ∃ r ∈ spans, r.Inside m s up := by
  induction spans with
  | nil => simp [spanMask]
  | cons r rs ih =>
    simp only [spanMask,Nat.testBit_or,Bool.or_eq_true,Span.mask_at,ih,List.mem_cons]
    constructor
    · rintro (hit | ⟨q,mem,hit⟩)
      · exact ⟨r,Or.inl rfl,hit⟩
      · exact ⟨q,Or.inr mem,hit⟩
    · rintro ⟨q, (rfl | mem), hit⟩
      · exact Or.inl hit
      · exact Or.inr ⟨q,mem,hit⟩

def check (demand short : ℕ → Bool → ℕ) (spans : List Span) : Bool :=
  (List.range 3).all fun m =>
    contains (demand m false) (spanMask m false spans ||| short m false) &&
    contains (demand m true) (spanMask m true spans ||| short m true)

theorem check_at {demand short : ℕ → Bool → ℕ} {spans : List Span}
    {m s : ℕ} {up : Bool} (checked : check demand short spans=true)
    (small : m<3) (demanded : (demand m up).testBit s=true) :
    (∃ r ∈ spans, r.Inside m s up) ∨ (short m up).testBit s=true := by
  have byLane := Bool.and_eq_true_iff.mp (List.all_eq_true.mp checked m (List.mem_range.mpr small))
  have byDirection : contains (demand m up) (spanMask m up spans ||| short m up)=true := by
    cases up
    · exact byLane.1
    · exact byLane.2
  simpa only [Nat.testBit_or,Bool.or_eq_true,spanMask_at] using contains_at byDirection demanded

theorem witnesses {trim Q level cap M : ℕ} {initial : Bool} {g : Group}
    {base : Table} {old next : TerminalWords} {demand short : ℕ → Bool → ℕ} {spans : List Span}
    (checked : check demand short spans=true)
    (ranges : ∀ {r m s up}, r∈spans → r.Inside m s up →
      ∃ offer : MarkOffer, offer.checked trim Q level cap M s m old
        (completeMarks trim g base next (fun m s up => (demand m up).testBit s)) base initial up g)
    (remainder : ∀ {m s up}, m<3 → (short m up).testBit s=true →
      ∃ offer : MarkOffer, offer.checked trim Q level cap M s m old
        (completeMarks trim g base next (fun m s up => (demand m up).testBit s)) base initial up g)
    {m s : ℕ} {up : Bool} (small : m<3) :
    ∃ offer : MarkOffer, offer.checked trim Q level cap M s m old
      (completeMarks trim g base next (fun m s up => (demand m up).testBit s)) base initial up g := by
  cases needed : (demand m up).testBit s
  · exact ⟨.fallback, by simp [MarkOffer.checked,completeMarks,needed]⟩
  · rcases check_at checked small needed with ⟨r,mem,here⟩ | tail
    · exact ranges mem here
    · exact remainder small tail

#print axioms witnesses

end OppermannP2.HalfTerminalQuadratic.Shared.RunCover
