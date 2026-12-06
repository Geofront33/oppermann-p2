import OppermannP2.HalfTerminalSharedStep

/-! A checkpoint needs one sound upper bound per signed entry. Its producer may
choose between the inclusion-exclusion, occupancy and affine estimates. -/

namespace OppermannP2.HalfTerminalQuadratic.Shared

open Finset LegendreP2 LegendreP2.FiniteSieve HalfJoint
open LegendreP2.Greaves (GroupCertificate)
open LegendreP2.Joint (hits linear)
open SieveMass (halfInterval)
open private depth_fits from OppermannP2.HalfTerminalSharedStep

inductive MarkOffer where
  | fallback
  | inclusion (terms : ℕ)
  | pair
  | translate (source : ℕ)

def MarkOffer.decode (code : UInt8) : Option MarkOffer :=
  match code.toNat with
  | 0 => some .fallback
  | 1 => some (.inclusion 0)
  | 2 => some (.inclusion 1)
  | 3 => some (.inclusion 2)
  | 4 => some (.inclusion 3)
  | 5 => some .pair
  | 6 => some (.translate 0)
  | 7 => some (.translate 1)
  | _ => none

def shiftMark (trim s source destination : ℕ) (next : TerminalWords) (up : Bool) : ℤ :=
  let drift := 2*(trim:ℤ)*((destination:ℤ)-source)
  next.marks source s up + linear (if up then drift else -drift) (next.hard.pos s) (next.hard.neg s)

private def inclusionPrice (trim Q level cap s m j : ℕ) (old : TerminalWords) (base : Table)
    (initial up : Bool) (g : Group) : ℤ :=
  if 2*trim ≤ g.score then truncatedAligned trim Q level cap s m j old base initial up g
  else truncated trim Q level cap s m j old base initial up g

private theorem inclusionPrice_eq {trim : ℕ} (positive : 0 < trim) (Q level cap s m j : ℕ)
    (old : TerminalWords) (base : Table) (initial up : Bool) (g : Group) :
    inclusionPrice trim Q level cap s m j old base initial up g = truncated trim Q level cap s m j old base initial up g := by
  unfold inclusionPrice
  split
  next h => exact truncatedAligned_eq positive h old base initial up
  next => rfl

def MarkOffer.checked (offer : MarkOffer) (trim Q level cap M s m : ℕ)
    (old next : TerminalWords) (base : Table) (initial up : Bool) (g : Group) : Prop :=
  let a := Rebate.residual trim s m
  let b := g.score-2*trim
  let target := next.marks m s up
  match offer with
  | .fallback => Shared.fallback next.hard base s b a up ≤ target
  | .inclusion j => j ≤ depth g s ∧ admits trim g s m j up ∧
      inclusionPrice trim Q level cap s m j old base initial up g ≤ target
  | .pair => up = true ∧ (b:ℤ) ≤ a ∧ 2 ≤ depth g s ∧
      quadratic trim Q level cap s m M old base initial g ≤ target
  | .translate source => source < m ∧ shiftMark trim s source m next up ≤ target

instance (offer : MarkOffer) (trim Q level cap M s m : ℕ) (old next : TerminalWords)
    (base : Table) (initial up : Bool) (g : Group) :
    Decidable (offer.checked trim Q level cap M s m old next base initial up g) := by
  cases offer <;> unfold MarkOffer.checked <;> infer_instance

def checkMark (trim Q level cap M s m : ℕ) (old next : TerminalWords) (base : Table)
    (initial up : Bool) (g : Group) (code : UInt8) : Bool :=
  match MarkOffer.decode code with
  | none => false
  | some offer => decide (offer.checked trim Q level cap M s m old next base initial up g)

def checkMarks (trim Q level cap M : ℕ) (old next : TerminalWords) (base : Table)
    (initial : Bool) (g : Group) (route : ℕ → ℕ → Bool → UInt8) : Bool :=
  (List.range 3).all fun m =>
    let first := (m+1)*g.score
    (List.range' first (terminalHigh+1-first)).all fun s =>
      checkMark trim Q level cap M s m old next base initial true g (route m s true) &&
        checkMark trim Q level cap M s m old next base initial false g (route m s false)

theorem checkMarks_at {trim Q level cap M s m : ℕ} {old next : TerminalWords} {base : Table}
    {initial up : Bool} {g : Group} {route : ℕ → ℕ → Bool → UInt8}
    (checked : checkMarks trim Q level cap M old next base initial g route = true)
    (small : m < 3) (live : (m+1)*g.score ≤ s) (fits : s ≤ terminalHigh) :
    ∃ offer : MarkOffer, offer.checked trim Q level cap M s m old next base initial up g := by
  have byLane := List.all_eq_true.mp checked m (List.mem_range.mpr small)
  have byAddr := List.all_eq_true.mp byLane s
    (List.mem_range'.mpr ⟨s-(m+1)*g.score, by omega, by omega⟩)
  have ok := Bool.and_eq_true_iff.mp byAddr
  have bit : checkMark trim Q level cap M s m old next base initial up g (route m s up) = true := by
    cases up
    · exact ok.2
    · exact ok.1
  unfold checkMark at bit
  split at bit
  next => contradiction
  next offer _ => exact ⟨offer, of_decide_eq_true bit⟩

/-- Each selected offer has its own analytic inequality. Translations can only
read a lower-numbered lane of the same checkpoint. -/
theorem sound_of_witnesses {trim Q n A lower level cap M : ℕ} {initial : Bool}
    {base P B : Finset ℕ} {w : ℕ → ℝ} {g : Group} {old next : TerminalWords}
    (trimPos : 0 < trim) (prior : Sound trim Q n A lower level initial base P w old)
    (cert : GroupCertificate Q terminalHigh B g 1) (hQ : 0 < Q)
    (dis : Disjoint (base ∪ P) B) (primes : ∀ p ∈ base ∪ P, p.Prime) (previous : level ≤ g.score)
    (weights : ∀ p ∈ P, 0 ≤ w p ∧ w p ≤ cap) (cap_le : cap ≤ g.score-2*trim)
    (blockMark : ∀ p ∈ B, w p = (g.score-2*trim:ℕ))
    (count : ∀ x ∈ halfInterval n A, (hits B x).card ≤ M)
    (baseWords : Table) (baseBound : ∀ {e t}, TerminalCell lower base e t →
      hardMass Q n A e base ≤ baseWords.pos t)
    (hard : ∀ s ≤ terminalHigh, (step Q terminalHigh g old.hard).pos s ≤ next.hard.pos s ∧
      (step Q terminalHigh g old.hard).neg s ≤ next.hard.neg s)
    (checked : ∀ {s m up}, m < 3 → (m+1)*g.score ≤ s → s ≤ terminalHigh →
      ∃ offer : MarkOffer, offer.checked trim Q level cap M s m old next baseWords initial up g) :
    Sound trim Q n A lower g.score false base (P ∪ B) w next := by
  have hardSound {d s : ℕ} (cell : TerminalCell lower (base ∪ (P ∪ B)) d s) :
      hardMass Q n A d (base ∪ (P ∪ B)) ≤ next.hard.pos s ∧
        -hardMass Q n A d (base ∪ (P ∪ B)) ≤ next.hard.neg s := by
    obtain ⟨up, down⟩ := hard s cell.live
    rw [← union_assoc] at cell ⊢
    obtain ⟨pos, neg⟩ := terminal_hard_step_sound hQ cert dis primes cell old.hard (fun c => prior.hard c)
    exact ⟨pos.trans (by exact_mod_cast up), neg.trans (by exact_mod_cast down)⟩
  refine ⟨fun c => hardSound c, ?_, fun h => Bool.noConfusion h⟩
  intro d s m cell small live up
  have joined : TerminalCell lower ((base ∪ P) ∪ B) d s := by simpa only [union_assoc] using cell
  obtain ⟨pos, neg⟩ := hardSound cell
  have weightBound : ∀ p ∈ P ∪ B, 0 ≤ w p ∧ w p ≤ ((g.score-2*trim:ℕ):ℝ) := by
    intro p hp
    rcases mem_union.mp hp with oldMember | fresh
    · exact ⟨(weights p oldMember).1, (weights p oldMember).2.trans (Nat.cast_le.mpr cap_le)⟩
    · rw [blockMark p fresh]
      exact ⟨Nat.cast_nonneg _, le_rfl⟩
  induction m using Nat.strong_induction_on with
  | h m ih =>
    obtain ⟨offer, accepted⟩ := checked (up:=up) small live cell.live
    cases offer with
    | fallback =>
      exact (fallback_sound _ _ _ _ weightBound (baseBound joined.previous.previous) pos neg).trans
        (by exact_mod_cast accepted)
    | inclusion j =>
      obtain ⟨degree, legal, cap⟩ := accepted
      have fits := depth_fits cert.score_pos cell.live degree
      have bound := truncated_sound trimPos prior cert hQ dis primes previous small live joined weights blockMark
        fits (Or.inl legal.1) (fun more gap => depth_fits cert.score_pos cell.live
          (legal.2 more (by linarith only [gap]))) baseWords baseBound
      rw [inclusionPrice_eq trimPos] at cap
      exact bound.trans (by exact_mod_cast cap)
    | pair =>
      obtain ⟨rfl, order, room, cap⟩ := accepted
      have bound := quadratic_sound trimPos prior cert hQ dis primes previous small live joined weights blockMark
        (depth_fits cert.score_pos cell.live room) order (fun x hx _ => count x hx) baseWords baseBound
      exact bound.trans (by exact_mod_cast cap)
    | translate source =>
      obtain ⟨before, cap⟩ := accepted
      have available : (source+1)*g.score ≤ s :=
        (Nat.mul_le_mul_right _ (by omega : source+1 ≤ m+1)).trans live
      have oldBound := ih source before (before.trans small) available
      have displacement : Rebate.residual trim s m - Rebate.residual trim s source =
          2*(trim:ℤ)*((m:ℤ)-source) := by unfold Rebate.residual; ring
      have bound := signed_at_translated_word (target:=Rebate.residual trim s m) w up oldBound pos neg
      rw [displacement] at bound
      unfold shiftMark at cap
      exact bound.trans (by exact_mod_cast cap)

#print axioms checkMarks_at
#print axioms sound_of_witnesses

end OppermannP2.HalfTerminalQuadratic.Shared
