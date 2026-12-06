import OppermannP2.HalfTerminalSharedSparse

/-! Retain a single valid read at each residual. Its price dominates the
minimum, and each directed coefficient acts monotonically on that price. -/

namespace OppermannP2.HalfTerminalQuadratic.Shared

open Finset LegendreP2 LegendreP2.FiniteSieve
open LegendreP2.Joint (linear)
open LegendreP2.Joint.Direct25 (term)
open private localOffers foldl_min_le_start foldl_min_le_member from OppermannP2.HalfTerminalSharedRead

inductive ReadChoice where
  | coarse
  | shift (lane : ℕ)
  | chord (lane : ℕ)

def ReadChoice.decode : ℕ → ReadChoice
  | 1 => .shift 0
  | 2 => .shift 1
  | 4 => .shift 2
  | 3 => .chord 0
  | 6 => .chord 1
  | _ => .coarse

private def translated (trim s lane : ℕ) (words : TerminalWords) (target : ℤ) (up : Bool) : ℤ :=
  let drift := target - Rebate.residual trim s lane
  words.marks lane s up + linear (if up then drift else -drift) (words.hard.pos s) (words.hard.neg s)

private def chordPrice (trim s lane : ℕ) (words : TerminalWords) (target : ℤ) (up : Bool) : ℤ :=
  interpolatedWord (Rebate.residual trim s lane) (Rebate.residual trim s (lane+1)) target
    (words.marks lane s up) (words.marks (lane+1) s up)

def readPicked (trim : ℕ) (words : TerminalWords) (base : Table) (initial : Bool)
    (level cap s : ℕ) (target : ℤ) (up : Bool) (chosen : ReadChoice) : ℤ :=
  if initial then linear (if up then target else -target) (words.hard.pos s) (words.hard.neg s)
  else
    let defaultPrice := fallback words.hard base s cap target up
    match chosen with
    | .coarse => defaultPrice
    | .shift lane =>
      if lane < liveCount level s then translated trim s lane words target up else defaultPrice
    | .chord lane =>
      if lane+1 < liveCount level s ∧ Rebate.residual trim s lane ≤ target ∧
          target ≤ Rebate.residual trim s (lane+1) then
        chordPrice trim s lane words target up
      else defaultPrice

theorem read_le_picked (trim : ℕ) (words : TerminalWords) (base : Table) (initial : Bool)
    (level cap s : ℕ) (target : ℤ) (up : Bool) (chosen : ReadChoice) :
    read trim words base initial level cap s target up ≤
      readPicked trim words base initial level cap s target up chosen := by
  cases initial with
  | true => exact le_rfl
  | false =>
    cases chosen with
    | coarse => exact foldl_min_le_start _ _
    | shift lane =>
      simp only [read, readPicked, Bool.false_eq_true, ite_false]
      split
      next active =>
        apply foldl_min_le_member
        apply List.mem_flatMap.mpr
        refine ⟨lane, List.mem_range.mpr active, ?_⟩
        by_cases between : lane+1 < liveCount level s ∧
            Rebate.residual trim s lane ≤ target ∧ target ≤ Rebate.residual trim s (lane+1)
        · simp [localOffers, between, translated]
        · simp [localOffers, between, translated]
      next => apply foldl_min_le_start
    | chord lane =>
      simp only [read, readPicked, Bool.false_eq_true, ite_false]
      split
      next active =>
        apply foldl_min_le_member
        apply List.mem_flatMap.mpr
        refine ⟨lane, List.mem_range.mpr (Nat.lt_of_succ_lt active.1), ?_⟩
        simp [localOffers, active, chordPrice]
      next => apply foldl_min_le_start

private theorem ceilZ_mono {Q : ℕ} (hQ : 0 < Q) {x y : ℤ} (h : x ≤ y) :
    ceilZ x Q ≤ ceilZ y Q := by
  unfold ceilZ
  exact neg_le_neg (Int.ediv_le_ediv (by exact_mod_cast hQ) (neg_le_neg h))

private theorem addterm_mono {Q : ℕ} (hQ : 0 < Q) (g : Group) (j : ℕ) {x y : ℤ} (h : x ≤ y) :
    addterm Q g x j ≤ addterm Q g y j := by
  unfold addterm
  apply ceilZ_mono hQ
  by_cases xp : 0 ≤ x
  · simp only [ite_eq_left xp, ite_eq_left (xp.trans h)]
    exact mul_le_mul_of_nonneg_right h (Int.natCast_nonneg _)
  · simp only [ite_eq_right xp]
    by_cases yp : 0 ≤ y
    · rw [ite_eq_left yp]
      exact (mul_nonpos_of_nonpos_of_nonneg (le_of_not_ge xp) (Int.natCast_nonneg _)).trans
        (mul_nonneg yp (Int.natCast_nonneg _))
    · rw [ite_eq_right yp]
      exact mul_le_mul_of_nonneg_right h (Int.natCast_nonneg _)

private def sumLayers (Q : ℕ) (g : Group) (word : ℕ → ℤ) : ℕ → ℤ
  | 0 => word 0
  | j+1 => sumLayers Q g word j + addterm Q g (word (j+1)) (j+1)

private theorem sumLayers_eq (Q : ℕ) (g : Group) (word : ℕ → ℤ) (j : ℕ) :
    sumLayers Q g word j = ∑ i ∈ range (j+1), term Q g word i := by
  induction j with
  | zero => simp [sumLayers, term]
  | succ i ih => rw [sumLayers, sum_range_succ, ih]; simp [term]

def truncatedPicked (trim Q level cap s m j : ℕ) (old : TerminalWords) (base : Table)
    (initial up : Bool) (g : Group) (picks : ℕ → ReadChoice) : ℤ :=
  let a := Rebate.residual trim s m
  let b : ℤ := (g.score-2*trim:ℕ)
  let word (i : ℕ) := if i = 0 then old.marks m s up else
    readPicked trim old base initial level cap (s+i*g.score) (a-i*b) (flip up i) (picks i)
  sumLayers Q g word j + debit trim Q s m j old g

theorem truncated_le_picked (trim Q level cap s m j : ℕ) (old : TerminalWords) (base : Table)
    (initial up : Bool) (g : Group) (picks : ℕ → ReadChoice) (hQ : 0 < Q) :
    truncated trim Q level cap s m j old base initial up g ≤
      truncatedPicked trim Q level cap s m j old base initial up g picks := by
  simp only [truncated, truncatedPicked, sumLayers_eq]
  refine add_le_add ?_ le_rfl
  apply sum_le_sum
  intro i _
  by_cases first : i = 0
  · simp [term, first]
  · simp only [term, first, ite_false]
    exact addterm_mono hQ _ _ (read_le_picked _ _ _ _ _ _ _ _ _ _)

def quadraticPicked (trim Q level cap s m M : ℕ) (old : TerminalWords) (base : Table)
    (initial : Bool) (g : Group) (picks : ℕ → ReadChoice) : ℤ :=
  let a := (Rebate.residual trim s m).toNat
  let b := g.score - 2*trim
  let first := firstResidual 1 a b
  price Q 1 g (old.marks m s true)
    (readPicked trim old base initial level cap (s+g.score) first false (picks 1))
    (readPicked trim old base initial level cap (s+2*g.score) (secondResidual 1 a first M) true (picks 2))

theorem quadratic_le_picked (trim Q level cap s m M : ℕ) (old : TerminalWords) (base : Table)
    (initial : Bool) (g : Group) (picks : ℕ → ReadChoice) (hQ : 0 < Q) :
    quadratic trim Q level cap s m M old base initial g ≤
      quadraticPicked trim Q level cap s m M old base initial g picks := by
  simp only [quadratic, quadraticPicked, price]
  refine add_le_add (add_le_add le_rfl ?_) ?_
  all_goals
    apply ceilZ_mono (by decide)
    apply mul_le_mul_of_nonneg_left _ (by decide)
    exact addterm_mono hQ _ _ (read_le_picked _ _ _ _ _ _ _ _ _ _)

open private inclusionPrice_eq from OppermannP2.HalfTerminalSharedWitness

def MarkOffer.picked (offer : MarkOffer) (trim Q level cap M s m : ℕ)
    (old next : TerminalWords) (base : Table) (initial up : Bool) (g : Group)
    (picks : ℕ → ReadChoice) : Prop :=
  let a := Rebate.residual trim s m
  let b := g.score-2*trim
  let target := next.marks m s up
  match offer with
  | .fallback => Shared.fallback next.hard base s b a up ≤ target
  | .inclusion j => j ≤ depth g s ∧ admits trim g s m j up ∧
      truncatedPicked trim Q level cap s m j old base initial up g picks ≤ target
  | .pair => up = true ∧ (b:ℤ) ≤ a ∧ 2 ≤ depth g s ∧
      quadraticPicked trim Q level cap s m M old base initial g picks ≤ target
  | .translate source => source < m ∧ shiftMark trim s source m next up ≤ target

instance (offer : MarkOffer) (trim Q level cap M s m : ℕ) (old next : TerminalWords)
    (base : Table) (initial up : Bool) (g : Group) (picks : ℕ → ReadChoice) :
    Decidable (offer.picked trim Q level cap M s m old next base initial up g picks) := by
  cases offer <;> unfold MarkOffer.picked <;> infer_instance

theorem MarkOffer.checked_of_picked {offer : MarkOffer} {trim Q level cap M s m : ℕ}
    {old next : TerminalWords} {base : Table} {initial up : Bool} {g : Group} {picks : ℕ → ReadChoice}
    (trimPos : 0<trim) (hQ : 0<Q)
    (checked : offer.picked trim Q level cap M s m old next base initial up g picks) :
    offer.checked trim Q level cap M s m old next base initial up g := by
  cases offer with
  | fallback => exact checked
  | translate source => exact checked
  | inclusion j =>
    obtain ⟨degree, legal, bound⟩ := checked
    refine ⟨degree,legal,?_⟩
    rw [inclusionPrice_eq trimPos]
    exact (truncated_le_picked trim Q level cap s m j old base initial up g picks hQ).trans bound
  | pair =>
    obtain ⟨side, order, room, bound⟩ := checked
    exact ⟨side,order,room,(quadratic_le_picked trim Q level cap s m M old base initial g picks hQ).trans bound⟩

def checkPicked (trim Q level cap M s m : ℕ) (old next : TerminalWords)
    (base : Table) (initial up : Bool) (g : Group) (code : ℕ) : Bool :=
  match MarkOffer.decode (code%8).toUInt8 with
  | none => false
  | some offer => decide (offer.picked trim Q level cap M s m old next base initial up g
      (fun i => ReadChoice.decode ((code >>> (3*i)) % 8)))

theorem checkPicked_sound {trim Q level cap M s m code : ℕ} {old next : TerminalWords}
    {base : Table} {initial up : Bool} {g : Group} (trimPos : 0<trim) (hQ : 0<Q)
    (ok : checkPicked trim Q level cap M s m old next base initial up g code = true) :
    ∃ offer : MarkOffer, offer.checked trim Q level cap M s m old next base initial up g := by
  unfold checkPicked at ok
  split at ok
  next => contradiction
  next offer _ => exact ⟨offer, MarkOffer.checked_of_picked trimPos hQ (of_decide_eq_true ok)⟩

theorem completeMarks_picked_witnesses {trim Q level cap M : ℕ} {initial : Bool} {g : Group}
    {base : Table} {old stored : TerminalWords} {kept : ℕ → ℕ → Bool → Bool}
    {route : ℕ → ℕ → Bool → ℕ} (trimPos : 0<trim) (hQ : 0<Q)
    (checked : ∀ {s m up}, m < 3 → (m+1)*g.score ≤ s → s ≤ terminalHigh →
      kept m s up = true →
      checkPicked trim Q level cap M s m old (completeMarks trim g base stored kept)
        base initial up g (route m s up) = true) :
    ∀ {s m up}, m < 3 → (m+1)*g.score ≤ s → s ≤ terminalHigh →
      ∃ offer : MarkOffer, offer.checked trim Q level cap M s m old
        (completeMarks trim g base stored kept) base initial up g := by
  intro s m up small live fits
  cases present : kept m s up
  · exact ⟨.fallback, by simp [MarkOffer.checked, completeMarks, present]⟩
  · exact checkPicked_sound trimPos hQ (checked small live fits present)

#print axioms checkPicked_sound
#print axioms completeMarks_picked_witnesses

end OppermannP2.HalfTerminalQuadratic.Shared
