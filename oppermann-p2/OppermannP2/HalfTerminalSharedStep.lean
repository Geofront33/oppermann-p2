import OppermannP2.HalfTerminalSharedRead
import OppermannP2.HalfTerminalQuadraticUpdate

/-! The marked update uses the same three residual positions on every row.
Every candidate bounds the actual signed mass before taking their minimum. -/

namespace OppermannP2.HalfTerminalQuadratic.Shared

open Finset LegendreP2 LegendreP2.FiniteSieve HalfJoint
open LegendreP2.Greaves (GroupCertificate)
open LegendreP2.Joint (hits linear)
open LegendreP2.Joint.Direct25 (term)
open SieveMass (halfInterval)
open private fold_min_bound from OppermannP2.HalfTerminalQuadraticWords
open private HalfJoint.addterm_nonneg from OppermannP2.HalfJointClamped

private theorem hardMass_nonnegative (Q n A d : ℕ) (P : Finset ℕ) : 0 ≤ hardMass Q n A d P := by
  unfold hardMass signed HalfGreaves.Recurrence.multiples
  simp only [sign, ite_true, one_mul]
  refine mul_nonneg (by positivity) (sum_nonneg fun m _ => ?_)
  split
  · exact HalfGreaves.Recurrence.hardWeight_nonneg _ _ _ _
  · exact le_rfl

theorem seed_sound {trim Q n A lower : ℕ} {base : Finset ℕ} (w : ℕ → ℝ) (hard : Table)
    (emptyBound : ∀ {d s}, TerminalCell lower base d s →
      hardMass Q n A d base ≤ hard.pos s ∧ -hardMass Q n A d base ≤ hard.neg s) :
    Sound trim Q n A lower 0 true base ∅ w (Rebate.seed trim hard) := by
  have prior := Rebate.seed_sound (trim:=trim) w hard emptyBound
  exact ⟨fun cell => prior.hard cell,
    fun cell small live up => prior.marked cell (small.trans (by decide)) (Or.inr live) up,
    fun _ => rfl⟩

def debit (trim Q s m j : ℕ) (old : TerminalWords) (g : Group) : ℤ :=
  let gap := ((j+1:ℕ):ℤ) * (g.score-2*trim:ℕ) - Rebate.residual trim s m
  if j < g.size ∧ 0 < gap then gap * addterm Q g (old.hard.pos (s+(j+1)*g.score)) (j+1) else 0

def truncated (trim Q level cap s m j : ℕ) (old : TerminalWords) (base : Table)
    (initial up : Bool) (g : Group) : ℤ :=
  let a := Rebate.residual trim s m
  let b : ℤ := (g.score-2*trim:ℕ)
  let word (i : ℕ) := if i = 0 then old.marks m s up else
    read trim old base initial level cap (s+i*g.score) (a-i*b) (flip up i)
  (∑ i ∈ range (j+1), term Q g word i) + debit trim Q s m j old g

def truncatedAligned (trim Q level cap s m j : ℕ) (old : TerminalWords) (base : Table)
    (initial up : Bool) (g : Group) : ℤ :=
  let word (i : ℕ) := if i = 0 then old.marks m s up else
    readAligned trim old base initial level cap (s+i*g.score) (m+i) (flip up i)
  (∑ i ∈ range (j+1), term Q g word i) + debit trim Q s m j old g

theorem truncatedAligned_eq {trim Q level cap s m j : ℕ} {g : Group} (positive : 0 < trim)
    (large : 2*trim ≤ g.score) (old : TerminalWords) (base : Table) (initial up : Bool) :
    truncatedAligned trim Q level cap s m j old base initial up g =
      truncated trim Q level cap s m j old base initial up g := by
  unfold truncatedAligned truncated
  dsimp only
  congr 1
  apply sum_congr rfl
  intro i _
  unfold term
  by_cases zero : i = 0
  · simp [zero]
  · simp only [ite_eq_right zero]
    rw [← residual_after_shift large, read_aligned_eq positive]

def truncatedWithQuote (trim Q s m j : ℕ) (old : TerminalWords) (up : Bool) (g : Group)
    (quote : ℕ → ℕ → ℤ → Bool → ℤ) : ℤ :=
  let a := Rebate.residual trim s m
  let b : ℤ := (g.score-2*trim:ℕ)
  let word (i : ℕ) := if i = 0 then old.marks m s up else
    quote i (s+i*g.score) (a-i*b) (flip up i)
  (∑ i ∈ range (j+1), term Q g word i) + debit trim Q s m j old g

theorem truncated_quote_sound {trim Q n A lower level cap d s m j : ℕ} {initial up : Bool}
    {base P B : Finset ℕ} {w : ℕ → ℝ} {g : Group} {old : TerminalWords}
    (prior : Sound trim Q n A lower level initial base P w old)
    (cert : GroupCertificate Q terminalHigh B g 1) (hQ : 0 < Q)
    (dis : Disjoint (base ∪ P) B) (primes : ∀ p ∈ base ∪ P, p.Prime)
    (previous : level ≤ g.score) (channel : m < 3) (live : (m+1)*g.score ≤ s)
    (cell : TerminalCell lower ((base ∪ P) ∪ B) d s)
    (weights : ∀ p ∈ P, 0 ≤ w p ∧ w p ≤ cap) (blockMark : ∀ p ∈ B, w p = (g.score-2*trim:ℕ))
    (fits : s+j*g.score ≤ terminalHigh) (valid : legal up j B.card)
    (extraFit : j < g.size →
      0 < ((j+1:ℕ):ℤ)*(g.score-2*trim:ℕ)-Rebate.residual trim s m → s+(j+1)*g.score ≤ terminalHigh)
    (quote : ℕ → ℕ → ℤ → Bool → ℤ) (quoteSound : ∀ {e t}, TerminalCell lower (base ∪ P) e t →
      ∀ (i : ℕ) (target : ℤ) (up : Bool),
        signed Q n A e (jointWeight n A base P w target) up ≤ quote i t target up) :
    signed Q n A d (jointWeight n A base (P ∪ B) w (Rebate.residual trim s m)) up ≤
      truncatedWithQuote trim Q s m j old up g quote := by
  let a := Rebate.residual trim s m
  let b : ℤ := (g.score-2*trim:ℕ)
  let t := s+(j+1)*g.score
  let gap := ((j+1:ℕ):ℤ)*b-a
  have room : j*g.score ≤ terminalHigh := by omega
  have paid : 0 ≤ debit trim Q s m j old g := by
    change 0 ≤ if j < g.size ∧ 0 < gap then gap * addterm Q g (old.hard.pos t) (j+1) else 0
    split
    next enabled =>
      have high : t ≤ terminalHigh := extraFit enabled.1 enabled.2
      have initialAddress : 33536-lower ≤ t := cell.starts.trans (Nat.le_add_right ..)
      have atOne : TerminalCell lower (base ∪ P) 1 t :=
        ⟨by decide, high, initialAddress, by rw [one_pow]; exact Nat.pow_pos (by decide),
          fun _ _ => Nat.coprime_one_left _⟩
      have nonnegative : 0 ≤ old.hard.pos t := by
        exact_mod_cast (hardMass_nonnegative Q n A 1 (base ∪ P)).trans (prior.hard atOne).1
      exact mul_nonneg enabled.2.le (HalfJoint.addterm_nonneg hQ nonnegative)
    next => exact le_rfl
  unfold truncatedWithQuote
  apply marked_truncation_word up j (dis.mono_left subset_union_right) w
    (fun p hp => (weights p hp).1) a b (by positivity)
    (fun p hp => by simpa only [b, Int.cast_natCast] using blockMark p hp)
    cert hQ (fun p hp => cell.coprime p (mem_union_right _ hp)) valid room _ _ paid
  · intro i hi U member
    by_cases first : i = 0
    · subst i
      have empty : U = ∅ := Finset.card_eq_zero.mp (Finset.mem_powersetCard.mp member).2
      subst U
      simpa [FiniteSieve.flip, LegendreP2.BlockSieve.divisor, a] using
        prior.marked cell.previous channel ((Nat.mul_le_mul_left _ previous).trans live) up
    · have childFits : s+i*g.score ≤ terminalHigh :=
        (Nat.add_le_add_left (Nat.mul_le_mul_right _ hi) _).trans fits
      have child := cell.product dis primes cert member childFits
      simpa only [ite_eq_right first, Int.cast_sub, Int.cast_mul, Int.cast_natCast] using
        quoteSound child i (a-i*b) (flip up i)
  · intro size positive
    have notFull : j < g.size := lt_of_not_ge fun full =>
      (not_lt_of_ge ((cert.full ((Nat.mul_le_mul_right _ full).trans room)).trans full)) size
    have high := extraFit notFull positive
    refine ⟨old.hard.pos t, by omega, ?_, ?_⟩
    · intro U member
      exact (prior.hard (cell.product dis primes cert member high)).1
    · change gap * _ ≤ debit trim Q s m j old g
      change gap * _ ≤ if j < g.size ∧ 0 < gap then gap * _ else 0
      rw [ite_eq_left ⟨notFull, positive⟩]

theorem truncated_sound {trim Q n A lower level cap d s m j : ℕ} {initial up : Bool}
    {base P B : Finset ℕ} {w : ℕ → ℝ} {g : Group} {old : TerminalWords}
    (trimPos : 0 < trim) (prior : Sound trim Q n A lower level initial base P w old)
    (cert : GroupCertificate Q terminalHigh B g 1) (hQ : 0 < Q)
    (dis : Disjoint (base ∪ P) B) (primes : ∀ p ∈ base ∪ P, p.Prime)
    (previous : level ≤ g.score) (channel : m < 3) (live : (m+1)*g.score ≤ s)
    (cell : TerminalCell lower ((base ∪ P) ∪ B) d s)
    (weights : ∀ p ∈ P, 0 ≤ w p ∧ w p ≤ cap) (blockMark : ∀ p ∈ B, w p = (g.score-2*trim:ℕ))
    (fits : s+j*g.score ≤ terminalHigh) (valid : legal up j B.card)
    (extraFit : j < g.size →
      0 < ((j+1:ℕ):ℤ)*(g.score-2*trim:ℕ)-Rebate.residual trim s m → s+(j+1)*g.score ≤ terminalHigh)
    (baseWords : Table) (baseBound : ∀ {e t}, TerminalCell lower base e t →
      hardMass Q n A e base ≤ baseWords.pos t) :
    signed Q n A d (jointWeight n A base (P ∪ B) w (Rebate.residual trim s m)) up ≤
      truncated trim Q level cap s m j old baseWords initial up g :=
  truncated_quote_sound prior cert hQ dis primes previous channel live cell weights blockMark fits
    valid extraFit (fun _ => read trim old baseWords initial level cap)
    (fun child _ target up => read_sound trimPos prior child weights baseWords
      (baseBound child.previous) target up)

def quadratic (trim Q level cap s m M : ℕ) (old : TerminalWords) (base : Table)
    (initial : Bool) (g : Group) : ℤ :=
  let a := (Rebate.residual trim s m).toNat
  let b := g.score - 2*trim
  let first := firstResidual 1 a b
  price Q 1 g (old.marks m s true)
    (read trim old base initial level cap (s+g.score) first false)
    (read trim old base initial level cap (s+2*g.score) (secondResidual 1 a first M) true)

def quadraticWithQuote (trim Q s m M : ℕ) (old : TerminalWords) (g : Group)
    (quote : ℕ → ℕ → ℤ → Bool → ℤ) : ℤ :=
  let a := (Rebate.residual trim s m).toNat
  let b := g.score - 2*trim
  let first := firstResidual 1 a b
  price Q 1 g (old.marks m s true)
    (quote 1 (s+g.score) first false)
    (quote 2 (s+2*g.score) (secondResidual 1 a first M) true)

theorem quadratic_quote_sound {trim Q n A lower level cap d s m M : ℕ} {initial : Bool}
    {base P B : Finset ℕ} {w : ℕ → ℝ} {g : Group} {old : TerminalWords}
    (prior : Sound trim Q n A lower level initial base P w old)
    (cert : GroupCertificate Q terminalHigh B g 1) (hQ : 0 < Q)
    (dis : Disjoint (base ∪ P) B) (primes : ∀ p ∈ base ∪ P, p.Prime)
    (previous : level ≤ g.score) (channel : m < 3) (live : (m+1)*g.score ≤ s)
    (cell : TerminalCell lower ((base ∪ P) ∪ B) d s)
    (weights : ∀ p ∈ P, 0 ≤ w p ∧ w p ≤ cap) (blockMark : ∀ p ∈ B, w p = (g.score-2*trim:ℕ))
    (fits : s+2*g.score ≤ terminalHigh) (order : ((g.score-2*trim:ℕ):ℤ) ≤ Rebate.residual trim s m)
    (count : ∀ x ∈ halfInterval n A, d ∣ x → (hits B x).card ≤ M)
    (quote : ℕ → ℕ → ℤ → Bool → ℤ) (quoteSound : ∀ {e t}, TerminalCell lower (base ∪ P) e t →
      ∀ (i : ℕ) (target : ℤ) (up : Bool),
        signed Q n A e (jointWeight n A base P w target) up ≤ quote i t target up) :
    signed Q n A d (jointWeight n A base (P ∪ B) w (Rebate.residual trim s m)) true ≤
      quadraticWithQuote trim Q s m M old g quote := by
  let a := (Rebate.residual trim s m).toNat
  have anchored : (a:ℤ) = Rebate.residual trim s m :=
    Int.toNat_of_nonneg ((Int.natCast_nonneg _).trans order)
  have ordered : g.score-2*trim ≤ a := by omega
  unfold quadraticWithQuote
  rw [← anchored, Int.cast_natCast, Int.toNat_natCast]
  apply marked_word_sound hQ (by decide : 0 < 1) ordered (by omega : 2*g.score ≤ terminalHigh) cert
    (dis.mono_left subset_union_right) w (fun p hp => (weights p hp).1) blockMark
    (fun p hp => cell.coprime p (mem_union_right _ hp)) count
  · simpa only [← anchored, Int.cast_natCast] using
      prior.marked cell.previous channel ((Nat.mul_le_mul_left _ previous).trans live) true
  · intro U member
    have child := cell.product dis primes cert member (by omega : s+1*g.score ≤ terminalHigh)
    simp only [one_mul] at child
    have bound := quoteSound child 1 (firstResidual 1 a (g.score-2*trim)) false
    exact_mod_cast bound
  · intro U member
    have child := cell.product dis primes cert member fits
    have bound := quoteSound child 2 (secondResidual 1 a (firstResidual 1 a (g.score-2*trim)) M) true
    exact_mod_cast bound

theorem quadratic_sound {trim Q n A lower level cap d s m M : ℕ} {initial : Bool}
    {base P B : Finset ℕ} {w : ℕ → ℝ} {g : Group} {old : TerminalWords}
    (trimPos : 0 < trim) (prior : Sound trim Q n A lower level initial base P w old)
    (cert : GroupCertificate Q terminalHigh B g 1) (hQ : 0 < Q)
    (dis : Disjoint (base ∪ P) B) (primes : ∀ p ∈ base ∪ P, p.Prime)
    (previous : level ≤ g.score) (channel : m < 3) (live : (m+1)*g.score ≤ s)
    (cell : TerminalCell lower ((base ∪ P) ∪ B) d s)
    (weights : ∀ p ∈ P, 0 ≤ w p ∧ w p ≤ cap) (blockMark : ∀ p ∈ B, w p = (g.score-2*trim:ℕ))
    (fits : s+2*g.score ≤ terminalHigh) (order : ((g.score-2*trim:ℕ):ℤ) ≤ Rebate.residual trim s m)
    (count : ∀ x ∈ halfInterval n A, d ∣ x → (hits B x).card ≤ M)
    (baseWords : Table) (baseBound : ∀ {e t}, TerminalCell lower base e t →
      hardMass Q n A e base ≤ baseWords.pos t) :
    signed Q n A d (jointWeight n A base (P ∪ B) w (Rebate.residual trim s m)) true ≤
      quadratic trim Q level cap s m M old baseWords initial g :=
  quadratic_quote_sound prior cert hQ dis primes previous channel live cell weights blockMark fits
    order count (fun _ => read trim old baseWords initial level cap)
    (fun child _ target up => read_sound trimPos prior child weights baseWords
      (baseBound child.previous) target up)

def depth (g : Group) (s : ℕ) : ℕ := min 3 (min g.size ((terminalHigh-s)/g.score))

private theorem depth_fits {g : Group} {s j : ℕ} (positive : 0 < g.score) (live : s ≤ terminalHigh)
    (below : j ≤ depth g s) : s+j*g.score ≤ terminalHigh := by
  have last : j ≤ (terminalHigh-s)/g.score := below.trans ((min_le_right 3 _).trans (min_le_right _ _))
  have products := (Nat.le_div_iff_mul_le positive).mp last
  omega

def admits (trim : ℕ) (g : Group) (s m j : ℕ) (up : Bool) : Prop :=
  up = decide (Even j) ∧
    (j < g.size → Rebate.residual trim s m < ((j+1:ℕ):ℤ)*(g.score-2*trim:ℕ) → j+1 ≤ depth g s)

instance (trim : ℕ) (g : Group) (s m j : ℕ) (up : Bool) : Decidable (admits trim g s m j up) := by
  unfold admits
  infer_instance

def localWord (trim Q level cap M s m : ℕ) (old : TerminalWords) (base hard : Table)
    (initial up : Bool) (g : Group) : ℤ :=
  let a := Rebate.residual trim s m
  let b := g.score-2*trim
  let bonferroni := ((List.range (depth g s+1)).filter (fun j => decide (admits trim g s m j up))).map
    (fun j => truncated trim Q level cap s m j old base initial up g)
  let pair := if up = true ∧ (b:ℤ) ≤ a ∧ 2 ≤ depth g s then
    [quadratic trim Q level cap s m M old base initial g] else []
  (bonferroni ++ pair).foldl min (fallback hard base s b a up)

private def nextWord (trim : ℕ) (hard : Table) (s : ℕ) (up : Bool) (atPosition : ℕ → ℤ) : ℕ → ℤ
  | 0 => atPosition 0
  | m+1 => min (atPosition (m+1)) (nextWord trim hard s up atPosition m +
      linear (if up then 2*(trim:ℤ) else -(2*(trim:ℤ))) (hard.pos s) (hard.neg s))

def advance (trim Q level cap M : ℕ) (old : TerminalWords) (base : Table)
    (initial : Bool) (g : Group) : TerminalWords :=
  let hard := step Q terminalHigh g old.hard
  ⟨hard, fun m s up => nextWord trim hard s up (fun i => localWord trim Q level cap M s i old base hard initial up g) m⟩

theorem advance_sound {trim Q n A lower level cap M : ℕ} {initial : Bool}
    {base P B : Finset ℕ} {w : ℕ → ℝ} {g : Group} {old : TerminalWords}
    (trimPos : 0 < trim) (prior : Sound trim Q n A lower level initial base P w old)
    (cert : GroupCertificate Q terminalHigh B g 1) (hQ : 0 < Q)
    (dis : Disjoint (base ∪ P) B) (primes : ∀ p ∈ base ∪ P, p.Prime) (previous : level ≤ g.score)
    (weights : ∀ p ∈ P, 0 ≤ w p ∧ w p ≤ cap) (cap_le : cap ≤ g.score-2*trim)
    (blockMark : ∀ p ∈ B, w p = (g.score-2*trim:ℕ))
    (count : ∀ x ∈ halfInterval n A, (hits B x).card ≤ M)
    (baseWords : Table) (baseBound : ∀ {e t}, TerminalCell lower base e t →
      hardMass Q n A e base ≤ baseWords.pos t) :
    Sound trim Q n A lower g.score false base (P ∪ B) w
      (advance trim Q level cap M old baseWords initial g) := by
  let hard := step Q terminalHigh g old.hard
  have hardSound {d s : ℕ} (cell : TerminalCell lower (base ∪ (P ∪ B)) d s) :
      hardMass Q n A d (base ∪ (P ∪ B)) ≤ hard.pos s ∧
        -hardMass Q n A d (base ∪ (P ∪ B)) ≤ hard.neg s := by
    rw [← union_assoc] at cell ⊢
    exact terminal_hard_step_sound hQ cert dis primes cell old.hard (fun c => prior.hard c)
  refine ⟨fun c => hardSound c, ?_, fun h => Bool.noConfusion h⟩
  intro d s m cell channel live up
  have joined : TerminalCell lower ((base ∪ P) ∪ B) d s := by simpa only [union_assoc] using cell
  obtain ⟨positive, negative⟩ := hardSound cell
  have weightBound : ∀ p ∈ P ∪ B, 0 ≤ w p ∧ w p ≤ ((g.score-2*trim:ℕ):ℝ) := by
    intro p hp
    rcases mem_union.mp hp with inOld | fresh
    · exact ⟨(weights p inOld).1, (weights p inOld).2.trans (Nat.cast_le.mpr cap_le)⟩
    · rw [blockMark p fresh]
      exact ⟨Nat.cast_nonneg _, le_rfl⟩
  let value (i : ℕ) := signed Q n A d (jointWeight n A base (P ∪ B) w (Rebate.residual trim s i)) up
  have localSound (i : ℕ) (small : i < 3) (active : (i+1)*g.score ≤ s) :
      value i ≤ localWord trim Q level cap M s i old baseWords hard initial up g := by
    unfold localWord
    apply fold_min_bound
    · exact fallback_sound _ _ _ _ weightBound (baseBound joined.previous.previous) positive negative
    · intro word somewhere
      rcases List.mem_append.mp somewhere with byTruncation | byQuadratic
      · obtain ⟨j, hj, rfl⟩ := List.mem_map.mp byTruncation
        obtain ⟨inRange, enabled⟩ := List.mem_filter.mp hj
        have valid := of_decide_eq_true enabled
        have fits := depth_fits cert.score_pos cell.live (Nat.lt_succ_iff.mp (List.mem_range.mp inRange))
        exact truncated_sound trimPos prior cert hQ dis primes previous small active joined weights blockMark
          fits (Or.inl valid.1) (fun more gap => depth_fits cert.score_pos cell.live
            (valid.2 more (by linarith only [gap]))) baseWords baseBound
      · split at byQuadratic
        next enabled =>
          obtain ⟨rfl, order, room⟩ := enabled
          obtain rfl := List.mem_singleton.mp byQuadratic
          exact quadratic_sound trimPos prior cert hQ dis primes previous small active joined weights blockMark
            (depth_fits cert.score_pos cell.live room) order (fun x hx _ => count x hx) baseWords baseBound
        next => cases byQuadratic
  change value m ≤ nextWord trim hard s up (fun i => localWord trim Q level cap M s i old baseWords hard initial up g) m
  induction m with
  | zero => exact localSound 0 channel live
  | succ i ih =>
    rw [nextWord.eq_2, Int.cast_min]
    have before := (Nat.mul_le_mul_right g.score (Nat.le_succ (i+1))).trans live
    have location : Rebate.residual trim s (i+1) - Rebate.residual trim s i = 2*(trim:ℤ) := by
      unfold Rebate.residual
      push_cast
      ring
    have moved := signed_at_translated_word (target:=Rebate.residual trim s (i+1)) w up
      (ih (by omega) before) positive negative
    rw [location] at moved
    exact le_min (localSound (i+1) channel live) moved

/-- Materialize the valid entries once per group, so reading a checkpoint does
not re-run its earlier marked updates. Invalid entries are never consulted by
the soundness invariant. The ordinary hard step already stores an array. -/
def materialize (level : ℕ) (words : TerminalWords) : TerminalWords :=
  let stored := Array.ofFn (n:=terminalHigh+1) fun (s : Fin (terminalHigh+1)) =>
    Array.ofFn (n:=3) fun (m : Fin 3) =>
      if ((m:ℕ)+1)*level ≤ (s:ℕ) then (words.marks m s true, words.marks m s false) else (0,0)
  ⟨words.hard, fun m s up =>
    let entry := (((stored[s]?).getD #[])[m]?).getD (0,0)
    if up then entry.1 else entry.2⟩

theorem materialize_mark {level s m : ℕ} (words : TerminalWords) (up : Bool)
    (fits : s ≤ terminalHigh) (small : m < 3) (live : (m+1)*level ≤ s) :
    (materialize level words).marks m s up = words.marks m s up := by
  have address : s < terminalHigh+1 := Nat.lt_succ_of_le fits
  cases up <;> simp [materialize, address, small, live]

theorem Sound.materialized {trim Q n A lower level : ℕ} {initial : Bool}
    {base P : Finset ℕ} {w : ℕ → ℝ} {words : TerminalWords}
    (prior : Sound trim Q n A lower level initial base P w words) :
    Sound trim Q n A lower level initial base P w (materialize level words) := by
  refine ⟨fun cell => prior.hard cell, ?_, prior.empty_of_initial⟩
  intro d s m cell small live up
  rw [materialize_mark words up cell.live small live]
  exact prior.marked cell small live up

#print axioms truncated_sound
#print axioms quadratic_sound
#print axioms advance_sound
#print axioms Sound.materialized

end OppermannP2.HalfTerminalQuadratic.Shared
