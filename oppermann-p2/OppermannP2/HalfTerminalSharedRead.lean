import OppermannP2.HalfTerminalQuadraticRebate
import OppermannP2.HalfTerminalQuadraticOffers

/-! Three signed residual positions suffice for the shared finite sieve. A read
uses the base and zero-hit masses, an affine shift, or the chord between two
available positions at the requested modulus. -/

namespace OppermannP2.HalfTerminalQuadratic.Shared

open Finset LegendreP2 LegendreP2.FiniteSieve HalfJoint
open LegendreP2.Joint (linear linear_ge)
open private fold_min_bound from OppermannP2.HalfTerminalQuadraticWords

structure Sound (trim Q n A lower level : ℕ) (initial : Bool)
    (base P : Finset ℕ) (w : ℕ → ℝ) (words : TerminalWords) : Prop where
  hard : ∀ {d s}, TerminalCell lower (base ∪ P) d s →
    hardMass Q n A d (base ∪ P) ≤ words.hard.pos s ∧
      -hardMass Q n A d (base ∪ P) ≤ words.hard.neg s
  marked : ∀ {d s m}, TerminalCell lower (base ∪ P) d s → m < 3 →
    (m + 1) * level ≤ s → ∀ up,
      signed Q n A d (jointWeight n A base P w (Rebate.residual trim s m)) up ≤
        words.marks m s up
  empty_of_initial : initial = true → P = ∅

def liveCount (level s : ℕ) : ℕ := min 3 (s / level)

def fallback (hard base : Table) (s cap : ℕ) (target : ℤ) (upper : Bool) : ℤ :=
  if upper then
    cap * base.pos s + linear (target - cap) (hard.pos s) (hard.neg s)
  else
    linear (-target) (hard.pos s) (hard.neg s)

private def localOffers (trim : ℕ) (words : TerminalWords) (s count : ℕ)
    (target : ℤ) (upper : Bool) (m : ℕ) : List ℤ :=
  let left := Rebate.residual trim s m
  let right := Rebate.residual trim s (m + 1)
  let drift := target - left
  let translated := words.marks m s upper +
    linear (if upper then drift else -drift) (words.hard.pos s) (words.hard.neg s)
  if m + 1 < count ∧ left ≤ target ∧ target ≤ right then
    [translated, interpolatedWord left right target (words.marks m s upper) (words.marks (m+1) s upper)]
  else [translated]

def read (trim : ℕ) (words : TerminalWords) (base : Table) (initial : Bool)
    (level cap s : ℕ) (target : ℤ) (upper : Bool) : ℤ :=
  if initial then
    linear (if upper then target else -target) (words.hard.pos s) (words.hard.neg s)
  else
    let count := liveCount level s
    ((List.range count).flatMap (localOffers trim words s count target upper)).foldl min
      (fallback words.hard base s cap target upper)

/-- A divisor-subset shift moves the target by a whole number of residual lanes. -/
theorem residual_after_shift {trim s m j v : ℕ} (score : 2*trim ≤ v) :
    Rebate.residual trim (s+j*v) (m+j) = Rebate.residual trim s m - (j:ℤ)*(v-2*trim:ℕ) := by
  unfold Rebate.residual
  rw [Int.natCast_sub score]
  push_cast
  ring

def alignedOffer (trim s target atLane : ℕ) (words : TerminalWords) (upper : Bool) : ℤ :=
  let drift := 2*(trim:ℤ)*((target:ℤ)-atLane)
  words.marks atLane s upper + linear (if upper then drift else -drift) (words.hard.pos s) (words.hard.neg s)

def readAligned (trim : ℕ) (words : TerminalWords) (base : Table) (initial : Bool)
    (level cap s target : ℕ) (upper : Bool) : ℤ :=
  let a := Rebate.residual trim s target
  if initial then linear (if upper then a else -a) (words.hard.pos s) (words.hard.neg s)
  else ((List.range (liveCount level s)).map (fun m => alignedOffer trim s target m words upper)).foldl min
    (fallback words.hard base s cap a upper)

private theorem foldl_min_le_start (xs : List ℤ) (x : ℤ) : xs.foldl min x ≤ x := by
  induction xs generalizing x with
  | nil => exact le_rfl
  | cons y ys ih => exact (ih (min x y)).trans (min_le_left _ _)

private theorem foldl_min_le_member {xs : List ℤ} {y : ℤ} (member : y ∈ xs) (x : ℤ) : xs.foldl min x ≤ y := by
  induction xs generalizing x with
  | nil => simp at member
  | cons b rest ih =>
    rcases List.mem_cons.mp member with rfl | after
    · exact (foldl_min_le_start rest _).trans (min_le_right _ _)
    · exact ih after (min x b)

private theorem foldl_min_eq_of_members {xs ys : List ℤ} (same : ∀ y, y ∈ xs ↔ y ∈ ys) (x : ℤ) :
    xs.foldl min x = ys.foldl min x := by
  apply le_antisymm
  · have inequality := fold_min_bound ((xs.foldl min x:ℤ):ℝ) ys x
      (by exact_mod_cast foldl_min_le_start xs x)
      (fun y hy => by exact_mod_cast foldl_min_le_member ((same y).mpr hy) x)
    exact_mod_cast inequality
  · have inequality := fold_min_bound ((ys.foldl min x:ℤ):ℝ) xs x
      (by exact_mod_cast foldl_min_le_start ys x)
      (fun y hy => by exact_mod_cast foldl_min_le_member ((same y).mp hy) x)
    exact_mod_cast inequality

private theorem interpolate_at_ends {l r y z : ℤ} (order : l < r) :
    interpolatedWord l r l y z = y ∧ interpolatedWord l r r y z = z := by
  have signed : ((r-l).toNat:ℤ) = r-l := Int.toNat_of_nonneg (by omega)
  have exercise (v : ℤ) : ceilZ ((r-l)*v) (r-l).toNat = v := by
    unfold ceilZ
    rw [signed, ← mul_neg, Int.mul_ediv_cancel_left _ (by omega)]
    omega
  constructor <;> simpa [interpolatedWord] using exercise _

/-- At a residual reached by a divisor-subset shift, a chord can only read an
endpoint. All translated reads have an address-independent multiplier. -/
theorem read_aligned_eq {trim : ℕ} (positive : 0 < trim) (words : TerminalWords) (base : Table)
    (initial : Bool) (level cap s target : ℕ) (upper : Bool) :
    read trim words base initial level cap s (Rebate.residual trim s target) upper =
      readAligned trim words base initial level cap s target upper := by
  have drift (m : ℕ) : Rebate.residual trim s target - Rebate.residual trim s m =
      2*(trim:ℤ)*((target:ℤ)-m) := by unfold Rebate.residual; ring
  have order : StrictMono (Rebate.residual trim s) := by
    intro i j increasing
    have ht : (0:ℤ) < trim := by exact_mod_cast positive
    have ij : (i:ℤ) < j := by exact_mod_cast increasing
    unfold Rebate.residual
    linarith only [mul_lt_mul_of_pos_left ij (show (0:ℤ) < 2*trim by omega)]
  have atSelf (m : ℕ) : alignedOffer trim s m m words upper = words.marks m s upper := by
    cases upper <;> simp [alignedOffer, linear]
  unfold read readAligned
  split
  · rfl
  · dsimp only
    apply foldl_min_eq_of_members
    intro value
    constructor
    · intro occurrence
      obtain ⟨m, member, found⟩ := List.mem_flatMap.mp occurrence
      simp only [localOffers, drift] at found
      change value ∈ (if _ then [alignedOffer trim s target m words upper, _]
        else [alignedOffer trim s target m words upper]) at found
      split at found
      next between =>
        obtain ⟨nextLive, first, last⟩ := between
        rcases List.mem_cons.mp found with rfl | chord
        · exact List.mem_map.mpr ⟨m, member, rfl⟩
        have inside : m ≤ target ∧ target ≤ m+1 :=
          ⟨(order.le_iff_le).mp first, (order.le_iff_le).mp last⟩
        have sides := interpolate_at_ends (order (Nat.lt_succ_self m))
          (y:=words.marks m s upper) (z:=words.marks (m+1) s upper)
        have chordValue := List.mem_singleton.mp chord
        have hit : target = m ∨ target = m+1 := by omega
        rcases hit with eq | eq
        · rw [eq, sides.1] at chordValue
          refine List.mem_map.mpr ⟨m, member, ?_⟩
          rw [eq, atSelf, chordValue]
        · rw [eq, sides.2] at chordValue
          refine List.mem_map.mpr ⟨m+1, List.mem_range.mpr nextLive, ?_⟩
          rw [eq, atSelf, chordValue]
      next =>
        exact List.mem_map.mpr ⟨m, member, (List.mem_singleton.mp found).symm⟩
    · intro occurrence
      obtain ⟨m, member, rfl⟩ := List.mem_map.mp occurrence
      refine List.mem_flatMap.mpr ⟨m, member, ?_⟩
      simp only [localOffers, drift]
      split <;> simp [alignedOffer]

theorem fallback_sound {Q n A d s cap : ℕ} {base P : Finset ℕ} {w : ℕ → ℝ}
    (target : ℤ) (upper : Bool) (hard baseWords : Table)
    (weights : ∀ p ∈ P, 0 ≤ w p ∧ w p ≤ cap)
    (baseBound : hardMass Q n A d base ≤ baseWords.pos s)
    (positive : hardMass Q n A d (base ∪ P) ≤ hard.pos s)
    (negative : -hardMass Q n A d (base ∪ P) ≤ hard.neg s) :
    signed Q n A d (jointWeight n A base P w target) upper ≤
      fallback hard baseWords s cap target upper := by
  have both := marked_fallback_words (a:=target) (b:=(cap:ℤ))
    w (by positivity) (by simpa only [Int.cast_natCast] using weights) baseBound positive negative
  cases upper
  · exact both.2
  · exact both.1

theorem read_sound {trim Q n A d lower level s cap : ℕ} {initial : Bool}
    {base P : Finset ℕ} {w : ℕ → ℝ} {words : TerminalWords}
    (trimPos : 0 < trim) (prior : Sound trim Q n A lower level initial base P w words)
    (cell : TerminalCell lower (base ∪ P) d s)
    (weights : ∀ p ∈ P, 0 ≤ w p ∧ w p ≤ cap) (baseWords : Table)
    (baseBound : hardMass Q n A d base ≤ baseWords.pos s) (target : ℤ) (upper : Bool) :
    signed Q n A d (jointWeight n A base P w target) upper ≤
      read trim words baseWords initial level cap s target upper := by
  obtain ⟨pos, neg⟩ := prior.hard cell
  unfold read
  split
  next first =>
    rw [prior.empty_of_initial first] at pos neg ⊢
    rw [Finset.union_empty] at pos neg
    rw [signed_eq_hard, signed_empty]
    cases upper
    · simpa only [sign, Bool.false_eq_true, ite_false, neg_one_mul, ← neg_mul, Int.cast_neg] using
        (linear_ge (c:=-target) pos neg)
    · simpa only [sign, ite_true, one_mul] using (linear_ge (c:=target) pos neg)
  next =>
    have stored {m : ℕ} (live : m < liveCount level s) :
        signed Q n A d (jointWeight n A base P w (Rebate.residual trim s m)) upper ≤
          words.marks m s upper := by
      have small := live.trans_le (min_le_left 3 (s / level))
      have available : (m + 1) * level ≤ s := by
        by_cases zero : level = 0
        · simp [zero]
        · exact (Nat.le_div_iff_mul_le (Nat.pos_of_ne_zero zero)).mp
            (Nat.succ_le_of_lt (live.trans_le (min_le_right 3 (s / level))))
      exact prior.marked cell small available upper
    apply fold_min_bound
    · exact fallback_sound target upper words.hard baseWords weights baseBound pos neg
    · intro word occurs
      obtain ⟨m, member, found⟩ := List.mem_flatMap.mp occurs
      have available := List.mem_range.mp member
      have moved := signed_at_translated_word (target:=target) w upper (stored available) pos neg
      simp only [localOffers] at found
      split at found
      next between =>
        rcases (by simpa only [List.mem_cons, List.not_mem_nil, or_false] using found : _ ∨ _) with eq | eq
        · rw [eq]
          exact moved
        · rw [eq]
          have increased : Rebate.residual trim s m < Rebate.residual trim s (m + 1) := by
            unfold Rebate.residual
            push_cast
            have positive : (0 : ℤ) < trim := by exact_mod_cast trimPos
            nlinarith only [positive]
          exact signed_between_words w upper increased between.2.1 between.2.2
            (stored available) (stored between.1)
      next =>
        rw [List.mem_singleton.mp found]
        exact moved

#print axioms read_sound

end OppermannP2.HalfTerminalQuadratic.Shared
