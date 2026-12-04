import OppermannP2.HalfTerminalQuadraticUpdate
import OppermannP2.HalfTerminalQuadraticPackedGeometry
import OppermannP2.HalfTerminalQuadraticPackedRounding

/-! Marked quadratic offers using only affine translations and directed coefficients. -/

namespace OppermannP2.HalfTerminalQuadratic

open Finset LegendreP2.FiniteSieve HalfJoint
open LegendreP2.Greaves (GroupCertificate)
open LegendreP2.Joint (hits linear)
open HalfGreaves.Recurrence (hardWeight_nonneg multiples)
open SieveMass (halfInterval)

set_option Elab.async false

def TerminalWords.translation (t : TerminalWords) (s m target : ℕ) (up : Bool) : ℤ :=
  let diff := (target:ℤ)-channelResidual s m
  t.marks m s up+linear (if up then diff else -diff) (t.hard.pos s) (t.hard.neg s)

def TerminalWords.translated (t : TerminalWords) (initial : Bool) (level s target : ℕ) (up : Bool) : ℤ :=
  let first := if up then t.translation s 0 target true else 0
  (List.range 4).foldl (fun price m =>
    if initial=true ∨ (m+1)*level ≤ s then min price (t.translation s m target up) else price) first

theorem TerminalWords.translated_sound {Q n A lower level d s target : ℕ} {initial up : Bool}
    {base P : Finset ℕ} {w : ℕ→ℝ} {t : TerminalWords} {cap : ℝ}
    (sound : t.Sound Q n A lower level initial base P w)
    (reachable : initial=true ∨ level ≤ s) (cell : TerminalCell lower (base∪P) d s)
    (cap_nonnegative : 0 ≤ cap) (weights : ∀ p∈P,0 ≤ w p ∧ w p ≤ cap) :
    signed Q n A d (jointWeight n A base P w target) up ≤ t.translated initial level s target up := by
  obtain ⟨positive,negative⟩ := sound.hard cell
  let value := signed Q n A d (jointWeight n A base P w target) up
  have available {u : Bool} {i : ℕ} (range : i < 4) (live : initial=true ∨ (i+1)*level ≤ s) :
      signed Q n A d (jointWeight n A base P w target) u ≤ t.translation s i target u := by
    simpa only [TerminalWords.translation,Int.cast_natCast] using
      signed_at_translated_word (target:=(target:ℤ)) w u
        (sound.marked cell range live u) positive negative
  have seed : value ≤ (if up then t.translation s 0 target true else 0 : ℤ) := by
    cases up
    · simpa only [value,ite_false,Bool.false_eq_true,Int.cast_zero] using
        (signed_at_negative_fallback w target cap_nonnegative weights positive negative).trans
          (by rw [Int.cast_min,Int.cast_zero]; exact min_le_left _ _)
    · simp only [value,ite_true]
      exact available (by decide) (reachable.imp_right (fun h => by simpa only [Nat.zero_add,Nat.one_mul] using h))
  have loop (indices : List ℕ) (inRange : ∀ i∈indices,i < 4) (price : ℤ) (valid : value ≤ price) :
      value ≤ (indices.foldl (fun p i => if initial=true ∨ (i+1)*level ≤ s then
        min p (t.translation s i target up) else p) price : ℤ) := by
    induction indices generalizing price with
    | nil => exact valid
    | cons i rest suffix =>
      rw [List.foldl_cons]
      apply suffix (fun j hj => inRange j (List.mem_cons_of_mem _ hj))
      split
      next live =>
        rw [Int.cast_min]
        exact le_min valid (available (inRange i (by simp)) live)
      next => exact valid
  exact loop (List.range 4) (fun _ => List.mem_range.mp) _ seed

private theorem anchor_mono {Q n A d r a : ℕ} {base P : Finset ℕ} {w : ℕ→ℝ} (below : r ≤ a) :
    signed Q n A d (jointWeight n A base P w r) true ≤
      signed Q n A d (jointWeight n A base P w a) true := by
  have order : (r:ℝ) ≤ a := by exact_mod_cast below
  have nonnegative : 0 ≤ hardMass Q n A d (base∪P) := by
    unfold hardMass signed
    simp only [sign,ite_true,one_mul]
    apply mul_nonneg (by positivity)
    unfold multiples
    exact sum_nonneg fun m _ => by
      split
      · exact hardWeight_nonneg n A _ m
      · exact le_rfl
  rw [show (a:ℝ)=(r:ℝ)+((a:ℝ)-r) by ring,signed_translate]
  rw [show sign true=(1:ℝ) by simp [sign],one_mul]
  exact le_add_of_nonneg_right (mul_nonneg (sub_nonneg.mpr order) nonnegative)

def TerminalWords.packedQuadratic (old : TerminalWords) (initial : Bool)
    (Q R level s m a b : ℕ) (g : Group) : ℤ :=
  let one := old.translated initial level (s+g.score) (firstResidual R a b) false
  let two := old.translated initial level (s+2*g.score) a true
  old.marks m s true+directedTerm Q 2 (R+1) (g.low 1) (g.high 1) one+
    directedTerm Q 2 (R*(R+1)) (g.low 2) (g.high 2) two

theorem TerminalWords.packedQuadratic_sound {Q cap R n A lower level d s m M : ℕ} {initial : Bool}
    {base P B : Finset ℕ} {w : ℕ→ℝ} {g : Group} {old : TerminalWords} {weightCap : ℝ}
    (prior : old.Sound Q n A lower level initial base P w)
    (cert : GroupCertificate Q cap B g 1) (hQ : 0 < Q) (root : R=2 ∨ R=3)
    (disjoint : Disjoint (base∪P) B) (primes : ∀ p∈base∪P,p.Prime)
    (previous : level ≤ g.score) (rebate : 944 ≤ g.score)
    (channel : m < 4) (live : (m+1)*g.score ≤ s) (fits : s+2*g.score ≤ terminalHigh)
    (cell : TerminalCell lower ((base∪P)∪B) d s)
    (cap_nonnegative : 0 ≤ weightCap) (weights : ∀ p∈P,0 ≤ w p ∧ w p ≤ weightCap)
    (blockMark : ∀ p∈B,w p=(g.score-944:ℕ))
    (count : ∀ x∈halfInterval n A, d ∣ x → (hits B x).card ≤ M) (room : 2*g.score ≤ cap) :
    signed Q n A d (jointWeight n A base (P∪B) w (channelResidual s m)) true ≤
      old.packedQuadratic initial Q R level s m (channelResidual s m).toNat (g.score-944) g := by
  let a := (channelResidual s m).toNat
  let b := g.score-944
  let one := old.translated initial level (s+g.score) (firstResidual R a b) false
  let two := old.translated initial level (s+2*g.score) a true
  have double : 2*b < a := twice_weight_lt_residual rebate fits
  have anchor : (a:ℤ)=channelResidual s m := by
    unfold a
    omega
  change _ ≤ (old.packedQuadratic initial Q R level s m a b g:ℝ)
  rw [←anchor,Int.cast_natCast]
  have oldLive : (m+1)*level ≤ s := (Nat.mul_le_mul_left _ previous).trans live
  have start : level ≤ s := (Nat.le_mul_of_pos_left _ (by omega)).trans oldLive
  have rootPositive : 0 < R := by omega
  have second : secondResidual R a (firstResidual R a b) (max M 2) ≤ a := by
    rcases root with rfl | rfl
    · exact quadratic_second_two_le double (le_max_right _ _)
    · obtain ⟨first,second⟩ := quadratic_residuals_three (M:=max M 2) double.le (by omega) (le_max_right _ _)
      rw [first,second]
      split <;> omega
  have physical : signed Q n A d (jointWeight n A base (P∪B) w a) true ≤
      (price Q R g (old.marks m s true) one two : ℝ) := by
    apply marked_word_sound hQ rootPositive (by omega) room cert (disjoint.mono_left subset_union_right)
      w (fun p hp => (weights p hp).1) blockMark (fun p hp => cell.coprime p (mem_union_right _ hp))
      (fun x hx hd => (count x hx hd).trans (le_max_left _ _))
    · simpa only [←anchor,Int.cast_natCast] using prior.marked cell.previous channel (Or.inr oldLive) true
    · intro U member
      have lift := cell.product disjoint primes cert member (by omega)
      rw [Nat.one_mul] at lift
      exact TerminalWords.translated_sound prior (Or.inr (by omega)) lift cap_nonnegative weights
    · intro U member
      exact (anchor_mono second).trans
        (TerminalWords.translated_sound prior (Or.inr (by omega)) (cell.product disjoint primes cert member fits)
          cap_nonnegative weights)
  refine physical.trans (Int.cast_le.mpr ?_)
  unfold price TerminalWords.packedQuadratic
  apply add_le_add (add_le_add le_rfl ?_) ?_
  · have den : 2 ≤ R+1 := by rcases root with rfl | rfl <;> decide
    exact directedTerm_covers (factor:=2) hQ (by omega) den one
  · have den : 2 ≤ R*(R+1) := by rcases root with rfl | rfl <;> decide
    exact directedTerm_covers (factor:=2) hQ (by omega) den two

#print axioms TerminalWords.translated_sound
#print axioms TerminalWords.packedQuadratic_sound

end OppermannP2.HalfTerminalQuadratic
