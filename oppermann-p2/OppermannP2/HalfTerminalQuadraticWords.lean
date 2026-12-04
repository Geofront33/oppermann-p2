import OppermannP2.HalfTerminalQuadraticReadout

/-! Read the signed bounds of the four terminal residual channels. -/

namespace OppermannP2.HalfTerminalQuadratic

open LegendreP2.FiniteSieve HalfJoint
open LegendreP2.Joint (linear)

def channelResidual (s m : ℕ) : ℤ := 33065-(s:ℤ)+944*(m:ℤ)

private def translatedOffer (hard : Table) (marked : ℕ→ℕ→Bool→ℤ)
    (s m target : ℕ) (upper : Bool) : ℤ :=
  let drift := (target:ℤ)-channelResidual s m
  marked m s upper+linear (if upper then drift else -drift) (hard.pos s) (hard.neg s)

private def channelOffers (hard : Table) (marked : ℕ→ℕ→Bool→ℤ)
    (s last target : ℕ) (upper : Bool) (m : ℕ) : List ℤ :=
  let a := channelResidual s m
  let b := channelResidual s (m+1)
  let moved := translatedOffer hard marked s m target upper
  if m<last ∧ a≤target ∧ (target:ℤ)≤b then
    [moved,interpolatedWord a b target (marked m s upper) (marked (m+1) s upper)]
  else [moved]

/-- The lowest of the translated, interpolated, and zero-hit offers at a given address. -/
def signedWordAt (hard : Table) (marked : ℕ→ℕ→Bool→ℤ)
    (s last target : ℕ) (upper : Bool) : ℤ :=
  let start := if upper then translatedOffer hard marked s 0 target upper else
    min 0 (linear (-(target:ℤ)) (hard.pos s) (hard.neg s))
  ((List.range (last+1)).flatMap (channelOffers hard marked s last target upper)).foldl min start

private theorem fold_min_bound (v : ℝ) (words : List ℤ) (start : ℤ) (first : v ≤ start)
    (bounded : ∀ w∈words,v≤w) : v≤(words.foldl min start:ℤ) := by
  induction words generalizing start with
  | nil => exact first
  | cons w tail ih =>
    rw [List.foldl_cons]
    apply ih
    · rw [Int.cast_min]
      exact le_min first (bounded w (by simp))
    · exact fun z hz => bounded z (List.mem_cons_of_mem _ hz)

theorem signedWordAt_sound {Q n A d s last : ℕ} {base P : Finset ℕ} {cap : ℝ}
    (w : ℕ→ℝ) (target : ℕ) (upper : Bool) (hard : Table) (marked : ℕ→ℕ→Bool→ℤ)
    (cap_nonnegative : 0≤cap) (weights : ∀ p∈P,0≤w p ∧ w p≤cap)
    (positive : hardMass Q n A d (base∪P) ≤ hard.pos s)
    (negative : -hardMass Q n A d (base∪P) ≤ hard.neg s)
    (stored : ∀ m≤last,signed Q n A d (jointWeight n A base P w (channelResidual s m)) upper ≤
      marked m s upper) :
    signed Q n A d (jointWeight n A base P w target) upper ≤ signedWordAt hard marked s last target upper := by
  have translate (m : ℕ) (fit : m≤last) :
      signed Q n A d (jointWeight n A base P w target) upper ≤
        (translatedOffer hard marked s m target upper:ℤ) := by
    simpa only [translatedOffer,Int.cast_natCast] using
      signed_at_translated_word (target:=(target:ℤ)) w upper (stored m fit) positive negative
  unfold signedWordAt
  apply fold_min_bound
  · cases upper
    · simpa only [Bool.false_eq_true,ite_false] using
        signed_at_negative_fallback w target cap_nonnegative weights positive negative
    · simpa only [ite_true] using translate 0 (Nat.zero_le _)
  · intro word occurs
    obtain ⟨m,h,found⟩ := List.mem_flatMap.mp occurs
    have range : m≤last := Nat.lt_succ_iff.mp (List.mem_range.mp h)
    simp only [channelOffers] at found
    split at found
    next enclosed =>
      simp only [List.mem_cons,List.not_mem_nil,or_false] at found
      rcases found with eq|eq
      · rw [eq]
        exact translate m range
      · rw [eq]
        have increased : channelResidual s m < channelResidual s (m+1) := by
          unfold channelResidual
          push_cast
          omega
        simpa only [Int.cast_natCast] using signed_between_words w upper increased
          enclosed.2.1 enclosed.2.2 (stored m range) (stored (m+1) (by omega))
    next =>
      rw [List.mem_singleton.mp found]
      exact translate m range

#print axioms signedWordAt_sound

end OppermannP2.HalfTerminalQuadratic
