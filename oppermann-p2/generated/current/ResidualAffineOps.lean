import ResidualPlanes

namespace OppermannP2.CoupledLattice.Packed

open LegendreP2.FiniteSieve SimdWords Simd.Cache
open LegendreP2.Joint.Packed (bias biasWord view)

theorem bias_get {count i : ℕ} (hi : i<count) : digit (biasWord count) i = bias := by
  rw [biasWord, digit_splat _ _ _ (by decide), ite_eq_left hi]

def wordConstant (count value : ℕ) : Option ℕ :=
  if value < 2^80 then some (splat count (bias+value)) else none

theorem wordConstant_get {count i value word : ℕ} (h : wordConstant count value = some word)
    (hi : i<count) : view word i = (value:ℤ) := by
  unfold wordConstant at h
  split at h
  · rename_i small
    have bound : bias + value < radix := by
      exact (Nat.add_le_add_left small.le bias).trans_lt (by decide)
    cases h
    rw [view, digit_splat _ _ _ bound, ite_eq_left hi]
    omega
  · contradiction

def wordSub (count a b : ℕ) : Option ℕ := do
  let cache := make count
  let padded ← cache.add a (biasWord count)
  cache.sub padded b

theorem wordSub_get {count a b word i : ℕ} (h : wordSub count a b = some word) (hi : i<count) :
    view word i = view a i-view b i := by
  simp only [wordSub, bind, Option.bind_eq_some_iff] at h
  obtain ⟨x, added, subtracted⟩ := h
  rw [add_eq] at added
  rw [sub_eq] at subtracted
  obtain ⟨order, out⟩ := checkedSub_get subtracted i
  have padded := checkedAdd_get added i
  rw [bias_get hi] at padded
  unfold view
  omega

def wordNeg (count a : ℕ) : Option ℕ := wordSub count (biasWord count) a

theorem wordNeg_get {count a word i : ℕ} (h : wordNeg count a = some word) (hi : i<count) :
    view word i = -view a i := by
  unfold wordNeg at h
  rw [wordSub_get h hi, view, bias_get hi]
  omega

theorem minimum_digit {count a b word i : ℕ} (h : (make count).minimum a b = some word)
    (hi : i<count) : digit word i = min (digit a i) (digit b i) := by
  rw [minimum_eq, min158_eq] at h
  exact guardedMin_get h hi

def wordMax (count a b : ℕ) : Option ℕ := do
  let cache := make count
  let low ← cache.minimum a b
  let total ← cache.add a b
  cache.sub total low

theorem wordMax_get {count a b word i : ℕ} (h : wordMax count a b = some word) (hi : i<count) :
    view word i = max (view a i) (view b i) := by
  simp only [wordMax, bind, Option.bind_eq_some_iff] at h
  obtain ⟨low, hlow, total, htotal, out⟩ := h
  rw [add_eq] at htotal
  rw [sub_eq] at out
  obtain ⟨order, read⟩ := checkedSub_get out i
  have readLow := minimum_digit hlow hi
  have sum := checkedAdd_get htotal i
  unfold view
  omega

def wordOffset (count a b : ℕ) : Option ℕ := (make count).offset a b

theorem wordOffset_get {count a b word i : ℕ} (h : wordOffset count a b = some word) (hi : i<count) :
    view word i = (digit a i:ℤ)-digit b i := by
  unfold wordOffset at h
  rw [offset_eq] at h
  exact LegendreP2.Joint.Packed.offset_get h hi

/-- Multiplication by this reciprocal gives exactly floor(x/3) in the
entire 18-bit range. The extra term has size less than 1/6. -/
theorem floor_magic_three {x : ℕ} (small : x < 2^18) :
    x*349526 / 2^20 = x/3 := by
  have split := Nat.mod_add_div x 3
  have remain := Nat.mod_lt x (by decide : 0 < 3)
  change x < 262144 at small
  change x*349526 / 1048576=x/3
  omega

def tinyDen (three : Bool) : ℕ := if three then 3 else 2

def floorSmallWord (count : ℕ) (three : Bool) (word : ℕ) : Option ℕ :=
  if fits count 18 word then
    if three then some (extract count (word*349526) 20 18)
    else some (extract count word 1 18)
  else none

theorem floorSmallWord_get {count word result i : ℕ} {three : Bool}
    (accepted : floorSmallWord count three word = some result) (hi : i<count) :
    digit result i = digit word i/tinyDen three := by
  unfold floorSmallWord at accepted
  split at accepted
  · rename_i fits
    have exactFit : SimdWords.fits count 18 word=true := fits
    have small := fits_bound (by decide) exactFit i
    cases three
    · simp only [Bool.false_eq_true, ite_false, Option.some.injEq] at accepted
      subst result
      rw [extract_get hi (by decide), Nat.mod_eq_of_lt ((Nat.div_le_self ..).trans_lt small)]
      rfl
    · simp only [ite_true, Option.some.injEq] at accepted
      subst result
      have product : digit (word*349526) i = digit word i*349526 :=
        digit_mul (fun j _ => (Nat.mul_le_mul_right _ (fits_bound (by decide) exactFit j).le).trans_lt
          (by decide : (2:ℕ)^18*349526 < radix))
      rw [extract_get hi (by decide), product, floor_magic_three small,
        Nat.mod_eq_of_lt ((Nat.div_le_self ..).trans_lt small)]
      rfl
  · contradiction

def wordCeil (count : ℕ) (three : Bool) (word : ℕ) : Option ℕ := do
  let cache := make count
  let parts ← cache.parts word
  let rounded ← cache.add parts.1 (splat count (tinyDen three-1))
  let pos ← floorSmallWord count three rounded
  let neg ← floorSmallWord count three parts.2
  wordOffset count pos neg

private theorem signed_ceil_small (x : ℤ) (three : Bool) :
    ceilZ x (tinyDen three) =
      (((x.toNat+(tinyDen three-1))/tinyDen three : ℕ) : ℤ) -
      (((-x).toNat/tinyDen three : ℕ) : ℤ) := by
  cases three <;>
    simp only [tinyDen, Bool.false_eq_true, ite_false, ite_true, ceilZ, Nat.cast_ofNat] <;>
    omega

theorem wordCeil_get {count word result i : ℕ} {three : Bool}
    (h : wordCeil count three word = some result) (hi : i<count) :
    view result i = ceilZ (view word i) (tinyDen three) := by
  simp only [wordCeil, bind, Option.bind_eq_some_iff] at h
  obtain ⟨parts, hp, rounded, hr, pos, hlo, neg, hhi, offset⟩ := h
  rw [parts_eq, LegendreP2.Joint.Packed.leanParts_eq] at hp
  obtain ⟨p, n⟩ := LegendreP2.Joint.Packed.parts_get hp hi
  rw [add_eq] at hr
  have digitRound := checkedAdd_get hr i
  rw [p, digit_splat _ _ _ (by cases three <;> decide), ite_eq_left hi] at digitRound
  rw [wordOffset_get offset hi, floorSmallWord_get hlo hi, floorSmallWord_get hhi hi,
    digitRound, n, signed_ceil_small]

/-- Duplicating a complete prefix with one constant offset packs every
ordinal in logarithmically many large-integer joins. -/
def ordinals : ℕ → ℕ
  | 0 => 0
  | h+1 =>
    let previous := ordinals h
    let half := 2^h
    joinWords half previous (previous+splat half half)

theorem ordinals_get {h i : ℕ} (size : h≤16) (hi : i<2^h) : digit (ordinals h) i = i := by
  induction h generalizing i with
  | zero =>
    have eq : i=0 := by omega
    simp [eq, ordinals, digit]
  | succ h ih =>
    rw [ordinals, joinWords_get]
    by_cases left : i<2^h
    · rw [ite_eq_left left, ih (by omega) left]
    · rw [ite_eq_right left]
      have le : 2^h ≤ i := Nat.le_of_not_gt left
      have right : i-2^h<2^h := by rw [pow_succ] at hi; omega
      have hsmall : 2^h < radix :=
        (Nat.pow_le_pow_right (by decide : 0<(2:ℕ)) (show h≤16 by omega)).trans_lt (by decide)
      rw [digit_add (fun j hj => by
        have here := hj.trans_lt right
        rw [ih (by omega) here, digit_splat _ _ _ hsmall, ite_eq_left here]
        have bound := Nat.pow_le_pow_right (by decide : 0<(2:ℕ)) (show h≤16 by omega)
        exact (Nat.add_le_add (here.le.trans bound) bound).trans_lt (by decide)),
        ih (by omega) right, digit_splat _ _ _ hsmall, ite_eq_left right]
      omega

def packedAddresses : ℕ :=
  joinWords regularCount (ordinals 11 * 32) terminalAddress

theorem packedAddresses_get {i : ℕ} (hi : i<regularCount+1) :
    digit packedAddresses i = latticeAddress i := by
  rw [packedAddresses, joinWords_get, latticeAddress]
  by_cases regular : i<regularCount
  · rw [ite_eq_left regular, ite_eq_left regular]
    have small : i<2^11 := regular.trans (by decide)
    rw [digit_mul (fun j hj => by
      have before := hj.trans_lt small
      rw [ordinals_get (by decide) before]
      exact (Nat.mul_le_mul_right 32 before.le).trans_lt (by decide)),
      ordinals_get (by decide) small]
    omega
  · rw [ite_eq_right regular, ite_eq_right regular, show i-regularCount=0 by omega,
      digit_zero, Nat.mod_eq_of_lt (by decide)]

end OppermannP2.CoupledLattice.Packed
