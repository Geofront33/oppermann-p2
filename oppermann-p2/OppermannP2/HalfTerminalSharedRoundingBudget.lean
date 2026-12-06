import OppermannP2.HalfTerminalSharedSelected

/-! Certify the total directed rounding budget by a numerator comparison.
Each rounded dividend contributes at most one denominator minus one. -/

namespace OppermannP2.HalfTerminalQuadratic.Shared

open LegendreP2 LegendreP2.FiniteSieve
open private sumLayers from OppermannP2.HalfTerminalSharedSelected

private theorem roundGap {Q : ℕ} (positive : 0 < Q) (x : ℤ) :
    (Q:ℤ)*ceilZ x Q ≤ x + (Q:ℤ)-1 := by
  have q : (0:ℤ) < Q := by exact_mod_cast positive
  have division := Int.emod_add_mul_ediv (-x) (Q:ℤ)
  have leftover := Int.emod_lt_of_pos (-x) q
  rw [ceilZ, mul_neg]
  omega

private theorem paidRounding {Q : ℕ} (positive : 0 < Q) {cost amount target : ℤ}
    (bound : (Q:ℤ)*cost ≤ amount)
    (paid : amount < (Q:ℤ)*(target+1)) :
    cost ≤ target := by
  have q : (0:ℤ) < Q := by exact_mod_cast positive
  have h := (mul_lt_mul_iff_of_pos_left q).mp (bound.trans_lt paid)
  omega

private def dividend (g : Group) (x : ℤ) (j : ℕ) : ℤ :=
  x * (if x≥0 then g.high j else g.low j : ℕ)

private def layerNumerator (g : Group) (word : ℕ → ℤ) : ℕ → ℤ
  | 0 => 0
  | j+1 => layerNumerator g word j + dividend g (word (j+1)) (j+1)

private theorem layerRounding {Q : ℕ} (positive : 0 < Q) (g : Group) (word : ℕ → ℤ) (j : ℕ) :
    (Q:ℤ)*(sumLayers Q g word j-word 0) ≤ layerNumerator g word j + (j:ℤ)*((Q:ℤ)-1) := by
  induction j with
  | zero => simp [sumLayers, layerNumerator]
  | succ j ih =>
    have single := roundGap positive (dividend g (word (j+1)) (j+1))
    rw [show ceilZ (dividend g (word (j+1)) (j+1)) Q = addterm Q g (word (j+1)) (j+1) by rfl] at single
    rw [sumLayers, layerNumerator, show sumLayers Q g word j + addterm Q g (word (j+1)) (j+1) - word 0 =
      (sumLayers Q g word j - word 0) + addterm Q g (word (j+1)) (j+1) by ring, mul_add]
    push_cast
    linarith only [ih, single]

private def correctionGap (trim s m j : ℕ) (g : Group) : ℕ :=
  if j < g.size then
    (((j+1:ℕ):ℤ)*(g.score-2*trim:ℕ)-Rebate.residual trim s m).toNat
  else 0

private theorem debit_eq_gap (trim Q s m j : ℕ) (old : TerminalWords) (g : Group) :
    debit trim Q s m j old g = (correctionGap trim s m j g:ℤ)*
      addterm Q g (old.hard.pos (s+(j+1)*g.score)) (j+1) := by
  unfold debit correctionGap
  dsimp only
  by_cases size : j < g.size
  · simp only [size, true_and, ite_true]
    split
    next pos => rw [Int.toNat_of_nonneg pos.le]
    next nonpos =>
      rw [Int.toNat_of_nonpos (by omega), Nat.cast_zero, zero_mul]
  · simp [size]

def checkNumerator (trim Q level cap s m j : ℕ) (old : TerminalWords) (base : Table)
    (initial up : Bool) (g : Group) (picks : ℕ → ReadChoice) (limit : ℤ) : Bool :=
  let a := Rebate.residual trim s m
  let b : ℤ := (g.score-2*trim:ℕ)
  let word (i : ℕ) :=
    readPicked trim old base initial level cap (s+i*g.score) (a-i*b) (flip up i) (picks i)
  let gap := correctionGap trim s m j g
  let coefficient := if gap=0 then 0 else dividend g (old.hard.pos (s+(j+1)*g.score)) (j+1)
  decide (layerNumerator g word j+(gap:ℤ)*coefficient+((j+gap:ℕ):ℤ)*((Q:ℤ)-1) <
    (Q:ℤ)*(limit-old.marks m s up+1))

theorem checkNumerator_sound {trim Q level cap s m j : ℕ} {old : TerminalWords} {base : Table}
    {initial up : Bool} {g : Group} {picks : ℕ → ReadChoice} {limit : ℤ} (positive : 0<Q)
    (checked : checkNumerator trim Q level cap s m j old base initial up g picks limit = true) :
    truncatedPicked trim Q level cap s m j old base initial up g picks ≤ limit := by
  let a := Rebate.residual trim s m
  let b : ℤ := (g.score-2*trim:ℕ)
  let word (i : ℕ) := if i = 0 then old.marks m s up else
    readPicked trim old base initial level cap (s+i*g.score) (a-i*b) (flip up i) (picks i)
  let gap := correctionGap trim s m j g
  let H := old.hard.pos (s+(j+1)*g.score)
  let raw := dividend g H (j+1)
  have ignoreZero {u v : ℕ → ℤ} (eq : ∀ i : ℕ, u (i+1) = v (i+1)) (k : ℕ) :
      layerNumerator g u k = layerNumerator g v k := by
    induction k with
    | zero => rfl
    | succ k ih => rw [layerNumerator, layerNumerator, ih, eq]
  have layer := layerRounding positive g word j
  have round := roundGap positive raw
  change (Q:ℤ)*addterm Q g H (j+1) ≤ raw+(Q:ℤ)-1 at round
  have extra := mul_le_mul_of_nonneg_left round (Int.natCast_nonneg gap)
  rw [←mul_assoc, mul_comm (gap:ℤ) (Q:ℤ), mul_assoc] at extra
  have paid : layerNumerator g word j+(gap:ℤ)*raw+((j+gap:ℕ):ℤ)*((Q:ℤ)-1) <
      (Q:ℤ)*(limit-old.marks m s up+1) := by
    have ok := of_decide_eq_true checked
    change layerNumerator g _ j+(gap:ℤ)*(if gap=0 then 0 else raw)+((j+gap:ℕ):ℤ)*((Q:ℤ)-1) <
      (Q:ℤ)*(limit-old.marks m s up+1) at ok
    rw [ignoreZero (v:=word) (fun i => by simp [word,a,b]) j] at ok
    by_cases empty : gap=0
    · simpa [empty] using ok
    · simpa [empty] using ok
  have combined := add_le_add layer extra
  have summary : (Q:ℤ)*((sumLayers Q g word j-word 0)+(gap:ℤ)*addterm Q g H (j+1)) ≤
      layerNumerator g word j+(gap:ℤ)*raw+((j+gap:ℕ):ℤ)*((Q:ℤ)-1) := by
    rw [mul_add]
    push_cast
    linarith only [combined, show (gap:ℤ)*(raw+(Q:ℤ)-1) =
      (gap:ℤ)*raw+(gap:ℤ)*((Q:ℤ)-1) by ring]
  have bound := paidRounding positive summary paid
  change sumLayers Q g word j + debit trim Q s m j old g ≤ limit
  rw [debit_eq_gap]
  change sumLayers Q g word j+(gap:ℤ)*addterm Q g H (j+1) ≤ limit
  have previous : word 0 = old.marks m s up := rfl
  rw [previous] at bound
  linarith only [bound]

open private inclusionPrice_eq from OppermannP2.HalfTerminalSharedWitness

def checkRoundedPick (trim Q level cap M s m : ℕ) (old next : TerminalWords)
    (base : Table) (initial up : Bool) (g : Group) (code : ℕ) : Bool :=
  let picks := fun i => ReadChoice.decode ((code >>> (3*i)) % 8)
  match MarkOffer.decode (code%8).toUInt8 with
  | none => false
  | some (.inclusion j) => decide (j ≤ depth g s ∧ admits trim g s m j up) &&
      checkNumerator trim Q level cap s m j old base initial up g picks (next.marks m s up)
  | some offer => decide (offer.picked trim Q level cap M s m old next base initial up g picks)

theorem checkRoundedPick_sound {trim Q level cap M s m code : ℕ} {old next : TerminalWords}
    {base : Table} {initial up : Bool} {g : Group} (trimPos : 0<trim) (hQ : 0<Q)
    (ok : checkRoundedPick trim Q level cap M s m old next base initial up g code = true) :
    ∃ offer : MarkOffer, offer.checked trim Q level cap M s m old next base initial up g := by
  unfold checkRoundedPick at ok
  dsimp only at ok
  split at ok
  next => contradiction
  next j _ =>
    obtain ⟨geom, arithmetic⟩ := Bool.and_eq_true_iff.mp ok
    obtain ⟨depth, legal⟩ := of_decide_eq_true geom
    have bound := checkNumerator_sound hQ arithmetic
    exact ⟨.inclusion j, MarkOffer.checked_of_picked trimPos hQ ⟨depth,legal,bound⟩⟩
  next offer _ _ =>
    exact ⟨offer, MarkOffer.checked_of_picked trimPos hQ (of_decide_eq_true ok)⟩

#print axioms checkNumerator_sound
#print axioms checkRoundedPick_sound

end OppermannP2.HalfTerminalQuadratic.Shared
