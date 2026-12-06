import OppermannP2.HalfTerminalSharedRoundingBudget
import LegendreP2.JointSignedWords

/-! The unrounded numerator can exceed the common signed offset. Keep the
positive and negative contributions in separate packed words until the comparison. -/

namespace OppermannP2.HalfTerminalQuadratic.Shared.PackedBudget

open LegendreP2 LegendreP2.FiniteSieve LegendreP2.FiniteSieve.SimdWords
open LegendreP2.Joint.Packed (bias parts parts_get view)

def fieldProduct (K w c : ℕ) : Option ℕ :=
  if fits K 80 w && c < 2^70 then some (w*c) else none

theorem fieldProduct_at {K w c result i : ℕ} (checked : fieldProduct K w c = some result) :
    digit result i = digit w i*c := by
  unfold fieldProduct at checked
  split at checked
  next fitsProduct =>
    obtain ⟨width,small⟩ := Bool.and_eq_true_iff.mp fitsProduct
    cases checked
    apply digit_mul
    intro k _
    have cell := fits_bound (by decide : 80 ≤ SimdWords.width) width k
    have coefficient : c < 2^70 := of_decide_eq_true small
    exact (Nat.mul_le_mul cell.le coefficient.le).trans_lt (by decide)
  next => contradiction

structure Layer where
  word : ℕ
  lo : ℕ
  hi : ℕ
  subtract : Bool := false

def Layer.value (t : Layer) (i : ℕ) : ℤ :=
  let z := view t.word i
  let contribution := z*(if 0≤z then t.hi else t.lo : ℕ)
  if t.subtract then -contribution else contribution

private def Layer.fields (K : ℕ) (t : Layer) : Option (ℕ × ℕ) := do
  let (pos,neg) ← parts K t.word
  let p ← fieldProduct K pos t.hi
  let n ← fieldProduct K neg t.lo
  return if t.subtract then (n,p) else (p,n)

private theorem Layer.fields_at {K p n i : ℕ} {t : Layer} (live : i<K)
    (checked : t.fields K = some (p,n)) :
    (digit p i:ℤ)-digit n i = t.value i := by
  let z := view t.word i
  have signed : ((z.toNat:ℕ):ℤ)*t.hi-(((-z).toNat:ℕ):ℤ)*t.lo =
      z*(if 0≤z then t.hi else t.lo : ℕ) := by
    by_cases h : 0≤z
    · simp [h,Int.toNat_of_nonneg h,Int.toNat_eq_zero.mpr (neg_nonpos.mpr h)]
    · have neg : 0≤-z := by omega
      simp [h,Int.toNat_of_nonneg neg,Int.toNat_eq_zero.mpr (le_of_not_ge h)]
  simp only [Layer.fields, bind, pure, Option.bind_eq_some_iff, Prod.exists] at checked
  obtain ⟨p₀,n₀,h,p₁,hp,n₁,hn,he⟩ := checked
  obtain ⟨pWord,nWord⟩ := parts_get h live
  have pos := fieldProduct_at (i:=i) hp
  have neg := fieldProduct_at (i:=i) hn
  simp only [pWord,nWord] at pos neg
  by_cases sub : t.subtract = true
  · simp only [ite_eq_left sub, Option.some.injEq, Prod.mk.injEq] at he
    rcases he with ⟨rfl, rfl⟩
    simp only [Layer.value, ite_eq_left sub, pos, neg, Nat.cast_mul]
    linarith only [signed]
  · simp only [ite_eq_right sub, Option.some.injEq, Prod.mk.injEq] at he
    rcases he with ⟨rfl, rfl⟩
    simpa only [Layer.value, ite_eq_right sub, pos, neg, Nat.cast_mul] using signed

private def numerator (K : ℕ) : List Layer → Option (ℕ × ℕ)
  | [] => some (0,0)
  | t::rest => do
    let (p,n) ← t.fields K
    let (a,b) ← numerator K rest
    return (←checkedAdd K p a, ←checkedAdd K n b)

private theorem numerator_at {K i p n : ℕ} {terms : List Layer} (live : i<K)
    (checked : numerator K terms = some (p,n)) :
    (digit p i:ℤ)-digit n i = (terms.map (fun term => term.value i)).sum := by
  induction terms generalizing p n with
  | nil =>
    simp [numerator] at checked
    rcases checked with ⟨rfl,rfl⟩
    simp [digit]
  | cons term tail ih =>
    simp only [numerator, bind, pure, Option.bind_eq_some_iff, Prod.exists, Option.some.injEq,
      Prod.mk.injEq] at checked
    obtain ⟨x,y,head,a,b,rest,p₀,addP,n₀,addN,rfl,rfl⟩ := checked
    rw [checkedAdd_get addP,checkedAdd_get addN,List.map_cons,List.sum_cons]
    push_cast
    linarith only [term.fields_at live head,ih rest]

def check (K : ℕ) (terms : List Layer) (extra allowance : ℕ) : Bool :=
  (do
    unless extra < radix && allowance < radix do none
    let (p,n) ← numerator K terms
    let left ← checkedAdd K p (splat K extra)
    let right ← checkedAdd K n (splat K allowance)
    let cap ← guardedMin K left right
    return cap==left).getD false

/-- Compute every lane's floor after adding a common unsigned offset. The
caller can include an aligned signed bias in `offset`. -/
def roundWord (K shift : ℕ) (terms : List Layer) (offset : ℕ) : Option ℕ := do
  unless shift ≤ width && offset < radix do none
  let (p,n) ← numerator K terms
  let biased ← checkedAdd K p (splat K offset)
  let dividend ← checkedSub K biased n
  return extract K dividend shift (width-shift)

theorem roundWord_at {K shift i offset result : ℕ} {terms : List Layer} (live : i<K)
    (checked : roundWord K shift terms offset = some result) :
    (digit result i : ℤ) =
      ((terms.map (fun term => term.value i)).sum+offset)/(2^shift : ℤ) := by
  unfold roundWord at checked
  split at checked
  next valid =>
    have ⟨shiftBound,offsetBound⟩ := Bool.and_eq_true_iff.mp valid
    have shiftLe : shift ≤ width := of_decide_eq_true shiftBound
    simp only [bind,pure,Option.bind_eq_some_iff,Prod.exists,Option.some.injEq] at checked
    obtain ⟨p,n,total,biased,biasAdded,dividend,debited,rfl⟩ := checked
    rw [extract_get live (Nat.add_sub_of_le shiftLe).le]
    have small : digit dividend i / 2^shift < 2^(width-shift) := by
      apply Nat.div_lt_of_lt_mul
      rw [←pow_add,Nat.add_sub_of_le shiftLe]
      exact digit_lt _ _
    rw [Nat.mod_eq_of_lt small,Int.natCast_ediv,Nat.cast_pow,Nat.cast_ofNat]
    have ⟨le,debit⟩ := checkedSub_get debited i
    rw [debit,Nat.cast_sub le,checkedAdd_get biasAdded,
      digit_splat _ _ _ (of_decide_eq_true offsetBound),ite_eq_left live,Nat.cast_add]
    congr 1
    linarith only [numerator_at live total]
  next => contradiction

theorem roundWord_view {K shift i extra result : ℕ} {terms : List Layer} (live : i<K)
    (checked : roundWord K shift terms (2^shift*bias+extra) = some result) :
    view result i = ((terms.map (fun term => term.value i)).sum+extra)/(2^shift : ℤ) := by
  have integer := roundWord_at live checked
  simp only [view]
  rw [integer]
  push_cast
  have permute : (terms.map (fun term => term.value i)).sum+((2:ℤ)^shift*bias+(extra:ℤ)) =
      ((terms.map (fun term => term.value i)).sum+extra)+2^shift*bias := by ring
  rw [permute,Int.add_mul_ediv_left _ _ (pow_ne_zero _ (by decide)),add_sub_cancel_right]

theorem check_at {K i extra allowance : ℕ} {terms : List Layer} (live : i<K)
    (checked : check K terms extra allowance = true) :
    (terms.map (fun term => term.value i)).sum + (extra:ℤ) ≤ allowance := by
  unfold check at checked
  split at checked
  next legal =>
    obtain ⟨addExtra,addAllowance⟩ := Bool.and_eq_true_iff.mp legal
    cases summed : numerator K terms with
    | none => simp [summed] at checked
    | some total =>
      obtain ⟨p,n⟩ := total
      simp only [summed,bind,Option.bind_some] at checked
      cases l : checkedAdd K p (splat K extra) with
      | none => simp [l] at checked
      | some left =>
        simp only [l,Option.bind_some] at checked
        cases r : checkedAdd K n (splat K allowance) with
        | none => simp [r] at checked
        | some right =>
          simp only [r,Option.bind_some] at checked
          cases cmp : guardedMin K left right with
          | none => simp [cmp] at checked
          | some cap =>
            simp only [cmp,pure,Option.bind_some,Option.getD_some] at checked
            have eq : cap=left := beq_iff_eq.mp checked
            rw [eq] at cmp
            have le := min_eq_left_iff.mp (guardedMin_get cmp live).symm
            rw [checkedAdd_get l,checkedAdd_get r,
              digit_splat _ _ _ (of_decide_eq_true addExtra),ite_eq_left live,
              digit_splat _ _ _ (of_decide_eq_true addAllowance),ite_eq_left live] at le
            have signed := numerator_at live summed
            have integer : (digit p i:ℤ)+extra ≤ (digit n i:ℤ)+allowance := by exact_mod_cast le
            linarith only [signed,integer]
  next => contradiction

#print axioms check_at
#print axioms roundWord_at
#print axioms roundWord_view

end OppermannP2.HalfTerminalQuadratic.Shared.PackedBudget
