import LegendreP2.SimdCachedOps
import LegendreP2.SimdMin

namespace OppermannP2.CoupledLattice.Packed

open LegendreP2 LegendreP2.FiniteSieve
open SimdWords Simd.Cache
open LegendreP2.Joint.Packed (bias view)

/-- A mask digit is zero or one. The list is in increasing bit order. -/
def planeProduct (column : ℕ) : List ℕ → ℕ
  | [] => 0
  | mask :: tail => (column &&& (mask * (radix - 1))) + planeProduct column tail * 2

def planeCoeff : List ℕ → ℕ → ℕ
  | [], _ => 0
  | mask :: tail, i => digit mask i + planeCoeff tail i * 2

structure Coefficients where
  pos : List ℕ
  neg : List ℕ

structure Words where
  up : ℕ
  neg : ℕ
  deriving DecidableEq, Repr

structure Side where
  hard : Words
  drift : Coefficients
  fallback : Coefficients
  telescope : ℕ

structure StepInput where
  firstMove : ℕ
  secondMove : ℕ
  firstLive : ℕ
  secondLive : ℕ
  firstLow : ℕ
  firstHigh : ℕ
  secondLow : ℕ
  secondHigh : ℕ
  nextHard : Words
  nextTel : ℕ
  nextUp : Coefficients
  nextNeg : Coefficients
  linear : Side
  subtract : Side
  quadratic : Side

/-- Both hard magnitudes are unencoded. `offset` stores their signed price. -/
def linear (cache : Masks) (hard : Words) (coeff : Coefficients) : Option ℕ := do
  if !fitsMask hard.up cache.bits80 || !fitsMask hard.neg cache.bits80 ||
      24 < coeff.pos.length || 24 < coeff.neg.length ||
      !coeff.pos.all (fun w => fitsMask w cache.unit) ||
      !coeff.neg.all (fun w => fitsMask w cache.unit) then none
  else cache.offset (planeProduct hard.up coeff.pos) (planeProduct hard.neg coeff.neg)

def shiftMark (length count word : ℕ) : ℕ :=
  blend (length-count) (drop word count) (splat length bias)

def quoteUp (cache : Masks) (stored : ℕ) (side : Side) : Option ℕ := do
  let transport ← linear cache side.hard side.drift
  let transported ← cache.signedAdd stored transport
  let ordinary ← linear cache side.hard side.fallback
  let fallback ← cache.add ordinary side.telescope
  cache.minimum transported fallback

def quoteNeg (cache : Masks) (stored : ℕ) (side : Side) : Option ℕ := do
  let transport ← linear cache side.hard side.drift
  let transported ← cache.signedAdd stored transport
  let fallback ← linear cache side.hard side.fallback
  cache.minimum transported fallback

def step (length : ℕ) (cache : Masks) (input : StepInput) (prior : Words) : Option Words := do
  if length < input.firstMove || length < input.secondMove ||
      length < input.firstLive || length < input.secondLive then none
  else
    let ordinaryUp ← linear cache input.nextHard input.nextUp
    let fallbackUp ← cache.add ordinaryUp input.nextTel
    let fallbackNeg ← linear cache input.nextHard input.nextNeg
    let linearPrice ← quoteUp cache (shiftMark length input.firstMove prior.up) input.linear
    let linearTerm ← cache.scale input.firstLow input.firstHigh linearPrice
    let linearOffer ← cache.signedAdd prior.neg linearTerm
    let neg ← cache.minimum fallbackNeg linearOffer
    let firstPrice ← quoteNeg cache (shiftMark length input.firstMove prior.neg) input.subtract
    let firstTerm ← cache.scale input.firstLow input.firstHigh firstPrice
    let secondPrice ← quoteUp cache (shiftMark length input.secondMove prior.up) input.quadratic
    let secondTerm ← cache.scale input.secondLow input.secondHigh secondPrice
    let joined ← cache.signedAdd prior.up firstTerm
    let quadraticOffer ← cache.signedAdd joined secondTerm
    let up ← cache.minimum fallbackUp quadraticOffer
    return ⟨blend input.secondLive up fallbackUp, blend input.firstLive neg fallbackNeg⟩

def run (length : ℕ) (initial : Words) (inputs : List StepInput) : Option Words :=
  let cache := make length
  inputs.foldlM (fun prior input => step length cache input prior) initial

def capStep (length : ℕ) (cache : Masks) (previous increase hardUp : ℕ) : Option ℕ := do
  let added ← LegendreP2.Joint.Packed.plainMul length hardUp increase
  cache.add previous added

def capRun (length initial : ℕ) (inputs : List (ℕ × ℕ)) : Option ℕ :=
  let cache := make length
  inputs.foldlM (fun previous (increase, hardUp) => capStep length cache previous increase hardUp) initial

private theorem planeCoeff_lt {length i : ℕ} {masks : List ℕ}
    (valid : ∀ m ∈ masks, fits length 1 m = true) :
    planeCoeff masks i < 2^masks.length := by
  induction masks with
  | nil => simp [planeCoeff]
  | cons m tail ih =>
    have head := fits_bound (by decide) (valid m (by simp)) i
    have rest := ih (fun n hn => valid n (by simp [hn]))
    simp only [planeCoeff, List.length_cons, pow_succ]
    omega

private theorem plane_select {length mask column i : ℕ} (valid : fits length 1 mask = true) :
    digit (column &&& (mask * (radix - 1))) i = digit column i * digit mask i := by
  have bit (j : ℕ) : digit mask j < 2 := fits_bound (by decide) valid j
  rw [digit_and, digit_mul (fun j _ => by
    calc
      digit mask j * (radix - 1) ≤ 1 * (radix-1) := Nat.mul_le_mul_right _ (by have h := bit j; omega)
      _ < radix := by decide)]
  by_cases blank : digit mask i = 0
  · simp [blank]
  · have set : digit mask i = 1 := by have h := bit i; omega
    rw [set, one_mul, mul_one]
    change digit column i &&& (2^width-1) = digit column i
    rw [Nat.and_two_pow_sub_one_eq_mod]
    exact Nat.mod_eq_of_lt (digit_lt column i)

/-- Each field multiplies only its own coefficient, and the guard excludes a carry. -/
theorem planeProduct_get {length column i : ℕ} {masks : List ℕ}
    (hard : fits length 80 column = true) (small : masks.length ≤ 24)
    (valid : ∀ m ∈ masks, fits length 1 m = true) :
    digit (planeProduct column masks) i = digit column i * planeCoeff masks i := by
  induction masks generalizing i with
  | nil => simp [planeProduct, planeCoeff, digit]
  | cons mask tail ih =>
    have tailLength : tail.length ≤ 24 := by
      exact (Nat.le_succ tail.length).trans small
    have tailValid : ∀ m ∈ tail, fits length 1 m = true := fun m hm => valid m (by simp [hm])
    have headValid : fits length 1 mask = true := valid mask (by simp)
    have tailEq (j : ℕ) : digit (planeProduct column tail) j = digit column j * planeCoeff tail j :=
      ih tailLength tailValid
    have tailBound (j : ℕ) : digit (planeProduct column tail) j ≤ 2^104 := by
      rw [tailEq]
      have col := (fits_bound (by decide) hard j).le
      have coeff := (planeCoeff_lt (i:=j) tailValid).le.trans
        (Nat.pow_le_pow_right (by decide : 0 < (2 : ℕ)) tailLength)
      calc
        digit column j * planeCoeff tail j ≤ 2^80 * 2^24 := Nat.mul_le_mul col coeff
        _ = 2^104 := by decide
    have twiceEq (j : ℕ) : digit (planeProduct column tail * 2) j = digit (planeProduct column tail) j * 2 :=
      digit_mul (fun u _ => (Nat.mul_le_mul_right 2 (tailBound u)).trans_lt (by decide : (2:ℕ)^104*2 < radix))
    have headBound (j : ℕ) : digit (column &&& (mask * (radix-1))) j ≤ 2^80 := by
      rw [plane_select headValid]
      have bit : digit mask j ≤ 1 := by have h := fits_bound (by decide) headValid j; omega
      exact (Nat.mul_le_mul (fits_bound (by decide) hard j).le bit).trans (by simp)
    rw [planeProduct, digit_add (fun j _ => by
      rw [twiceEq]
      exact (Nat.add_le_add (headBound j) (Nat.mul_le_mul_right 2 (tailBound j))).trans_lt
        (by decide : (2:ℕ)^80 + 2^104*2 < radix))]
    rw [plane_select headValid, twiceEq, tailEq, planeCoeff, Nat.mul_add, Nat.mul_assoc]

theorem linear_view {length word i : ℕ} {hard : Words} {coeff : Coefficients}
    (computed : linear (make length) hard coeff = some word) (hi : i < length)
    (up : fits length 80 hard.up = true) (neg : fits length 80 hard.neg = true)
    (posBits : coeff.pos.length ≤ 24) (negBits : coeff.neg.length ≤ 24)
    (posMask : ∀ m ∈ coeff.pos, fits length 1 m = true)
    (negMask : ∀ m ∈ coeff.neg, fits length 1 m = true) :
    view word i = ((digit hard.up i * planeCoeff coeff.pos i : ℕ) : ℤ) -
                   ((digit hard.neg i * planeCoeff coeff.neg i : ℕ) : ℤ) := by
  unfold linear at computed
  split at computed
  · contradiction
  rw [offset_eq] at computed
  rw [LegendreP2.Joint.Packed.offset_get computed hi, planeProduct_get up posBits posMask,
      planeProduct_get neg negBits negMask]

theorem linear_view_success {length word i : ℕ} {hard : Words} {coeff : Coefficients}
    (computed : linear (make length) hard coeff = some word) (hi : i < length) :
    view word i = ((digit hard.up i * planeCoeff coeff.pos i : ℕ) : ℤ) -
                   ((digit hard.neg i * planeCoeff coeff.neg i : ℕ) : ℤ) := by
  have accepted := computed
  unfold linear at accepted
  split at accepted
  · contradiction
  · rename_i passes
    have ok : fits length 80 hard.up = true ∧ fits length 80 hard.neg = true ∧
        coeff.pos.length ≤ 24 ∧ coeff.neg.length ≤ 24 ∧
        coeff.pos.all (fits length 1) = true ∧ coeff.neg.all (fits length 1) = true := by
      simpa [Bool.or_eq_true, Bool.not_eq_true, not_or, decide_eq_true_eq,
        fitsMask, fits, make, and_assoc] using passes
    exact linear_view computed hi ok.1 ok.2.1 ok.2.2.1 ok.2.2.2.1
      (fun m hm => List.all_eq_true.mp ok.2.2.2.2.1 m hm)
      (fun m hm => List.all_eq_true.mp ok.2.2.2.2.2 m hm)

theorem minimum_view {length a b w i : ℕ}
    (h : (make length).minimum a b = some w) (hi : i < length) :
    view w i = min (view a i) (view b i) := by
  rw [minimum_eq, min158_eq] at h
  exact LegendreP2.Joint.Packed.minimum_get h hi

theorem signedAdd_view {length a b w i : ℕ}
    (h : (make length).signedAdd a b = some w) (hi : i < length) :
    view w i = view a i + view b i := by
  rw [signedAdd_eq] at h
  exact LegendreP2.Joint.Packed.add_get h hi

theorem scale_view {length a w i : ℕ} (g : Group) (j : ℕ)
    (h : (make length).scale (g.low j) (g.high j) a = some w) (hi : i < length) :
    view w i = addterm Grid.Q g (view a i) j := by
  rw [scale_eq, LegendreP2.Joint.Packed.leanScale_eq] at h
  exact LegendreP2.Joint.Packed.scale_get g j h hi

theorem unsigned_add_view {length a b w i : ℕ}
    (h : (make length).add a b = some w) :
    view w i = view a i + digit b i := by
  rw [add_eq] at h
  unfold view
  rw [checkedAdd_get h i]
  omega

theorem blend_view (cutoff a b i : ℕ) :
    view (blend cutoff a b) i = if i < cutoff then view a i else view b i := by
  rw [blend_eq]
  unfold view
  rw [mix_get]
  split <;> rfl

theorem shiftMark_view {length count word i : ℕ} (live : i < length-count) :
    view (shiftMark length count word) i = view word (count+i) := by
  rw [shiftMark, blend_view, ite_eq_left live, view, digit_drop, view]

theorem capStep_get {length previous increase hardUp after i : ℕ}
    (h : capStep length (make length) previous increase hardUp = some after) :
    digit after i = digit previous i + digit hardUp i * increase := by
  simp only [capStep, bind, Option.bind_eq_some_iff] at h
  obtain ⟨word, mul, add⟩ := h
  rw [add_eq] at add
  rw [checkedAdd_get add i, LegendreP2.Joint.Packed.plainMul_get mul]

def linearAt (hard : Words) (coeff : Coefficients) (i : ℕ) : ℤ :=
  ((digit hard.up i * planeCoeff coeff.pos i : ℕ) : ℤ) -
  ((digit hard.neg i * planeCoeff coeff.neg i : ℕ) : ℤ)

theorem quoteUp_view {length word stored i : ℕ} {side : Side}
    (computed : quoteUp (make length) stored side = some word) (hi : i < length) :
    view word i = min (view stored i + linearAt side.hard side.drift i)
      (linearAt side.hard side.fallback i + digit side.telescope i) := by
  simp only [quoteUp, bind, Option.bind_eq_some_iff] at computed
  obtain ⟨t, ht, moved, hm, basic, hb, fallback, hf, chosen⟩ := computed
  rw [minimum_view chosen hi, signedAdd_view hm hi, unsigned_add_view hf,
      linear_view_success ht hi, linear_view_success hb hi]
  rfl

theorem quoteNeg_view {length word stored i : ℕ} {side : Side}
    (computed : quoteNeg (make length) stored side = some word) (hi : i < length) :
    view word i = min (view stored i + linearAt side.hard side.drift i)
      (linearAt side.hard side.fallback i) := by
  simp only [quoteNeg, bind, Option.bind_eq_some_iff] at computed
  obtain ⟨t, ht, moved, hm, fallback, hf, chosen⟩ := computed
  rw [minimum_view chosen hi, signedAdd_view hm hi, linear_view_success ht hi, linear_view_success hf hi]
  rfl

end OppermannP2.CoupledLattice.Packed
