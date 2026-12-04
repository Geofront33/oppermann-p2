module

public import Mathlib.Tactic

@[expose] public section

namespace LegendreP2.FiniteSieve.SimdWords

def width : ℕ := 160
def radix : ℕ := 2^width
def digit (x i : ℕ) := (x >>> (width*i)) % radix
def drop (x i : ℕ) := x >>> (width*i)

/-- A geometric sum builds every lane of a single integer without a loop. -/
def ones (len : ℕ) := (radix^len-1)/(radix-1)
def splat (len v : ℕ) := v*ones len

private theorem positive : 0<radix := by decide
private theorem order : 1<radix := by decide

theorem digit_div (x i : ℕ) : digit x i=(x/radix^i)%radix := by
  simp only [digit,Nat.shiftRight_eq_div_pow,radix,pow_mul]

theorem digit_zero (x : ℕ) : digit x 0=x%radix := by simp [digit_div]

theorem digit_drop (x k i : ℕ) : digit (drop x k) i=digit x (k+i) := by
  simp only [digit,drop,Nat.mul_add,Nat.shiftRight_add]

theorem digit_succ (x i : ℕ) : digit x (i+1)=digit (x/radix) i := by
  simp only [digit_div,Nat.div_div_eq_div_mul,pow_succ,mul_comm radix]

private theorem ones_mul (len : ℕ) : (∑ j∈Finset.range len,radix^j)*(radix-1)=radix^len-1 :=
  by
    have identity : (∑ j∈Finset.range len,radix^j)*(radix-1)+1=radix^len := by
      induction len with
      | zero => simp
      | succ n ih =>
        rw [Finset.sum_range_succ,add_mul,pow_succ]
        have scale := congrArg (radix^n * ·) (Nat.sub_add_cancel (show 1≤radix from order.le))
        linarith only [ih,scale]
    omega

private theorem ones_eq (len : ℕ) : ones len=∑ j∈Finset.range len,radix^j := by
  rw [ones,←ones_mul,Nat.mul_div_cancel _ (by have := order; omega)]

theorem splat_succ (len v : ℕ) : splat (len+1) v=v+radix*splat len v := by
  rw [splat,splat,ones_eq,ones_eq,Finset.sum_range_succ']
  simp only [pow_succ',←Finset.mul_sum,pow_zero]; ring

theorem digit_splat (len v i : ℕ) (h : v<radix) :
    digit (splat len v) i = if i<len then v else 0 := by
  induction len generalizing i with
  | zero => simp [splat,ones,digit_div]
  | succ len ih =>
    rw [splat_succ]
    cases i with
    | zero => simp [digit_zero,Nat.add_mul_mod_self_left,Nat.mod_eq_of_lt h]
    | succ i =>
      rw [digit_succ,Nat.add_mul_div_left _ _ positive,Nat.div_eq_of_lt h,zero_add,ih]
      simp

theorem digit_and (x y i : ℕ) : digit (x &&& y) i=digit x i &&& digit y i := by
  simp only [digit,radix,Nat.shiftRight_and_distrib,Nat.and_mod_two_pow]

theorem digit_or (x y i : ℕ) : digit (x ||| y) i=digit x i ||| digit y i := by
  simp only [digit,radix,Nat.shiftRight_or_distrib,Nat.or_mod_two_pow]

theorem digit_lt (_x _i : ℕ) : digit _x _i<radix := Nat.mod_lt _ positive

def fits (len bits x : ℕ) : Bool := x &&& splat len (2^bits-1) == x

theorem fits_bound {len bits x : ℕ} (hb : bits ≤ width) (h : fits len bits x=true)
    (i : ℕ) : digit x i<2^bits := by
  have fit := of_decide_eq_true (show decide (x &&& splat len (2^bits-1)=x)=true by simpa [fits] using h)
  have mask : 2^bits-1<radix := by
    have po := Nat.two_pow_pos bits
    have cap : 2^bits ≤ radix := Nat.pow_le_pow_right (by decide) hb
    omega
  have eqn := congrArg (digit · i) fit
  rw [digit_and,digit_splat _ _ _ mask] at eqn
  split at eqn
  · rw [Nat.and_two_pow_sub_one_eq_mod] at eqn
    exact eqn ▸ Nat.mod_lt _ (Nat.two_pow_pos _)
  · simp only [Nat.and_zero] at eqn
    rw [←eqn]; exact Nat.two_pow_pos _

theorem digit_add {x y i : ℕ} (h : ∀ j, j ≤ i → digit x j+digit y j<radix) :
    digit (x+y) i=digit x i+digit y i := by
  induction i generalizing x y with
  | zero =>
    have small := h 0 le_rfl
    simp only [digit_zero] at small ⊢
    rw [Nat.add_mod,Nat.mod_eq_of_lt small]
  | succ i ih =>
    have small := h 0 (Nat.zero_le _)
    rw [digit_zero,digit_zero] at small
    rw [digit_succ,Nat.add_div positive,if_neg small.not_ge,Nat.add_zero]
    rw [ih (fun j hj => by simpa only [←digit_succ] using h (j+1) (Nat.succ_le_succ hj))]
    simp only [digit_succ]

/-- Constant multiplication is independent in each field when all lower
field products fit the radix. -/
theorem digit_mul {x c i : ℕ} (h : ∀ j, j ≤ i → digit x j*c<radix) :
    digit (x*c) i=digit x i*c := by
  induction i generalizing x with
  | zero =>
    have s := h 0 le_rfl
    simp only [digit_zero] at s ⊢
    rw [←Nat.mod_mul_mod x c radix]
    exact Nat.mod_eq_of_lt s
  | succ i ih =>
    have small := h 0 (Nat.zero_le _)
    rw [digit_zero] at small
    have decomp : x*c=(x%radix*c)+radix*(x/radix*c) := by
      calc
        _ = (x%radix+radix*(x/radix))*c := by rw [Nat.mod_add_div]
        _ = _ := by ring
    rw [digit_succ,decomp,Nat.add_mul_div_left _ _ positive,Nat.div_eq_of_lt small,zero_add]
    rw [ih (fun j hj => by simpa only [←digit_succ] using h (j+1) (Nat.succ_le_succ hj))]
    rw [digit_succ]

private theorem low_digits {k i : ℕ} (hi : i<k) (x : ℕ) : digit (x%radix^k) i=digit x i := by
  rw [digit_div,digit_div,←pow_mul_pow_sub radix hi.le,Nat.mod_mul_right_div_self]
  apply Nat.mod_mod_of_dvd
  simpa using (pow_dvd_pow radix (by omega : 1 ≤ k-i))

def mix (k a b : ℕ) := a%radix^k+radix^k*(b/radix^k)

theorem mix_get (k a b i : ℕ) : digit (mix k a b) i=if i<k then digit a i else digit b i := by
  have p := pow_pos positive k
  by_cases small : i<k
  · rw [if_pos small,←low_digits small (mix k a b),mix,Nat.add_mul_mod_self_left,Nat.mod_mod,low_digits small]
  · have hi : i=k+(i-k) := by omega
    rw [if_neg small,hi,←digit_drop,←digit_drop b]
    congr 1
    unfold drop mix
    simp only [Nat.shiftRight_eq_div_pow,pow_mul]
    change (a%radix^k+radix^k*(b/radix^k))/radix^k=b/radix^k
    simp only [Nat.add_mul_div_left _ _ p,
      Nat.div_eq_of_lt (Nat.mod_lt a p),zero_add]

def checkedAdd (K a b : ℕ) : Option ℕ :=
  if fits K 159 a && fits K 159 b then some (a+b) else none

theorem checkedAdd_get {K a b w : ℕ} (h : checkedAdd K a b=some w) (i : ℕ) :
    digit w i=digit a i+digit b i := by
  unfold checkedAdd at h
  split at h <;> simp_all only [Option.some.injEq,reduceCtorEq,Bool.and_eq_true]
  rename_i valid
  subst w; apply digit_add
  intro j _
  have x := fits_bound (by decide : 159 ≤ width) valid.1 j
  have y := fits_bound (by decide : 159 ≤ width) valid.2 j
  have eqn : radix=2^159+2^159 := by decide
  omega

def checkedSub (K a b : ℕ) : Option ℕ :=
  let w:=a-b
  if w+b==a && fits K 159 w && fits K 159 b then some w else none

theorem checkedSub_get {K a b w : ℕ} (h : checkedSub K a b=some w) (i : ℕ) :
    digit b i ≤ digit a i ∧ digit w i=digit a i-digit b i := by
  unfold checkedSub at h
  dsimp only at h
  split at h
  case isFalse => contradiction
  rename_i valid
  have hw := Option.some.inj h
  subst w
  simp only [Bool.and_eq_true,beq_iff_eq] at valid
  have yes : checkedAdd K (a-b) b=some a := by simp [checkedAdd,valid.1.2,valid.2,valid.1.1]
  have eqn := checkedAdd_get yes i
  omega

/-- Select bits within each lane. The width of the field plus its offset
cannot cross into the following lane. -/
def extract (K x off count : ℕ) := (x >>> off) &&& splat K (2^count-1)

theorem extract_get {K i off count : ℕ} (hi : i<K) (size : off+count ≤ width) (x : ℕ) :
    digit (extract K x off count) i=(digit x i/2^off)%2^count := by
  have cp : 2^count ≤ radix := Nat.pow_le_pow_right (by decide) (by omega)
  have mask : 2^count-1<radix := by have := Nat.two_pow_pos count; omega
  rw [extract,digit_and,digit_splat _ _ _ mask,if_pos hi,Nat.and_two_pow_sub_one_eq_mod]
  unfold digit
  rw [←Nat.shiftRight_add,add_comm off,Nat.shiftRight_add,Nat.shiftRight_eq_div_pow]
  have dvd : 2^count ∣ radix := pow_dvd_pow 2 (by omega)
  rw [Nat.mod_mod_of_dvd _ dvd]
  have offsmall : off ≤ width := by omega
  have eqn : radix=2^off*2^(width-off) := by unfold radix; rw [←pow_add]; congr 1; omega
  rw [eqn,Nat.mod_mul_right_div_self,Nat.mod_mod_of_dvd _ (pow_dvd_pow 2 (by omega : count ≤ width-off))]

def checkedMulDiv (K a c : ℕ) (up : Bool) : Option ℕ := do
  if !fits K 80 a || 2^70 ≤ c then none else
    let offset := if up then 2^43-1 else 0
    let x ← checkedAdd K (a*c) (splat K offset)
    return extract K x 43 117

theorem checkedMulDiv_get {K a c w : ℕ} {up : Bool} (h : checkedMulDiv K a c up=some w)
    {i : ℕ} (hi : i<K) :
    digit w i=(digit a i*c+(if up then 2^43-1 else 0))/2^43 := by
  unfold checkedMulDiv at h
  split at h
  · contradiction
  rename_i valid
  have fit : fits K 80 a=true ∧ c<2^70 := by
    simp only [Bool.or_eq_true,Bool.not_eq_true',decide_eq_true_eq,not_or,not_le] at valid
    exact ⟨by cases e : fits K 80 a <;> simp_all,valid.2⟩
  let d := if up then 2^43-1 else 0
  cases e : checkedAdd K (a*c) (splat K d) with
  | none =>
    change (checkedAdd K (a*c) (splat K d)).bind _=some w at h
    simp [e] at h
  | some v =>
    change (checkedAdd K (a*c) (splat K d)).bind _=some w at h
    simp only [e,Option.bind_some] at h
    have hw : extract K v 43 117=w := Option.some.inj h
    subst w
    have safe (j : ℕ) (_ : j ≤ i) : digit a j*c<radix := by
      have x := fits_bound (by decide : 80 ≤ width) fit.1 j
      apply (Nat.mul_lt_mul_of_lt_of_lt x fit.2).trans_le
      decide
    have dm : d<radix := by unfold d; cases up <;> decide
    rw [extract_get hi (by decide),checkedAdd_get e,digit_mul safe,digit_splat _ _ _ dm,if_pos hi]
    apply Nat.mod_eq_of_lt
    have vbound := digit_lt v i
    rw [checkedAdd_get e i,digit_mul safe,digit_splat _ _ _ dm,if_pos hi] at vbound
    apply (Nat.div_lt_iff_lt_mul (by decide)).mpr
    exact vbound


end LegendreP2.FiniteSieve.SimdWords
