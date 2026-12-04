import OppermannP2.Analytic.D9RunRows

/-! Read the common powers from packed natural numbers while keeping the
original proof of their validity. -/

namespace OppermannP2.D9CoarseProfile

open BrunBudget
open private BrunBudget.defaultWord from OppermannP2.Analytic.BrunPowerRegistry

structure PackedPowers where
  count : ℕ
  lower : ℤ
  keyBits : ℕ
  wordBits : ℕ
  keys : ℕ
  words : ℕ

def PackedPowers.read (bank : PackedPowers) (i : ℕ) : PowerEntry :=
  ⟨bank.lower+((bank.keys >>> (bank.keyBits*i))%(2^bank.keyBits):ℕ),
    (bank.words >>> (bank.wordBits*i))%(2^bank.wordBits)⟩

def PackedPowers.asArray (bank : PackedPowers) : Array PowerEntry :=
  Array.ofFn (fun i : Fin bank.count => bank.read i.val)

def PackedPowers.checkSlice (bank : PackedPowers) (entries : Array PowerEntry) (start count : ℕ) : Bool :=
  (List.range' start count).all fun i =>
    match entries[i]? with
    | none => false
    | some entry =>
      let actual := bank.read i
      decide (actual.exponent=entry.exponent) && decide (actual.upper=entry.upper)

theorem PackedPowers.joinChecks {bank : PackedPowers} {entries : Array PowerEntry} {start left right : ℕ}
    (first : bank.checkSlice entries start left=true)
    (second : bank.checkSlice entries (start+left) right=true) :
    bank.checkSlice entries start (left+right)=true := by
  unfold PackedPowers.checkSlice at *
  rw [←List.range'_append_1,List.all_append,first,second]
  rfl

theorem PackedPowers.asArray_eq_of_check {bank : PackedPowers} {entries : Array PowerEntry}
    (size : bank.count=entries.size) (checked : bank.checkSlice entries 0 bank.count=true) :
    bank.asArray=entries := by
  apply Array.ext
  · simpa [PackedPowers.asArray] using size
  intro i inBank inEntries
  have below : i<bank.count := by simpa [PackedPowers.asArray] using inBank
  have live : i∈List.range' 0 bank.count := List.mem_range'_1.mpr ⟨Nat.zero_le _,by simpa using below⟩
  have accepted := List.all_eq_true.mp checked i live
  simp only [Array.getElem?_eq_getElem inEntries, Bool.and_eq_true, decide_eq_true_eq] at accepted
  simp only [PackedPowers.asArray, Array.getElem_ofFn]
  have equal (p q : PowerEntry) (key : p.exponent=q.exponent) (word : p.upper=q.upper) : p=q := by
    cases p
    cases q
    cases key
    cases word
    rfl
  exact equal _ _ accepted.1 accepted.2

def PackedPowers.word (bank : PackedPowers) (lookup : ℤ→ℕ) (exponent : ℤ) : ℕ :=
  let i := lookup exponent
  if i<bank.count then
    let p := bank.read i
    if p.exponent=exponent then p.upper else BrunBudget.defaultWord exponent
  else BrunBudget.defaultWord exponent

theorem PackedPowers.word_eq {bank : PackedPowers} {entries : Array PowerEntry} (stored : bank.asArray=entries)
    (lookup : ℤ→ℕ) (exponent : ℤ) : bank.word lookup exponent=registryWord entries lookup exponent := by
  rw [←stored]
  unfold PackedPowers.word registryWord
  dsimp only
  let i := lookup exponent
  by_cases inside : i<bank.count
  · have index : i < bank.asArray.size := by simpa [PackedPowers.asArray] using inside
    have read : bank.asArray[i]'index=bank.read i := Array.getElem_ofFn (f:=fun k : Fin bank.count => bank.read k.val) index
    rw [ite_eq_left inside, Array.getElem?_eq_getElem index, read]
  · have index : bank.asArray.size ≤ i := by simpa [PackedPowers.asArray] using not_lt.mp inside
    rw [ite_eq_right inside, Array.getElem?_eq_none index]

private def pricedPowers (price : ℤ→ℕ) (p t j a : ℕ) : Powers :=
  ⟨price (diagonalNumerator p t j a*4),price (positiveNumerator p t j a),
    price (negativeNumerator p t j a),price (((j:ℤ)-p)*32)⟩

def Method.withPrice (m : Method) (price : ℤ→ℕ) (i r a : ℕ) : Method :=
  match m with
  | .early => .early
  | .direct .. =>
    let exponent := 8*((i:ℤ)+r)-a
    .direct (price (exponent*4)) (price (exponent*8))
  | .d6 false _ => .d6 false (pricedPowers price r i r a)
  | .d6 true _ => .d6 true (pricedPowers price i r i a)
  | .ordinary shift _ => .ordinary shift (pricedPowers price r i shift a)
  | .prime shift _ _ => .prime shift (pricedPowers price i r shift a) (price (-(shift:ℤ)*4))

theorem Method.withPrice_eq {entries : Array PowerEntry} {lookup : ℤ→ℕ} {price : ℤ→ℕ}
    (saved : ∀ m, price m=registryWord entries lookup m) (m : Method) (i r a : ℕ) :
    m.withPrice price i r a=m.withRegistry entries lookup i r a := by
  have function_eq : price=registryWord entries lookup := funext saved
  rw [function_eq]
  cases m with
  | d6 side _ => cases side <;> rfl
  | _ => rfl

def RunReceipt.checkedPrice (s : RunReceipt) (price : ℤ→ℕ)
    (profile : ℕ→ℕ→ℕ) (i a j : ℕ) : Prop :=
  let m := (s.shape.legalShape i s.last a).withPrice price i s.last a
  0<s.count ∧ s.stop ≤ D9Terminal.lastBit j+1 ∧ s.sameDensity j ∧ m.shiftFits s.last s.count ∧
    m.wordCheck (s.density profile j) (D9TerminalFirst.primeDensityWord i) s.quote s.roots ∧
      m.debitCheck s.last s.count s.quote s.debit

instance (s : RunReceipt) (price : ℤ→ℕ) (profile : ℕ→ℕ→ℕ) (i a j : ℕ) :
    Decidable (s.checkedPrice price profile i a j) := by
  have fits (m : Method) : Decidable (m.shiftFits s.last s.count) := by
    cases m <;> unfold Method.shiftFits <;> infer_instance
  unfold RunReceipt.checkedPrice RunReceipt.sameDensity
  infer_instance

def RunReceipt.checkedPriceRow (price : ℤ→ℕ) (profile : ℕ→ℕ→ℕ)
    (i a j : ℕ) : List RunReceipt → ℕ → Prop
  | [], first => first=D9Terminal.lastBit j+1
  | head::tail, first => head.start=first ∧ head.checkedPrice price profile i a j ∧
      checkedPriceRow price profile i a j tail head.stop

instance RunReceipt.checkedPriceRowDecidable (price : ℤ→ℕ) (profile : ℕ→ℕ→ℕ) (i a j : ℕ) :
    (rs : List RunReceipt) → (first : ℕ) → Decidable (checkedPriceRow price profile i a j rs first)
  | [], first => inferInstanceAs (Decidable (first=D9Terminal.lastBit j+1))
  | head::tail, first => by
    letI := checkedPriceRowDecidable price profile i a j tail head.stop
    simp only [checkedPriceRow]
    infer_instance

theorem RunReceipt.checkedPriceRow_iff {entries : Array PowerEntry} {lookup price : ℤ→ℕ}
    (saved : ∀ m, price m=registryWord entries lookup m) (profile : ℕ→ℕ→ℕ) (i a j : ℕ)
    (rs : List RunReceipt) (first : ℕ) :
    checkedPriceRow price profile i a j rs first ↔ checkedRow entries lookup profile i a j rs first := by
  induction rs generalizing first with
  | nil => rfl
  | cons head tail ih =>
    simp only [checkedPriceRow,checkedRow,checkedPrice,checked,method,Method.withPrice_eq saved,ih]

#print axioms PackedPowers.word_eq
#print axioms RunReceipt.checkedPriceRow_iff

end OppermannP2.D9CoarseProfile
