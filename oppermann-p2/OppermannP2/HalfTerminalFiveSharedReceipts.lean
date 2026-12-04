import OppermannP2.HalfTerminalFiveReceiptArithmetic

/-! One bound per observed stage, width and address can certify several rows. -/

namespace OppermannP2.HalfTerminalFive.SharedReceipts

open LegendreP2 LegendreP2.FiniteSieve
open LegendreP2.FiniteSieve.SimdWords (min158_eq)
open LegendreP2.Joint.Packed (minimum_get)
open HalfTerminalQuadratic (terminalHigh)
open private receiptLevel receiptLevel_eq from OppermannP2.HalfTerminalFiveReceiptArithmetic

set_option Elab.async false

structure Key where
  stage : ℕ
  span : ℕ
  address : ℕ
  deriving DecidableEq, Inhabited

structure Receipt where
  key : Key
  ceiling : ℕ
  deriving Inhabited

def Key.read (key : Key) (limits : ℕ → Limits) : ℤ :=
  (limits key.stage).read key.span key.address

def keyFor (rowIndex stage score : ℕ) : Key :=
  ⟨stage, rowRight rowIndex - rowLeft rowIndex, referenceAddress (rowLeft rowIndex) score⟩

/-- Check a grouped integer ceiling once, independently of how many rows will use it. -/
def checkBook (limits : ℕ → Limits) (book : ℕ → Receipt) (first count : ℕ) : Bool :=
  (List.range' first count).all fun k => decide ((book k).key.read limits ≤ (book k).ceiling)

theorem checkBook_append {limits : ℕ → Limits} {book : ℕ → Receipt}
    {first left right count : ℕ} (size : left + right = count)
    (head : checkBook limits book first left = true)
    (tail : checkBook limits book (first+left) right = true) : checkBook limits book first count = true := by
  unfold checkBook at *
  rw [← size, ← List.range'_append_1, List.all_append, head, tail]
  rfl

/-- Check the compact key references and the integer budgets, without rereading the packed limits. -/
def checkRefs (rowIndex : ℕ) (fee stages : ℕ → ℕ) (book : ℕ → Receipt) (bookSize : ℕ)
    (index : ℕ → ℕ) (first count : ℕ) : Bool :=
  (List.range' first count).all fun score =>
    let slot := index score
    let receipt := book slot
    decide (slot < bookSize ∧ receipt.key = keyFor rowIndex (stages score) score ∧
      receipt.ceiling ≤ fee score * (rowRight rowIndex - 416))

theorem bound_of_checks {limits : ℕ → Limits} {book : ℕ → Receipt}
    {rowIndex bookSize first count score : ℕ} {fee stages index : ℕ → ℕ}
    (checked : checkBook limits book 0 bookSize = true)
    (matched : checkRefs rowIndex fee stages book bookSize index first count = true)
    (low : first ≤ score) (high : score < first+count) :
    (limits (stages score)).read (rowRight rowIndex - rowLeft rowIndex) (referenceAddress (rowLeft rowIndex) score) ≤
      ((fee score * (rowRight rowIndex - 416) : ℕ) : ℤ) := by
  have live : score ∈ List.range' first count := List.mem_range'_1.mpr ⟨low, high⟩
  obtain ⟨fit, same, affordable⟩ := of_decide_eq_true (List.all_eq_true.mp matched score live)
  have inBook : index score ∈ List.range' 0 bookSize :=
    List.mem_range'_1.mpr ⟨Nat.zero_le _, by simpa only [zero_add] using fit⟩
  have shared := of_decide_eq_true (List.all_eq_true.mp checked _ inBook)
  rw [same, Key.read, keyFor] at shared
  exact shared.trans (by exact_mod_cast affordable)

theorem rowThrough_of_checks {limits : ℕ → Limits} {book : ℕ → Receipt}
    {rowIndex cap bookSize : ℕ} {fee stages index : ℕ → ℕ}
    (live : rowIndex < 442) (capBound : cap ≤ WitnessMap.horizon)
    (eligible : checkEarlyEligibility cap stages = true)
    (stageCap : ∀ k, 1664 ≤ k → k < rowRight rowIndex - 416 → stages k ≤ cap)
    (checked : checkBook limits book 0 bookSize = true)
    (matched : checkRefs rowIndex fee stages book bookSize index 1664 (rowRight rowIndex - 416 - 1664) = true) :
    checkRowThrough (rowLeft rowIndex) (rowRight rowIndex) cap fee stages limits = true := by
  apply checkRowThrough_of_receipts live capBound eligible stageCap
  intro k low high
  exact bound_of_checks checked matched low (by omega)

def checkStages (stages : ℕ → ℕ) (cap first count : ℕ) : Bool :=
  (List.range' first count).all fun k => decide (stages k ≤ cap ∧ receiptLevel (stages k) ≤ k)

theorem claim_of_checks {limits : ℕ → Limits} {book : ℕ → Receipt}
    {rowIndex cap bookSize first count score : ℕ} {fee stages index : ℕ → ℕ}
    (live : rowIndex < 442) (capBound : cap ≤ WitnessMap.horizon)
    (checked : checkBook limits book 0 bookSize = true)
    (matched : checkRefs rowIndex fee stages book bookSize index first count = true)
    (eligible : checkStages stages cap first count = true)
    (active : 1664 ≤ score) (below : score < rowRight rowIndex - 416)
    (low : first ≤ score) (high : score < first + count) :
    stages score ≤ cap ∧ rowClaim (rowLeft rowIndex) (rowRight rowIndex) score fee stages limits := by
  have found : score ∈ List.range' first count := List.mem_range'_1.mpr ⟨low,high⟩
  have selected := of_decide_eq_true (List.all_eq_true.mp eligible score found)
  exact rowClaim_of_receipt live capBound active below selected.1
    (fun _ => (receiptLevel_eq _).ge.trans selected.2) (bound_of_checks checked matched low high)

/-- Compare a whole width at once by reusing the packed guarded minimum. -/
noncomputable def checkCeilingLane (current proposed : ℕ) : Bool :=
  (Simd.Cache.literal.minimum current proposed) == some current

theorem view_le_of_checkCeilingLane {current proposed address : ℕ}
    (live : address < Program.count) (checked : checkCeilingLane current proposed = true) :
    Joint.Packed.view current address ≤ Joint.Packed.view proposed address := by
  have minimum : SimdWords.guardedMin Program.count current proposed = some current := by
    simpa only [checkCeilingLane, Simd.Cache.literal_eq, Simd.Cache.minimum_eq, min158_eq, beq_iff_eq]
      using checked
  have lane := minimum_get minimum live
  omega

theorem read_le_of_checkCeilingLane {current proposed : Limits} {address span : ℕ}
    (live : address ≤ terminalHigh)
    (checked : checkCeilingLane (if span = 4 then current.narrow else current.wide)
      (if span = 4 then proposed.narrow else proposed.wide) = true) :
    current.read span address ≤ proposed.read span address :=
  view_le_of_checkCeilingLane (live.trans_lt (by decide)) checked

#print axioms bound_of_checks
#print axioms rowThrough_of_checks
#print axioms claim_of_checks
#print axioms read_le_of_checkCeilingLane

end OppermannP2.HalfTerminalFive.SharedReceipts
