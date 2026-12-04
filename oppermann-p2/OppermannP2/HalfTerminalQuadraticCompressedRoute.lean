import OppermannP2.HalfTerminalQuadraticCompressedRowBudgets
import OppermannP2.HalfTerminalQuadraticGap
import OppermannP2.HalfTerminalQuadraticPackedBand

/-! Any certified offer at a tail index serves all rows whose tail includes that index. -/

namespace OppermannP2.HalfTerminalQuadratic.CompressedTail

open Finset LegendreP2 LegendreP2.FiniteSieve
open LegendreP2.Cutpoints (edge)
open LegendreP2.Elementary (up)
open HalfJoint (localFee «width»)
open Greaves (score)

set_option Elab.async false

/-- Number rows from the last row down, so that their reference indices increase. -/
def rowLo (i : Fin 416) : ℕ := 31164-4*i.val
def rowHi (i : Fin 416) : ℕ := rowLo i+4
def rowTrim (i : Fin 416) : ℕ := rowHi i-472

def referenceIndex (i : Fin 416) (k : ℕ) : ℕ := 4*i.val+(k-8193)
def referenceAddress (j offset : ℕ) : ℕ := 10566+j+offset
def rowFee (i : Fin 416) (k : ℕ) : ℕ := up (raw (referenceIndex i k)) (rowTrim i)

theorem rowTrim_eq (i : Fin 416) : rowTrim i=30696-4*i.val := by
  have count := i.isLt
  unfold rowTrim rowHi rowLo
  omega

theorem referenceIndex_lt {i : Fin 416} {k : ℕ} (head : 8193≤k) (within : k<rowTrim i) :
    referenceIndex i k < 22503 := by
  rw [rowTrim_eq] at within
  have count := i.isLt
  unfold referenceIndex
  omega

theorem reference_geometry (i : Fin 416) {k : ℕ} (head : 8193≤k) (offset : ℕ) :
    feeAddress (rowLo i) k offset=referenceAddress (referenceIndex i k) offset := by
  have count := i.isLt
  unfold feeAddress rowLo referenceIndex referenceAddress
  omega

theorem reference_eligible (i : Fin 416) {k slack level : ℕ} (head : 8193≤k)
    (stage : level≤8193) :
    prefixEligible (rowLo i) k slack level ↔
      prefixEligible 31164 (8193+referenceIndex i k) slack level := by
  apply cutoff_tail_eligible stage head (by omega)
  have count := i.isLt
  unfold rowLo referenceIndex
  omega

theorem rounded_row_of_reference {saved : TerminalWords} {i : Fin 416} {k offset : ℕ}
    (head : 8193≤k)
    (checked : rawOffer saved (referenceAddress (referenceIndex i k) offset) (4+offset) ≤
      (raw (referenceIndex i k):ℤ)) :
    roundedOffer saved (rowLo i) (rowHi i) k offset ≤ rowFee i k := by
  let query : ReadRequest := ⟨rowLo i,rowHi i,k,offset,rowFee i k⟩
  have count := i.isLt
  have positive : 0<rowTrim i := by rw [rowTrim_eq]; omega
  have room : 472<query.hi := by
    change 0<rowHi i-472 at positive
    change 472<rowHi i
    omega
  apply (query.rounded_le_iff saved room).2
  have geometry : query.address=referenceAddress (referenceIndex i k) offset :=
    reference_geometry i head offset
  have span : query.span=4+offset := by simp [query,ReadRequest.span,rowHi]
  rw [geometry,span]
  exact (Int.toNat_le_toNat checked).trans (by
    change (raw (referenceIndex i k):ℤ).toNat ≤ rowTrim i*rowFee i k
    rw [Int.toNat_natCast]
    exact (ceilDiv_le_iff_le_mul positive).1 (le_refl _))

theorem quote_of_reference {n A level p offset : ℕ} {i : Fin 416} {initial : Bool}
    {P : Finset ℕ} {w : ℕ → ℝ} {saved : TerminalWords}
    (prime : p.Prime) (rough : 5793 ≤ p) (last : (p:ℝ) < edge (rowTrim i))
    (head : 8193 ≤ smallScore p) (stage : level ≤ 8193) (small : offset ≤ 512)
    (marks : ∀ q∈P, q.Prime ∧ score q < (level:ℝ) ∧ score q-944 ≤ w q)
    (state : saved.Sound Grid.Q n A (rowLo i) level initial ((5793:ℕ).primesBelow) P w)
    (checked : rawOffer saved (referenceAddress (referenceIndex i (smallScore p)) offset) (4+offset) ≤
      (raw (referenceIndex i (smallScore p)):ℤ)) :
    (p:ℝ)*((Grid.Q:ℝ)/«width» n)*localFee n A p 5793 (2*rowHi i:ℕ) (rowTrim i)/(rowTrim i) ≤
      rowFee i (smallScore p) := by
  have count := i.isLt
  have lower : 29504≤rowLo i := by unfold rowLo; omega
  have fit : rowLo i≤33536 := (Nat.sub_le _ _).trans (by decide)
  have idx := referenceIndex_lt head ((BuchstabTwoCut.score_lt_edge prime).mpr last)
  have live : feeAddress (rowLo i) (smallScore p) offset ≤ terminalHigh := by
    rw [reference_geometry i head]
    unfold referenceAddress terminalHigh
    omega
  exact Gap.quote_of_readable_words lower rfl fit prime rough last (stage.trans head)
    (stage.trans (by decide)) live marks state (rounded_row_of_reference head checked)

#print axioms reference_eligible
#print axioms rounded_row_of_reference
#print axioms quote_of_reference

end OppermannP2.HalfTerminalQuadratic.CompressedTail
