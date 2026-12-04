import OppermannP2.HalfTerminalQuadraticCompressedRoute

/-! Accept one common tail and a separate head ledger throughout the finite bridge. -/

namespace OppermannP2.HalfTerminalQuadratic.CompressedTail

open Finset LegendreP2 LegendreP2.FiniteSieve
open LegendreP2.Cutpoints (edge)
open LegendreP2.Joint (marked)
open HalfJoint (grossWord localFee «width»)
open HalfGreaves (peakWeight)
open SievePointwise (halfSupport)

set_option Elab.async false
set_option maxRecDepth 30000
set_option exponentiation.threshold 32000

def combinedFees (i : Fin 416) (head : ℕ → ℕ) (k : ℕ) : ℕ :=
  if k<8193 then head k else rowFee i k

/-- The last head term uses the first tail price in its Abel difference. -/
def headDebit (i : Fin 416) (head : ℕ → ℕ) : ℕ :=
  lowWord (combinedFees i head)+middleWord (combinedFees i head)+
    ∑ j∈range 4993, centeredFee (3200+j) (combinedFees i head (3200+j)) (combinedFees i head (3200+j+1))

theorem centeredMarkingWord_le_head_add_tail (i : Fin 416) (head : ℕ → ℕ) :
    centeredMarkingWord (rowTrim i) (combinedFees i head) ≤ headDebit i head+(rowLedger i).2 := by
  let count := 22503-i.val*4
  have size : rowTrim i-3200=4993+count := by
    rw [rowTrim_eq]
    have limit := i.isLt
    unfold count
    omega
  have positive : 0<count := by
    have limit := i.isLt
    unfold count
    omega
  have atEnd : rowFee i (8193+count)=0 := by
    have index : referenceIndex i (8193+count)=22503 := by
      have limit := i.isLt
      unfold referenceIndex count
      omega
    have trimPos : 0<rowTrim i := by omega
    simp [rowFee,index,raw,Elementary.up,trimPos]
  have headPart : (∑ j∈range 4993, centeredFee (3200+j)
      (if j<4993+count then combinedFees i head (3200+j) else 0)
      (if j+1<4993+count then combinedFees i head (3200+(j+1)) else 0)) =
      ∑ j∈range 4993, centeredFee (3200+j) (combinedFees i head (3200+j))
        (combinedFees i head (3200+j+1)) := by
    apply sum_congr rfl
    intro j hj
    have live := mem_range.mp hj
    simp [show j<4993+count by omega,show j+1<4993+count by omega,Nat.add_assoc]
  unfold centeredMarkingWord centeredSuffix headDebit
  rw [size,sum_range_add,headPart]
  simp only [←add_assoc]
  apply Nat.add_le_add_left
  calc
    _ = ∑ j∈range count,centeredFee (8193+j)
        (rowFee i (8193+j)) (rowFee i (8193+(j+1))) := by
      apply sum_congr rfl
      intro j member
      have before := mem_range.mp member
      have live : 4993+j<4993+count := by omega
      by_cases exactEnd : j+1=count
      · simp [Nat.add_assoc,exactEnd,atEnd,combinedFees,live]
      · simp [←Nat.add_assoc,combinedFees,live,show 4993+j+1<4993+count by omega,
          show ¬8193+j<8193 by omega,show ¬8193+j+1<8193 by omega]
    _ ≤ (rowLedger i).2 := by
      unfold rowFee referenceIndex
      simpa only [rowTrim_eq,Nat.add_sub_cancel_left,Nat.mul_comm 4] using row_tail_debit i

theorem row_cover {n : ℕ} (band : InFiniteScore 29504 31168 n) :
    ∃ i : Fin 416, InFiniteScore (rowLo i) (rowHi i) n := by
  let P := fun j : ℕ => (n+1)^128 ≤ (2:ℕ)^(29504+4*(j+1))
  have last : P 415 := band.2
  have inhabited : ∃ j, P j := ⟨415,last⟩
  have fits := Nat.find_min' inhabited last
  let i : Fin 416 := ⟨415-Nat.find inhabited, by omega⟩
  have low : rowLo i=29504+4*Nat.find inhabited := by unfold rowLo i; simp; omega
  have high : rowHi i=29504+4*(Nat.find inhabited+1) := by unfold rowHi; rw [low]; omega
  refine ⟨i,?_,?_⟩
  · rw [low]
    cases e : Nat.find inhabited with
    | zero => exact band.1
    | succ j => exact le_of_lt (lt_of_not_ge (Nat.find_min inhabited (e ▸ Nat.lt_succ_self j)))
  · rw [high]
    exact Nat.find_spec inhabited

def squareCost (i : Fin 416) : ℕ := if rowLo i<30812 then 18000001 else 17200001

theorem holdsAt_of_row_debits {n : ℕ} {budget : Fin 416 → ℕ}
    (band : InFiniteScore 29504 31168 n)
    (room : ∀ i, budget i+squareCost i<grossWord (baseWord (rowLo i)) (rowHi i) (rowTrim i))
    (debits : ∀ i, InFiniteScore (rowLo i) (rowHi i) n → ∀ A, A=n^2 ∨ A=n*(n+1) →
      (Grid.Q:ℝ)/«width» n*(∑ m∈halfSupport n A 5793,peakWeight n A m*
        marked (2*rowHi i:ℕ) (rowTrim i) m)/(rowTrim i) ≤ budget i) : HoldsAt n := by
  obtain ⟨i,rowValid⟩ := row_cover band
  have limit := i.isLt
  have lower : 29504 ≤ rowLo i := by unfold rowLo; omega
  have order : rowLo i ≤ rowHi i := by unfold rowHi; omega
  have upper : rowHi i ≤ 31168 := by unfold rowHi rowLo; omega
  have lattice : rowLo i%4=0 := by unfold rowLo; omega
  apply holdsAt_of_terminal_mark_with_square lower order upper rowValid _ (debits i rowValid) (room i)
  intro large
  unfold squareCost
  split
  · simpa only [Nat.cast_ofNat] using square_loss_bridge large lower order (by unfold rowHi; omega) rowValid
  · simpa only [Nat.cast_ofNat] using square_loss_sharp_first89 large (by omega) order upper rowValid

theorem holdsAt_of_compressed_quotes {n : ℕ} {heads : Fin 416 → ℕ → ℕ} {budget : Fin 416 → ℕ}
    (band : InFiniteScore 29504 31168 n)
    (ledger : ∀ i, headDebit i (heads i)+(rowLedger i).2 ≤ budget i)
    (room : ∀ i, budget i+squareCost i<grossWord (baseWord (rowLo i)) (rowHi i) (rowTrim i))
    (fees : ∀ i, InFiniteScore (rowLo i) (rowHi i) n → ∀ A, A=n^2 ∨ A=n*(n+1) →
      ∀ p : ℕ, p.Prime → 5793 ≤ p → (p:ℝ)<edge (rowTrim i) →
        (p:ℝ)*((Grid.Q:ℝ)/«width» n)*localFee n A p 5793 (2*rowHi i:ℕ) (rowTrim i)/(rowTrim i) ≤
          combinedFees i (heads i) (smallScore p)) : HoldsAt n := by
  apply holdsAt_of_row_debits band room
  intro i rowValid A side
  have live : 3200≤rowTrim i := by rw [rowTrim_eq]; have count := i.isLt; omega
  have bill := (centeredMarkingWord_le_head_add_tail i (heads i)).trans (ledger i)
  have markedBound := marked_readout_of_fee_total (combinedFees i (heads i))
    (centered_bank_fee_total live _) (fun m hm =>
      (Nat.zero_le A).trans_lt (SievePointwise.mem_halfSupport.mp hm).1.1) (fees i rowValid A side)
  exact markedBound.trans (by exact_mod_cast bill)

#print axioms centeredMarkingWord_le_head_add_tail
#print axioms holdsAt_of_compressed_quotes

end OppermannP2.HalfTerminalQuadratic.CompressedTail
