import OppermannP2.HalfTerminalQuadraticHeadChordTables

/-! The five shared head costs and the two tail panels leave a positive integer
margin in every row of the finite bridge. -/

namespace OppermannP2.HalfTerminalQuadratic.CompressedTail

open LegendreP2 LegendreP2.FiniteSieve
open LegendreP2.Elementary (up)
open LegendreP2.Cutpoints (edge)
open HalfJoint (grossWord localFee «width»)
open HeadChordData

set_option Elab.async false
set_option maxRecDepth 50000
set_option maxHeartbeats 0

private def rowIndex (i : Fin 416) : ℕ := 415-i.val

def headQuotes (i : Fin 416) : ℕ → ℕ :=
  let j := rowIndex i
  if j=0 then tape 0 else if j=256 then tape 1 else if j=415 then tape 2
  else if j<256 then chordFees 256 j (tape 0) (tape 1) (tape 3)
  else chordFees 159 (j-256) (tape 1) (tape 2) (tape 4)

private def prefixCap (i : Fin 416) : ℕ :=
  let j := rowIndex i
  if j=0 then 425201580842 else if j=256 then 426002843991 else if j=415 then 426517945577
  else if j<256 then up ((256-j)*425201580842+j*426002843991) 256+7972707+32576
  else up ((159-(j-256))*426002843991+(j-256)*426517945577) 159+2870062+32576

theorem headPrefix_cap (i : Fin 416) : headPrefix (headQuotes i)≤prefixCap i := by
  have last : rowIndex i≤415 := Nat.sub_le _ _
  unfold headQuotes prefixCap
  dsimp only
  split
  · exact cost0.le
  split
  · exact cost1.le
  split
  · exact cost2.le
  split
  · simpa only [cost0,cost1,cost3] using
      headPrefix_of_chord (by decide : 0<256) (by omega : rowIndex i≤256) (tape 0) (tape 1) (tape 3)
  · simpa only [cost1,cost2,cost4] using
      headPrefix_of_chord (by decide : 0<159) (by omega : rowIndex i-256≤159) (tape 1) (tape 2) (tape 4)

def fullBudget (i : Fin 416) : ℕ :=
  prefixCap i+centeredFee 8192 (headQuotes i 8192) (rowFee i 8193)+(rowLedger i).2

theorem headTailBudget (i : Fin 416) : headDebit i (headQuotes i)+(rowLedger i).2≤fullBudget i := by
  rw [headDebit_eq_prefix_seam]
  exact Nat.add_le_add_right (Nat.add_le_add_right (headPrefix_cap i) _) _

theorem fullBudget_room : ∀ i : Fin 416,
    fullBudget i+squareCost i+9335182≤grossWord (baseWord (rowLo i)) (rowHi i) (rowTrim i) := by
  decide +kernel

/-- The remaining input is that the sieve states supply the quoted head and tail fees. -/
theorem holdsAt_of_chord_reads {n : ℕ} (band : InFiniteScore 29504 31168 n)
    (fees : ∀ i, InFiniteScore (rowLo i) (rowHi i) n → ∀ A, A=n^2 ∨ A=n*(n+1) →
      ∀ p : ℕ, p.Prime → 5793 ≤ p → (p:ℝ)<edge (rowTrim i) →
        (p:ℝ)*((Grid.Q:ℝ)/«width» n)*localFee n A p 5793 (2*rowHi i:ℕ) (rowTrim i)/(rowTrim i) ≤
          combinedFees i (headQuotes i) (smallScore p)) : HoldsAt n :=
  holdsAt_of_compressed_quotes band headTailBudget (fun i => by have room := fullBudget_room i; omega) fees

#print axioms headPrefix_cap
#print axioms fullBudget_room
#print axioms holdsAt_of_chord_reads

end OppermannP2.HalfTerminalQuadratic.CompressedTail
