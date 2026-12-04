import OppermannP2.HalfTerminalQuadraticStock64HeadChords

/-! On one stage and physical panel, all successive score fees come from the same integer affine expression. -/

namespace OppermannP2.HalfTerminalQuadratic.ExtendedCover.Stock64

set_option Elab.async false

def headStageWidth (stage : ℕ) : ℕ := if stage < 2112 then 4 else 8

theorem headSlot_at {stage j : ℕ} (first : 1920 ≤ stage) (before : j < headStageWidth stage) :
    headSlot (headLevel stage+j) = stage := by
  unfold headSlot headLevel headStageWidth at *
  split_ifs at * <;> omega

theorem middleFee_add_of_same_chord (i : Fin 99) {first j : ℕ}
    (same : headSlot (first+j)=headSlot first)
    (panel : headPanel (headSlot first) (feeAddress (rowAt i).lo (first+j) 0) =
      headPanel (headSlot first) (feeAddress (rowAt i).lo first 0))
    (start : middleFirstAddress i first = feeAddress (rowAt i).lo first 0) :
    let c := middleChord i first
    let w := (rowAt i).hi-(rowAt i).lo
    let Y := (rowAt i).hi-400
    middleFee i (first+j) =
      (c.feeStart (feeAddress (rowAt i).lo first 0) w Y+(j:ℤ)*c.feeStep w Y).toNat := by
  have chord : middleChord i (first+j)=middleChord i first := by
    simp only [middleChord,same,panel]
  have firstAddress : middleFirstAddress i (first+j)=middleFirstAddress i first := by
    unfold middleFirstAddress
    rw [same,chord]
  have moved : feeAddress (rowAt i).lo (first+j) 0 = feeAddress (rowAt i).lo first 0+j := by
    unfold feeAddress
    omega
  dsimp only [middleFee,HeadChord.fee]
  rw [chord,firstAddress,start,moved,Nat.add_sub_cancel_left]

#print axioms headSlot_at
#print axioms middleFee_add_of_same_chord

end OppermannP2.HalfTerminalQuadratic.ExtendedCover.Stock64
