import OppermannP2.HalfTerminalQuadraticStock64PrefixDecrease

/-! Certify all adjacent comparisons using the common endpoint selections. -/

namespace OppermannP2.HalfTerminalQuadratic.ExtendedCover.Stock64

open OrdinaryPackedRuns

set_option Elab.async false
set_option maxHeartbeats 0
set_option maxRecDepth 65000
set_option exponentiation.threshold 45000

private def Checked (first last : ℕ) : Prop :=
  ∀ k, first ≤ k → k < last → columnsDecrease k = true

private theorem checkedPage (first count : ℕ)
    (checked : (List.range' first count).all columnsDecrease=true) : Checked first (first+count) := by
  intro k low high
  exact List.all_eq_true.mp checked k (List.mem_range'_1.mpr ⟨low,high⟩)

private theorem Checked.append {first middle last : ℕ}
    (left : Checked first middle) (right : Checked middle last) : Checked first last := by
  intro k start stop
  by_cases early : k < middle
  · exact left k start early
  · exact right k (Nat.le_of_not_gt early) stop

private theorem page0 : Checked 3200 3360 :=
  checkedPage 3200 160 (lateStockEq% "Archived fee decrease 3200 to 3359")

private theorem page1 : Checked 3360 3520 :=
  checkedPage 3360 160 (lateStockEq% "Archived fee decrease 3360 to 3519")

private theorem page2 : Checked 3520 3680 :=
  checkedPage 3520 160 (lateStockEq% "Archived fee decrease 3520 to 3679")

private theorem page3 : Checked 3680 3840 :=
  checkedPage 3680 160 (lateStockEq% "Archived fee decrease 3680 to 3839")

private theorem page4 : Checked 3840 4000 :=
  checkedPage 3840 160 (lateStockEq% "Archived fee decrease 3840 to 3999")

private theorem page5 : Checked 4000 4160 :=
  checkedPage 4000 160 (lateStockEq% "Archived fee decrease 4000 to 4159")

private theorem page6 : Checked 4160 4320 :=
  checkedPage 4160 160 (lateStockEq% "Archived fee decrease 4160 to 4319")

private theorem page7 : Checked 4320 4480 :=
  checkedPage 4320 160 (lateStockEq% "Archived fee decrease 4320 to 4479")

private theorem page8 : Checked 4480 4640 :=
  checkedPage 4480 160 (lateStockEq% "Archived fee decrease 4480 to 4639")

private theorem page9 : Checked 4640 4800 :=
  checkedPage 4640 160 (lateStockEq% "Archived fee decrease 4640 to 4799")

private theorem page10 : Checked 4800 4960 :=
  checkedPage 4800 160 (lateStockEq% "Archived fee decrease 4800 to 4959")

private theorem page11 : Checked 4960 5120 :=
  checkedPage 4960 160 (lateStockEq% "Archived fee decrease 4960 to 5119")

private theorem page12 : Checked 5120 5280 :=
  checkedPage 5120 160 (lateStockEq% "Archived fee decrease 5120 to 5279")

private theorem page13 : Checked 5280 5440 :=
  checkedPage 5280 160 (lateStockEq% "Archived fee decrease 5280 to 5439")

private theorem page14 : Checked 5440 5600 :=
  checkedPage 5440 160 (lateStockEq% "Archived fee decrease 5440 to 5599")

private theorem page15 : Checked 5600 5632 :=
  checkedPage 5600 32 (lateStockEq% "Archived fee decrease 5600 to 5631")

private theorem verified : Checked 3200 5632 :=
  page0
    |>.append page1
    |>.append page2
    |>.append page3
    |>.append page4
    |>.append page5
    |>.append page6
    |>.append page7
    |>.append page8
    |>.append page9
    |>.append page10
    |>.append page11
    |>.append page12
    |>.append page13
    |>.append page14
    |>.append page15

theorem prefixNumerator_adjacent (i : Fin 99) {k : ℕ} (first : 3200 ≤ k) (last : k < 5632) :
    prefixNumerator (prefixPoint i (k+1)) (k+1) ((rowAt i).hi-400) ≤
      prefixNumerator (prefixPoint i k) k ((rowAt i).hi-400) :=
  prefixNumerator_decrease_of_check i (verified k first last)

theorem prefixFee_adjacent (i : Fin 99) {k : ℕ} (first : 3200 ≤ k) (last : k < 5632) :
    prefixFee i (k+1) ≤ prefixFee i k :=
  prefixFee_decrease_of_check i (by omega) (by omega) (verified k first last)

#print axioms prefixFee_adjacent

end OppermannP2.HalfTerminalQuadratic.ExtendedCover.Stock64
