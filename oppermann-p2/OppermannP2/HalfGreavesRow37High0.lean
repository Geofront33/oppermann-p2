import OppermannP2.HalfGreavesRow37Arithmetic

namespace OppermannP2.HalfGreaves.SubpacketBound.ExactRow37

set_option Elab.async false
set_option maxRecDepth 50000
set_option maxHeartbeats 0
set_option exponentiation.threshold 100000

open Reduced (lowPart joinLow highAcc joinHigh)

set_option maxHeartbeats 0 in
private theorem high8704 : highAcc rowCost 8704 128 (0, 0) = (99313298283, 735522107) := by decide +kernel

theorem throughHigh8704 : highAcc rowCost 8704 128 (0,0) = (99313298283, 735522107) :=
  high8704

set_option maxHeartbeats 0 in
private theorem high8576 : highAcc rowCost 8576 128 (99313298283, 735522107) = (105417966799, 1905935985) := by decide +kernel

theorem throughHigh8576 : highAcc rowCost 8576 256 (0,0) = (105417966799, 1905935985) :=
  @joinHigh rowCost 8576 128 128 (0,0) (99313298283, 735522107) (105417966799, 1905935985) throughHigh8704 high8576

set_option maxHeartbeats 0 in
private theorem high8448 : highAcc rowCost 8448 128 (105417966799, 1905935985) = (115792684010, 3167396324) := by decide +kernel

theorem throughHigh8448 : highAcc rowCost 8448 384 (0,0) = (115792684010, 3167396324) :=
  @joinHigh rowCost 8448 128 256 (0,0) (105417966799, 1905935985) (115792684010, 3167396324) throughHigh8576 high8448

set_option maxHeartbeats 0 in
private theorem high8320 : highAcc rowCost 8320 128 (115792684010, 3167396324) = (135257924218, 4597092665) := by decide +kernel

theorem throughHigh8320 : highAcc rowCost 8320 512 (0,0) = (135257924218, 4597092665) :=
  @joinHigh rowCost 8320 128 384 (0,0) (115792684010, 3167396324) (135257924218, 4597092665) throughHigh8448 high8320

end OppermannP2.HalfGreaves.SubpacketBound.ExactRow37
