import SharedZeroStripes
import ReverseTailTape

/-! High scores share a single tail indexed by physical address. Each
page reads one small slice of the actual stopped state and fee tape. -/

namespace OppermannP2.FiniteFeeChord.Zero800

open LegendreP2 FiniteSieve SimdWords
open LegendreP2.Joint.Packed (view)
open FourierRadixCertificate (readDigit)
open HalfTerminalQuadratic.Rebased (round32)
open OppermannP2.CoupledLattice.Packed (laneSlice laneSlice_digit denseTable)
open OppermannP2.CoupledLattice.Packed.Extended (State frameOf)

def checkTailPage (stage start length : ℕ) (state : State) (tail : ℕ) : Bool :=
  let hard := laneSlice state.hard.a start length
  let first := (start+31)/32
  let marks := laneSlice state.mark.up first (length/32+2)
  let paid := tailPage tail (start-tailStart) length
  (List.range length).all fun i =>
    let s := start+i
    let rounded := nextLattice s
    let offer : ℤ :=
      if stage=0 then ((reference:ℤ)+34-s)*digit hard i
      else view marks ((s+31)/32-first) + ((32+(rounded-s):ℕ):ℤ)*digit hard i
    decide (offer ≤ (readDigit paid 128 (length-1-i):ℤ))

theorem checkTailPage_at {stage start length tail i : ℕ} {state : State}
    (first : tailStart ≤ start) (live : i < length) (range : start+length ≤ reference+34)
    (verified : checkTailPage stage start length state tail=true) :
    addressOffer (state.frame lastLattice) stage (start+i) ≤ (tailAt tail (start+i-tailStart):ℤ) := by
  unfold checkTailPage at verified
  have check := of_decide_eq_true (List.all_eq_true.mp verified i (List.mem_range.mpr live))
  have fits : start-tailStart+length ≤ 35678 := by
    unfold tailStart headSplit reference at *
    omega
  rw [laneSlice_digit live,tailPage_at fits live] at check
  have position : start-tailStart+i=start+i-tailStart := by omega
  rw [position] at check
  have edge : nextLattice (start+i)≤reference+511 := by unfold nextLattice; omega
  have round : round32 reference (start+i)=nextLattice (start+i) := min_eq_right edge
  have index : latticeIndex lastLattice (nextLattice (start+i))=(start+i+31)/32 := by
    unfold latticeIndex lastLattice nextLattice reference at *
    omega
  have localIndex : (start+i+31)/32-(start+31)/32 < length/32+2 := by omega
  have globalIndex : (start+31)/32+((start+i+31)/32-(start+31)/32)=(start+i+31)/32 := by omega
  have read : view (laneSlice state.mark.up ((start+31)/32) (length/32+2))
      ((start+i+31)/32-(start+31)/32) = view state.mark.up ((start+i+31)/32) := by
    unfold view
    rw [laneSlice_digit localIndex,globalIndex]
  rw [read] at check
  simpa only [addressOffer,State.frame,frameOf,denseTable,round,index] using check

def checkTailRange (stage first last : ℕ) (state : State) (tail : ℕ) : Bool :=
  (List.range ((last-first+63)/64)).all fun page =>
    let start := first+64*page
    checkTailPage stage start (min 64 (last-start)) state tail

theorem checkTailRange_at {stage first last s tail : ℕ} {state : State}
    (base : tailStart ≤ first) (upper : last ≤ reference+34) (begin : first ≤ s) (finish : s < last)
    (verified : checkTailRange stage first last state tail=true) :
    addressOffer (state.frame lastLattice) stage s ≤ (tailAt tail (s-tailStart):ℤ) := by
  let page := (s-first)/64
  let i := (s-first)%64
  let start := first+64*page
  have present : page<(last-first+63)/64 := by dsimp [page]; omega
  have address : start+i=s := by dsimp [start,page,i]; omega
  have live : i < min 64 (last-start) := by omega
  have checked := List.all_eq_true.mp verified page (List.mem_range.mpr present)
  have claim := checkTailPage_at (show tailStart ≤ start by dsimp [start]; omega) live
    (show start+min 64 (last-start) ≤ reference+34 by omega) checked
  simpa only [address] using claim

#print axioms checkTailRange_at

end OppermannP2.FiniteFeeChord.Zero800
