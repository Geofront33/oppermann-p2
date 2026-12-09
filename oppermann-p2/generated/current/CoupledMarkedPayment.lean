import CoupledPaidPacked
import CoupledMarkPage
import CoupledDenseReadback

/-! Read a paid page at a nonzero packed stage. Frame soundness can be
supplied by any verified trajectory with these ordinary and marked columns. -/

namespace OppermannP2.CoupledLattice.Packed

open LegendreP2.FiniteSieve SimdWords
open LegendreP2.Joint.Packed (view)
open HalfTerminalQuadratic HalfTerminalQuadratic.Shared
open CoupledSingleton Route

def checkDrift (b : Budget) (start length : ℕ) (drift : List ℕ) : Bool :=
  let begin := physicalAddress b start
  (List.range length).all fun i =>
    planeCoeff drift i == b.hi-b.lo+(round32 (begin+i)-(begin+i))

def checkFeeWord (start length word : ℕ) (fee : ℕ→ℕ) : Bool :=
  (List.range length).all fun i => digit word i == fee (start+i)

private theorem physicalAddress_add (b : Budget) (start i : ℕ) :
    physicalAddress b (start+i) = physicalAddress b start+i := by
  unfold physicalAddress feeAddress
  omega

theorem marked_page_paid {b : Budget} {stage start length word tel i : ℕ} {hard mark : Words}
    {drift : List ℕ} {fee : ℕ→ℕ} (positive : 0<stage) (live : i<length)
    (accepted : payment length (b.hi-400) word
      (denseMarkPage (physicalAddress b start) length mark.up)
      (HalfTerminalQuadratic.Shared.ShiftRuns.slice (physicalAddress b start) length hard.up) drift =
      some true)
    (driftOK : checkDrift b start length drift=true)
    (feeOK : checkFeeWord start length word fee=true) :
    rawOffer b (frameOf hard mark tel) stage (start+i) ≤
      (((b.hi-400)*fee (start+i):ℕ):ℤ) := by
  have member := List.mem_range.mpr live
  have ordinary : (digit (ShiftRuns.slice (physicalAddress b start) length hard.up) i:ℤ) =
      (frameOf hard mark tel).hard.pos (physicalAddress b (start+i)) := by
    rw [ShiftRuns.slice_digit live, physicalAddress_add]
    rfl
  have marked : view (denseMarkPage (physicalAddress b start) length mark.up) i =
      (frameOf hard mark tel).mark.pos (round32 (physicalAddress b (start+i))) := by
    rw [physicalAddress_add]
    exact denseMarkPage_round_view live
  have shift := beq_iff_eq.mp (List.all_eq_true.mp driftOK i member)
  have price := beq_iff_eq.mp (List.all_eq_true.mp feeOK i member)
  rw [←physicalAddress_add] at shift
  rw [←price]
  exact paid_word live accepted ordinary
    (by simpa only [ite_eq_right positive.ne'] using marked)
    (by simpa only [ite_eq_right positive.ne'] using congrArg (fun x : ℕ => (x:ℤ)) shift)

#print axioms marked_page_paid

end OppermannP2.CoupledLattice.Packed
