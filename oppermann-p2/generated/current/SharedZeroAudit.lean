import SharedZeroSchedule
import ExtendedAuditedRun

/-! Check the four head chords and the one tail strip while the actual
ordinary, carry, and marked states are produced. -/

namespace OppermannP2.FiniteFeeChord.Zero800

open LegendreP2.FiniteSieve.SimdWords (digit)
open OppermannP2.CoupledLattice.Packed (laneSlice laneSlice_digit)
open OppermannP2.CoupledLattice.Packed.Extended (State Audit atStage auditedRun auditedRun_sound)

structure HeadTape where
  first : ℕ
  last : ℕ
  firstWord : ℕ
  lastWord : ℕ

def HeadTape.left (tape : HeadTape) (k : ℕ) : ℕ := digit tape.firstWord (k-firstScore)
def HeadTape.right (tape : HeadTape) (k : ℕ) : ℕ := digit tape.lastWord (k-firstScore)

def HeadTape.check (tape : HeadTape) (stage count : ℕ) (state : State) : Bool :=
  let first := headStart stage
  let length := headPast stage count-first
  let left := laneSlice tape.firstWord (first-firstScore) length
  let right := laneSlice tape.lastWord (first-firstScore) length
  (List.range length).all fun i =>
    checkHeadStripe tape.first tape.last (first+i) stage (digit left i) (digit right i) state == some true

theorem HeadTape.check_sound {tape : HeadTape} {stage count : ℕ} {state : State}
    (checked : tape.check stage count state=true) :
    checkHeadStage tape.first tape.last stage count state tape.left tape.right=true := by
  unfold HeadTape.check at checked
  unfold checkHeadStage
  apply List.all_eq_true.mpr
  intro i inside
  have live := List.mem_range.mp inside
  have eq : headStart stage-firstScore+i=headStart stage+i-firstScore := by
    have first : firstScore ≤ headStart stage := le_max_left ..
    omega
  have paid := List.all_eq_true.mp checked i inside
  rw [laneSlice_digit live,laneSlice_digit live,eq] at paid
  exact paid

def paymentAudit (count : ℕ) (heads : List HeadTape) (tail : ℕ) : Audit :=
  fun stage state => heads.all (fun tape => tape.check stage count state) &&
    checkTailStage stage count state tail

theorem offers_of_audit {count tail : ℕ} {heads : List HeadTape} {seed result : State}
    (level : stageScore count=headSplit)
    (checked : auditedRun (paymentAudit count heads tail) reference lastLattice 0 0 seed count=some result) :
    let frames := fun t => (atStage reference lastLattice 0 0 seed t).frame lastLattice
    (∀ tape ∈ heads, tape.last ≤ maxRow → tape.last-tape.first < 256 →
      HeadOffers frames count tape.first tape.last tape.left tape.right) ∧
    TailOffers frames count (tailAt tail) := by
  obtain ⟨_, audited⟩ := auditedRun_sound checked
  constructor
  · intro tape member scope size
    apply headOffers_of_stages scope size level
    intro stage live
    have proof := audited stage live
    simp only [Nat.zero_add,paymentAudit,Bool.and_eq_true] at proof
    exact HeadTape.check_sound (List.all_eq_true.mp proof.1 tape member)
  · apply tailOffers_of_stages level
    intro stage live
    have proof := audited stage live
    simp only [Nat.zero_add,paymentAudit,Bool.and_eq_true] at proof
    exact proof.2

#print axioms offers_of_audit

end OppermannP2.FiniteFeeChord.Zero800
