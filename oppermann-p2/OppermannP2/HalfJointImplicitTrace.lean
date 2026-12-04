import OppermannP2.HalfJointImplicitInitial
import OppermannP2.HalfJointImplicitLayout

/-! Join finite blocks of the packed recurrence using their shared state
at the boundary. -/

namespace OppermannP2.HalfJoint.ImplicitJoint

open LegendreP2 Joint.Packed

set_option Elab.async false

attribute [local irreducible] roughWord

structure StageTrace (lo count : ℕ) where
  state : ℕ→State
  step : ∀ i<count, Family.update roughWord (state i) (group (lo+i))=some (state (i+1))

namespace StageTrace

def one {lo : ℕ} (before after : State)
    (checked : Family.update roughWord before (group lo)=some after) : StageTrace lo 1 where
  state i := if i=0 then before else after
  step := by
    intro i hi
    have : i=0 := by omega
    subst i
    simpa using checked

def append {lo a b : ℕ} (head : StageTrace lo a) (tail : StageTrace (lo+a) b)
    (shared : head.state a=tail.state 0) : StageTrace lo (a+b) where
  state i := if i ≤ a then head.state i else tail.state (i-a)
  step := by
    intro i hi
    by_cases earlier : i<a
    · simp only [ite_eq_left earlier.le,ite_eq_left (Nat.succ_le_of_lt earlier)]
      exact head.step i earlier
    have le : a ≤ i := le_of_not_gt earlier
    have next : ¬ i+1 ≤ a := by omega
    have idx : i-a<b := by omega
    have addr : lo+i=lo+a+(i-a) := by omega
    have inc : i+1-a=(i-a)+1 := by omega
    have old : (if i ≤ a then head.state i else tail.state (i-a))=tail.state (i-a) := by
      split_ifs with first
      · have equal : i=a := le_antisymm first le
        simpa only [equal,Nat.sub_self] using shared
      · rfl
    rw [old,ite_eq_right next,addr,inc]
    exact tail.step _ idx

@[simp] theorem append_first {lo a b : ℕ} {head : StageTrace lo a}
    {tail : StageTrace (lo+a) b} (shared : head.state a=tail.state 0) :
    (head.append tail shared).state 0=head.state 0 := by
  simp [append]

@[simp] theorem append_last {lo a b : ℕ} {head : StageTrace lo a}
    {tail : StageTrace (lo+a) b} (shared : head.state a=tail.state 0) :
    (head.append tail shared).state (a+b)=tail.state b := by
  by_cases zero : b=0
  · subst b
    simpa [append] using shared
  have notEarly : ¬a+b ≤ a := by omega
  simp [append,notEarly]

end StageTrace

#print axioms StageTrace.append

end OppermannP2.HalfJoint.ImplicitJoint
