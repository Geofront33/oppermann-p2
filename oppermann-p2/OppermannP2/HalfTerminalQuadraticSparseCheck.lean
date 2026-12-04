import OppermannP2.HalfTerminalQuadraticStepCheck

/-! Check only the even addresses consumed by later marked prices. -/

namespace OppermannP2.HalfTerminalQuadratic

open LegendreP2.FiniteSieve

def slotMask : List ℕ → ℕ
  | [] => 0
  | slot::rest => (2^slot) ||| slotMask rest

theorem slotMask_member (slots : List ℕ) (i : ℕ) :
    (slotMask slots).testBit i=true ↔ i∈slots := by
  induction slots with
  | nil => simp [slotMask]
  | cons head tail ih =>
    simp only [slotMask,Nat.testBit_or,Nat.testBit_two_pow,Bool.or_eq_true,decide_eq_true_eq,ih,List.mem_cons]
    exact or_congr eq_comm Iff.rfl

def evenSlot (mask address : ℕ) : Prop := 2∣address ∧ mask.testBit (address/2)=true

instance (mask address : ℕ) : Decidable (evenSlot mask address) := by
  unfold evenSlot
  infer_instance

def checkSlotList (old stored : TerminalWords) (base : Table) (initial : Bool)
    (Q level previousWeight M : ℕ) (g : Group) (slots : List ℕ) : Bool :=
  slots.all (fun i=>checkFastStepAt old stored base initial Q level previousWeight M g (2*i))

theorem checkSlotList_append {old stored : TerminalWords} {base : Table} {initial : Bool}
    {Q level previousWeight M : ℕ} {g : Group} {left right : List ℕ}
    (a : checkSlotList old stored base initial Q level previousWeight M g left=true)
    (b : checkSlotList old stored base initial Q level previousWeight M g right=true) :
    checkSlotList old stored base initial Q level previousWeight M g (left++right)=true := by
  simp only [checkSlotList,List.all_append] at a b ⊢
  simp only [a,b,Bool.and_self]

open private checkFastStepAt_sound from OppermannP2.HalfTerminalQuadraticStepCheck

theorem covers_of_slot_check {old stored : TerminalWords} {base : Table} {initial : Bool}
    {Q level previousWeight M mask s : ℕ} {g : Group} {slots : List ℕ}
    (eq : mask=slotMask slots)
    (checked : checkSlotList old stored base initial Q level previousWeight M g slots=true)
    (selected : evenSlot mask s) :
    CoversAt (old.advanceLocal base initial Q level previousWeight M g) stored false g.score s := by
  obtain ⟨⟨i,rfl⟩,selected⟩ := selected
  have d : 2*i/2=i := by omega
  rw [d,eq,slotMask_member] at selected
  exact covers_of_checked_step (checkFastStepAt_sound (List.all_eq_true.mp checked _ selected))

#print axioms covers_of_slot_check

end OppermannP2.HalfTerminalQuadratic
