import OppermannP2.Analytic.AdaptiveD9BandCredit
import Batteries.Tactic.OpenPrivate

/-! Reuse a checked index when reading a compact D8 price. -/

namespace OppermannP2.AdaptiveD9CompactPairBanks

open AdaptivePairRepriced (Choice)
open AdaptivePairError (cut)
open private certifiedPrice from OppermannP2.Analytic.AdaptiveD9BandCredit

def choiceKey (choice : Choice) : ℕ × ℕ := (choice.p,choice.q)

def indexedPrice (Z a J Y : ℕ) (choice : Choice) : ℕ :=
  if Y+cut choice.p+cut choice.q ≤ J then
    ((repriced Z a choice).map (price Z J Y)).getD 0
  else 0

private theorem find_key {choices : List Choice} {choice : Choice}
    (keys : (choices.map choiceKey).Nodup) (member : choice ∈ choices) :
    choices.find? (fun c => choiceKey c == choiceKey choice) = some choice := by
  cases selected : choices.find? (fun c => choiceKey c == choiceKey choice) with
  | none =>
    have rejected := List.find?_eq_none.mp selected choice member
    simp at rejected
  | some result =>
    have matched : (choiceKey result == choiceKey choice) = true :=
      List.find?_some (p:=fun c => choiceKey c == choiceKey choice) (a:=result) selected
    have located : choiceKey result=choiceKey choice := beq_iff_eq.mp matched
    obtain ⟨i, input⟩ := List.mem_iff_get.mp member
    obtain ⟨j, output⟩ := List.mem_iff_get.mp (List.mem_of_find?_eq_some selected)
    have left : i.val < (choices.map choiceKey).length := by simpa using i.isLt
    have right : j.val < (choices.map choiceKey).length := by simpa using j.isLt
    have equal : (choices.map choiceKey)[i.val]'left=(choices.map choiceKey)[j.val]'right := by
      simp only [List.getElem_map]
      change choiceKey (choices.get i)=choiceKey (choices.get j)
      rw [input,output,located]
    have collision : i.val=j.val := keys.getElem_inj_iff.mp equal
    have same : i=j := Fin.ext collision
    exact congrArg some (output.symm.trans ((congrArg choices.get same.symm).trans input))

theorem bandPrice_eq_indexedPrice (Z a J Y : ℕ) {choices : List Choice} {choice : Choice}
    (keys : (choices.map choiceKey).Nodup) (member : choice ∈ choices) :
    bandPrice Z a J Y choices (choiceKey choice)=indexedPrice Z a J Y choice := by
  have hit : choices.find? (fun c => (c.p,c.q)==choiceKey choice) = some choice :=
    find_key keys member
  unfold bandPrice certifiedPrice indexedPrice
  split
  · rename_i empty
    rw [empty] at hit
    cases hit
  · rename_i selected receipt
    have same := Option.some.inj (receipt.symm.trans hit)
    subst selected
    split
    · split <;> rename_i result <;> simp only [result,Option.map_none,Option.map_some,Option.getD]
    · rfl

#print axioms bandPrice_eq_indexedPrice

end OppermannP2.AdaptiveD9CompactPairBanks
