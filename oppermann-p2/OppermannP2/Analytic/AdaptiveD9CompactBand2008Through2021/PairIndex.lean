import OppermannP2.Analytic.AdaptiveD9CompactBand2008Through2021.Prices

/-! The fixed pair routes and the analytic refund use the same ordered
637 box keys. Check the compact projection of the stored profiles. -/

namespace OppermannP2.AdaptiveD9CompactBand2008Through2021

open Finset
open AdaptivePairRepriced (Choice)

set_option Elab.async false
set_option maxHeartbeats 0
set_option maxRecDepth 60000

noncomputable def offDiagonal : Finset (ℕ×ℕ) := boxKeys.toFinset.filter (fun b => b.1 ≠ b.2)

def routeChoice (i : Fin 637) : Choice := choiceData[i.val]!

private def choiceKey (c : Choice) : ℕ×ℕ := (c.p,c.q)

def routeKey (i : Fin 637) : ℕ×ℕ := choiceKey (routeChoice i)

private def keyRows : List (ℕ×ℕ) := choiceData.toList.map choiceKey

private theorem profiles_size : choiceData.toList.length=637 := by decide +kernel

private theorem key_rows : List.ofFn routeKey=keyRows := by
  unfold keyRows
  rw [←List.ofFn_getElem_eq_map]
  apply List.ext_getElem
  · simp only [List.length_ofFn,profiles_size]
  · intro i left right
    have fit : i<choiceData.size := by simpa only [List.length_ofFn,Array.length_toList] using right
    simp only [List.getElem_ofFn,routeKey,routeChoice,getElem!_pos choiceData i fit,Array.getElem_toList]

private def keyCode (b : ℕ×ℕ) : ℕ := 128*b.1+b.2

private def strictSteps : List ℕ → Bool
  | [] => true
  | a::rest => (rest.head?.map fun b => decide (a<b)).getD true && strictSteps rest

private theorem strictSteps_sound (rows : List ℕ) (checked : strictSteps rows=true) : rows.Pairwise (·<·) := by
  induction rows with
  | nil => simp
  | cons a rest ih =>
    cases rest with
    | nil => simp
    | cons b tail =>
      have measured : decide (a<b) && strictSteps (b::tail)=true := checked
      obtain ⟨first,remaining⟩ := Bool.and_eq_true_iff.mp measured
      have order := ih remaining
      apply List.pairwise_cons.mpr ⟨?_,order⟩
      intro x member
      rcases List.mem_cons.mp member with rfl|inTail
      · exact of_decide_eq_true first
      · exact Nat.lt_trans (of_decide_eq_true first) ((List.pairwise_cons.mp order).1 _ inTail)

private theorem checked_steps : strictSteps (keyRows.map keyCode)=true := by decide +kernel

private theorem projected_nodup : keyRows.Nodup :=
  List.Nodup.of_map keyCode ((strictSteps_sound _ checked_steps).imp (fun h => Nat.ne_of_lt h))

theorem routeKey_injective : Function.Injective routeKey :=
  List.nodup_ofFn.mp (key_rows.symm ▸ projected_nodup)

theorem routeChoice_mem (i : Fin 637) : routeChoice i∈choices :=
  List.mem_map.mpr ⟨i,List.mem_finRange i,rfl⟩

private theorem keys_nodup : (choices.map choiceKey).Nodup := by
  change (((List.finRange 637).map routeChoice).map choiceKey).Nodup
  rw [List.map_map]
  change ((List.finRange 637).map routeKey).Nodup
  rw [←List.ofFn_eq_map,key_rows]
  exact projected_nodup

private theorem key_vector_checked : (keyRows == boxKeys.filter (fun b => !(Nat.beq b.1 b.2)))=true := by decide +kernel

private theorem key_vector : keyRows=boxKeys.filter (fun b => b.1 != b.2) :=
  beq_iff_eq.mp key_vector_checked

private theorem key_list : List.ofFn routeKey=boxKeys.filter (fun b => b.1 != b.2) := key_rows.trans key_vector

theorem routeKey_mem (i : Fin 637) : routeKey i∈offDiagonal := by
  have member : routeKey i∈List.ofFn routeKey := by
    rw [List.ofFn_eq_map]
    exact List.mem_map.mpr ⟨i,List.mem_finRange i,rfl⟩
  rw [key_list] at member
  obtain ⟨inList,different⟩ := List.mem_filter.mp member
  exact mem_filter.mpr ⟨List.mem_toFinset.mpr inList,bne_iff_ne.mp different⟩

theorem routeChoice_found (i : Fin 637) : choices.find? (fun c => (c.p,c.q)==routeKey i)=some (routeChoice i) := by
  cases located : choices.find? (fun c => (c.p,c.q)==routeKey i) with
  | none => exact (List.find?_eq_none.mp located _ (routeChoice_mem i) (by simp [routeKey,choiceKey])).elim
  | some c =>
    have test := List.find?_some located
    have key : choiceKey c=routeKey i := beq_iff_eq.mp test
    have same : c=routeChoice i := List.inj_on_of_nodup_map keys_nodup
      (List.mem_of_find?_eq_some located) (routeChoice_mem i) key
    rw [same]

#print axioms routeKey_injective
#print axioms routeKey_mem
#print axioms routeChoice_found

end OppermannP2.AdaptiveD9CompactBand2008Through2021
