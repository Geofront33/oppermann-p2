import OppermannP2.Analytic.ScoreSieveWordMasksCanonical
import OppermannP2.Analytic.ScoreSieveWordMasksFibers

/-! The bin-multiplicity fiber gives exactly the canonical key words on the
row and column, including the row split across two ends. -/

namespace OppermannP2.ScoreSieveWordMasks

open Finset
open scoped Classical

section

variable {α κ : Type*}

private theorem count_key_word {key : α → κ} {xs : List α} (nodup : xs.Nodup) (i : κ) :
    (xs.map key).count i = (bin xs.toFinset key i).card := by
  have h := nodup.card_eq_countP (P := fun p => key p=i)
  rw [List.count_eq_countP,List.countP_map,bin,h]
  congr 1

/-- Sorted words are determined by the multiplicities of their key bins. -/
theorem key_word_eq_of_counts [LinearOrder κ] {key : α → κ} {xs ys : List α}
    (nx : xs.Nodup) (ny : ys.Nodup)
    (ox : xs.Pairwise fun p q => key q ≤ key p) (oy : ys.Pairwise fun p q => key q ≤ key p)
    (counts : ∀ i, (bin xs.toFinset key i).card = (bin ys.toFinset key i).card) :
    xs.map key = ys.map key := by
  apply List.Perm.eq_of_pairwise' (r := (· ≥ ·)) (List.pairwise_map.mpr ox) (List.pairwise_map.mpr oy)
  apply List.perm_iff_count.mpr
  intro i
  rw [count_key_word nx,count_key_word ny,counts]

theorem bin_count_eq_of_key_word {key : α → κ} {xs ys : List α}
    (nx : xs.Nodup) (ny : ys.Nodup) (equal : xs.map key=ys.map key) (i : κ) :
    (bin xs.toFinset key i).card=(bin ys.toFinset key i).card := by
  rw [←count_key_word nx,←count_key_word ny,equal]

private theorem bin_empty_of_key_absent {key : α → κ} {d rword : Finset α} {i : κ}
    (sub : rword⊆d) (missing : i∉d.image key) : bin rword key i=∅ := by
  apply eq_empty_iff_forall_notMem.mpr
  intro p hp
  have entry := mem_filter.mp hp
  exact missing (mem_image.mpr ⟨p,sub entry.1,entry.2⟩)

/-- Membership in the split fiber fixes both axis words, not just the row
word: each column key count is the complementary count in the modulus. -/
theorem key_words_eq_of_axes [LinearOrder κ] {key : α → κ} {d : Finset α} {rword col row₀ col₀ : List α}
    (nr : rword.Nodup) (nc : col.Nodup) (nr₀ : row₀.Nodup) (nc₀ : col₀.Nodup)
    (orderR : rword.Pairwise fun p q => key q≤key p) (orderC : col.Pairwise fun p q => key q≤key p)
    (orderR₀ : row₀.Pairwise fun p q => key q≤key p) (orderC₀ : col₀.Pairwise fun p q => key q≤key p)
    (orig : row₀.toFinset∪col₀.toFinset=d) (separate : Disjoint row₀.toFinset col₀.toFinset)
    (actual : (rword.toFinset,col.toFinset) ∈ axes d key (fun i => (bin row₀.toFinset key i).card)) :
    rword.map key=row₀.map key ∧ col.map key=col₀.map key := by
  obtain ⟨join, disjoint, bins⟩ := mem_axes.mp actual
  have sub : rword.toFinset⊆d := by rw [←join]; exact subset_union_left
  have sub₀ : row₀.toFinset⊆d := by rw [←orig]; exact subset_union_left
  have complement : d\rword.toFinset=col.toFinset := by rw [←join,union_sdiff_cancel_left disjoint]
  have complement₀ : d\row₀.toFinset=col₀.toFinset := by rw [←orig,union_sdiff_cancel_left separate]
  have rowCounts (i : κ) : (bin rword.toFinset key i).card=(bin row₀.toFinset key i).card := by
    by_cases hi : i∈d.image key
    · exact bins i hi
    · rw [bin_empty_of_key_absent sub hi,bin_empty_of_key_absent sub₀ hi]
  refine ⟨key_word_eq_of_counts nr nr₀ orderR orderR₀ rowCounts,?_⟩
  apply key_word_eq_of_counts nc nc₀ orderC orderC₀
  intro i
  have a := bin_count_split sub key i
  have b := bin_count_split sub₀ key i
  rw [complement,rowCounts] at a
  rw [complement₀] at b
  omega

end

theorem key_word_take_drop {α κ : Type*} {key : α → κ} {rword s h : List α}
    (e : rword.map key=(s++h).map key) :
    (rword.take s.length).map key=s.map key ∧ (rword.drop s.length).map key=h.map key := by
  constructor
  · rw [List.map_take,e,List.map_append,←List.length_map (f := key),List.take_left]
  · rw [List.map_drop,e,List.map_append,←List.length_map (f := key),List.drop_left]

#print axioms key_word_eq_of_counts
#print axioms key_words_eq_of_axes
#print axioms key_word_take_drop

end OppermannP2.ScoreSieveWordMasks
