import OppermannP2.Analytic.HeadTail.HeadTailDecodedSupportAudit
import OppermannP2.Analytic.HeadTail.HeadTailHighMarkSupportAudit

/-! The original low-mark shifted support and its basic projections.
They are independent of the numerical proofs for particular heights. -/
namespace OppermannP2.OccupiedSupport

open Finset Real TentTailCount ScoreSievePhysicalAxes
open ScoreSieveDyadicBudget (gross)
open ScoreSievePhysicalFootprint (rowFactor)
open LegendreP2.FullScore (Cell)
open HeadTailDecodedSupport (joined)
open HeadTailKeyFibre (decodedPieces)
open ScoreSieveShiftedAssembly (supportAt capAt moduliAt mem_supportAt weightAt remainder_at_eq_support
  accepted_moduli_mono)
open ScoreSieveLevels (base marked)
open ScoreSieveWordMasks (actualKey)
open private full_axes from OppermannP2.Analytic.HeadTail.HeadTailHighMarkSupportAudit

noncomputable section
open scoped Classical

abbrev longFraction : ℝ := 0.4459

abbrev gap : ℝ := gross-longFraction

def selectedAt (n s : ℕ) (b : ℝ) (terminal : ℕ → ℤ) : Finset MarkedAxes :=
  supportAt (reference n) terminal (base (logReference n)-s)
    (fun p => marked (logReference n) p-s) (HeadTailSelection.selector (reference n) b) (actualKey terminal)

def sourceAt (n s : ℕ) (b : ℝ) (terminal : ℕ → ℤ) : Finset MarkedAxes :=
  (selectedAt n s b terminal).filter (fun a => ¬ b*logReference n < log (a.1:ℝ))

def source (n s : ℕ) (terminal : ℕ → ℤ) : Finset MarkedAxes :=
  sourceAt n s longFraction terminal

def pairsAt (n s : ℕ) (b : ℝ) (terminal : ℕ → ℤ) : Finset Cell :=
  physicalSupport (sourceAt n s b terminal)

def pairs (n s : ℕ) (terminal : ℕ → ℤ) : Finset Cell :=
  pairsAt n s longFraction terminal

/-- The indexing convention here is long first, short second. Physical
support remains in its original short, long order. -/
def boxesAt (n s : ℕ) (b : ℝ) (terminal : ℕ → ℤ) : Finset Cell :=
  (pairsAt n s b terminal).image (fun k => (k.2.log2,k.1.log2))

def boxes (n s : ℕ) (terminal : ℕ → ℤ) : Finset Cell :=
  boxesAt n s longFraction terminal

def shortAxisAt (n s : ℕ) (b : ℝ) (terminal : ℕ → ℤ) (j : ℕ) : Finset ℕ :=
  ((pairsAt n s b terminal).filter (fun k => k.1.log2=j)).image Prod.fst

def shortAxis (n s : ℕ) (terminal : ℕ → ℤ) (j : ℕ) : Finset ℕ :=
  shortAxisAt n s longFraction terminal j

def payoffAt (n A B : ℕ) (b : ℝ) (terminal : ℕ → ℤ) (a : MarkedAxes) : ℝ :=
  weightAt (reference n) (HeadTailSelection.selector (reference n) b) (actualKey terminal) a *
    ScoreSieveOddTent.discrepancy (B-A) A ((encode a).1*(encode a).2)

def highSourceAt (n s : ℕ) (b : ℝ) (terminal : ℕ → ℤ) : Finset MarkedAxes :=
  (selectedAt n s b terminal).filter (fun a => b*logReference n < log (a.1:ℝ))

theorem remainder_split_at (n A B s : ℕ) (b : ℝ) (terminal : ℕ → ℤ) :
    ScoreSievePhysical.remainderAt n A B (base (logReference n)-s)
      (fun p => marked (logReference n) p-s) terminal =
    (∑ a ∈ highSourceAt n s b terminal,payoffAt n A B b terminal a) +
      ∑ a ∈ sourceAt n s b terminal,payoffAt n A B b terminal a := by
  have all := remainder_at_eq_support n A B (base (logReference n)-s)
    (fun p => marked (logReference n) p-s) terminal (HeadTailSelection.selector (reference n) b)
    (actualKey terminal) (fun p _ d _ => HeadTailSelection.selector_subset _ _ p d)
  change _ = ∑ a ∈ selectedAt n s b terminal,payoffAt n A B b terminal a at all
  rw [all,highSourceAt,sourceAt,sum_filter,sum_filter,← sum_add_distrib]
  exact sum_congr rfl (fun a _ => by by_cases h : b*logReference n < log (a.1:ℝ) <;> simp [h])

theorem source_at_shift_mono {n s t : ℕ} {b : ℝ} {terminal : ℕ → ℤ} (hst : t ≤ s) :
    sourceAt n s b terminal ⊆ sourceAt n t b terminal := by
  intro a ha
  obtain ⟨mem,low⟩ := mem_filter.mp ha
  obtain ⟨mark,passes,axes⟩ := mem_supportAt.mp mem
  refine mem_filter.mpr ⟨mem_supportAt.mpr ⟨mark,?_,axes⟩,low⟩
  refine accepted_moduli_mono ?_ passes
  unfold capAt
  split <;> exact Nat.sub_le_sub_left hst _

theorem pairs_at_shift_mono {n s t : ℕ} {b : ℝ} {terminal : ℕ → ℤ} (hst : t ≤ s) :
    pairsAt n s b terminal ⊆ pairsAt n t b terminal :=
  image_subset_image (source_at_shift_mono hst)

theorem mem_high_source_at {n s : ℕ} {b : ℝ} {terminal : ℕ → ℤ} {a : MarkedAxes}
    (height : 0 < logReference n) (bp : 0 ≤ b) :
    a ∈ highSourceAt n s b terminal ↔
      a.1 ∈ ScoreSievePhysical.markedPrimes (logReference n) ∧
      b*logReference n < log (a.1:ℝ) ∧ a.2.2 = ∅ ∧
      a.2.1 ∈ moduliAt (reference n) terminal (base (logReference n)-s)
        (fun p => marked (logReference n) p-s) a.1 := by
  rw [highSourceAt,mem_filter,selectedAt,mem_supportAt]
  constructor
  · rintro ⟨⟨mark,passes,fibre⟩,high⟩
    have nonunit : a.1 ≠ 1 := by
      intro eq
      rw [eq,Nat.cast_one,log_one] at high
      exact (not_lt_of_ge (mul_nonneg bp height.le)) high
    have selector : HeadTailSelection.selector (reference n) b a.1 (a.2.1 ∪ a.2.2) =
        a.2.1 ∪ a.2.2 := ite_eq_left high
    unfold ScoreSieveShiftedAssembly.rowCounts at fibre
    rw [selector,full_axes] at fibre
    have empty : a.2.2 = ∅ := congrArg Prod.snd fibre
    exact ⟨(mem_insert.mp mark).resolve_left nonunit,high,empty,
      by simpa only [empty,union_empty] using passes⟩
  · rintro ⟨mark,high,empty,passes⟩
    refine ⟨⟨mem_insert.mpr (Or.inr mark),by simpa only [empty,union_empty] using passes,?_⟩,high⟩
    unfold ScoreSieveShiftedAssembly.rowCounts
    rw [show HeadTailSelection.selector (reference n) b a.1 (a.2.1 ∪ a.2.2) =
      a.2.1 ∪ a.2.2 from ite_eq_left high,full_axes,empty,union_empty]
    exact Prod.ext rfl empty

theorem word_product (d : Finset ℕ) : (primeWord d).prod=product d := by
  have eq : ∏ q∈(primeWord d).toFinset,id q = ((primeWord d).map id).prod :=
    List.prod_toFinset id (sort_nodup d (· ≥ ·))
  simpa only [primeWord_toFinset,List.map_id,id_eq,product] using eq.symm

theorem joined_ordinary {n : ℕ} {a : MarkedAxes}
    (h : a.2.1 ∪ a.2.2 ⊆ ordinarySet (reference n)) :
    ∀ q∈joined a 1,q∈ordinarySet (reference n) := by
  intro q hq
  apply h
  have word (d : Finset ℕ) (hq : q∈primeWord d) : q∈d := by
    rw [←primeWord_toFinset d]
    exact List.mem_toFinset.mpr hq
  simp only [joined,List.mem_append] at hq
  rcases hq with ⟨r | m⟩ | t
  · exact mem_union_left _ (word _ (List.mem_of_mem_take r))
  · exact mem_union_right _ (word _ m)
  · exact mem_union_left _ (word _ (List.mem_of_mem_drop t))

theorem row_read (a : MarkedAxes) :
    rowFactor (decodedPieces a 1)=product a.2.1 := by
  rw [←word_product]
  unfold rowFactor
  change ((primeWord a.2.1).take 1).prod*((primeWord a.2.1).drop 1).prod=_
  rw [←List.prod_append,List.take_append_drop]

theorem row_order (a : MarkedAxes) :
    ((decodedPieces a 1).pre++(decodedPieces a 1).suf).Pairwise (· > ·) := by
  change ((primeWord a.2.1).take 1++(primeWord a.2.1).drop 1).Pairwise (· > ·)
  rw [List.take_append_drop]
  exact ((Finset.pairwise_sort a.2.1 (· ≥ ·)).and (sort_nodup a.2.1 (· ≥ ·))).imp
    (fun h => lt_of_le_of_ne h.1 h.2.symm)

private theorem log_dyad_nat (j : ℕ) : log ((2^j:ℕ):ℝ) = (j:ℝ)*log 2 := by
  push_cast
  exact log_pow _ _

theorem log_index_le {m : ℕ} (m0 : 0 < m) :
    (m.log2:ℝ)*log 2 ≤ log (m:ℝ) := by
  rw [←log_dyad_nat]
  have lo := ((Nat.log2_eq_iff m0.ne').mp (rfl : m.log2=m.log2)).1
  exact log_le_log (Nat.cast_pos.mpr (by positivity : 0 < (2:ℕ)^m.log2)) (by exact_mod_cast lo)

theorem gap_eq : gap=(0.1041:ℝ) := by norm_num [gap,gross,longFraction]

#print axioms remainder_split_at
#print axioms pairs_at_shift_mono
#print axioms mem_high_source_at

end
end OppermannP2.OccupiedSupport
