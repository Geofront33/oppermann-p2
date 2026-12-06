import OppermannP2.Analytic.HeadTail.HeadTailSelectionAudit
import OppermannP2.Analytic.HeadTail.MonotoneHighMarkScoreAudit
import OppermannP2.Analytic.ScoreSieveDyadicPartition

/-! The large-mark lane of the head-and-tail selector has one ordinary
row and a prime-only column. There is one split in the fibre. -/
namespace OppermannP2.HeadTailHighMarkSupport

open Real Finset TentTailCount
open ScoreSieveShiftedAssembly ScoreSievePhysicalAxes
open ScoreSievePhysicalPackets ScoreSievePhysical ScoreSieveLevels ScoreSieveWordMasks
open ScoreSieveFirstLayer
open EulerScoreLaw (charge law)
open LegendreP2.NestedWeights (accepted)
open LegendreP2.FullScore (Cell)
open private marked_readback from OppermannP2.Analytic.HeadTail.PrefixPureTransportAudit

open scoped Classical

noncomputable section

def High (X : ℝ) (p : ℕ) : Prop := 0.4459*log X < log (p:ℝ)

instance (X : ℝ) (p : ℕ) : Decidable (High X p) := inferInstanceAs (Decidable (_ < _))

abbrev choose (n : ℕ) : RowSelector := HeadTailSelection.selector (reference n) 0.4459

def selected (n s : ℕ) (terminal : ℕ → ℤ) : Finset MarkedAxes :=
  supportAt (reference n) terminal (base (logReference n)-s)
    (fun p => marked (logReference n) p-s) (choose n) (actualKey terminal)

def source (n s : ℕ) (terminal : ℕ → ℤ) : Finset MarkedAxes :=
  (selected n s terminal).filter fun a => High (reference n) a.1

def pairs (n s : ℕ) (terminal : ℕ → ℤ) : Finset Cell :=
  physicalSupport (source n s terminal)

def pass (n s : ℕ) (terminal : ℕ → ℤ) (p : ℕ) (d : Finset ℕ) : Prop :=
  d ∈ moduliAt (reference n) terminal (base (logReference n)-s)
    (fun q => marked (logReference n) q-s) p

private theorem full_axes {α κ : Type*} (d : Finset α) (key : α → κ) (a : Finset α × Finset α) :
    a ∈ axes d key (fun i => (bin d key i).card) ↔ a = (d,∅) := by
  constructor
  · intro ha
    obtain ⟨union,disj,counts⟩ := mem_axes.mp ha
    have rowSub : a.1 ⊆ d := union ▸ subset_union_left
    have rowEq : a.1 = d := by
      apply Subset.antisymm rowSub
      intro q hq
      have kq : key q ∈ d.image key := mem_image_of_mem _ hq
      have sub : bin a.1 key (key q) ⊆ bin d key (key q) :=
        fun _ h => mem_filter.mpr ⟨rowSub (mem_filter.mp h).1,(mem_filter.mp h).2⟩
      have eq := eq_of_subset_of_card_le sub (counts _ kq).ge
      have hit : q ∈ bin a.1 key (key q) := eq ▸ mem_filter.mpr ⟨hq,rfl⟩
      exact (mem_filter.mp hit).1
    have empty : a.2 = ∅ := by
      apply eq_empty_iff_forall_notMem.mpr
      intro q hq
      exact disjoint_left.mp disj (rowEq ▸ (union ▸ mem_union_right _ hq)) hq
    exact Prod.ext rowEq empty
  · rintro rfl
    exact mem_axes.mpr ⟨union_empty _,disjoint_empty_right _,fun _ _ => rfl⟩

private theorem high_not_unit {n p : ℕ} (height : 1000 ≤ logReference n)
    (high : High (reference n) p) : p ≠ 1 := by
  intro unit
  unfold High at high
  rw [unit,Nat.cast_one,log_one] at high
  linarith only [high,height]

/-- Exact source membership before encoding the physical divisors. -/
theorem mem_source {n s : ℕ} {terminal : ℕ → ℤ} (height : 1000 ≤ logReference n)
    {a : MarkedAxes} :
    a ∈ source n s terminal ↔
      a.1 ∈ markedPrimes (logReference n) ∧ High (reference n) a.1 ∧
      a.2.2 = ∅ ∧ pass n s terminal a.1 a.2.1 := by
  rw [source,mem_filter,selected,mem_supportAt]
  constructor
  · rintro ⟨⟨mark,passes,fibre⟩,high⟩
    have selectorEq : choose n a.1 (a.2.1 ∪ a.2.2) = a.2.1 ∪ a.2.2 :=
      ite_eq_left high
    unfold rowCounts at fibre
    rw [selectorEq,full_axes] at fibre
    have col : a.2.2 = ∅ := congrArg Prod.snd fibre
    simp only [col,union_empty] at passes
    exact ⟨(mem_insert.mp mark).resolve_left (high_not_unit height high),high,col,passes⟩
  · rintro ⟨mark,high,col,passes⟩
    refine ⟨⟨mem_insert.mpr (Or.inr mark),by simpa only [pass,col,union_empty] using passes,?_⟩,high⟩
    unfold rowCounts
    rw [show choose n a.1 (a.2.1 ∪ a.2.2) = a.2.1 ∪ a.2.2 from ite_eq_left high, full_axes,
      col,union_empty]
    exact Prod.ext rfl col

private theorem source_admissible {n s : ℕ} {terminal : ℕ → ℤ} (large : 3 ≤ cutoff n)
    {a : MarkedAxes} (ha : a ∈ source n s terminal) : Admissible (ordinarySet (reference n)) a :=
  admissible_at large (mem_filter.mp ha).1

private theorem prime_decoded {n d p : ℕ} (hp : p ∈ markedPrimes (logReference n)) :
    decode (ordinarySet (reference n)) (d,p) = (p,d.primeFactors,∅) := by
  have ⟨he,hword⟩ := marked_readback hp
  have empty : p.primeFactors ∩ ordinarySet (reference n) = ∅ := by
    have tt := primeWord_toFinset (p.primeFactors ∩ ordinarySet (reference n))
    change (columnWord n p).toFinset = _ at tt
    simpa [hword] using tt.symm
  exact Prod.ext he (Prod.ext rfl empty)

/-- An encoded large mark is itself the column, and the row consists
of exactly the corresponding ordinary prime factors. -/
theorem pairs_read {n s : ℕ} {terminal : ℕ → ℤ} (height : 1000 ≤ logReference n)
    (large : 3 ≤ cutoff n) {d p : ℕ} (hit : (d,p) ∈ pairs n s terminal) :
    rowOK n d ∧ p ∈ markedPrimes (logReference n) ∧ High (reference n) p ∧
      pass n s terminal p d.primeFactors := by
  obtain ⟨inside,enc⟩ := (mem_physicalSupport (fun _ => source_admissible large)
    (ordinarySet_primes _)).mp hit
  let a := decode (ordinarySet (reference n)) (d,p)
  change a ∈ source n s terminal at inside
  obtain ⟨mark,high,empty,passes⟩ := (mem_source height).mp inside
  have cEq : a.1 = p := by
    have eq := congrArg Prod.snd enc
    change a.1 * product a.2.2 = p at eq
    simpa only [empty,product,prod_empty,mul_one] using eq
  have dEq : a.2.1 = d.primeFactors := rfl
  have eq : product a.2.1 = d := congrArg Prod.fst enc
  have sub : a.2.1 ⊆ ordinarySet (reference n) := acceptedModuli_subset passes
  have primes (q : ℕ) (hq : q ∈ a.2.1) := ordinarySet_primes (reference n) q (sub hq)
  refine ⟨⟨eq ▸ product_pos primes,eq ▸ product_squarefree primes,dEq ▸ sub⟩,cEq ▸ mark,
    cEq ▸ high,?_⟩
  rwa [cEq,dEq] at passes

theorem pairs_iff_pass {n s : ℕ} {terminal : ℕ → ℤ} (height : 1000 ≤ logReference n)
    (large : 3 ≤ cutoff n) {d p : ℕ} :
    (d,p) ∈ pairs n s terminal ↔
      rowOK n d ∧ p ∈ markedPrimes (logReference n) ∧ High (reference n) p ∧
        pass n s terminal p d.primeFactors := by
  refine ⟨pairs_read height large,?_⟩
  rintro ⟨ok,mark,high,passes⟩
  apply (mem_physicalSupport (fun _ => source_admissible large) (ordinarySet_primes _)).mpr
  rw [prime_decoded mark]
  exact ⟨(mem_source height).mpr ⟨mark,high,rfl,passes⟩,
    Prod.ext (Nat.prod_primeFactors_of_squarefree ok.2.1) (by simp [encode,product])⟩

private theorem active_modulus {n : ℕ} {d : Finset ℕ} {terminal : ℕ → ℤ} {cap : ℕ}
    {checked : Bool} (ordinary : d ⊆ ordinarySet (reference n)) :
    d ∈ acceptedModuli (reference n) terminal cap checked ↔
      accepted (fun l q => l-charge q) (fun l q => terminal q < l) (cap:ℤ) checked (primeWord d) := by
  refine ⟨fun h => (mem_filter.mp (primeWord_mem h)).2,?_⟩
  intro accept
  have sub : primeWord d ⊆ primesBelow (cutoff n) := fun q hq => by
    apply List.mem_toFinset.mp
    exact ordinary (by simpa [primeWord] using hq)
  have desc := (primesBelow_spec (cutoff n)).descending.imp fun h => h.le
  have sublist := List.sublist_of_subperm_of_pairwise
    (List.subperm_of_subset (sort_nodup d (· ≥ ·)) sub)
    (show (primeWord d).Pairwise (· ≥ ·) from pairwise_sort _ _) desc
  exact mem_image.mpr ⟨primeWord d,
    mem_filter.mpr ⟨List.mem_toFinset.mpr (List.mem_sublists'.mpr sublist),accept⟩,primeWord_toFinset d⟩

theorem pass_iff_rank {n d p s : ℕ} {terminal : ℕ → ℤ} (rowValid : rowOK n d)
    (hp : p ∈ markedPrimes (logReference n))
    (choices : ∀ q ∈ ordinarySet (reference n), ∃ w > 0, (terminal q,w) ∈ law q) :
    pass n s terminal p d.primeFactors ↔
      rank terminal charge true (rowWord d) ≤ marked (logReference n) p-s := by
  have h := MonotoneHighMarkScoreAudit.actual_acceptance_iff_rank (s:=s) rowValid hp choices
  have ⟨markEq,wordEq⟩ := marked_readback hp
  rw [markEq,wordEq,List.append_nil] at h
  exact (active_modulus rowValid.2.2).trans h

/-- Physical support is the exact Cartesian predicate with one monotone
score gate. -/
theorem pairs_iff {n s : ℕ} {terminal : ℕ → ℤ} (height : 1000 ≤ logReference n)
    (large : 3 ≤ cutoff n)
    (choices : ∀ q ∈ ordinarySet (reference n), ∃ w > 0, (terminal q,w) ∈ law q)
    {d p : ℕ} :
    (d,p) ∈ pairs n s terminal ↔
      rowOK n d ∧ p ∈ markedPrimes (logReference n) ∧ High (reference n) p ∧
        rank terminal charge true (rowWord d) ≤ marked (logReference n) p-s := by
  rw [pairs_iff_pass height large]
  constructor
  · rintro ⟨rowValid,mark,high,passes⟩
    exact ⟨rowValid,mark,high,(pass_iff_rank rowValid mark choices).mp passes⟩
  · rintro ⟨rowValid,mark,high,passes⟩
    exact ⟨rowValid,mark,high,(pass_iff_rank rowValid mark choices).mpr passes⟩

def sign (d : ℕ) : ℝ := (-1:ℝ)^d.primeFactors.card

theorem physical_weight {n s : ℕ} {terminal : ℕ → ℤ} (height : 1000 ≤ logReference n)
    (large : 3 ≤ cutoff n) {d p : ℕ} (hit : (d,p) ∈ pairs n s terminal) :
    weightAt (reference n) (choose n) (actualKey terminal)
      (decode (ordinarySet (reference n)) (d,p)) = -markWeight (logReference n) p * sign d := by
  have info := pairs_read height large hit
  have touch := ((mem_physicalSupport (fun _ => source_admissible large) (ordinarySet_primes _)).mp hit).1
  have src := (mem_filter.mp touch).1
  rw [weight_at_factorized src,prime_decoded info.2.1]
  have unit := (mem_markedPrimes.mp info.2.1).1.ne_one
  simp [sign,markCoefficient,unit,logReference]

#print axioms mem_source
#print axioms pairs_iff
#print axioms physical_weight

end
end OppermannP2.HeadTailHighMarkSupport
