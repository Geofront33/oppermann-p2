import OppermannP2.Analytic.ScoreTieBeta
import Mathlib.Algebra.BigOperators.Ring.Finset
import Mathlib.Data.Finset.Pi
import Mathlib.Data.Finset.Powerset

/-! Splitting a squarefree modulus into two axes can be done independently
inside each key bin. Reciprocal binomial weights give total weight one
for the complete fiber of choices with prescribed key multiplicities. -/

namespace OppermannP2.ScoreSieveWordMasks

open Finset
open scoped BigOperators Classical

noncomputable section

variable {α κ : Type*}

def bin (d : Finset α) (key : α → κ) (i : κ) : Finset α := d.filter fun p => key p = i

def rows (d : Finset α) (key : α → κ) (count : κ → ℕ) : Finset (Finset α) :=
  d.powerset.filter fun row => ∀ i ∈ d.image key, (bin row key i).card = count i

def binChoices (d : Finset α) (key : α → κ) (count : κ → ℕ) (i : κ) : Finset (Finset α) :=
  (bin d key i).powersetCard (count i)

private def rowOf (d : Finset α) (key : α → κ) (r : ∀ i ∈ d.image key, Finset α) : Finset α :=
  (d.image key).attach.biUnion fun i => r i.1 i.2

private theorem bin_rowOf {d : Finset α} {key : α → κ} {count : κ → ℕ}
    {r : ∀ i ∈ d.image key, Finset α} (hr : r ∈ (d.image key).pi (binChoices d key count))
    {i : κ} (hi : i ∈ d.image key) : bin (rowOf d key r) key i = r i hi := by
  ext p
  constructor
  · intro hp
    obtain ⟨seen, actual⟩ := mem_filter.mp hp
    obtain ⟨j,_,inPart⟩ := mem_biUnion.mp seen
    have subs := (mem_powersetCard.mp (mem_pi.mp hr j.val j.property)).1
    have past := (mem_filter.mp (subs inPart)).2
    have eq : j.val = i := past.symm.trans actual
    cases j with
    | mk j hj =>
      change j=i at eq
      subst j
      exact inPart
  · intro hp
    have subs := (mem_powersetCard.mp (mem_pi.mp hr i hi)).1
    refine mem_filter.mpr ⟨?_,(mem_filter.mp (subs hp)).2⟩
    exact mem_biUnion.mpr ⟨⟨i,hi⟩,mem_attach _ _,hp⟩

private theorem image_rowOf {d : Finset α} {key : α → κ} {count : κ → ℕ} :
    ((d.image key).pi (binChoices d key count)).image (rowOf d key) = rows d key count := by
  ext row
  constructor
  · intro h
    obtain ⟨r,hr,rfl⟩ := mem_image.mp h
    refine mem_filter.mpr ⟨mem_powerset.mpr ?_,?_⟩
    · intro p hp
      obtain ⟨i,_,part⟩ := mem_biUnion.mp hp
      exact (mem_filter.mp ((mem_powersetCard.mp (mem_pi.mp hr i.val i.property)).1 part)).1
    · intro i hi
      rw [bin_rowOf hr hi]
      exact (mem_powersetCard.mp (mem_pi.mp hr i hi)).2
  · intro h
    obtain ⟨sub,counts⟩ := mem_filter.mp h
    have hsub := mem_powerset.mp sub
    let res : ∀ i ∈ d.image key, Finset α := fun i _ => bin row key i
    refine mem_image.mpr ⟨res,mem_pi.mpr ?_,?_⟩
    · intro i hi
      refine mem_powersetCard.mpr ⟨?_,counts i hi⟩
      exact fun p hp => mem_filter.mpr ⟨hsub (mem_filter.mp hp).1,(mem_filter.mp hp).2⟩
    · ext p
      constructor
      · intro hp
        obtain ⟨i,_,hpart⟩ := mem_biUnion.mp hp
        exact (mem_filter.mp hpart).1
      · intro hp
        have hi := mem_image_of_mem key (hsub hp)
        exact mem_biUnion.mpr ⟨⟨key p,hi⟩,mem_attach _ _,mem_filter.mpr ⟨hp,rfl⟩⟩

private theorem rowOf_injective {d : Finset α} {key : α → κ} {count : κ → ℕ} :
    Set.InjOn (rowOf d key) (↑((d.image key).pi (binChoices d key count)) : Set _) := by
  intro r hr s hs equal
  funext i hi
  rw [←bin_rowOf hr hi,←bin_rowOf hs hi,equal]

/-- A row with the prescribed key multiplicities is equivalent to one
choice of a subset in each key bin, independently of the other bins. -/
theorem card_rows (d : Finset α) (key : α → κ) (count : κ → ℕ) :
    (rows d key count).card = ∏ i ∈ d.image key, (bin d key i).card.choose (count i) := by
  rw [←image_rowOf,card_image_of_injOn rowOf_injective,card_pi]
  simp only [binChoices,card_powersetCard]

def fiberWeight (d : Finset α) (key : α → κ) (count : κ → ℕ) : ℝ :=
  ∏ i ∈ d.image key, ((bin d key i).card.choose (count i):ℝ)⁻¹

/-- Every original squarefree modulus receives exactly its original coefficient
when summed over axis splits compatible with its key word. A constant real
payoff can include the sign, the discrepancy and the fixed marked prime. -/
theorem sum_fiber_weight (d : Finset α) (key : α → κ) (count : κ → ℕ)
    (fits : ∀ i ∈ d.image key, count i ≤ (bin d key i).card) (payoff : ℝ) :
    ∑ _row ∈ rows d key count, fiberWeight d key count * payoff = payoff := by
  rw [sum_const,nsmul_eq_mul,card_rows,fiberWeight,Nat.cast_prod,prod_inv_distrib,←mul_assoc]
  have nonzero : (∏ i ∈ d.image key, ((bin d key i).card.choose (count i):ℝ)) ≠ 0 := by
    apply prod_ne_zero_iff.mpr
    intro i hi
    exact_mod_cast (Nat.choose_pos (fits i hi)).ne'
  rw [mul_inv_cancel₀ nonzero,one_mul]

/-- A positive row and column count use the transport coefficient with each
count written as a successor. Unsplit bins have weight one. -/
theorem choose_of_split {size row col : ℕ} (whole : size=row+col) :
    (size.choose row:ℝ)⁻¹ =
      if row=0 ∨ col=0 then 1 else ((Nat.choose ((row-1+1)+(col-1+1)) (row-1+1):ℝ)⁻¹) := by
  subst size
  by_cases a : row=0
  · simp [a]
  by_cases b : col=0
  · simp [b]
  have a' : row-1+1=row := by omega
  have b' : col-1+1=col := by omega
  simp [a,b,a',b']

theorem bin_count_split {d row : Finset α} (sub : row ⊆ d) (key : α → κ) (i : κ) :
    (bin d key i).card = (bin row key i).card+(bin (d\row) key i).card := by
  have filterSub : bin row key i ⊆ bin d key i := by
    intro p hp
    exact mem_filter.mpr ⟨sub (mem_filter.mp hp).1,(mem_filter.mp hp).2⟩
  have filterDiff : bin (d\row) key i = bin d key i\bin row key i := by
    ext p
    simp only [bin,mem_filter,mem_sdiff]
    tauto
  rw [filterDiff,add_comm,card_sdiff_add_card_eq_card filterSub]

def sharedBins (d row : Finset α) (key : α → κ) : Finset κ :=
  (row.image key) ∩ ((d\row).image key)

private theorem key_mem_image {d : Finset α} {key : α → κ} {i : κ} :
    i ∈ d.image key ↔ (bin d key i).card ≠ 0 := by
  simp only [mem_image,ne_eq,card_eq_zero,←nonempty_iff_ne_empty]
  change (∃ a ∈ d, key a = i) ↔ ∃ a, a ∈ (bin d key i)
  simp only [bin,mem_filter]

/-- Only keys present on both axes contribute any factor to the fiber weight. -/
theorem fiberWeight_shared {d row : Finset α} {key : α → κ} {count : κ → ℕ}
    (hr : row ∈ rows d key count) :
    fiberWeight d key count = ∏ i ∈ sharedBins d row key,
      (Nat.choose ((bin row key i).card+(bin (d\row) key i).card) (bin row key i).card:ℝ)⁻¹ := by
  obtain ⟨sub,counts⟩ := mem_filter.mp hr
  have hsub := mem_powerset.mp sub
  have keySubset : sharedBins d row key ⊆ d.image key :=
    fun _ hi => image_subset_image hsub (mem_inter.mp hi).1
  have remove : ((d.image key).filter fun i => i ∈ sharedBins d row key) = sharedBins d row key := by
    ext i
    exact ⟨fun h => (mem_filter.mp h).2, fun h => mem_filter.mpr ⟨keySubset h,h⟩⟩
  rw [←remove,prod_filter,fiberWeight]
  apply prod_congr rfl
  intro i hi
  rw [←counts i hi,bin_count_split hsub]
  simp only [sharedBins,mem_inter,key_mem_image]
  by_cases x : (bin row key i).card=0 <;> by_cases y : (bin (d\row) key i).card=0 <;> simp [x,y]

def axes (d : Finset α) (key : α → κ) (count : κ → ℕ) : Finset (Finset α × Finset α) :=
  (rows d key count).image fun row => (row,d\row)

theorem mem_axes {d : Finset α} {key : α → κ} {count : κ → ℕ} {a : Finset α × Finset α} :
    a ∈ axes d key count ↔ a.1∪a.2=d ∧ Disjoint a.1 a.2 ∧
      ∀ i ∈ d.image key, (bin a.1 key i).card=count i := by
  constructor
  · intro ha
    obtain ⟨row,hr,eq⟩ := mem_image.mp ha
    rw [←eq]
    obtain ⟨sub,counts⟩ := mem_filter.mp hr
    exact ⟨union_sdiff_of_subset (mem_powerset.mp sub),disjoint_sdiff,counts⟩
  · rintro ⟨union,disjoint,counts⟩
    refine mem_image.mpr ⟨a.1,mem_filter.mpr ⟨mem_powerset.mpr ?_,counts⟩,?_⟩
    · rw [←union]
      exact subset_union_left
    · have eq : d\a.1=a.2 := by rw [←union,union_sdiff_cancel_left disjoint]
      exact Prod.ext rfl eq

/-- The exact signed divisor sum can be taken over disjoint pairs of axes
with the prescribed key multiplicities. Each pair determines its modulus
by union and therefore keeps the original payoff for that modulus. -/
theorem sum_axes_eq_sum_moduli (moduli : Finset (Finset α)) (key : α → κ)
    (count : Finset α → κ → ℕ) (fits : ∀ d ∈ moduli, ∀ i ∈ d.image key, count d i ≤ (bin d key i).card)
    (payoff : Finset α → ℝ) :
    (∑ a ∈ moduli.biUnion (fun d => axes d key (count d)),
      fiberWeight (a.1∪a.2) key (count (a.1∪a.2)) * payoff (a.1∪a.2)) = ∑ d ∈ moduli, payoff d := by
  rw [sum_biUnion]
  · apply sum_congr rfl
    intro d hd
    unfold axes
    rw [sum_image (fun row _ other _ equal => congrArg Prod.fst equal)]
    refine (sum_congr rfl ?_).trans (sum_fiber_weight d key (count d) (fits d hd) (payoff d))
    intro row hr
    have sub := mem_powerset.mp (mem_filter.mp hr).1
    simp only [union_sdiff_of_subset sub]
  · intro d hd e he different
    apply disjoint_left.mpr
    intro a da ea
    exact different ((mem_axes.mp da).1.symm.trans (mem_axes.mp ea).1)

#print axioms card_rows
#print axioms sum_fiber_weight
#print axioms choose_of_split
#print axioms fiberWeight_shared
#print axioms sum_axes_eq_sum_moduli

end
end OppermannP2.ScoreSieveWordMasks
