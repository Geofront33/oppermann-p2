import OppermannP2.Analytic.HeadTail.HeadTailHighMarkSupportAudit
import OppermannP2.Analytic.HeadTail.MonotoneHighMarkRayAudit

/-! The high-mark part of the actual head-and-tail remainder is
a finite sum of the monotone-gated odd tent score boxes. -/
namespace OppermannP2.HeadTailHighMarkRemainder

open Real Finset TentTailCount
open ScoreSievePhysicalAxes ScoreSievePhysicalPackets ScoreSievePhysical ScoreSieveLevels
open ScoreSieveShiftedAssembly ScoreSieveDyadicBudget ScoreSieveWordMasks
open ScoreSieveShiftedMass (triangularMean shiftWidth)
open EulerScoreLaw (charge law)
open LegendreP2.FullScore (Cell)
open HeadTailHighMarkSupport
open MonotoneHighMarkBoxAudit
open private source_admissible from OppermannP2.Analytic.HeadTail.HeadTailHighMarkSupportAudit
open scoped Classical

noncomputable section

def payoff (n A B : ℕ) (terminal : ℕ → ℤ) (a : MarkedAxes) : ℝ :=
  weightAt (reference n) (choose n) (actualKey terminal) a *
    ScoreSieveOddTent.discrepancy (B-A) A ((encode a).1*(encode a).2)

def highContribution (n A B s : ℕ) (terminal : ℕ → ℤ) : ℝ :=
  ∑ a ∈ source n s terminal, payoff n A B terminal a

/-- The two sums use one common selector and give precisely the shifted
physical sieve remainder. The low side can be split further. -/
theorem remainder_eq_high_add_low {n A B s : ℕ} {terminal : ℕ → ℤ} :
    remainderAt n A B (base (logReference n)-s) (fun p => marked (logReference n) p-s) terminal =
      highContribution n A B s terminal +
      ∑ a ∈ (selected n s terminal).filter (fun a => ¬ High (reference n) a.1),
        payoff n A B terminal a := by
  have conserved := remainder_at_eq_support n A B (base (logReference n)-s)
    (fun p => marked (logReference n) p-s) terminal (choose n) (actualKey terminal)
    (fun p _ d _ => HeadTailSelection.selector_subset _ _ p d)
  change _ = ∑ a ∈ selected n s terminal, payoff n A B terminal a at conserved
  rw [conserved,highContribution,source,sum_filter,sum_filter,← sum_add_distrib]
  exact sum_congr rfl fun a _ => by
    by_cases high : High (reference n) a.1 <;> simp [reference] at high ⊢ <;> simp [high]

private theorem pairs_sub_zero {n s : ℕ} {terminal : ℕ → ℤ} (height : 1000 ≤ logReference n)
    (large : 3 ≤ cutoff n) : pairs n s terminal ⊆ pairs n 0 terminal := by
  intro k hk
  obtain ⟨d,p⟩ := k
  obtain ⟨rowValid,mark,high,passes⟩ := (pairs_iff_pass height large).mp hk
  refine (pairs_iff_pass height large).mpr ⟨rowValid,mark,high,?_⟩
  unfold HeadTailHighMarkSupport.pass moduliAt capAt at passes ⊢
  have unit := (mem_markedPrimes.mp mark).1.ne_one
  rw [ite_eq_right unit] at passes
  rw [ite_eq_right unit]
  exact accepted_moduli_mono (show marked (logReference n) p - s ≤ marked (logReference n) p - 0 by omega)
    passes

def boxIndex (k : Cell) : Cell := (k.2.log2,k.1.log2)

/-- Occupied dyadic boxes are computed once, before the common shift. -/
def boxes (n : ℕ) (terminal : ℕ → ℤ) : Finset Cell :=
  (pairs n 0 terminal).image boxIndex

def ordinaryAxis (n j : ℕ) : Finset ℕ :=
  (oddAxis j).filter fun d => rowOK n d

def primeAxis (n i : ℕ) : Finset ℕ :=
  (oddAxis i).filter fun p => p ∈ markedPrimes (logReference n) ∧ High (reference n) p

abbrev rankAt (terminal : ℕ → ℤ) (d : ℕ) : ℕ := rank terminal charge true (rowWord d)

theorem pairs_odd {n s : ℕ} {terminal : ℕ → ℤ} (large : 3 ≤ cutoff n)
    {k : Cell} (hit : k ∈ pairs n s terminal) : Odd k.1 ∧ Odd k.2 :=
  physicalSupport_odd (fun _ => source_admissible large) (ordinarySet_odd _) k hit

private theorem fibre_eq {n s : ℕ} {terminal : ℕ → ℤ} (height : 1000 ≤ logReference n)
    (large : 3 ≤ cutoff n)
    (choices : ∀ q ∈ ordinarySet (reference n), ∃ w > 0, (terminal q,w) ∈ law q) (k : Cell) :
    ((pairs n s terminal).filter fun p => boxIndex p = k).image Prod.swap =
      ((primeAxis n k.1) ×ˢ (ordinaryAxis n k.2)).filter fun p =>
        rankAt terminal p.2 ≤ marked (logReference n) p.1-s := by
  ext a
  obtain ⟨p,d⟩ := a
  constructor
  · intro hit
    obtain ⟨⟨d',p'⟩,mem,eq⟩ := mem_image.mp hit
    have pEq : p'=p := congrArg Prod.fst eq
    have dEq : d'=d := congrArg Prod.snd eq
    subst p'
    subst d'
    obtain ⟨valid,idx⟩ := mem_filter.mp mem
    obtain ⟨rowValid,mark,high,gates⟩ := (pairs_iff height large choices).mp valid
    obtain ⟨oddD,oddP⟩ := pairs_odd large valid
    have obP : p ∈ oddAxis k.1 := mem_oddAxis.mpr ⟨congrArg Prod.fst idx,oddP⟩
    have obD : d ∈ oddAxis k.2 := mem_oddAxis.mpr ⟨congrArg Prod.snd idx,oddD⟩
    exact mem_filter.mpr ⟨mem_product.mpr
      ⟨mem_filter.mpr ⟨obP,mark,high⟩,mem_filter.mpr ⟨obD,rowValid⟩⟩,gates⟩
  · intro hit
    obtain ⟨mem,gate⟩ := mem_filter.mp hit
    obtain ⟨pMem,dMem⟩ := mem_product.mp mem
    obtain ⟨pBox,mark,high⟩ := mem_filter.mp pMem
    obtain ⟨dBox,rowValid⟩ := mem_filter.mp dMem
    have active := (pairs_iff height large choices).mpr ⟨rowValid,mark,high,gate⟩
    refine mem_image.mpr ⟨(d,p),mem_filter.mpr ⟨active,?_⟩,rfl⟩
    exact Prod.ext (mem_oddAxis.mp pBox).1 (mem_oddAxis.mp dBox).1

/-- An identity for each shift, with exactly the signs, marks, discrepancies
and score gate already handled by the uniform high-mark estimate. -/
theorem high_contribution_eq_boxes {n A B s : ℕ} {terminal : ℕ → ℤ}
    (height : 1000 ≤ logReference n) (large : 3 ≤ cutoff n)
    (choices : ∀ q ∈ ordinarySet (reference n), ∃ w > 0, (terminal q,w) ∈ law q) :
    highContribution n A B s terminal =
      ∑ k ∈ boxes n terminal,
        scoreBox (B-A) A (logReference n) (primeAxis n k.1) (ordinaryAxis n k.2)
          HeadTailHighMarkSupport.sign (rankAt terminal) s := by
  unfold highContribution
  rw [← sum_physicalSupport (source n s terminal) (fun _ => source_admissible large)
    (ordinarySet_primes _) (payoff n A B terminal)]
  let f (k : Cell) := -markWeight (logReference n) k.2 * HeadTailHighMarkSupport.sign k.1 *
    ScoreSieveOddTent.discrepancy (B-A) A (k.1*k.2)
  have normalize : (∑ k ∈ pairs n s terminal,
      payoff n A B terminal (decode (ordinarySet (reference n)) k)) = ∑ k ∈ pairs n s terminal, f k := by
    apply sum_congr rfl
    rintro ⟨d,p⟩ hit
    have enc := ((mem_physicalSupport (fun _ => source_admissible large)
      (ordinarySet_primes _)).mp hit).2
    unfold payoff f
    rw [enc,physical_weight height large hit]
  change (∑ k ∈ pairs n s terminal, _) = _
  rw [normalize,← sum_fiberwise_of_maps_to
    (t := boxes n terminal) (g := boxIndex) (fun _ hm =>
      mem_image_of_mem boxIndex (pairs_sub_zero height large hm)) f]
  apply sum_congr rfl
  intro k _
  let v (a : Cell) := f a.swap
  have changeAxes :
      (∑ a ∈ (pairs n s terminal).filter (fun p => boxIndex p = k), f a) =
        ∑ a ∈ ((pairs n s terminal).filter (fun p => boxIndex p = k)).image Prod.swap, v a := by
    rw [sum_image Prod.swap_injective.injOn]
    rfl
  rw [changeAxes,fibre_eq height large choices k,sum_filter,sum_product,scoreBox]
  apply sum_congr rfl
  intro p _
  apply sum_congr rfl
  intro d _
  simp only [v,f,Prod.swap]
  rw [Nat.mul_comm d p]

#print axioms remainder_eq_high_add_low
#print axioms high_contribution_eq_boxes

end
end OppermannP2.HeadTailHighMarkRemainder
