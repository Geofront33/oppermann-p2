import OppermannP2.Analytic.HeadTail.HeadTailHighMarkRemainderAudit
import OccupiedSupport
import Batteries.Tactic.OpenPrivate

/-! Transport the same high-mark sieve coefficients to monotone score boxes.
Only positivity of the height is needed for this algebraic part. -/
namespace OppermannP2.PureMarkSupport1230

open Real Finset TentTailCount
open ScoreSievePhysicalAxes ScoreSievePhysicalPackets ScoreSievePhysical ScoreSieveLevels
open ScoreSieveShiftedAssembly ScoreSieveDyadicBudget ScoreSieveWordMasks ScoreSieveFirstLayer
open EulerScoreLaw (charge law)
open LegendreP2.FullScore (Cell)
open HeadTailHighMarkSupport hiding source pairs mem_source pairs_read pairs_iff_pass pairs_iff physical_weight
open HeadTailHighMarkRemainder hiding primeAxis boxes pairs_odd highContribution high_contribution_eq_boxes
open MonotoneHighMarkBoxAudit (scoreBox)
open private prime_decoded
  from OppermannP2.Analytic.HeadTail.HeadTailHighMarkSupportAudit
open scoped Classical

noncomputable section

abbrev source := OccupiedSupport.highSourceAt

def pairs (n s : ℕ) (b : ℝ) (terminal : ℕ → ℤ) : Finset Cell :=
  physicalSupport (source n s b terminal)

def primeAxis (n : ℕ) (b : ℝ) (i : ℕ) : Finset ℕ :=
  (oddAxis i).filter fun p => p ∈ markedPrimes (logReference n) ∧ b*logReference n < log (p:ℝ)

def boxes (n : ℕ) (b : ℝ) (terminal : ℕ → ℤ) : Finset Cell :=
  (pairs n 0 b terminal).image boxIndex

def highContribution (n A B s : ℕ) (b : ℝ) (terminal : ℕ → ℤ) : ℝ :=
  ∑ a ∈ source n s b terminal, OccupiedSupport.payoffAt n A B b terminal a

private theorem source_admissible {n s : ℕ} {b : ℝ} {terminal : ℕ → ℤ}
    (large : 3 ≤ cutoff n) {a : MarkedAxes} (ha : a ∈ source n s b terminal) :
    Admissible (ordinarySet (reference n)) a := by
  change a ∈ (OccupiedSupport.selectedAt n s b terminal).filter _ at ha
  exact admissible_at large (mem_filter.mp ha).1

private theorem pairs_odd {n s : ℕ} {b : ℝ} {terminal : ℕ → ℤ} (large : 3 ≤ cutoff n)
    {k : Cell} (hit : k ∈ pairs n s b terminal) : Odd k.1 ∧ Odd k.2 :=
  physicalSupport_odd (fun _ => source_admissible large) (ordinarySet_odd _) k hit

private theorem mem_source {n s : ℕ} {b : ℝ} {terminal : ℕ → ℤ}
    (height : 0 < logReference n) (bp : 0 ≤ b) {a : MarkedAxes} :
    a ∈ source n s b terminal ↔
      a.1 ∈ markedPrimes (logReference n) ∧ b*logReference n < log (a.1:ℝ) ∧
      a.2.2 = ∅ ∧ pass n s terminal a.1 a.2.1 :=
  OccupiedSupport.mem_high_source_at height bp

theorem pairs_read {n s : ℕ} {b : ℝ} {terminal : ℕ → ℤ} (height : 0 < logReference n) (bp : 0 ≤ b)
    (large : 3 ≤ cutoff n) {d p : ℕ} (hit : (d,p) ∈ pairs n s b terminal) :
    rowOK n d ∧ p ∈ markedPrimes (logReference n) ∧ b*logReference n < log (p:ℝ) ∧
      pass n s terminal p d.primeFactors := by
  obtain ⟨inside,enc⟩ := (mem_physicalSupport (fun _ => source_admissible large)
    (ordinarySet_primes _)).mp hit
  let a := decode (ordinarySet (reference n)) (d,p)
  change a ∈ source n s b terminal at inside
  obtain ⟨mark,high,empty,passes⟩ := (mem_source height bp).mp inside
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

theorem pairs_iff_pass {n s : ℕ} {b : ℝ} {terminal : ℕ → ℤ} (height : 0 < logReference n) (bp : 0 ≤ b)
    (large : 3 ≤ cutoff n) {d p : ℕ} :
    (d,p) ∈ pairs n s b terminal ↔
      rowOK n d ∧ p ∈ markedPrimes (logReference n) ∧ b*logReference n < log (p:ℝ) ∧
        pass n s terminal p d.primeFactors := by
  refine ⟨pairs_read height bp large,?_⟩
  rintro ⟨ok,mark,high,passes⟩
  apply (mem_physicalSupport (fun _ => source_admissible large) (ordinarySet_primes _)).mpr
  rw [prime_decoded mark]
  exact ⟨(mem_source height bp).mpr ⟨mark,high,rfl,passes⟩,
    Prod.ext (Nat.prod_primeFactors_of_squarefree ok.2.1) (by simp [encode,product])⟩

theorem pairs_iff {n s : ℕ} {b : ℝ} {terminal : ℕ → ℤ} (height : 0 < logReference n) (bp : 0 ≤ b)
    (large : 3 ≤ cutoff n)
    (choices : ∀ q ∈ ordinarySet (reference n), ∃ w > 0, (terminal q,w) ∈ law q)
    {d p : ℕ} :
    (d,p) ∈ pairs n s b terminal ↔
      rowOK n d ∧ p ∈ markedPrimes (logReference n) ∧ b*logReference n < log (p:ℝ) ∧
        rank terminal charge true (rowWord d) ≤ marked (logReference n) p-s := by
  rw [pairs_iff_pass height bp large]
  constructor
  · rintro ⟨rowValid,mark,high,passes⟩
    exact ⟨rowValid,mark,high,(pass_iff_rank rowValid mark choices).mp passes⟩
  · rintro ⟨rowValid,mark,high,passes⟩
    exact ⟨rowValid,mark,high,(pass_iff_rank rowValid mark choices).mpr passes⟩

theorem physical_weight {n s : ℕ} {b : ℝ} {terminal : ℕ → ℤ} (height : 0 < logReference n) (bp : 0 ≤ b)
    (large : 3 ≤ cutoff n) {d p : ℕ} (hit : (d,p) ∈ pairs n s b terminal) :
    weightAt (reference n) (HeadTailSelection.selector (reference n) b) (actualKey terminal)
      (decode (ordinarySet (reference n)) (d,p)) =
        -markWeight (logReference n) p * HeadTailHighMarkSupport.sign d := by
  have info := pairs_read height bp large hit
  have touch := ((mem_physicalSupport (fun _ => source_admissible large) (ordinarySet_primes _)).mp hit).1
  have src := (mem_filter.mp touch).1
  rw [weight_at_factorized src,prime_decoded info.2.1]
  have unit := (mem_markedPrimes.mp info.2.1).1.ne_one
  simp [HeadTailHighMarkSupport.sign,markCoefficient,unit,logReference]

theorem pairs_sub_zero {n s : ℕ} {b : ℝ} {terminal : ℕ → ℤ} (height : 0 < logReference n) (bp : 0 ≤ b)
    (large : 3 ≤ cutoff n) : pairs n s b terminal ⊆ pairs n 0 b terminal := by
  intro k hk
  obtain ⟨d,p⟩ := k
  obtain ⟨rowValid,mark,high,passes⟩ := (pairs_iff_pass height bp large).mp hk
  refine (pairs_iff_pass height bp large).mpr ⟨rowValid,mark,high,?_⟩
  unfold HeadTailHighMarkSupport.pass moduliAt capAt at passes ⊢
  have unit := (mem_markedPrimes.mp mark).1.ne_one
  rw [ite_eq_right unit] at passes
  rw [ite_eq_right unit]
  exact accepted_moduli_mono (show marked (logReference n) p - s ≤ marked (logReference n) p - 0 by omega)
    passes

theorem fibre_eq {n s : ℕ} {b : ℝ} {terminal : ℕ → ℤ} (height : 0 < logReference n) (bp : 0 ≤ b)
    (large : 3 ≤ cutoff n)
    (choices : ∀ q ∈ ordinarySet (reference n), ∃ w > 0, (terminal q,w) ∈ law q) (k : Cell) :
    ((pairs n s b terminal).filter fun p => boxIndex p = k).image Prod.swap =
      ((primeAxis n b k.1) ×ˢ (ordinaryAxis n k.2)).filter fun p =>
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
    obtain ⟨rowValid,mark,high,gates⟩ := (pairs_iff height bp large choices).mp valid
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
    have active := (pairs_iff height bp large choices).mpr ⟨rowValid,mark,high,gate⟩
    refine mem_image.mpr ⟨(d,p),mem_filter.mpr ⟨active,?_⟩,rfl⟩
    exact Prod.ext (mem_oddAxis.mp pBox).1 (mem_oddAxis.mp dBox).1

theorem high_contribution_eq_boxes {n A B s : ℕ} {b : ℝ} {terminal : ℕ → ℤ}
    (height : 0 < logReference n) (bp : 0 ≤ b) (large : 3 ≤ cutoff n)
    (choices : ∀ q ∈ ordinarySet (reference n), ∃ w > 0, (terminal q,w) ∈ law q) :
    highContribution n A B s b terminal =
      ∑ k ∈ boxes n b terminal,
        scoreBox (B-A) A (logReference n) (primeAxis n b k.1) (ordinaryAxis n k.2)
          HeadTailHighMarkSupport.sign (rankAt terminal) s := by
  unfold highContribution
  rw [← sum_physicalSupport (source n s b terminal) (fun _ => source_admissible large)
    (ordinarySet_primes _) (OccupiedSupport.payoffAt n A B b terminal)]
  let f (k : Cell) := -markWeight (logReference n) k.2 * HeadTailHighMarkSupport.sign k.1 *
    ScoreSieveOddTent.discrepancy (B-A) A (k.1*k.2)
  have normalize : (∑ k ∈ pairs n s b terminal,
      OccupiedSupport.payoffAt n A B b terminal (decode (ordinarySet (reference n)) k)) = ∑ k ∈ pairs n s b terminal, f k := by
    apply sum_congr rfl
    rintro ⟨d,p⟩ hit
    have enc := ((mem_physicalSupport (fun _ => source_admissible large)
      (ordinarySet_primes _)).mp hit).2
    unfold OccupiedSupport.payoffAt f
    rw [enc,physical_weight height bp large hit]
  change (∑ k ∈ pairs n s b terminal, _) = _
  rw [normalize,← sum_fiberwise_of_maps_to
    (t := boxes n b terminal) (g := boxIndex) (fun _ hm =>
      mem_image_of_mem boxIndex (pairs_sub_zero height bp large hm)) f]
  apply sum_congr rfl
  intro k _
  let v (a : Cell) := f a.swap
  have changeAxes :
      (∑ a ∈ (pairs n s b terminal).filter (fun p => boxIndex p = k), f a) =
        ∑ a ∈ ((pairs n s b terminal).filter (fun p => boxIndex p = k)).image Prod.swap, v a := by
    rw [sum_image Prod.swap_injective.injOn]
    rfl
  rw [changeAxes,fibre_eq height bp large choices k,sum_filter,sum_product,scoreBox]
  apply sum_congr rfl
  intro p _
  apply sum_congr rfl
  intro d _
  simp only [v,f,Prod.swap]
  rw [Nat.mul_comm d p]

#print axioms high_contribution_eq_boxes

end
end OppermannP2.PureMarkSupport1230
