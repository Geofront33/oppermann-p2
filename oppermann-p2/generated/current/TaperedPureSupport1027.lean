import TaperedPureSourceGeometry
import PureMarkWeightedBox1077
import Batteries.Tactic.OpenPrivate

/-! The adjusted pure contribution is the actual physical rectangle
with the new monotone cap and the original marked weights. -/

namespace OppermannP2.TaperedPureSupport1027

open Real Finset TentTailCount
open ScoreSievePhysicalAxes ScoreSievePhysicalPackets ScoreSievePhysical ScoreSieveLevels
open ScoreSieveShiftedAssembly ScoreSieveDyadicBudget ScoreSieveWordMasks ScoreSieveFirstLayer
open EulerScoreLaw (charge law)
open LegendreP2.FullScore (Cell)
open HeadTailHighMarkSupport hiding source pairs pass mem_source pairs_read pairs_iff_pass pairs_iff pass_iff_rank
  physical_weight
open HeadTailHighMarkRemainder hiding primeAxis boxes pairs_odd highContribution high_contribution_eq_boxes
open PureMarkWeightedBox1077 (capScoreBox)
open AdaptiveMarkedDepth (capAtSpatial pureSource)
open LegendreP2.NestedWeights (accepted)
open private full_axes from OppermannP2.Analytic.HeadTail.HeadTailHighMarkSupportAudit
open private active_modulus from OppermannP2.Analytic.HeadTail.HeadTailHighMarkSupportAudit
open private prime_decoded
  from OppermannP2.Analytic.HeadTail.HeadTailHighMarkSupportAudit
open scoped Classical

noncomputable section

def source (markCap : ℕ → ℕ) (n s : ℕ) (terminal : ℕ → ℤ) : Finset MarkedAxes :=
  pureSource n s (2/5) markCap terminal

def pairs (markCap : ℕ → ℕ) (n s : ℕ) (terminal : ℕ → ℤ) : Finset Cell :=
  physicalSupport (source markCap n s terminal)

abbrev primeAxis (n : ℕ) (i : ℕ) := PureMarkSupport1230.primeAxis n (2/5) i

def boxes (markCap : ℕ → ℕ) (n : ℕ) (terminal : ℕ → ℤ) : Finset Cell :=
  (pairs markCap n 0 terminal).image boxIndex

def highContribution (markCap : ℕ → ℕ) (n A B s : ℕ) (terminal : ℕ → ℤ) : ℝ :=
  ∑ a ∈ source markCap n s terminal, OccupiedSupport.payoffAt n A B (2/5) terminal a

private theorem source_admissible {markCap : ℕ → ℕ} {n s : ℕ} {terminal : ℕ → ℤ}
    (large : 3 ≤ cutoff n) {a : MarkedAxes} (ha : a ∈ source markCap n s terminal) :
    Admissible (ordinarySet (reference n)) a := by
  exact admissible_at large (mem_filter.mp ha).1

private theorem pairs_odd {markCap : ℕ → ℕ} {n s : ℕ} {terminal : ℕ → ℤ} (large : 3 ≤ cutoff n)
    {k : Cell} (hit : k ∈ pairs markCap n s terminal) : Odd k.1 ∧ Odd k.2 :=
  physicalSupport_odd (fun _ => source_admissible large) (ordinarySet_odd _) k hit

def pass (markCap : ℕ → ℕ) (n s : ℕ) (terminal : ℕ → ℤ) (p : ℕ) (d : Finset ℕ) : Prop :=
  d ∈ acceptedModuli (reference n) terminal (markCap p-s) (markChecked p)

private theorem mem_source {markCap : ℕ → ℕ} {n s : ℕ} {terminal : ℕ → ℤ} {a : MarkedAxes}
    (height : 0 < logReference n) :
    a ∈ source markCap n s terminal ↔
      a.1 ∈ markedPrimes (logReference n) ∧ (2/5:ℝ)*logReference n < log (a.1:ℝ) ∧
      a.2.2 = ∅ ∧ pass markCap n s terminal a.1 a.2.1 := by
  refine ⟨TaperedPureSourceGeometry.source_read height,?_⟩
  rintro ⟨mark,high,empty,passes⟩
  have unit := (mem_markedPrimes.mp mark).1.ne_one
  refine mem_filter.mpr ⟨mem_supportAt.mpr ⟨mem_insert.mpr (Or.inr mark),?_,?_⟩,high⟩
  · unfold moduliAt capAt
    simpa only [ite_eq_right unit,empty,union_empty,pass] using passes
  · unfold rowCounts
    rw [show HeadTailSelection.selector (reference n) (2/5) a.1 (a.2.1 ∪ a.2.2) =
      a.2.1 ∪ a.2.2 from ite_eq_left high, full_axes,empty,union_empty]
    exact Prod.ext rfl empty

private theorem pass_iff_rank {markCap : ℕ → ℕ} {n d p s : ℕ} {terminal : ℕ → ℤ} (rowValid : rowOK n d)
    (hp : p∈markedPrimes (logReference n))
    (choices : ∀ q∈ordinarySet (reference n), ∃ w>0,(terminal q,w)∈law q) :
    pass markCap n s terminal p d.primeFactors ↔ rankAt terminal d ≤ markCap p-s := by
  have ne1 := (mem_markedPrimes.mp hp).1.ne_one
  have scores (q : ℕ) (hq : q ∈ rowWord d) : 0 ≤ charge q ∧ 0 ≤ terminal q := by
    have ord : q∈ordinarySet (reference n) := rowValid.2.2 (by simpa [rowWord] using hq)
    obtain ⟨w,wp,hw⟩ := choices q ord
    have charge0 : 0 ≤ charge q := by unfold charge; positivity
    have lo := EulerScoreLaw.terminal_support (mem_ordinarySet.mp ord).2.1 hw wp
    exact ⟨charge0,by omega⟩
  unfold pass HeadTailHighMarkRemainder.rankAt
  rw [active_modulus rowValid.2.2]
  have checked : markChecked p = true := by simp [markChecked,ne1]
  rw [checked]
  change accepted _ _ _ true (rowWord d) ↔ _
  rw [accepted_iff_rank scores,Int.toNat_natCast]

theorem pairs_read {markCap : ℕ → ℕ} {n s : ℕ} {terminal : ℕ → ℤ} (height : 0 < logReference n)
    (large : 3 ≤ cutoff n) {d p : ℕ} (hit : (d,p) ∈ pairs markCap n s terminal) :
    rowOK n d ∧ p ∈ markedPrimes (logReference n) ∧ (2/5:ℝ)*logReference n < log (p:ℝ) ∧
      pass markCap n s terminal p d.primeFactors := by
  obtain ⟨inside,enc⟩ := (mem_physicalSupport (fun _ => source_admissible large)
    (ordinarySet_primes _)).mp hit
  let a := decode (ordinarySet (reference n)) (d,p)
  change a ∈ source markCap n s terminal at inside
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

theorem pairs_iff_pass {markCap : ℕ → ℕ} {n s : ℕ} {terminal : ℕ → ℤ} (height : 0 < logReference n)
    (large : 3 ≤ cutoff n) {d p : ℕ} :
    (d,p) ∈ pairs markCap n s terminal ↔
      rowOK n d ∧ p ∈ markedPrimes (logReference n) ∧ (2/5:ℝ)*logReference n < log (p:ℝ) ∧
        pass markCap n s terminal p d.primeFactors := by
  refine ⟨pairs_read height large,?_⟩
  rintro ⟨ok,mark,high,passes⟩
  apply (mem_physicalSupport (fun _ => source_admissible large) (ordinarySet_primes _)).mpr
  rw [prime_decoded mark]
  exact ⟨(mem_source height).mpr ⟨mark,high,rfl,passes⟩,
    Prod.ext (Nat.prod_primeFactors_of_squarefree ok.2.1) (by simp [encode,product])⟩

theorem pairs_iff {markCap : ℕ → ℕ} {n s : ℕ} {terminal : ℕ → ℤ} (height : 0 < logReference n)
    (large : 3 ≤ cutoff n)
    (choices : ∀ q ∈ ordinarySet (reference n), ∃ w > 0, (terminal q,w) ∈ law q)
    {d p : ℕ} :
    (d,p) ∈ pairs markCap n s terminal ↔
      rowOK n d ∧ p ∈ markedPrimes (logReference n) ∧ (2/5:ℝ)*logReference n < log (p:ℝ) ∧
        rank terminal charge true (rowWord d) ≤ markCap p-s := by
  rw [pairs_iff_pass height large]
  constructor
  · rintro ⟨rowValid,mark,high,passes⟩
    exact ⟨rowValid,mark,high,(pass_iff_rank rowValid mark choices).mp passes⟩
  · rintro ⟨rowValid,mark,high,passes⟩
    exact ⟨rowValid,mark,high,(pass_iff_rank rowValid mark choices).mpr passes⟩

theorem physical_weight {markCap : ℕ → ℕ} {n s : ℕ} {terminal : ℕ → ℤ} (height : 0 < logReference n)
    (large : 3 ≤ cutoff n) {d p : ℕ} (hit : (d,p) ∈ pairs markCap n s terminal) :
    weightAt (reference n) (HeadTailSelection.selector (reference n) (2/5)) (actualKey terminal)
      (decode (ordinarySet (reference n)) (d,p)) =
        -markWeight (logReference n) p * HeadTailHighMarkSupport.sign d := by
  have info := pairs_read height large hit
  have touch := ((mem_physicalSupport (fun _ => source_admissible large) (ordinarySet_primes _)).mp hit).1
  have src := (mem_filter.mp touch).1
  rw [weight_at_factorized src,prime_decoded info.2.1]
  have unit := (mem_markedPrimes.mp info.2.1).1.ne_one
  simp [HeadTailHighMarkSupport.sign,markCoefficient,unit,logReference]

theorem pairs_sub_zero {markCap : ℕ → ℕ} {n s : ℕ} {terminal : ℕ → ℤ} (height : 0 < logReference n)
    (large : 3 ≤ cutoff n) : pairs markCap n s terminal ⊆ pairs markCap n 0 terminal := by
  intro k hk
  obtain ⟨d,p⟩ := k
  obtain ⟨rowValid,mark,high,passes⟩ := (pairs_iff_pass height large).mp hk
  refine (pairs_iff_pass height large).mpr ⟨rowValid,mark,high,?_⟩
  unfold pass at passes ⊢
  exact accepted_moduli_mono (show markCap p - s ≤ markCap p - 0 by omega)
    passes

theorem fibre_eq {markCap : ℕ → ℕ} {n s : ℕ} {terminal : ℕ → ℤ} (height : 0 < logReference n)
    (large : 3 ≤ cutoff n)
    (choices : ∀ q ∈ ordinarySet (reference n), ∃ w > 0, (terminal q,w) ∈ law q) (k : Cell) :
    ((pairs markCap n s terminal).filter fun p => boxIndex p = k).image Prod.swap =
      ((primeAxis n k.1) ×ˢ (ordinaryAxis n k.2)).filter fun p =>
        rankAt terminal p.2 ≤ markCap p.1-s := by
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

theorem boxes_geometry {spatial : ℝ} {n : ℕ} {terminal : ℕ → ℤ} {h : ℝ} {k : Cell}
    (spatialLower : 0.498 ≤ spatial) (height : 0 < logReference n) (large : 3 ≤ cutoff n)
    (choices : ∀ q∈ordinarySet (reference n), ∃ w>0,(terminal q,w)∈law q)
    (scale : logReference n=h*log 2) (hit : k∈boxes (capAtSpatial spatial (logReference n)) n terminal) :
    (k.1:ℝ)+k.2 ≤ ScoreSieveMarked.grossHeight*h ∧
    4*(k.1:ℝ)+k.2 ≤ (2*ScoreSieveMarked.spatialHeight+2*ScoreSieveMarked.lastHeight)*h ∧
    (2/5:ℝ)*h-1 ≤ k.1 ∧ (k.1:ℝ) ≤ ScoreSieveMarked.lastHeight*h := by
  obtain ⟨⟨d,p⟩,mem,rfl⟩ := mem_image.mp hit
  obtain ⟨inside,enc⟩ := (mem_physicalSupport (fun _ => source_admissible large)
    (ordinarySet_primes _)).mp mem
  let a := decode (ordinarySet (reference n)) (d,p)
  change a∈source (capAtSpatial spatial (logReference n)) n 0 terminal at inside
  obtain ⟨_,_,empty,_⟩ := (mem_source height).mp inside
  have col : a.1 = p := by
    have eq := congrArg Prod.snd enc
    change a.1*product a.2.2=p at eq
    simpa only [empty,product,prod_empty,mul_one] using eq
  have rows : product a.2.1 = d := congrArg Prod.fst enc
  have geometry := TaperedPureSourceGeometry.source_dyadic_bounds spatialLower height scale choices inside
  dsimp only at geometry
  rwa [col,rows] at geometry

theorem high_contribution_eq_boxes {markCap : ℕ → ℕ} {n A B s : ℕ} {terminal : ℕ → ℤ}
    (height : 0 < logReference n) (large : 3 ≤ cutoff n)
    (choices : ∀ q ∈ ordinarySet (reference n), ∃ w > 0, (terminal q,w) ∈ law q) :
    highContribution markCap n A B s terminal =
      ∑ k ∈ boxes markCap n terminal,
        capScoreBox (B-A) A (logReference n) (primeAxis n k.1) (ordinaryAxis n k.2)
          HeadTailHighMarkSupport.sign (rankAt terminal) markCap s := by
  unfold highContribution
  rw [← sum_physicalSupport (source markCap n s terminal) (fun _ => source_admissible large)
    (ordinarySet_primes _) (OccupiedSupport.payoffAt n A B (2/5) terminal)]
  let f (k : Cell) := -markWeight (logReference n) k.2 * HeadTailHighMarkSupport.sign k.1 *
    ScoreSieveOddTent.discrepancy (B-A) A (k.1*k.2)
  have normalize : (∑ k ∈ pairs markCap n s terminal,
      OccupiedSupport.payoffAt n A B (2/5) terminal (decode (ordinarySet (reference n)) k)) = ∑ k ∈ pairs markCap n s terminal, f k := by
    apply sum_congr rfl
    rintro ⟨d,p⟩ hit
    have enc := ((mem_physicalSupport (fun _ => source_admissible large)
      (ordinarySet_primes _)).mp hit).2
    unfold OccupiedSupport.payoffAt f
    rw [enc,physical_weight height large hit]
  change (∑ k ∈ pairs markCap n s terminal, _) = _
  rw [normalize,← sum_fiberwise_of_maps_to
    (t := boxes markCap n terminal) (g := boxIndex) (fun _ hm =>
      mem_image_of_mem boxIndex (pairs_sub_zero height large hm)) f]
  apply sum_congr rfl
  intro k _
  let v (a : Cell) := f a.swap
  have changeAxes :
      (∑ a ∈ (pairs markCap n s terminal).filter (fun p => boxIndex p = k), f a) =
        ∑ a ∈ ((pairs markCap n s terminal).filter (fun p => boxIndex p = k)).image Prod.swap, v a := by
    rw [sum_image Prod.swap_injective.injOn]
    rfl
  rw [changeAxes,fibre_eq height large choices k,sum_filter,sum_product,capScoreBox]
  apply sum_congr rfl
  intro p _
  apply sum_congr rfl
  intro d _
  simp only [v,f,Prod.swap]
  rw [Nat.mul_comm d p]

#print axioms high_contribution_eq_boxes
#print axioms boxes_geometry

end
end OppermannP2.TaperedPureSupport1027
