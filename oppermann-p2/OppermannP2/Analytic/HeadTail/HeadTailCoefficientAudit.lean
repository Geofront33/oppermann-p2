import OppermannP2.Analytic.HeadTail.HeadTailDecodedSupportAudit
import OppermannP2.Analytic.HeadTail.HeadTailFoldWheelAudit

/-! Exact coefficient readback for the low-mark head-and-tail selector.
The chosen fibre supplies all tie normalizations. -/

namespace OppermannP2.HeadTailCoefficient

open Finset ScoreSieveWordMasks ScoreSieveShiftedAssembly ScoreSievePhysicalAxes
open ScoreSievePhysicalPackets ScoreSievePhysical
open ScoreSieveLevels (base marked)
open EulerScoreLaw (charge law)
open HeadTailDecodedSupport HeadTailFoldTransport HeadTailFoldWheel
open TentTailCount (reference logReference cutoff)
open LegendreP2.NestedWeights (accepted)
open scoped Classical

noncomputable section

abbrev decoded (n m c : ℕ) : MarkedAxes := decode (ordinarySet (reference n)) (m,c)

abbrev choose (n : ℕ) (b : ℝ) : RowSelector := HeadTailSelection.selector (reference n) b

def source (n s : ℕ) (b : ℝ) (terminal : ℕ → ℤ) : Finset MarkedAxes :=
  supportAt (reference n) terminal (base (logReference n)-s)
    (fun p => marked (logReference n) p-s) (choose n b) (actualKey terminal)

def physicalCoefficient (n s : ℕ) (b : ℝ) (terminal : ℕ → ℤ) (m c : ℕ) : ℝ :=
  if (m,c) ∈ physicalSupport (source n s b terminal) then
    weightAt (reference n) (choose n b) (actualKey terminal) (decoded n m c) else 0

/-- The coefficients independent of the joint tests, including the
two factorization signs and the marked or base multiplier. -/
def signedAxes (n m c : ℕ) : ℝ :=
  (-1:ℝ)^m.primeFactors.card *
    (markCoefficient (reference n) (mark n c) *
      (-1:ℝ)^(c.primeFactors ∩ ordinarySet (reference n)).card)

private theorem row_set {n m c : ℕ} : (rowWord m).toFinset = (decoded n m c).2.1 :=
  primeWord_toFinset m.primeFactors

private theorem column_set {n m c : ℕ} : (columnWord n c).toFinset = (decoded n m c).2.2 :=
  primeWord_toFinset (c.primeFactors ∩ ordinarySet (reference n))

private theorem local_order {n s m c : ℕ} {terminal : ℕ → ℤ} {b : ℝ}
    (h : Local n s terminal b (decoded n m c)) :
    ((rowWord m).take 1 ++ columnWord n c ++ (rowWord m).drop 1).Pairwise
      (fun p q => actualKey terminal q ≤ actualKey terminal p) := h.order

private theorem fibre_data {n s : ℕ} {terminal : ℕ → ℤ} {b : ℝ} {a : MarkedAxes}
    (h : a ∈ source n s b terminal) :
    let d := a.2.1 ∪ a.2.2
    let count := rowCounts (choose n b) (actualKey terminal) a.1 d
    a.2.1 ∈ rows d (actualKey terminal) count ∧ d \ a.2.1 = a.2.2 ∧ Disjoint a.2.1 a.2.2 := by
  intro d count
  have supported := (mem_supportAt.mp h).2.2
  have split := (mem_axes.mp supported).2.1
  simp only [axes, mem_image] at supported
  obtain ⟨r,hr,eq⟩ := supported
  have hrEq := congrArg Prod.fst eq
  refine ⟨hrEq ▸ hr,?_,split⟩
  exact union_sdiff_cancel_left split

private theorem weight_eq_signed {n s m c : ℕ} {terminal : ℕ → ℤ} {b : ℝ}
    (h : decoded n m c ∈ source n s b terminal) :
    let a := decoded n m c
    let d := a.2.1 ∪ a.2.2
    let count := rowCounts (choose n b) (actualKey terminal) a.1 d
    weightAt (reference n) (choose n b) (actualKey terminal) a =
      signedAxes n m c * fiberWeight d (actualKey terminal) count := by
  intro a d count
  have split : Disjoint a.2.1 a.2.2 := (fibre_data h).2.2
  have countEq : d.card = a.2.1.card+a.2.2.card := card_union_of_disjoint split
  change markCoefficient (reference n) a.1 * fiberWeight d (actualKey terminal) count *
      (-1:ℝ)^d.card =
      (-1:ℝ)^a.2.1.card * (markCoefficient (reference n) a.1 * (-1:ℝ)^a.2.2.card) *
        fiberWeight d (actualKey terminal) count
  rw [countEq,pow_add]
  ring

private theorem ordinary_axes {n m c p : ℕ} (rowValid : rowOK n m)
    (hp : p ∈ rowWord m ++ columnWord n c) : p ∈ ordinarySet (reference n) :=
  (List.mem_append.mp hp).elim (row_word_prime rowValid) (fun h => (mem_col_word.mp h).2)

/-- The two normalized seam weights on a true tail fibre recover the
exact coefficient used by the original shifted remainder. -/
theorem tail_value {n s m c : ℕ} {terminal : ℕ → ℤ} {b : ℝ}
    (xp : 0 < reference n) (height : 1000 ≤ logReference n)
    (choices : ∀ p ∈ ordinarySet (reference n), ∃ w > 0, (terminal p,w) ∈ law p)
    (rowValid : rowOK n m) (low : Real.log (mark n c:ℝ) ≤ b*logReference n)
    (st : decoded n m c ∈ source n s b terminal)
    (head : (rowWord m).take 1 ≠ []) (mid : columnWord n c ≠ []) (tail : (rowWord m).drop 1 ≠ []) :
    weightAt (reference n) (choose n b) (actualKey terminal) (decoded n m c) =
      signedAxes n m c * (tailOrderWeight n terminal m c).re := by
  have form := (support_iff_local xp height choices low).mp st
  let r := rowWord m
  let front := r.take 1
  let back := r.drop 1
  let middle := columnWord n c
  let a := decoded n m c
  let d := a.2.1 ∪ a.2.2
  let count := rowCounts (choose n b) (actualKey terminal) a.1 d
  have merge : front ++ back = r := List.take_append_drop ..
  have rs : (front++back).toFinset = a.2.1 := by rw [merge,row_set]
  have cs : middle.toFinset = a.2.2 := column_set
  obtain ⟨fibre,complement,split⟩ := fibre_data st
  have inRows : (front++back).toFinset ∈ rows d (actualKey terminal) count := rs ▸ fibre
  have colEq : d \ (front++back).toFinset = middle.toFinset := by rw [rs,cs]; exact complement
  have disjoint : Disjoint (front++back).toFinset middle.toFinset := by rw [rs,cs]; exact split
  have ordinary (p : ℕ) (hp : p ∈ (front++back)++middle) :=
    ordinary_axes rowValid (by simpa only [merge] using hp)
  have primes (p : ℕ) (hp : p ∈ (front++back)++middle) :=
    (mem_ordinarySet.mp (ordinary p hp))
  have gate := mixed_coefficient inRows colEq (local_order form) head mid tail disjoint
    (fun p hp => ⟨(primes p hp).1,(primes p hp).2.1⟩) (fun p hp => choices p (ordinary p hp))
  change _ = (fiberWeight d (actualKey terminal) count:ℂ) at gate
  rw [merge] at gate
  change tailOrderWeight n terminal m c = _ at gate
  rw [gate,Complex.ofReal_re]
  exact weight_eq_signed st

/-- A head-only fibre is the existing one-seam normalization. This
also covers a truly empty middle, with its positive head key. -/
theorem head_value {n s m c : ℕ} {terminal : ℕ → ℤ} {b : ℝ}
    (xp : 0 < reference n) (height : 1000 ≤ logReference n)
    (choices : ∀ p ∈ ordinarySet (reference n), ∃ w > 0, (terminal p,w) ∈ law p)
    (rowValid : rowOK n m) (low : Real.log (mark n c:ℝ) ≤ b*logReference n)
    (st : decoded n m c ∈ source n s b terminal)
    (head : (rowWord m).take 1 ≠ []) (noTail : (rowWord m).drop 1 = []) :
    weightAt (reference n) (choose n b) (actualKey terminal) (decoded n m c) =
      signedAxes n m c * (headOrderWeight n terminal m c).re := by
  have form := (support_iff_local xp height choices low).mp st
  let a := decoded n m c
  let d := a.2.1 ∪ a.2.2
  let count := rowCounts (choose n b) (actualKey terminal) a.1 d
  have merge : (rowWord m).take 1 = rowWord m := by
    simpa only [noTail,List.append_nil] using List.take_append_drop 1 (rowWord m)
  have noEmpty : rowWord m ≠ [] := merge ▸ head
  have rset : (rowWord m).toFinset = a.2.1 := row_set
  have cset : (columnWord n c).toFinset = a.2.2 := column_set
  obtain ⟨fibre,complement,split⟩ := fibre_data st
  have inRows : (rowWord m).toFinset ∈ rows d (actualKey terminal) count := rset ▸ fibre
  have colEq : d \ (rowWord m).toFinset = (columnWord n c).toFinset := by rw [rset,cset]; exact complement
  have disjoint : Disjoint (rowWord m).toFinset (columnWord n c).toFinset := by rw [rset,cset]; exact split
  have order : (rowWord m ++ columnWord n c).Pairwise (fun p q => actualKey terminal q≤actualKey terminal p) := by
    simpa only [merge,noTail,List.append_nil] using local_order form
  have positive := key_bottom_pos noEmpty (fun p hp => (mem_ordinarySet.mp (row_word_prime rowValid hp)).2.1)
    (fun p hp => choices p (row_word_prime rowValid hp))
  have gate := front_coefficient inRows colEq order noEmpty positive disjoint
    (fun p hp => ⟨(mem_ordinarySet.mp (ordinary_axes rowValid hp)).1,
      (mem_ordinarySet.mp (ordinary_axes rowValid hp)).2.1⟩)
    (fun p hp => choices p (ordinary_axes rowValid hp))
  have gate' : headOrderWeight n terminal m c = (fiberWeight d (actualKey terminal) count:ℂ) := by
    simpa only [headOrderWeight,headKey,topKey,merge] using gate
  rw [gate',Complex.ofReal_re]
  exact weight_eq_signed st

/-- An empty column word leaves one split, irrespective of the
short-word route. This is the coefficient used with the upper sentinel. -/
theorem empty_middle_value {n s m c : ℕ} {terminal : ℕ → ℤ} {b : ℝ}
    (st : decoded n m c ∈ source n s b terminal) (empty : columnWord n c = []) :
    weightAt (reference n) (choose n b) (actualKey terminal) (decoded n m c) = signedAxes n m c := by
  let a := decoded n m c
  let d := a.2.1 ∪ a.2.2
  let count := rowCounts (choose n b) (actualKey terminal) a.1 d
  have emptyAxis : a.2.2 = ∅ := by rw [←column_set (n:=n) (m:=m) (c:=c),empty,List.toFinset_nil]
  have same : d = a.2.1 := by
    change a.2.1 ∪ a.2.2 = a.2.1
    rw [emptyAxis,union_empty]
  have fibre : d ∈ rows d (actualKey terminal) count := by
    have init := (fibre_data st).1
    change a.2.1 ∈ rows d (actualKey terminal) count at init
    rw [same] at init ⊢
    exact init
  rw [weight_eq_signed st]
  change signedAxes n m c * fiberWeight d (actualKey terminal) count = _
  rw [fiberWeight_row_only fibre,mul_one]

/-- The route and shifted sieve tests before the seam weights and
coprimality indicator are inserted. -/
structure Checks (n s : ℕ) (terminal : ℕ → ℤ) (b : ℝ) (a : MarkedAxes) : Prop where
  mark : a.1 ∈ allMarks (reference n)
  ordinary : a.2.1 ∪ a.2.2 ⊆ ordinarySet (reference n)
  route : HeadTailPhysical.Route (Real.log (a.1:ℝ)) (b*logReference n) (HeadTailKeyFibre.decodedPieces a 1)
  passes : accepted (fun l q => l - charge q) (fun l q => terminal q < l)
    (capAt (base (logReference n)-s) (fun p => marked (logReference n) p-s) a.1 : ℤ)
    (markChecked a.1) (joined a 1)

private theorem local_checks {n s : ℕ} {terminal : ℕ → ℤ} {b : ℝ} {a : MarkedAxes}
    (h : Local n s terminal b a) : Checks n s terminal b a :=
  ⟨h.mark,h.ordinary,h.route,h.passes⟩

private theorem local_of_checks {n s m c : ℕ} {terminal : ℕ → ℤ} {b : ℝ}
    (rowValid : rowOK n m) (colValid : columnOK c)
    (checks : Checks n s terminal b (decoded n m c)) (coprime : m.Coprime c)
    (order : (joined (decoded n m c) 1).Pairwise (fun p q => actualKey terminal q ≤ actualKey terminal p)) :
    Local n s terminal b (decoded n m c) :=
  ⟨checks.mark,checks.ordinary,
    (PrefixPacket.decoded_disjoint_iff rowValid colValid.1).mpr coprime,
    order,checks.route,checks.passes⟩

private theorem physical_support_iff {n s m c : ℕ} {terminal : ℕ → ℤ} {b : ℝ}
    (xp : 0 < reference n) (height : 1000 ≤ logReference n) (large : 3 ≤ cutoff n)
    (choices : ∀ p ∈ ordinarySet (reference n), ∃ w > 0, (terminal p,w) ∈ law p)
    (rowValid : rowOK n m) (colValid : columnOK c)
    (low : Real.log (mark n c:ℝ) ≤ b*logReference n) :
    (m,c) ∈ physicalSupport (source n s b terminal) ↔ Local n s terminal b (decoded n m c) := by
  have admit (a : MarkedAxes) (h : a ∈ source n s b terminal) :
      Admissible (ordinarySet (reference n)) a := admissible_at large h
  rw [mem_physicalSupport admit (ordinarySet_primes _)]
  change (decoded n m c ∈ source n s b terminal ∧ encode (decoded n m c) = (m,c)) ↔ _
  have enc := (PrefixPhysical.encode_decode_iff_squarefree (ordinarySet (reference n)) (m,c)).mpr
    ⟨rowValid.2.1,colValid.2⟩
  rw [and_iff_left enc]
  exact support_iff_local xp height choices low

private theorem sorted_rows {n m : ℕ} {terminal : ℕ → ℤ} (rowValid : rowOK n m)
    (choices : ∀ p ∈ ordinarySet (reference n), ∃ w > 0, (terminal p,w) ∈ law p) :
    (rowWord m).Pairwise (fun p q => actualKey terminal q ≤ actualKey terminal p) :=
  key_order_of_prime_order choices (fun _ => row_word_prime rowValid) (pairwise_sort _ _)

private theorem sorted_columns {n c : ℕ} {terminal : ℕ → ℤ}
    (choices : ∀ p ∈ ordinarySet (reference n), ∃ w > 0, (terminal p,w) ∈ law p) :
    (columnWord n c).Pairwise (fun p q => actualKey terminal q ≤ actualKey terminal p) :=
  key_order_of_prime_order choices (fun _ h => (mem_col_word.mp h).2) (pairwise_sort _ _)

private theorem tail_order_zero {n m c : ℕ} {terminal : ℕ → ℤ} (rowValid : rowOK n m)
    (choices : ∀ p ∈ ordinarySet (reference n), ∃ w > 0, (terminal p,w) ∈ law p)
    (head : (rowWord m).take 1 ≠ []) (mid : columnWord n c ≠ []) (tail : (rowWord m).drop 1 ≠ [])
    (bad : ¬ (joined (decoded n m c) 1).Pairwise (fun p q => actualKey terminal q ≤ actualKey terminal p)) :
    tailOrderWeight n terminal m c = 0 := by
  have rs := sorted_rows rowValid choices
  have ms := sorted_columns (c:=c) choices
  unfold tailOrderWeight
  dsimp only
  rw [twoSeamWeight_eq,ite_eq_right]
  intro weak
  apply bad
  exact (mixed_order head mid tail (rs.sublist (List.take_sublist ..))
    ms (rs.sublist (List.drop_sublist ..))).mpr weak

private theorem head_order_zero {n m c : ℕ} {terminal : ℕ → ℤ} (rowValid : rowOK n m)
    (choices : ∀ p ∈ ordinarySet (reference n), ∃ w > 0, (terminal p,w) ∈ law p)
    (head : (rowWord m).take 1 ≠ []) (noTail : (rowWord m).drop 1 = [])
    (bad : ¬ (joined (decoded n m c) 1).Pairwise (fun p q => actualKey terminal q ≤ actualKey terminal p)) :
    headOrderWeight n terminal m c = 0 := by
  have rs := sorted_rows rowValid choices
  have ms := sorted_columns (c:=c) choices
  unfold headOrderWeight
  dsimp only
  rw [seamWeight_eq,ite_eq_right]
  intro weak
  apply bad
  have pass := (front_order head (rs.sublist (List.take_sublist ..)) ms).mpr weak
  change ((rowWord m).take 1 ++ columnWord n c ++ (rowWord m).drop 1).Pairwise _
  simpa only [noTail,List.append_nil] using pass

/-- Off the decoded fibre, either the local checks fail or the seam
weight vanishes. This identity is ready for the finite Möbius expansion. -/
theorem tail_physical_coefficient {n s m c : ℕ} {terminal : ℕ → ℤ} {b : ℝ}
    (xp : 0 < reference n) (height : 1000 ≤ logReference n) (large : 3 ≤ cutoff n)
    (choices : ∀ p ∈ ordinarySet (reference n), ∃ w > 0, (terminal p,w) ∈ law p)
    (rowValid : rowOK n m) (colValid : columnOK c)
    (low : Real.log (mark n c:ℝ) ≤ b*logReference n)
    (head : (rowWord m).take 1 ≠ []) (mid : columnWord n c ≠ []) (tail : (rowWord m).drop 1 ≠ []) :
    physicalCoefficient n s b terminal m c =
      if m.Coprime c ∧ Checks n s terminal b (decoded n m c) then
        signedAxes n m c * (tailOrderWeight n terminal m c).re else 0 := by
  unfold physicalCoefficient
  simp only [physical_support_iff xp height large choices rowValid colValid low]
  by_cases active : Local n s terminal b (decoded n m c)
  · have pass : m.Coprime c ∧ Checks n s terminal b (decoded n m c) :=
      ⟨(PrefixPacket.decoded_disjoint_iff rowValid colValid.1).mp active.coprime,
      local_checks active⟩
    rw [ite_eq_left active,ite_eq_left pass]
    exact tail_value xp height choices rowValid low
      ((support_iff_local xp height choices low).mpr active) head mid tail
  · rw [ite_eq_right active]
    by_cases pass : m.Coprime c ∧ Checks n s terminal b (decoded n m c)
    · have bad := fun order => active (local_of_checks rowValid colValid pass.2 pass.1 order)
      rw [ite_eq_left pass,tail_order_zero rowValid choices head mid tail bad,Complex.zero_re,mul_zero]
    · rw [ite_eq_right pass]

theorem head_physical_coefficient {n s m c : ℕ} {terminal : ℕ → ℤ} {b : ℝ}
    (xp : 0 < reference n) (height : 1000 ≤ logReference n) (large : 3 ≤ cutoff n)
    (choices : ∀ p ∈ ordinarySet (reference n), ∃ w > 0, (terminal p,w) ∈ law p)
    (rowValid : rowOK n m) (colValid : columnOK c)
    (low : Real.log (mark n c:ℝ) ≤ b*logReference n)
    (head : (rowWord m).take 1 ≠ []) (noTail : (rowWord m).drop 1 = []) :
    physicalCoefficient n s b terminal m c =
      if m.Coprime c ∧ Checks n s terminal b (decoded n m c) then
        signedAxes n m c * (headOrderWeight n terminal m c).re else 0 := by
  unfold physicalCoefficient
  simp only [physical_support_iff xp height large choices rowValid colValid low]
  by_cases active : Local n s terminal b (decoded n m c)
  · have pass : m.Coprime c ∧ Checks n s terminal b (decoded n m c) :=
      ⟨(PrefixPacket.decoded_disjoint_iff rowValid colValid.1).mp active.coprime,
      local_checks active⟩
    rw [ite_eq_left active,ite_eq_left pass]
    exact head_value xp height choices rowValid low
      ((support_iff_local xp height choices low).mpr active) head noTail
  · rw [ite_eq_right active]
    by_cases pass : m.Coprime c ∧ Checks n s terminal b (decoded n m c)
    · have bad := fun order => active (local_of_checks rowValid colValid pass.2 pass.1 order)
      rw [ite_eq_left pass,head_order_zero rowValid choices head noTail bad,Complex.zero_re,mul_zero]
    · rw [ite_eq_right pass]

/-- An empty ordinary middle needs neither a seam weight nor a
coprimality gate. The actual pair coefficient is wholly local. -/
theorem empty_middle_physical_coefficient {n s m c : ℕ} {terminal : ℕ → ℤ} {b : ℝ}
    (xp : 0 < reference n) (height : 1000 ≤ logReference n) (large : 3 ≤ cutoff n)
    (choices : ∀ p ∈ ordinarySet (reference n), ∃ w > 0, (terminal p,w) ∈ law p)
    (rowValid : rowOK n m) (colValid : columnOK c)
    (low : Real.log (mark n c:ℝ) ≤ b*logReference n) (empty : columnWord n c = []) :
    physicalCoefficient n s b terminal m c =
      if Checks n s terminal b (decoded n m c) then signedAxes n m c else 0 := by
  have noFactors : (decoded n m c).2.2 = ∅ := by
    rw [← column_set,empty,List.toFinset_nil]
  have cop : m.Coprime c := (PrefixPacket.decoded_disjoint_iff rowValid colValid.1).mp
    (by rw [noFactors]; exact disjoint_empty_right _)
  have order :
      (joined (decoded n m c) 1).Pairwise (fun p q => actualKey terminal q ≤ actualKey terminal p) := by
    change ((rowWord m).take 1 ++ columnWord n c ++ (rowWord m).drop 1).Pairwise _
    rw [empty,List.append_nil,List.take_append_drop]
    exact sorted_rows rowValid choices
  unfold physicalCoefficient
  simp only [physical_support_iff xp height large choices rowValid colValid low]
  have eq : Local n s terminal b (decoded n m c) ↔ Checks n s terminal b (decoded n m c) :=
    ⟨local_checks,fun checks => local_of_checks rowValid colValid checks cop order⟩
  simp only [eq]
  by_cases tests : Checks n s terminal b (decoded n m c)
  · have supported := (support_iff_local xp height choices low).mpr (eq.mpr tests)
    simp only [ite_eq_left tests]
    exact empty_middle_value supported empty
  · simp only [ite_eq_right tests]

#print axioms tail_physical_coefficient
#print axioms head_physical_coefficient
#print axioms empty_middle_physical_coefficient

#print axioms tail_value
#print axioms head_value
#print axioms empty_middle_value

end
end OppermannP2.HeadTailCoefficient
