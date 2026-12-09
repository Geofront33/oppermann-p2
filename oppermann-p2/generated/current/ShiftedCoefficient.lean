import OccupiedBoxGeometry
import OppermannP2.Analytic.HeadTail.HeadTailCoefficientAudit
import Batteries.Tactic.OpenPrivate

/-! Exact original shifted packet coefficients below the old height.
The local decoder and tie-normalization are independent of the ray. -/
namespace OppermannP2.ShiftedCoefficient

open Real Finset ScoreSieveWordMasks ScoreSieveShiftedAssembly ScoreSievePhysicalAxes
open ScoreSievePhysicalPackets ScoreSievePhysical
open EulerScoreLaw (law)
open HeadTailDecodedSupport (Local support_of_local joined)
open HeadTailFoldTransport HeadTailFoldWheel
open HeadTailCoefficient (decoded choose source physicalCoefficient signedAxes Checks empty_middle_value)
open TentTailCount (reference logReference cutoff)
open private row_set column_set local_order fibre_data weight_eq_signed ordinary_axes local_checks
  local_of_checks sorted_rows tail_order_zero head_order_zero
  from OppermannP2.Analytic.HeadTail.HeadTailCoefficientAudit

open scoped Classical
noncomputable section

/-- Decode the exact remainder for any admissible low-mark boundary. -/
theorem support_iff_local_at {n s : ℕ} {terminal : ℕ → ℤ} {a : MarkedAxes} {b : ℝ}
    (height : 1 ≤ logReference n) (bhi : b ≤ 0.467)
    (choices : ∀ p ∈ ordinarySet (reference n), ∃ w > 0, (terminal p,w) ∈ law p)
    (low : log (a.1:ℝ) ≤ b*logReference n) :
    a ∈ source n s b terminal ↔ Local n s terminal b a := by
  constructor
  · intro inside
    have hit : a ∈ OccupiedSupport.sourceAt n s b terminal :=
      mem_filter.mpr ⟨inside,not_lt.mpr low⟩
    exact (OccupiedBoxGeometry.source_geometry_at height bhi choices hit).1
  · intro h
    exact support_of_local choices h.mark h.ordinary h.coprime low h.order h.route h.passes

/-- The two normalized seam weights on a true tail fibre recover the
exact coefficient used by the original shifted remainder. -/
private theorem tail_value_of_local {n s m c : ℕ} {terminal : ℕ → ℤ} {b : ℝ}
    (choices : ∀ p ∈ ordinarySet (reference n), ∃ w > 0, (terminal p,w) ∈ law p)
    (rowValid : rowOK n m) (form : Local n s terminal b (decoded n m c))
    (st : decoded n m c ∈ source n s b terminal)
    (head : (rowWord m).take 1 ≠ []) (mid : columnWord n c ≠ []) (tail : (rowWord m).drop 1 ≠ []) :
    weightAt (reference n) (choose n b) (actualKey terminal) (decoded n m c) =
      signedAxes n m c * (tailOrderWeight n terminal m c).re := by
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
private theorem head_value_of_local {n s m c : ℕ} {terminal : ℕ → ℤ} {b : ℝ}
    (choices : ∀ p ∈ ordinarySet (reference n), ∃ w > 0, (terminal p,w) ∈ law p)
    (rowValid : rowOK n m) (form : Local n s terminal b (decoded n m c))
    (st : decoded n m c ∈ source n s b terminal)
    (head : (rowWord m).take 1 ≠ []) (noTail : (rowWord m).drop 1 = []) :
    weightAt (reference n) (choose n b) (actualKey terminal) (decoded n m c) =
      signedAxes n m c * (headOrderWeight n terminal m c).re := by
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

private theorem physical_support_iff_at {n s m c : ℕ} {terminal : ℕ → ℤ} {b : ℝ}
    (height : 1 ≤ logReference n) (bhi : b ≤ 0.467) (large : 3 ≤ cutoff n)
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
  exact support_iff_local_at height bhi choices low

/-- Off the decoded fibre, either the local checks fail or the seam
weight vanishes. This identity is ready for the finite Möbius expansion. -/
theorem tail_physical_coefficient_at {n s m c : ℕ} {terminal : ℕ → ℤ} {b : ℝ}
    (height : 1 ≤ logReference n) (bhi : b ≤ 0.467) (large : 3 ≤ cutoff n)
    (choices : ∀ p ∈ ordinarySet (reference n), ∃ w > 0, (terminal p,w) ∈ law p)
    (rowValid : rowOK n m) (colValid : columnOK c)
    (low : Real.log (mark n c:ℝ) ≤ b*logReference n)
    (head : (rowWord m).take 1 ≠ []) (mid : columnWord n c ≠ []) (tail : (rowWord m).drop 1 ≠ []) :
    physicalCoefficient n s b terminal m c =
      if m.Coprime c ∧ Checks n s terminal b (decoded n m c) then
        signedAxes n m c * (tailOrderWeight n terminal m c).re else 0 := by
  unfold physicalCoefficient
  simp only [physical_support_iff_at height bhi large choices rowValid colValid low]
  by_cases active : Local n s terminal b (decoded n m c)
  · have pass : m.Coprime c ∧ Checks n s terminal b (decoded n m c) :=
      ⟨(PrefixPacket.decoded_disjoint_iff rowValid colValid.1).mp active.coprime,
      local_checks active⟩
    rw [ite_eq_left active,ite_eq_left pass]
    exact tail_value_of_local choices rowValid active
      ((support_iff_local_at height bhi choices low).mpr active) head mid tail
  · rw [ite_eq_right active]
    by_cases pass : m.Coprime c ∧ Checks n s terminal b (decoded n m c)
    · have bad := fun order => active (local_of_checks rowValid colValid pass.2 pass.1 order)
      rw [ite_eq_left pass,tail_order_zero rowValid choices head mid tail bad,Complex.zero_re,mul_zero]
    · rw [ite_eq_right pass]

theorem head_physical_coefficient_at {n s m c : ℕ} {terminal : ℕ → ℤ} {b : ℝ}
    (height : 1 ≤ logReference n) (bhi : b ≤ 0.467) (large : 3 ≤ cutoff n)
    (choices : ∀ p ∈ ordinarySet (reference n), ∃ w > 0, (terminal p,w) ∈ law p)
    (rowValid : rowOK n m) (colValid : columnOK c)
    (low : Real.log (mark n c:ℝ) ≤ b*logReference n)
    (head : (rowWord m).take 1 ≠ []) (noTail : (rowWord m).drop 1 = []) :
    physicalCoefficient n s b terminal m c =
      if m.Coprime c ∧ Checks n s terminal b (decoded n m c) then
        signedAxes n m c * (headOrderWeight n terminal m c).re else 0 := by
  unfold physicalCoefficient
  simp only [physical_support_iff_at height bhi large choices rowValid colValid low]
  by_cases active : Local n s terminal b (decoded n m c)
  · have pass : m.Coprime c ∧ Checks n s terminal b (decoded n m c) :=
      ⟨(PrefixPacket.decoded_disjoint_iff rowValid colValid.1).mp active.coprime,
      local_checks active⟩
    rw [ite_eq_left active,ite_eq_left pass]
    exact head_value_of_local choices rowValid active
      ((support_iff_local_at height bhi choices low).mpr active) head noTail
  · rw [ite_eq_right active]
    by_cases pass : m.Coprime c ∧ Checks n s terminal b (decoded n m c)
    · have bad := fun order => active (local_of_checks rowValid colValid pass.2 pass.1 order)
      rw [ite_eq_left pass,head_order_zero rowValid choices head noTail bad,Complex.zero_re,mul_zero]
    · rw [ite_eq_right pass]

/-- An empty ordinary middle needs neither a seam weight nor a
coprimality gate. The actual pair coefficient is wholly local. -/
theorem empty_middle_physical_coefficient_at {n s m c : ℕ} {terminal : ℕ → ℤ} {b : ℝ}
    (height : 1 ≤ logReference n) (bhi : b ≤ 0.467) (large : 3 ≤ cutoff n)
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
  simp only [physical_support_iff_at height bhi large choices rowValid colValid low]
  have eq : Local n s terminal b (decoded n m c) ↔ Checks n s terminal b (decoded n m c) :=
    ⟨local_checks,fun checks => local_of_checks rowValid colValid checks cop order⟩
  simp only [eq]
  by_cases tests : Checks n s terminal b (decoded n m c)
  · have supported := (support_iff_local_at height bhi choices low).mpr (eq.mpr tests)
    simp only [ite_eq_left tests]
    exact empty_middle_value supported empty
  · simp only [ite_eq_right tests]

theorem support_iff_local {n s : ℕ} {terminal : ℕ → ℤ} {a : MarkedAxes}
    (height : 1 ≤ logReference n)
    (choices : ∀ p ∈ ordinarySet (reference n), ∃ w > 0, (terminal p,w) ∈ law p)
    (low : log (a.1:ℝ) ≤ 0.4459*logReference n) :
    a ∈ source n s 0.4459 terminal ↔ Local n s terminal 0.4459 a :=
  support_iff_local_at height (b:=0.4459) (by norm_num) choices low

theorem tail_physical_coefficient {n s m c : ℕ} {terminal : ℕ → ℤ}
    (height : 1 ≤ logReference n) (large : 3 ≤ cutoff n)
    (choices : ∀ p ∈ ordinarySet (reference n), ∃ w > 0, (terminal p,w) ∈ law p)
    (rowValid : rowOK n m) (colValid : columnOK c)
    (low : Real.log (mark n c:ℝ) ≤ 0.4459*logReference n)
    (head : (rowWord m).take 1 ≠ []) (mid : columnWord n c ≠ []) (tail : (rowWord m).drop 1 ≠ []) :
    physicalCoefficient n s 0.4459 terminal m c =
      if m.Coprime c ∧ Checks n s terminal 0.4459 (decoded n m c) then
        signedAxes n m c * (tailOrderWeight n terminal m c).re else 0 :=
  tail_physical_coefficient_at height (b:=0.4459) (by norm_num) large choices rowValid colValid low head mid tail

theorem head_physical_coefficient {n s m c : ℕ} {terminal : ℕ → ℤ}
    (height : 1 ≤ logReference n) (large : 3 ≤ cutoff n)
    (choices : ∀ p ∈ ordinarySet (reference n), ∃ w > 0, (terminal p,w) ∈ law p)
    (rowValid : rowOK n m) (colValid : columnOK c)
    (low : Real.log (mark n c:ℝ) ≤ 0.4459*logReference n)
    (head : (rowWord m).take 1 ≠ []) (noTail : (rowWord m).drop 1 = []) :
    physicalCoefficient n s 0.4459 terminal m c =
      if m.Coprime c ∧ Checks n s terminal 0.4459 (decoded n m c) then
        signedAxes n m c * (headOrderWeight n terminal m c).re else 0 :=
  head_physical_coefficient_at height (b:=0.4459) (by norm_num) large choices rowValid colValid low head noTail

theorem empty_middle_physical_coefficient {n s m c : ℕ} {terminal : ℕ → ℤ}
    (height : 1 ≤ logReference n) (large : 3 ≤ cutoff n)
    (choices : ∀ p ∈ ordinarySet (reference n), ∃ w > 0, (terminal p,w) ∈ law p)
    (rowValid : rowOK n m) (colValid : columnOK c)
    (low : Real.log (mark n c:ℝ) ≤ 0.4459*logReference n) (empty : columnWord n c = []) :
    physicalCoefficient n s 0.4459 terminal m c =
      if Checks n s terminal 0.4459 (decoded n m c) then signedAxes n m c else 0 :=
  empty_middle_physical_coefficient_at height (b:=0.4459) (by norm_num) large choices rowValid colValid low empty

#print axioms tail_physical_coefficient_at
#print axioms head_physical_coefficient_at
#print axioms empty_middle_physical_coefficient_at

end
end OppermannP2.ShiftedCoefficient
