import OppermannP2.Analytic.HeadTail.HeadTailKeyFibreAudit

/-! The local order, cutoff, and rank tests characterize the original
low-mark fibre. Physical order across a seam is only needed up to ties. -/

namespace OppermannP2.HeadTailDecodedSupport

open Real Finset TentTailCount ScoreSieveFirstLayer
open ScoreSieveShiftedAssembly ScoreSievePhysicalAxes ScoreSievePhysical
open ScoreSieveWordMasks HeadTailKeyFibre HeadTailSelection
open ScoreSievePhysicalPackets (key_order_of_prime_order)
open ScoreSievePhysicalFootprint (eulerCharge)
open ScoreSieveScoreGeometry (Pieces)
open ScoreSieveLevels (base marked)
open EulerScoreLaw (law)
open LegendreP2.NestedWeights (accepted)

noncomputable section

def joined (a : MarkedAxes) (headLength : ℕ) : List ℕ :=
  (primeWord a.2.1).take headLength ++ primeWord a.2.2 ++ (primeWord a.2.1).drop headLength

private theorem mem_prime_word {s : Finset ℕ} {q : ℕ} : q ∈ primeWord s ↔ q ∈ s := by
  rw [← List.mem_toFinset, primeWord_toFinset]

private theorem classicalToFinset (xs : List ℕ) :
    @List.toFinset ℕ (Classical.decEq ℕ) xs = xs.toFinset := by
  ext q
  simp only [List.mem_toFinset]

private theorem empty_axis_route {mark cap : ℝ} {a : MarkedAxes} {k : ℕ}
    (empty : primeWord a.2.1 = []) (h : HeadTailPhysical.Route mark cap (decodedPieces a k)) :
    HeadTailPhysical.Route mark cap (decodedPieces a 1) := by
  let middle := primeWord a.2.2
  let pieces (u : List ℕ) (m : ℕ) : Pieces (u.take m ++ middle ++ u.drop m) :=
    ⟨u.take m,middle,u.drop m,rfl⟩
  have move (u : List ℕ) (none : u = []) :
      HeadTailPhysical.Route mark cap (pieces u k) → HeadTailPhysical.Route mark cap (pieces u 1) := by
    subst u
    cases k <;> exact id
  exact move (primeWord a.2.1) empty h

private theorem joined_mem {a : MarkedAxes} {headLength q : ℕ} :
    q ∈ joined a headLength ↔ q ∈ a.2.1 ∪ a.2.2 := by
  have axisMem : q ∈ (primeWord a.2.1).take headLength ∨
      q ∈ (primeWord a.2.1).drop headLength ↔ q ∈ a.2.1 := by
    rw [← List.mem_append, List.take_append_drop, mem_prime_word]
  simp only [joined, List.mem_append, Finset.mem_union, mem_prime_word]
  tauto

private theorem joined_nodup {a : MarkedAxes} {headLength : ℕ}
    (coprime : Disjoint a.2.1 a.2.2) : (joined a headLength).Nodup := by
  let head := (primeWord a.2.1).take headLength
  let tail := (primeWord a.2.1).drop headLength
  let mid := primeWord a.2.2
  have axisNodup : (head ++ tail).Nodup := by
    simp only [head, tail, List.take_append_drop, primeWord, Finset.sort_nodup]
  have col : mid.Nodup := Finset.sort_nodup _ _
  refine List.nodup_append.mpr ⟨List.nodup_append.mpr ⟨(List.nodup_append.mp axisNodup).1, col, ?_⟩,
    (List.nodup_append.mp axisNodup).2.1, ?_⟩
  · intro p hp q hq eq
    subst q
    exact (Finset.disjoint_left.mp coprime) (mem_prime_word.mp (List.mem_of_mem_take hp))
      (mem_prime_word.mp hq)
  · intro p hp q hq eq
    subst q
    rcases List.mem_append.mp hp with h | h
    · exact (List.nodup_append.mp axisNodup).2.2 p h p hq rfl
    · exact (Finset.disjoint_left.mp coprime) (mem_prime_word.mp (List.mem_of_mem_drop hq))
        (mem_prime_word.mp h)

private theorem canonical_mem {X : ℝ} {terminal : ℕ → ℤ} {cap : ℕ} {checked : Bool}
    {d : Finset ℕ} (ordinary : d ⊆ ordinarySet X)
    (passes : accepted (fun l q => l - EulerScoreLaw.charge q) (fun l q => terminal q < l)
      (cap : ℤ) checked (primeWord d)) : d ∈ acceptedModuli X terminal cap checked := by
  let all := primesBelow (exp ((31 / 250 : ℝ) * log X))
  have sub : primeWord d ⊆ all := fun _ h => List.mem_toFinset.mp (ordinary (mem_prime_word.mp h))
  have descending : all.Pairwise (· ≥ ·) := (primesBelow_spec _).descending.imp (fun h => h.le)
  have canonical := List.sublist_of_subperm_of_pairwise
    (List.subperm_of_subset (Finset.sort_nodup d (· ≥ ·)) sub)
    (Finset.pairwise_sort d (· ≥ ·)) descending
  exact mem_image.mpr ⟨primeWord d, mem_filter.mpr
    ⟨List.mem_toFinset.mpr (List.mem_sublists'.mpr canonical), passes⟩, primeWord_toFinset d⟩

/-- For a disjoint decoded pair, the weak seam order is equivalent to
having the original key word. No prime identities need to be recovered. -/
theorem key_word {n : ℕ} {terminal : ℕ → ℤ} {a : MarkedAxes} {headLength : ℕ}
    (choices : ∀ p ∈ ordinarySet (reference n), ∃ w > 0, (terminal p,w) ∈ law p)
    (ordinary : a.2.1 ∪ a.2.2 ⊆ ordinarySet (reference n))
    (coprime : Disjoint a.2.1 a.2.2) :
    let key := actualKey terminal
    (joined a headLength).Pairwise (fun p q => key q ≤ key p) ↔
      (joined a headLength).map key = (primeWord (a.2.1 ∪ a.2.2)).map key := by
  intro key
  have canonicalOrdered : (primeWord (a.2.1 ∪ a.2.2)).Pairwise (fun p q => key q ≤ key p) :=
    key_order_of_prime_order choices (fun _ h => ordinary (mem_prime_word.mp h)) (Finset.pairwise_sort ..)
  constructor
  · intro order
    apply key_word_eq_of_counts (joined_nodup coprime) (Finset.sort_nodup ..) order canonicalOrdered
    intro i
    congr 2
    ext q
    change q ∈ @List.toFinset ℕ (Classical.decEq ℕ) (joined a headLength) ↔
      q ∈ @List.toFinset ℕ (Classical.decEq ℕ) (primeWord (a.2.1 ∪ a.2.2))
    simp only [List.mem_toFinset, joined_mem, mem_prime_word]
  · intro equal
    have mapped : ((primeWord (a.2.1 ∪ a.2.2)).map key).Pairwise (· ≥ ·) :=
      List.pairwise_map.mpr canonicalOrdered
    rw [← equal] at mapped
    exact List.pairwise_map.mp mapped

/-- The local decoder's tests suffice for membership in the exact
original, weighted support. -/
theorem support_of_local {n baseCap : ℕ} {markCap : ℕ → ℕ} {terminal : ℕ → ℤ} {b : ℝ}
    {a : MarkedAxes} {headLength : ℕ}
    (choices : ∀ p ∈ ordinarySet (reference n), ∃ w > 0, (terminal p,w) ∈ law p)
    (mark : a.1 ∈ allMarks (reference n))
    (ordinary : a.2.1 ∪ a.2.2 ⊆ ordinarySet (reference n))
    (coprime : Disjoint a.2.1 a.2.2)
    (lowMark : log (a.1:ℝ) ≤ b*logReference n)
    (order : (joined a headLength).Pairwise (fun p q => actualKey terminal q ≤ actualKey terminal p))
    (route : HeadTailPhysical.Route (log (a.1:ℝ)) (b*logReference n) (decodedPieces a headLength))
    (rank : accepted (fun l q => l - EulerScoreLaw.charge q) (fun l q => terminal q < l)
      (capAt baseCap markCap a.1 : ℤ) (markChecked a.1) (joined a headLength)) :
    a ∈ supportAt (reference n) terminal baseCap markCap (selector (reference n) b) (actualKey terminal) := by
  let d := a.2.1 ∪ a.2.2
  let key := actualKey terminal
  have words := (key_word choices ordinary coprime).mp order
  have agree (p : ℕ) (hp : p ∈ joined a headLength) (q : ℕ) (hq : q ∈ primeWord d)
      (same : key p = key q) : EulerScoreLaw.charge p = EulerScoreLaw.charge q ∧ terminal p = terminal q := by
    have pOrd := ordinary (joined_mem.mp hp)
    have qOrd := ordinary (mem_prime_word.mp hq)
    exact Prod.mk.inj ((actual_key_eq (mem_ordinarySet.mp pOrd).1 (mem_ordinarySet.mp qOrd).1
      (choices p pOrd) (choices q qOrd)).mp same)
  have canonicalPass := (accepted_key_word words agree _ _).mp rank
  refine mem_supportAt.mpr ⟨mark, canonical_mem ordinary canonicalPass, mem_axes.mpr ⟨?_,coprime,?_⟩⟩
  · ext q
    simp only [Finset.mem_union]
  · intro i _
    have chosen := selected_key_word (log (a.1:ℝ)) (b*logReference n) words (fun p hp q hq same => by
      change EulerScoreLaw.delta*(EulerScoreLaw.charge p:ℝ) = EulerScoreLaw.delta*(EulerScoreLaw.charge q:ℝ)
      rw [(agree p hp q hq same).1])
    have localRow : rowWord (log (a.1:ℝ)) (b*logReference n) (joined a headLength) = primeWord a.2.1 := by
      simpa only [joined, decodedPieces, List.take_append_drop] using row_of_route route
    rw [localRow] at chosen
    have bins := bin_count_eq_of_key_word (Finset.sort_nodup ..)
      ((row_sublist ..).nodup (Finset.sort_nodup ..)) chosen i
    change (bin a.2.1 key i).card = (bin (selector (reference n) b a.1 d) key i).card
    simpa only [classicalToFinset, selector, ite_eq_right (not_lt_of_ge lowMark), primeWord,
      Finset.sort_toFinset, logReference, d, key] using bins

structure Local (n s : ℕ) (terminal : ℕ → ℤ) (b : ℝ) (a : MarkedAxes) : Prop where
  mark : a.1 ∈ allMarks (reference n)
  ordinary : a.2.1 ∪ a.2.2 ⊆ ordinarySet (reference n)
  coprime : Disjoint a.2.1 a.2.2
  order : (joined a 1).Pairwise (fun p q => actualKey terminal q ≤ actualKey terminal p)
  route : HeadTailPhysical.Route (log (a.1:ℝ)) (b*logReference n) (decodedPieces a 1)
  passes : accepted (fun l q => l - EulerScoreLaw.charge q) (fun l q => terminal q < l)
    (capAt (base (logReference n)-s) (fun p => marked (logReference n) p-s) a.1 : ℤ)
    (markChecked a.1) (joined a 1)

/-- The physical short axis can always be read by taking one element.
An empty axis gives empty head and tail, including for the all-long route. -/
theorem support_iff_local {n s : ℕ} {terminal : ℕ → ℤ} {b : ℝ} {a : MarkedAxes}
    (xp : 0 < reference n) (height : 1000 ≤ logReference n)
    (choices : ∀ q ∈ ordinarySet (reference n), ∃ w > 0, (terminal q,w) ∈ law q)
    (lowMark : log (a.1:ℝ) ≤ b*logReference n) :
    a ∈ supportAt (reference n) terminal (base (logReference n)-s)
      (fun p => marked (logReference n) p-s) (selector (reference n) b) (actualKey terminal) ↔
    Local n s terminal b a := by
  constructor
  · intro supported
    obtain ⟨hp,hd,ha⟩ := mem_supportAt.mp supported
    have ordinary := acceptedModuli_subset hd
    have coprime := (mem_axes.mp ha).2.1
    have level := levelAt ⟨height, choices⟩ hp
    let xs := primeWord (a.2.1 ∪ a.2.2)
    have inOrd (q : ℕ) (hq : q ∈ xs) : q ∈ ordinarySet (reference n) :=
      ordinary (mem_prime_word.mp hq)
    have cap : capAt (base (logReference n)-s) (fun p => marked (logReference n) p-s) a.1 =
        ScoreSievePhysicalAxes.markCap (reference n) a.1-s := by
      by_cases unit : a.1 = 1 <;> simp [capAt, ScoreSievePhysicalAxes.markCap, unit, logReference]
    have passes := (mem_filter.mp (primeWord_mem hd)).2
    rw [cap] at passes
    obtain ⟨parts, route, _⟩ := HeadTailPhysical.select_euler xp height level.valid level.base_mode
      lowMark (fun q hq => List.mem_toFinset.mp (inOrd q hq)) (fun q hq => choices q (inOrd q hq))
      (Finset.pairwise_sort ..) passes
    have words := HeadTailKeyFibre.joined_word choices supported lowMark parts route
    have stop := HeadTailKeyFibre.decoded_route choices supported lowMark parts route
    have checked := HeadTailKeyFibre.accepted_joined choices supported lowMark parts route
    have headSize : parts.pre.length = 1 ∨ parts.pre ++ parts.suf = [] := by
      cases route with
      | long_only _ h _ t => exact Or.inr (by simp [h,t])
      | split _ chosen =>
        cases chosen with
        | empty _ h t => exact Or.inr (by simp [h,t])
        | head _ h _ _ => exact Or.inl (by simp [h])
        | tail _ _ _ h _ _ _ => exact Or.inl (by simp [h])
    rcases headSize with size | empty
    · simp only [size] at words checked
      rw [size] at stop
      exact ⟨hp,ordinary,coprime,(key_word choices ordinary coprime).mpr words,stop,checked⟩
    · have rowKeys := (HeadTailKeyFibre.words choices supported lowMark parts route).1
      have emptyAxis := List.map_eq_nil_iff.mp (by simpa only [empty,List.map_nil] using rowKeys)
      refine ⟨hp,ordinary,coprime,(key_word choices ordinary coprime).mpr ?_,?_,?_⟩
      · simpa only [joined, emptyAxis, List.take_nil, List.drop_nil] using words
      · exact empty_axis_route emptyAxis stop
      · simpa only [joined, emptyAxis, List.take_nil, List.drop_nil] using checked
  · intro h
    exact support_of_local choices h.mark h.ordinary h.coprime lowMark h.order h.route h.passes

#print axioms key_word
#print axioms support_of_local
#print axioms support_iff_local

end
end OppermannP2.HeadTailDecodedSupport
