import OppermannP2.Analytic.HeadTail.HeadTailPhysicalCutsAudit

/-! Marker-only columns use the same head and pivot intervals with
sentinel endpoints. Both seams are strict, so their weight is one. -/

namespace OppermannP2.HeadTailEmptyMiddleCuts

open Finset Real
open TentTailCount (reference logReference cutoff)
open ScoreSievePhysicalAxes ScoreSievePhysicalPackets ScoreSieveWordMasks
open ScoreSieveScoreGeometry (Pieces)
open HeadTailAddresses HeadTailPhysicalCuts HeadTailCoefficient HeadTailLowCuts
open EulerScoreLaw (charge law)
open LegendreP2.NestedWeights (accepted)
open scoped Classical

noncomputable section

private def pieces (short mid : List ℕ) : Pieces (short.take 1 ++ mid ++ short.drop 1) :=
  ⟨short.take 1,mid,short.drop 1,rfl⟩

/-- Exact tail checks on an empty-middle physical column. The upper
sentinel is one above the largest possible ordinary key. -/
theorem empty_column {n s c : ℕ} {terminal : ℕ → ℤ} {b : ℝ}
    (theta : LegendreP2.DyadicPrimeMass.Theta4)
    (xp : 0 < reference n) (height : 1000 ≤ logReference n) (large : 3 ≤ cutoff n)
    (choices : ∀ p ∈ ordinarySet (reference n), ∃ w > 0, (terminal p,w) ∈ law p)
    (colValid : columnOK c) (markPositive : 1 ≤ mark n c)
    (low : log (mark n c:ℝ) ≤ b*logReference n) (midEmpty : columnWord n c = []) :
    ∃ upper < addressLimit n, ∃ lower < addressLimit n,
      ∀ (m head pivot : ℕ) (rest : List ℕ), rowOK n m → rowWord m = head :: pivot :: rest →
        physicalCoefficient n s b terminal m c =
          if (mark n c ∈ allMarks (reference n) ∧
              fits (log (mark n c:ℝ)) (b*logReference n) (columnWord n c)) ∧
            (0 ≤ actualKey terminal head ∧ actualKey terminal head < upper) ∧
            (lower ≤ actualKey terminal pivot ∧ actualKey terminal pivot < keyLimit n+1) ∧
            residualLeft n terminal (suffixMode n c) head (pivot::rest) <
              residualRight n (columnLevel n s c) (columnWord n c)
          then signedAxes n m c else 0 := by
  let key := actualKey terminal
  let mid := columnWord n c
  let cap := b*logReference n
  let markLog := log (mark n c:ℝ)
  let lvl := columnLevel n s c
  let checked := columnMode n c
  have midOrdinary (q : ℕ) (hq : q ∈ mid) : q ∈ ordinarySet (reference n) := (mem_col_word.mp hq).2
  have first (z : ℕ) : (∀ q ∈ mid, key q ≤ z) ↔ 0 ≤ z := by
    simp only [mid,midEmpty,List.not_mem_nil,false_implies,implies_true,Nat.zero_le]
  have last (z : ℕ) (small : z < keyLimit n) :
      (∀ q ∈ mid,z ≤ key q) ↔ z ≤ keyLimit n := by
    exact ⟨fun _ => small.le,fun _ q hq => by simp [mid,midEmpty] at hq⟩
  have middleSorted : mid.Pairwise (fun p q => key q ≤ key p) := by simp [mid,midEmpty]
  obtain ⟨U,UF,L,LF,read⟩ := tail_with_intervals (D:=keyLimit n) (ordinarySet (reference n))
    (ordinarySet_primes _) (ordinary_keys theta height choices) choices checked lvl markLog cap mid
    midOrdinary middleSorted 0 (keyLimit n) first last
  have size := addressLimit_eq height
  refine ⟨U,by omega,L,by omega,?_⟩
  intro m p q rest rowValid word
  let a := decoded n m c
  have rowOrd (z : ℕ) (hz : z ∈ p::q::rest) : z ∈ ordinarySet (reference n) :=
    row_word_prime rowValid (word ▸ hz)
  have rowOrdered : (p::q::rest).Pairwise (fun p q => key q ≤ key p) := by
    rw [←word]
    exact key_order_of_prime_order choices (fun _ => row_word_prime rowValid) (Finset.pairwise_sort ..)
  have wholeOrdered : ([p]++mid++(q::rest)).Pairwise (fun p q => key q ≤ key p) := by
    simpa only [mid,midEmpty,List.append_nil,List.singleton_append] using rowOrdered
  have cmp := read p q rest (rowOrd p (by simp)) (rowOrd q (by simp))
    (fun a ha => rowOrd a (by simp [ha])) rowOrdered
  have rank := residual_exact (level_le_base (s:=s) height markPositive) terminal checked p mid (q::rest)
  change tailTest terminal checked lvl mid p (q::rest) ↔
    residualLeft n terminal (suffixMode n c) p (q::rest) < residualRight n lvl mid at rank
  rw [rank,show actualKey terminal q ≤ keyLimit n ↔ actualKey terminal q < keyLimit n+1 from Nat.lt_succ_iff.symm] at cmp
  have ordinary : a.2.1 ∪ a.2.2 ⊆ ordinarySet (reference n) := by
    intro z hz
    exact (mem_union.mp hz).elim (fun h => rowValid.2.2 h) (fun h => (mem_inter.mp h).2)
  have routeRead : HeadTailPhysical.Route markLog cap (HeadTailKeyFibre.decodedPieces a 1) ↔
      HeadTailPhysical.Route markLog cap (⟨[p],mid,q::rest,rfl⟩ : Pieces ([p]++mid++q::rest)) := by
    change HeadTailPhysical.Route markLog cap (pieces (rowWord m) mid) ↔ _
    rw [word]
    rfl
  have rankRead : accepted (fun l q => l-charge q) (fun l q => terminal q < l) (lvl:ℤ) checked
      (HeadTailDecodedSupport.joined a 1) ↔ accepted (fun l q => l-charge q)
        (fun l q => terminal q < l) (lvl:ℤ) checked ([p]++mid++q::rest) := by
    change accepted _ _ _ _ ((rowWord m).take 1 ++ mid ++ (rowWord m).drop 1) ↔ _
    rw [word]
    rfl
  have checks : Checks n s terminal b a ↔
      mark n c ∈ allMarks (reference n) ∧ HeadTailPhysical.Route markLog cap (HeadTailKeyFibre.decodedPieces a 1) ∧
        accepted (fun l q => l-charge q) (fun l q => terminal q < l) (lvl:ℤ)
          checked (HeadTailDecodedSupport.joined a 1) :=
    ⟨fun h => ⟨h.mark,h.route,h.passes⟩,fun ⟨mark,route,passes⟩ => ⟨mark,ordinary,route,passes⟩⟩
  rw [routeRead,rankRead] at checks
  rw [empty_middle_physical_coefficient xp height large choices rowValid colValid low midEmpty]
  apply if_congr _ rfl rfl
  constructor
  · intro h
    obtain ⟨marked,route,passes⟩ := checks.mp h
    obtain ⟨front,back,fitsMid,rank⟩ := cmp.mp ⟨wholeOrdered,route,passes⟩
    exact ⟨⟨marked,fitsMid⟩,front,back,rank⟩
  · rintro ⟨⟨marked,fitsMid⟩,front,back,rank⟩
    obtain ⟨_,route,passes⟩ := cmp.mpr ⟨front,back,fitsMid,rank⟩
    exact checks.mpr ⟨marked,route,passes⟩

#print axioms empty_column

end
end OppermannP2.HeadTailEmptyMiddleCuts
