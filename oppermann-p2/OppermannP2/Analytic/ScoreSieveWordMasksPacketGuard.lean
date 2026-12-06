import OppermannP2.Analytic.ScoreSievePhysicalPackets

/-! Active packets expose the eligible keys for the Möbius fold. -/

namespace OppermannP2.ScoreSievePhysicalPackets

open Finset Real LegendreP2 TentTailCount ScoreSievePhysicalAxes ScoreSievePhysical
open ScoreSieveWordMasks ScoreSieveCoprime
open ScoreSieveScoreGeometry
open ScoreSievePhysicalFootprint (eulerCharge)
open ScoreSieveLevels
open LegendreP2.NestedWeights (accepted)
open EulerScoreLaw (charge law)
open scoped Classical BigOperators

noncomputable section

theorem mem_row_word {m p : ℕ} : p ∈ rowWord m ↔ p ∈ m.primeFactors := by simp [rowWord]

theorem mem_col_word {n c p : ℕ} :
    p ∈ columnWord n c ↔ p ∈ c.primeFactors ∧ p ∈ ordinarySet (reference n) := by simp [columnWord]

theorem row_word_prime {n m : ℕ} (ok : rowOK n m) {p : ℕ} (hp : p ∈ rowWord m) :
    p ∈ ordinarySet (reference n) := ok.2.2 (mem_row_word.mp hp)

theorem key_order_of_prime_order {n : ℕ} {terminal : ℕ → ℤ}
    (supported : ∀ p ∈ ordinarySet (reference n), ∃ w>0, (terminal p,w) ∈ law p)
    {xs : List ℕ} (ordinary : ∀ p ∈ xs, p ∈ ordinarySet (reference n))
    (desc : xs.Pairwise (· ≥ ·)) : xs.Pairwise fun p q => actualKey terminal q≤actualKey terminal p := by
  apply desc.imp_of_mem
  intro p q hp hq pq
  rcases pq.lt_or_eq with lt | eq
  · exact actual_key_order (mem_ordinarySet.mp (ordinary q hq)).1 lt
      (supported q (ordinary q hq)) (supported p (ordinary p hp))
  · simp [eq]

private theorem common_of_shared_code {n m c : ℕ} {terminal : ℕ → ℤ} (ok : rowOK n m) (posC : 0<c)
    (supported : ∀ p ∈ ordinarySet (reference n), ∃ w>0, (terminal p,w) ∈ law p)
    (eligible : ∀ i, Shared (actualKey terminal) (rowWord m) (columnWord n c) i → CodeEligible terminal i) :
    CommonKeys terminal m c := by
  intro p prime pm pc
  have inRow := mem_row_word.mpr (prime.mem_primeFactors pm ok.1.ne')
  have ord := row_word_prime ok inRow
  have inCol := mem_col_word.mpr ⟨prime.mem_primeFactors pc posC.ne',ord⟩
  have large := (mem_ordinarySet.mp ord).2.1
  exact ⟨large,(code_eligible_iff prime large (supported p ord)).mp
    (eligible _ ⟨⟨p,inRow,rfl⟩,⟨p,inCol,rfl⟩⟩)⟩

private theorem key_lt_of_ordinary {n p : ℕ} {terminal : ℕ → ℤ} (theta : DyadicPrimeMass.Theta4)
    (height : 1000≤logReference n)
    (supported : ∀ q ∈ ordinarySet (reference n), ∃ w>0, (terminal q,w) ∈ law q)
    (mem : p ∈ ordinarySet (reference n)) : actualKey terminal p < addrSize n :=
  actual_key_lt theta height (fun q hq => supported q (List.mem_toFinset.mpr hq)) mem

theorem front_gate_unclipped {n m c : ℕ} {terminal : ℕ → ℤ} (theta : DyadicPrimeMass.Theta4)
    (height : 1000≤logReference n) (ok : rowOK n m)
    (supported : ∀ p ∈ ordinarySet (reference n), ∃ w>0, (terminal p,w) ∈ law p) :
    let key := actualKey terminal
    let s := rowWord m
    let t := columnWord n c
    frontGate n terminal m c = seamWeight (top key t) (bot key s)
      (guardedTie terminal s t (bot key s) (top key t)) := by
  dsimp only [frontGate,guardedTie,binArg,binRank]
  rw [clipped_top_eq (fun p hp => key_lt_of_ordinary theta height supported (mem_col_word.mp hp).2),
    clipped_bot_eq (fun p hp => key_lt_of_ordinary theta height supported (row_word_prime ok hp))]

theorem mixed_gate_unclipped {n m c : ℕ} {terminal : ℕ → ℤ} (two : Bool) (theta : DyadicPrimeMass.Theta4)
    (height : 1000≤logReference n) (ok : rowOK n m)
    (supported : ∀ p ∈ ordinarySet (reference n), ∃ w>0, (terminal p,w) ∈ law p) :
    let key := actualKey terminal
    let r := rowWord m
    let s := prefixWord two m
    let h := suffixWord two m
    let t := columnWord n c
    mixedGate n terminal two m c = twoSeamWeight (top key t) (bot key s) (top key h) (bot key t)
      (guardedTie terminal r t (bot key s) (top key t))
      (guardedTie terminal r t (top key h) (bot key t))
      (guardedJoint terminal r t (bot key s) (top key h) (top key t) (bot key t)) := by
  have sBound : ∀ p ∈ prefixWord two m, actualKey terminal p < addrSize n := fun p hp =>
    key_lt_of_ordinary theta height supported (row_word_prime ok (List.mem_of_mem_take hp))
  have hBound : ∀ p ∈ suffixWord two m, actualKey terminal p < addrSize n := fun p hp =>
    key_lt_of_ordinary theta height supported (row_word_prime ok (List.mem_of_mem_drop hp))
  have tBound : ∀ p ∈ columnWord n c, actualKey terminal p < addrSize n := fun p hp =>
    key_lt_of_ordinary theta height supported (mem_col_word.mp hp).2
  dsimp only [mixedGate,guardedTie,guardedJoint,binArg,binRank]
  rw [clipped_top_eq tBound,clipped_bot_eq sBound,clipped_top_eq hBound,clipped_bot_eq tBound]

private theorem front_gate_eligible {n m c : ℕ} {terminal : ℕ → ℤ} (theta : DyadicPrimeMass.Theta4)
    (height : 1000≤logReference n) (ok : rowOK n m)
    (supported : ∀ p ∈ ordinarySet (reference n), ∃ w>0, (terminal p,w) ∈ law p)
    (gate : frontGate n terminal m c ≠ 0) :
    ∀ i, Shared (actualKey terminal) (rowWord m) (columnWord n c) i → CodeEligible terminal i := by
  intro i sh
  let key := actualKey terminal
  have rBound : ∀ p ∈ rowWord m, key p < addrSize n :=
    fun p hp => key_lt_of_ordinary theta height supported (row_word_prime ok hp)
  have cBound : ∀ p ∈ columnWord n c, key p < addrSize n :=
    fun p hp => key_lt_of_ordinary theta height supported (mem_col_word.mp hp).2
  unfold frontGate at gate
  dsimp only at gate
  rw [clipped_top_eq cBound,clipped_bot_eq rBound,seamWeight_eq] at gate
  have bound : top key (columnWord n c)≤bot key (rowWord m) := by
    by_contra! no
    exact gate (ite_eq_right (not_le.mpr no))
  have ns := List.ne_nil_of_mem sh.1.choose_spec.1
  have nc := List.ne_nil_of_mem sh.2.choose_spec.1
  have os := key_order_of_prime_order supported (fun _ => row_word_prime ok) (pairwise_sort _ _)
  have oc := key_order_of_prime_order (xs := columnWord n c) supported
    (fun _ h => (mem_col_word.mp h).2) (pairwise_sort _ _)
  have joined := (front_order ns os oc).mpr bound
  have ties := (shared_front joined ns nc).mp sh
  have equal : top key (columnWord n c)=bot key (rowWord m) := ties.2.symm.trans ties.1
  rw [ite_eq_left bound,ite_eq_left equal] at gate
  rw [ties.1]
  by_contra! no
  exact gate (by simp [bit,no])

private theorem mixed_gate_eligible {n m c : ℕ} {terminal : ℕ → ℤ} {two : Bool} (theta : DyadicPrimeMass.Theta4)
    (height : 1000≤logReference n) (ok : rowOK n m) (rowTest : mixedLocal n two m)
    (colTest : middleLocal n (columnWord n c))
    (supported : ∀ p ∈ ordinarySet (reference n), ∃ w>0, (terminal p,w) ∈ law p)
    (gate : mixedGate n terminal two m c ≠ 0) :
    ∀ i, Shared (actualKey terminal) (rowWord m) (columnWord n c) i → CodeEligible terminal i := by
  intro i sh
  let key := actualKey terminal
  let s := prefixWord two m
  let h := suffixWord two m
  let t := columnWord n c
  have combine : s++h=rowWord m := List.take_append_drop ..
  have rowMem (p : ℕ) (hp : p ∈ s++h) := row_word_prime ok (combine ▸ hp)
  have sBound : ∀ p ∈ s, key p < addrSize n :=
    fun p hp => key_lt_of_ordinary theta height supported (rowMem p (List.mem_append_left h hp))
  have hBound : ∀ p ∈ h, key p < addrSize n :=
    fun p hp => key_lt_of_ordinary theta height supported (rowMem p (List.mem_append_right s hp))
  have tBound : ∀ p ∈ t, key p < addrSize n :=
    fun p hp => key_lt_of_ordinary theta height supported (mem_col_word.mp hp).2
  unfold mixedGate at gate
  dsimp only at gate
  rw [clipped_top_eq tBound,clipped_bot_eq sBound,clipped_top_eq hBound,clipped_bot_eq tBound,twoSeamWeight_eq] at gate
  have order : top key t≤bot key s ∧ top key h≤bot key t := by
    by_contra no
    exact gate (ite_eq_right no)
  have ns : s≠[] := by
    intro empty
    have length : s.length=packetSize two := rowTest.1
    cases two <;> simp [empty,packetSize] at length
  have nh : h≠[] := by
    intro empty
    obtain ⟨r,z,eq,_⟩ := rowTest.2.endCut
    change h=r::z at eq
    simp [empty] at eq
  have nt : t≠[] := by
    intro empty
    obtain ⟨q,qs,eq,_⟩ := colTest
    change t=q::qs at eq
    simp [empty] at eq
  have os := key_order_of_prime_order supported (fun p hp => rowMem p (List.mem_append_left h hp))
    (show s.Pairwise (· ≥ ·) from (pairwise_sort m.primeFactors (· ≥ ·)).sublist (List.take_sublist ..))
  have oh := key_order_of_prime_order supported (fun p hp => rowMem p (List.mem_append_right s hp))
    (show h.Pairwise (· ≥ ·) from (pairwise_sort m.primeFactors (· ≥ ·)).sublist (List.drop_sublist ..))
  have ot := key_order_of_prime_order supported (fun _ hp => (mem_col_word.mp hp).2)
    (show t.Pairwise (· ≥ ·) from pairwise_sort _ _)
  have joined := (mixed_order ns nt nh os ot oh).mpr order
  have witness : Shared key (s++h) t i := combine.symm ▸ sh
  have ties := (shared_mixed joined ns nt nh).mp witness
  rw [ite_eq_left order] at gate
  rcases ties with ⟨ri,ci⟩ | ⟨ri,ci⟩
  · have eq : top key t=bot key s := ci.symm.trans ri
    rw [ri]
    by_contra! no
    apply gate
    have ng : ¬CodeEligible terminal (bot (actualKey terminal) (prefixWord two m)) := no
    simp [eq,bit,ng]
  · have eq : top key h=bot key t := ri.symm.trans ci
    rw [ri]
    by_contra! no
    apply gate
    have ng : ¬CodeEligible terminal (top (actualKey terminal) (suffixWord two m)) := no
    simp [eq,bit,ng]

theorem front_active {n m c : ℕ} {terminal : ℕ → ℤ} {parity : Bool} {shift : ℕ}
    (nz : frontPacket n terminal parity m c shift≠0) : rowOK n m ∧ columnOK c ∧ frontGate n terminal m c≠0 := by
  refine ⟨?_,?_,?_⟩
  · by_contra no
    exact nz (by simp [frontPacket,rowFactor,no])
  · by_contra no
    exact nz (by simp [frontPacket,baseFactor,markedFactor,no])
  · intro zero
    exact nz (by simp [frontPacket,zero])

theorem mixed_active {n m c : ℕ} {terminal : ℕ → ℤ} {flags : Bool×Bool} {shift : ℕ}
    (nz : mixedPacket n terminal flags m c shift≠0) : rowOK n m ∧ columnOK c ∧
      mixedLocal n flags.1 m ∧ middleLocal n (columnWord n c) ∧ mixedGate n terminal flags.1 m c≠0 := by
  refine ⟨?_,?_,?_,?_,?_⟩
  · by_contra no
    exact nz (by simp [mixedPacket,rowFactor,no])
  · by_contra no
    exact nz (by simp [mixedPacket,baseFactor,markedFactor,no])
  · by_contra no
    exact nz (by simp [mixedPacket,rowFactor,no])
  · by_contra no
    exact nz (by simp [mixedPacket,baseFactor,markedFactor,no])
  · intro zero
    exact nz (by simp [mixedPacket,zero])

theorem empty_active {n m c : ℕ} {terminal : ℕ → ℤ} {two : Bool} {shift : ℕ}
    (nz : emptyPacket n terminal two m c shift≠0) : rowOK n m ∧ columnOK c ∧ columnWord n c=[] := by
  refine ⟨?_,?_,?_⟩
  · by_contra no
    exact nz (by simp [emptyPacket,rowFactor,no])
  · by_contra no
    exact nz (by simp [emptyPacket,baseFactor,markedFactor,no])
  · by_contra no
    exact nz (by simp [emptyPacket,baseFactor,markedFactor,no])

/-- Any copied prime in a nonzero crossed coefficient lies in a genuinely
splittable score key. This applies before imposing coprimality. -/
theorem common_keys_of_crossedPacket {n m c : ℕ} {terminal : ℕ → ℤ} (theta : DyadicPrimeMass.Theta4)
    (height : 1000≤logReference n)
    (supported : ∀ p ∈ ordinarySet (reference n), ∃ w>0, (terminal p,w) ∈ law p)
    {shift : ℕ} (nz : (crossedPacket n terminal m c shift).re≠0) : CommonKeys terminal m c := by
  have any : (∃ flags, mixedPacket n terminal flags m c shift≠0) ∨
      (∃ parity, frontPacket n terminal parity m c shift≠0) ∨ (∃ two, emptyPacket n terminal two m c shift≠0) := by
    by_contra no
    have zm (flags : Bool×Bool) : mixedPacket n terminal flags m c shift=0 := by
      by_contra ne
      exact no (Or.inl ⟨flags,ne⟩)
    have zf (parity : Bool) : frontPacket n terminal parity m c shift=0 := by
      by_contra ne
      exact no (Or.inr (Or.inl ⟨parity,ne⟩))
    have ze (two : Bool) : emptyPacket n terminal two m c shift=0 := by
      by_contra ne
      exact no (Or.inr (Or.inr ⟨two,ne⟩))
    exact nz (by simp [crossedPacket,zm,zf,ze])
  rcases any with ⟨flags,ne⟩ | ⟨parity,ne⟩ | ⟨two,ne⟩
  · obtain ⟨ro,co,rowTest,colTest,gate⟩ := mixed_active ne
    exact common_of_shared_code ro co.1 supported (mixed_gate_eligible theta height ro rowTest colTest supported gate)
  · obtain ⟨ro,co,gate⟩ := front_active ne
    exact common_of_shared_code ro co.1 supported (front_gate_eligible theta height ro supported gate)
  · obtain ⟨ro,co,empty⟩ := empty_active ne
    exact common_of_shared_code ro co.1 supported (fun i h => by simp [Shared,empty] at h)

#print axioms common_keys_of_crossedPacket

end
end OppermannP2.ScoreSievePhysicalPackets
