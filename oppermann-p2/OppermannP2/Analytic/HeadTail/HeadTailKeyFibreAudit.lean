import OppermannP2.Analytic.HeadTail.HeadTailSelectionAudit
import OppermannP2.Analytic.ScoreSieveWordMasksCanonicalAxes
import OppermannP2.Analytic.ScoreSieveWordMasksPacketGuard

/-! Redistributing equal keys preserves the two axis words and the
two ends of the short word relevant for the exact score tests. -/

namespace OppermannP2.HeadTailKeyFibre

open Real Finset TentTailCount
open ScoreSieveScoreGeometry HeadTailSelection
open ScoreSieveShiftedAssembly ScoreSievePhysicalAxes ScoreSievePhysical
open ScoreSievePhysicalFootprint (eulerCharge)
open ScoreSieveWordMasks ScoreSievePhysicalPackets
open EulerScoreLaw (law)
open private lift_cons from OppermannP2.Analytic.ScoreSieveWordMasksCanonical
open scoped Classical

noncomputable section

private theorem in_prime_word {s : Finset ℕ} {q : ℕ} : q ∈ primeWord s ↔ q ∈ s := by
  simpa only [primeWord_toFinset] using
    (List.mem_toFinset : q ∈ (primeWord s).toFinset ↔ q ∈ primeWord s).symm

private theorem classicalToFinset (xs : List ℕ) :
    @List.toFinset ℕ (Classical.decEq ℕ) xs = xs.toFinset := by
  ext q
  simp only [List.mem_toFinset]

private theorem classicalUnion (r s : Finset ℕ) :
    (letI : DecidableEq ℕ := Classical.decEq ℕ; r ∪ s) = r ∪ s := by
  ext q
  simp only [Finset.mem_union]

/-- The chosen row's key word depends only on the original key word,
not on the identities of primes that have the same key. -/
theorem selected_key_word {κ : Type*} {key : ℕ → κ} {xs ys : List ℕ} (mark cap : ℝ)
    (same : xs.map key = ys.map key)
    (agree : ∀ p ∈ xs, ∀ q ∈ ys, key p = key q → eulerCharge p = eulerCharge q) :
    (HeadTailSelection.rowWord mark cap xs).map key =
      (HeadTailSelection.rowWord mark cap ys).map key := by
  have charges := map_eq_of_key_eq same agree
  have total : scoreSum eulerCharge xs = scoreSum eulerCharge ys := congrArg List.sum charges
  rw [HeadTailSelection.rowWord.eq_def, HeadTailSelection.rowWord.eq_def, total]
  split
  · rfl
  · cases xs with
    | nil =>
      cases ys with
      | nil => rfl
      | cons q rest => simp at same
    | cons p pre =>
      cases ys with
      | nil => simp at same
      | cons q post =>
        simp only [List.map_cons,List.cons.injEq] at same charges
        have length : lengthAt (mark+scoreSum eulerCharge (q::post)-cap) p pre =
            lengthAt (mark+scoreSum eulerCharge (q::post)-cap) q post := by
          unfold lengthAt
          rw [charges.1, List.map_reverse, List.map_reverse, charges.2]
        simp only [List.map_cons, List.map_reverse, List.map_take, same.1, same.2, length]

private theorem mapped_head {xs : List ℕ} {q : ℕ}
    (h : xs.map eulerCharge = [eulerCharge q]) :
    ∃ p, xs = [p] ∧ eulerCharge p = eulerCharge q := by
  obtain ⟨p,ps,shape,same,empty⟩ := lift_cons h
  rw [List.map_eq_nil_iff.mp empty] at shape
  exact ⟨p,shape,same⟩

/-- The three charge words determine all seam stop tests. This applies
to decoded pieces without comparing the physical primes at tied seams. -/
theorem route_from_charge_words {xs ys : List ℕ} {referenceParts : Pieces xs}
    {decodedParts : Pieces ys} {mark cap : ℝ}
    (pre : decodedParts.pre.map eulerCharge = referenceParts.pre.map eulerCharge)
    (mid : decodedParts.mid.map eulerCharge = referenceParts.mid.map eulerCharge)
    (suf : decodedParts.suf.map eulerCharge = referenceParts.suf.map eulerCharge)
    (route : HeadTailPhysical.Route mark cap referenceParts) :
    HeadTailPhysical.Route mark cap decodedParts := by
  have whole : ys.map eulerCharge = xs.map eulerCharge := by
    calc
      _ = decodedParts.pre.map eulerCharge ++ decodedParts.mid.map eulerCharge ++ decodedParts.suf.map eulerCharge := by
        simpa only [List.map_append] using congrArg (List.map eulerCharge) decodedParts.join
      _ = referenceParts.pre.map eulerCharge ++ referenceParts.mid.map eulerCharge ++ referenceParts.suf.map eulerCharge := by
        rw [pre,mid,suf]
      _ = _ := by simpa only [List.map_append] using (congrArg (List.map eulerCharge) referenceParts.join).symm
  have total : scoreSum eulerCharge ys = scoreSum eulerCharge xs := congrArg List.sum whole
  cases route with
  | long_only fits hp hm hs =>
    have emptyPre : decodedParts.pre = [] := List.map_eq_nil_iff.mp (hp ▸ pre)
    have emptySuf : decodedParts.suf = [] := List.map_eq_nil_iff.mp (hs ▸ suf)
    exact .long_only (by rwa [total]) emptyPre
      (by simpa only [emptyPre,emptySuf,List.nil_append,List.append_nil] using decodedParts.join.symm) emptySuf
  | split exceeds chosen =>
    refine .split (by rwa [total]) ?_
    cases chosen with
    | empty word hp hs =>
      exact .empty (List.map_eq_nil_iff.mp (word ▸ whole))
        (List.map_eq_nil_iff.mp (hp ▸ pre)) (List.map_eq_nil_iff.mp (hs ▸ suf))
    | head q hp hs enough =>
      obtain ⟨p,shape,headScore⟩ := mapped_head (q:=q) (by rwa [hp,List.map_cons,List.map_nil] at pre)
      exact .head p shape (List.map_eq_nil_iff.mp (hs ▸ suf)) (by rwa [total,headScore])
    | tail q pivot rest hp hs hbelow hreach =>
      obtain ⟨p,headShape,headScore⟩ := mapped_head (q:=q) (by rwa [hp,List.map_cons,List.map_nil] at pre)
      obtain ⟨x,z,tailShape,pivotScore,tailScores⟩ := lift_cons
        (key:=eulerCharge) (xs:=decodedParts.suf) (by rwa [hs,List.map_cons] at suf)
      have tails : scoreSum eulerCharge z = scoreSum eulerCharge rest := congrArg List.sum tailScores
      exact .tail p x z headShape tailShape (by rwa [headScore,tails,total])
        (by rwa [headScore,pivotScore,tails,total])

/-- Low-mark packets have the same two key words as the selected
decomposition. The short word can then be split at its first factor. -/
theorem words {n baseCap : ℕ} {markCap : ℕ → ℕ} {terminal : ℕ → ℤ} {b : ℝ} {a : MarkedAxes}
    (choices : ∀ q ∈ ordinarySet (reference n), ∃ w > 0, (terminal q,w) ∈ law q)
    (supported : a ∈ supportAt (reference n) terminal baseCap markCap
      (selector (reference n) b) (actualKey terminal))
    (lowMark : log (a.1:ℝ) ≤ b*logReference n)
    (parts : Pieces (primeWord (a.2.1 ∪ a.2.2)))
    (route : HeadTailPhysical.Route (log (a.1:ℝ)) (b*logReference n) parts) :
    (primeWord a.2.1).map (actualKey terminal) = (parts.pre++parts.suf).map (actualKey terminal) ∧
      (primeWord a.2.2).map (actualKey terminal) = parts.mid.map (actualKey terminal) := by
  let d := a.2.1 ∪ a.2.2
  let key := actualKey terminal
  have facts := mem_supportAt.mp supported
  have ordinary : d ⊆ ordinarySet (reference n) := acceptedModuli_subset facts.2.1
  have sorted (s : Finset ℕ) : (primeWord s).Pairwise (· ≥ ·) := pairwise_sort _ _
  have distinct (s : Finset ℕ) : (primeWord s).Nodup := sort_nodup _ _
  have refWord : primeWord d = parts.pre ++ (parts.mid ++ parts.suf) := by
    simpa only [List.append_assoc] using parts.join
  have srSub : (parts.pre++parts.suf).Sublist (primeWord d) := by
    have sub := (List.Sublist.refl parts.pre).append
      (List.sublist_append_right parts.mid parts.suf)
    exact Eq.mp (congrArg (List.Sublist (parts.pre++parts.suf)) refWord.symm) sub
  have lcSub : parts.mid.Sublist (primeWord d) := by
    have sub : parts.mid.Sublist (parts.pre++(parts.mid++parts.suf)) :=
      (List.sublist_append_left _ _).trans (List.sublist_append_right _ _)
    exact Eq.mp (congrArg (List.Sublist parts.mid) refWord.symm) sub
  have ordered (xs : List ℕ) (phys : xs.Pairwise (· ≥ ·))
      (inside : ∀ q ∈ xs, q ∈ d) : xs.Pairwise (fun p q => key q ≤ key p) :=
    key_order_of_prime_order choices (fun q hq => ordinary (inside q hq)) phys
  have rowOrder := ordered _ (sorted a.2.1)
    (fun q hq => mem_union.mpr (Or.inl (in_prime_word.mp hq)))
  have colOrder := ordered _ (sorted a.2.2)
    (fun q hq => mem_union.mpr (Or.inr (in_prime_word.mp hq)))
  have origRowOrder := ordered _ ((sorted d).sublist srSub)
    (fun q hq => in_prime_word.mp (srSub.subset hq))
  have origColOrder := ordered _ ((sorted d).sublist lcSub)
    (fun q hq => in_prime_word.mp (lcSub.subset hq))
  have union : ((parts.pre++parts.suf).toFinset ∪ parts.mid.toFinset) = d := by
    ext q
    have qWord : q ∈ d ↔ q ∈ parts.pre++(parts.mid++parts.suf) := by
      rw [← refWord, in_prime_word]
    rw [qWord]
    simp only [mem_union, List.mem_toFinset, List.mem_append]
    tauto
  have wordNodup : (parts.pre++(parts.mid++parts.suf)).Nodup := refWord ▸ distinct d
  have nd : ((parts.pre++parts.mid)++parts.suf).Nodup := by
    simpa only [List.append_assoc] using wordNodup
  have separate : Disjoint (parts.pre++parts.suf).toFinset parts.mid.toFinset := by
    rw [Finset.disjoint_left]
    intro q hrow hcol
    have col := List.mem_toFinset.mp hcol
    rcases List.mem_append.mp (List.mem_toFinset.mp hrow) with hpre | hsuf
    · exact (List.nodup_append.mp (List.nodup_append.mp nd).1).2.2 q hpre q col rfl
    · exact (List.nodup_append.mp nd).2.2 q (List.mem_append_right _ col) q hsuf rfl
  have sel : selector (reference n) b a.1 d = (parts.pre++parts.suf).toFinset := by
    unfold selector
    rw [ite_eq_right (not_lt_of_ge lowMark), row_of_route route]
  have axis := facts.2.2
  change (a.2.1,a.2.2) ∈ axes d key (rowCounts (selector (reference n) b) key a.1 d) at axis
  unfold rowCounts at axis
  rw [sel] at axis
  exact key_words_eq_of_axes (key:=key) (d:=d)
    (distinct _) (distinct _) (srSub.nodup (distinct d)) (lcSub.nodup (distinct d))
    rowOrder colOrder origRowOrder origColOrder
    (by simpa only [classicalToFinset, classicalUnion] using union)
    (by simpa only [classicalToFinset] using separate)
    (by simpa only [classicalToFinset, primeWord_toFinset] using axis)

/-- Decoding a tied pair and restoring the short prefix and suffix
preserves the original ordered key word. -/
theorem joined_word {n baseCap : ℕ} {markCap : ℕ → ℕ} {terminal : ℕ → ℤ} {b : ℝ} {a : MarkedAxes}
    (choices : ∀ q ∈ ordinarySet (reference n), ∃ w > 0, (terminal q,w) ∈ law q)
    (supported : a ∈ supportAt (reference n) terminal baseCap markCap
      (selector (reference n) b) (actualKey terminal))
    (lowMark : log (a.1:ℝ) ≤ b*logReference n)
    (parts : Pieces (primeWord (a.2.1 ∪ a.2.2)))
    (route : HeadTailPhysical.Route (log (a.1:ℝ)) (b*logReference n) parts) :
    (((primeWord a.2.1).take parts.pre.length) ++ primeWord a.2.2 ++
      (primeWord a.2.1).drop parts.pre.length).map (actualKey terminal) =
      (primeWord (a.2.1 ∪ a.2.2)).map (actualKey terminal) := by
  obtain ⟨rowKeys, colKeys⟩ := words choices supported lowMark parts route
  obtain ⟨pre, suf⟩ := key_word_take_drop rowKeys
  calc
    _ = (parts.pre++parts.mid++parts.suf).map (actualKey terminal) := by
      simp only [List.map_append, pre, colKeys, suf]
    _ = _ := congrArg (List.map (actualKey terminal)) parts.join.symm

def decodedPieces (a : MarkedAxes) (headLength : ℕ) :
    Pieces (((primeWord a.2.1).take headLength) ++ primeWord a.2.2 ++
      (primeWord a.2.1).drop headLength) :=
  ⟨(primeWord a.2.1).take headLength, primeWord a.2.2, (primeWord a.2.1).drop headLength, rfl⟩

/-- The head and the reversed stop can be read on the actual axes after
reassigning primes in a tied bin. -/
theorem decoded_route {n baseCap : ℕ} {markCap : ℕ → ℕ} {terminal : ℕ → ℤ} {b : ℝ} {a : MarkedAxes}
    (choices : ∀ q ∈ ordinarySet (reference n), ∃ w > 0, (terminal q,w) ∈ law q)
    (supported : a ∈ supportAt (reference n) terminal baseCap markCap
      (selector (reference n) b) (actualKey terminal))
    (lowMark : log (a.1:ℝ) ≤ b*logReference n)
    (parts : Pieces (primeWord (a.2.1 ∪ a.2.2)))
    (route : HeadTailPhysical.Route (log (a.1:ℝ)) (b*logReference n) parts) :
    HeadTailPhysical.Route (log (a.1:ℝ)) (b*logReference n) (decodedPieces a parts.pre.length) := by
  let d := a.2.1 ∪ a.2.2
  have ordinary : d ⊆ ordinarySet (reference n) := acceptedModuli_subset (mem_supportAt.mp supported).2.1
  have rowMem (p : ℕ) (hp : p ∈ primeWord a.2.1) : p ∈ d :=
    mem_union.mpr (Or.inl (in_prime_word.mp hp))
  have colMem (p : ℕ) (hp : p ∈ primeWord a.2.2) : p ∈ d :=
    mem_union.mpr (Or.inr (in_prime_word.mp hp))
  have inParts (p : ℕ) (hp : p ∈ parts.pre ∨ p ∈ parts.mid ∨ p ∈ parts.suf) : p ∈ d := by
    apply in_prime_word.mp
    rw [parts.join]
    simpa only [List.mem_append, or_assoc] using hp
  have charges {xs ys : List ℕ} (hx : ∀ p ∈ xs, p ∈ d) (hy : ∀ p ∈ ys, p ∈ d)
      (same : xs.map (actualKey terminal) = ys.map (actualKey terminal)) :
      xs.map eulerCharge = ys.map eulerCharge := by
    apply map_eq_of_key_eq same
    intro p hp q hq e
    have pOrd := ordinary (hx p hp)
    have qOrd := ordinary (hy q hq)
    have agree := Prod.mk.inj ((actual_key_eq
      (mem_ordinarySet.mp pOrd).1 (mem_ordinarySet.mp qOrd).1 (choices p pOrd) (choices q qOrd)).mp e)
    change EulerScoreLaw.delta*(EulerScoreLaw.charge p:ℝ) =
      EulerScoreLaw.delta*(EulerScoreLaw.charge q:ℝ)
    rw [agree.1]
  obtain ⟨rowKeys,colKeys⟩ := words choices supported lowMark parts route
  obtain ⟨preKeys,sufKeys⟩ := key_word_take_drop rowKeys
  apply route_from_charge_words _ _ _ route
  · exact charges (fun p hp => rowMem p (List.mem_of_mem_take hp)) (fun p hp => inParts p (Or.inl hp)) preKeys
  · exact charges colMem (fun p hp => inParts p (Or.inr (Or.inl hp))) colKeys
  · exact charges (fun p hp => rowMem p (List.mem_of_mem_drop hp))
      (fun p hp => inParts p (Or.inr (Or.inr hp))) sufKeys

/-- The actual accepted indicator can be read on the three decoded
pieces, even when equal keys have been redistributed. -/
theorem accepted_joined {n baseCap : ℕ} {markCap : ℕ → ℕ} {terminal : ℕ → ℤ}
    {b : ℝ} {a : MarkedAxes}
    (choices : ∀ q ∈ ordinarySet (reference n), ∃ w > 0, (terminal q,w) ∈ law q)
    (supported : a ∈ supportAt (reference n) terminal baseCap markCap
      (selector (reference n) b) (actualKey terminal))
    (lowMark : log (a.1:ℝ) ≤ b*logReference n)
    (parts : Pieces (primeWord (a.2.1 ∪ a.2.2)))
    (route : HeadTailPhysical.Route (log (a.1:ℝ)) (b*logReference n) parts) :
    let decoded := ((primeWord a.2.1).take parts.pre.length) ++ primeWord a.2.2 ++
      (primeWord a.2.1).drop parts.pre.length
    LegendreP2.NestedWeights.accepted (fun l q => l-EulerScoreLaw.charge q)
      (fun l q => terminal q<l) (capAt baseCap markCap a.1 : ℤ) (markChecked a.1) decoded := by
  intro decoded
  let d := a.2.1 ∪ a.2.2
  have hd : d ∈ moduliAt (reference n) terminal baseCap markCap a.1 := (mem_supportAt.mp supported).2.1
  have ordinary : d ⊆ ordinarySet (reference n) := acceptedModuli_subset hd
  have decodedOrd (p : ℕ) (hp : p ∈ decoded) : p ∈ ordinarySet (reference n) := by
    have hp' : p ∈ (primeWord a.2.1).take parts.pre.length ∨ p ∈ primeWord a.2.2 ∨
        p ∈ (primeWord a.2.1).drop parts.pre.length := by
      simpa only [decoded, List.mem_append, or_assoc] using hp
    apply ordinary
    rcases hp' with hpre | hcol | hsuf
    · exact mem_union.mpr (Or.inl (in_prime_word.mp (List.mem_of_mem_take hpre)))
    · exact mem_union.mpr (Or.inr (in_prime_word.mp hcol))
    · exact mem_union.mpr (Or.inl (in_prime_word.mp (List.mem_of_mem_drop hsuf)))
  have agree (p : ℕ) (hp : p ∈ decoded) (q : ℕ) (hq : q ∈ primeWord d)
      (same : actualKey terminal p = actualKey terminal q) :
      EulerScoreLaw.charge p = EulerScoreLaw.charge q ∧ terminal p = terminal q := by
    have hpo := decodedOrd p hp
    have hqo := ordinary (in_prime_word.mp hq)
    exact Prod.mk.inj ((actual_key_eq (mem_ordinarySet.mp hpo).1 (mem_ordinarySet.mp hqo).1
      (choices p hpo) (choices q hqo)).mp same)
  exact (accepted_key_word (joined_word choices supported lowMark parts route) agree _ _).mpr
    (mem_filter.mp (primeWord_mem hd)).2

#print axioms words
#print axioms selected_key_word
#print axioms route_from_charge_words
#print axioms joined_word
#print axioms decoded_route
#print axioms accepted_joined

end
end OppermannP2.HeadTailKeyFibre
