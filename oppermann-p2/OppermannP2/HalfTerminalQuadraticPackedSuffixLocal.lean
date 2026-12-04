import OppermannP2.HalfTerminalQuadraticPackedStage

/-! A marked offer at a retained address only uses that address and later ones. -/

namespace OppermannP2.HalfTerminalQuadratic

open LegendreP2.FiniteSieve

def TableMatchesFrom (first : ℕ) (left right : Table) : Prop :=
  ∀ s, first ≤ s → left.pos s=right.pos s ∧ left.neg s=right.neg s

structure WordsMatchFrom (first : ℕ) (left right : TerminalWords) : Prop where
  hard : TableMatchesFrom first left.hard right.hard
  marks : ∀ s, first ≤ s → ∀ m up, left.marks m s up=right.marks m s up

private theorem translated_matches {first s : ℕ} {left right : TerminalWords}
    (same : WordsMatchFrom first left right) (live : first ≤ s)
    (initial : Bool) (level target : ℕ) (up : Bool) :
    left.translated initial level s target up=right.translated initial level s target up := by
  have price (m : ℕ) (sign : Bool) : left.translation s m target sign=right.translation s m target sign := by
    simp only [TerminalWords.translation,same.marks s live,
      (same.hard s live).1,(same.hard s live).2]
  simp only [TerminalWords.translated,price]

private theorem child_matches {first s : ℕ} {left right : TerminalWords} {baseLeft baseRight : Table}
    (same : WordsMatchFrom first left right) (base : TableMatchesFrom first baseLeft baseRight)
    (live : first ≤ s) (initial : Bool) (weight m : ℕ) (up : Bool) :
    left.compactChild baseLeft initial weight s m up=right.compactChild baseRight initial weight s m up := by
  simp only [TerminalWords.compactChild,same.marks s live,(same.hard s live).1,(same.hard s live).2,
    (base s live).1]

theorem compactOffers_matches {first s : ℕ} {left right : TerminalWords}
    {baseLeft baseRight updatedLeft updatedRight : Table}
    (same : WordsMatchFrom first left right) (base : TableMatchesFrom first baseLeft baseRight)
    (updated : TableMatchesFrom first updatedLeft updatedRight) (live : first ≤ s)
    (initial up : Bool) (Q level weight m : ℕ) (g : Group) :
    left.compactOffers baseLeft updatedLeft initial up Q level weight s m g =
      right.compactOffers baseRight updatedRight initial up Q level weight s m g := by
  have truncated (j : ℕ) :
      left.compactTruncated baseLeft initial up Q weight s m j g =
        right.compactTruncated baseRight initial up Q weight s m j g := by
    unfold TerminalWords.compactTruncated TerminalWords.correction
    have children : (fun i => left.compactChild baseLeft initial weight (s+i*g.score) (m+i) (flip up i)) =
        (fun i => right.compactChild baseRight initial weight (s+i*g.score) (m+i) (flip up i)) := by
      funext i
      apply child_matches same base
      omega
    have atCorrection := (same.hard (s+(j+1)*g.score) (by omega)).1
    simp only [children,atCorrection]
  have quadratic (R : ℕ) :
      left.packedQuadratic initial Q R level s m (channelResidual s m).toNat (g.score-944) g =
        right.packedQuadratic initial Q R level s m (channelResidual s m).toNat (g.score-944) g := by
    unfold TerminalWords.packedQuadratic
    have firstRead := translated_matches (s:=s+g.score) same (by omega) initial
    have secondRead := translated_matches (s:=s+2*g.score) same (by omega) initial
    simp only [firstRead,secondRead,same.marks s live]
  simp only [TerminalWords.compactOffers,truncated,quadratic,fallbackAt,(base s live).1,
    (updated s live).1,(updated s live).2]

theorem compactMark_matches {first s : ℕ} {left right : TerminalWords}
    {baseLeft baseRight updatedLeft updatedRight : Table}
    (same : WordsMatchFrom first left right) (base : TableMatchesFrom first baseLeft baseRight)
    (updated : TableMatchesFrom first updatedLeft updatedRight) (live : first ≤ s)
    (initial up : Bool) (Q level weight m : ℕ) (g : Group) :
    nextMark (fun m s up => left.compactOffers baseLeft updatedLeft initial up Q level weight s m g)
        updatedLeft m s up =
      nextMark (fun m s up => right.compactOffers baseRight updatedRight initial up Q level weight s m g)
        updatedRight m s up := by
  have offersAgree (i : ℕ) := compactOffers_matches same base updated live initial up Q level weight i g
  induction m with
  | zero => exact offersAgree 0
  | succ m ih =>
    simp only [nextMark,offersAgree,neighborAt,ih,(updated s live).1,(updated s live).2]

#print axioms compactOffers_matches
#print axioms compactMark_matches

end OppermannP2.HalfTerminalQuadratic
