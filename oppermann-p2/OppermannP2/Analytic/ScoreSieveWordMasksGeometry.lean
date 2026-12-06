import OppermannP2.Analytic.ScoreSieveWordMasksSeams

/-! The comparison masks decode the additive-score route used to select actual axes. -/

namespace OppermannP2.ScoreSieveWordMasks

open LegendreP2.NestedWeights
open ScoreSieveScoreGeometry (Pieces Envelope Route scoreSum scaledIntCharge)
open scoped Classical

noncomputable section

def pieces (s c h : List ℕ) : Pieces (s++c++h) := ⟨s,c,h,rfl⟩

def FrontRow (f : ℕ → ℝ) (A : ℝ) (s : List ℕ) : Prop :=
  ∃ before p, s = before++[p] ∧ scoreSum f before < A ∧ A ≤ scoreSum f before+f p ∧
    (f p ≤ A/3 ∨ scoreSum f before ≤ 2*A/3) ∧ (∀ q ∈ before, f p ≤ f q) ∧ before≠[]

theorem front_route_iff {f : ℕ → ℝ} {A budget : ℝ} {s c : List ℕ} (nc : c≠[]) :
    Route f A budget (pieces s c []) ↔ FrontRow f A s := by
  constructor
  · intro route
    cases route with
    | small _ _ none _ => exact (nc none).elim
    | front before p hs _ lo hi short dom nonempty => exact ⟨before,p,hs,lo,hi,short,dom,nonempty⟩
    | ends q r t z _ impossible => cases impossible
  · rintro ⟨before,p,hs,lo,hi,short,dom,nonempty⟩
    exact .front before p hs rfl lo hi short dom nonempty

/-- A row already above the threshold may use a front packet even when
the ordinary column is empty. -/
theorem front_route_iff_above {f : ℕ → ℝ} {A budget : ℝ} {s c : List ℕ}
    (high : A ≤ scoreSum f s) : Route f A budget (pieces s c []) ↔ FrontRow f A s := by
  constructor
  · intro route
    cases route with
    | small small _ empty _ =>
      have none : c=[] := empty
      simp only [none,List.append_nil] at small
      exact (high.not_gt small).elim
    | front before p hs _ lo hi short dom nonempty => exact ⟨before,p,hs,lo,hi,short,dom,nonempty⟩
    | ends q r t z _ impossible => cases impossible
  · rintro ⟨before,p,hs,lo,hi,short,dom,nonempty⟩
    exact .front before p hs rfl lo hi short dom nonempty

structure MixedRow (f : ℕ → ℝ) (A : ℝ) (s h : List ℕ) : Prop where
  len : s.length=1 ∨ s.length=2
  low : scoreSum f s < A
  large : 2*A/3 < scoreSum f s
  endCut : ∃ r z, h=r::z ∧ scoreSum f s+scoreSum f z < A ∧ A ≤ scoreSum f s+scoreSum f z+f r

theorem mixed_route_iff {f : ℕ → ℝ} {A budget : ℝ} {s c h : List ℕ}
    (nc : c≠[]) (nh : h≠[]) (env : Envelope f budget (s++c++h))
    (dominates : ∀ p ∈ s, f (c.head nc) ≤ f p) :
    Route f A budget (pieces s c h) ↔
      MixedRow f A s h ∧ A/3 < f (c.head nc) ∧ A ≤ scoreSum f s+f (c.head nc) := by
  cases c with
  | nil => exact (nc rfl).elim
  | cons q c =>
    change Route f A budget (pieces s (q::c) h) ↔
      MixedRow f A s h ∧ A/3 < f q ∧ A ≤ scoreSum f s+f q
    constructor
    · intro route
      cases route with
      | small _ _ _ none => exact (nh none).elim
      | front _ _ _ none => exact (nh none).elim
      | ends q' r t z joined hs count lo hi large lowEnd highEnd =>
        have eq : q=q' := (List.cons.inj joined).1
        subst q'
        exact ⟨⟨count,lo,large.2,r,z,hs,lowEnd,highEnd⟩,large.1,hi⟩
    · rintro ⟨localTest,big,hit⟩
      obtain ⟨r,z,hs,lo,hi⟩ := localTest.endCut
      refine .ends q r (c++h) z rfl hs localTest.len localTest.low hit ⟨big,localTest.large⟩ lo hi dominates ?_
      have henv := env (s++q::c) r z (by rw [hs])
      simp only [Pieces.rowScore,pieces,hs,ScoreSieveScoreGeometry.scoreSum_append,
        ScoreSieveScoreGeometry.scoreSum_cons] at henv ⊢
      linarith only [henv,lo]

/-- The two local large-score conditions already imply the first crossing.
No additional comparison between row and column scores remains. -/
theorem mixed_route_local_iff {f : ℕ → ℝ} {A budget : ℝ} {s c h : List ℕ}
    (nc : c≠[]) (nh : h≠[]) (env : Envelope f budget (s++c++h))
    (dominates : ∀ p ∈ s, f (c.head nc) ≤ f p) :
    Route f A budget (pieces s c h) ↔ MixedRow f A s h ∧ A/3 < f (c.head nc) := by
  rw [mixed_route_iff nc nh env dominates]
  constructor
  · rintro ⟨r,big,_⟩
    exact ⟨r,big⟩
  · rintro ⟨r,big⟩
    exact ⟨r,big,by linarith only [r.large,big]⟩

/-- With an empty middle word the first threshold crossing is the head of
the suffix. The same local tests certify this row-only mixed branch. -/
theorem mixed_empty_route_iff {f : ℕ → ℝ} {A budget : ℝ} {s h : List ℕ}
    (nh : h≠[]) (env : Envelope f budget (s++[]++h))
    (dominates : ∀ p ∈ s, f (h.head nh) ≤ f p) :
    Route f A budget (pieces s [] h) ↔ MixedRow f A s h ∧ A/3 < f (h.head nh) := by
  cases h with
  | nil => exact (nh rfl).elim
  | cons q t =>
    change Route f A budget (pieces s [] (q::t)) ↔ MixedRow f A s (q::t) ∧ A/3 < f q
    constructor
    · intro route
      cases route with
      | small _ _ _ none => cases none
      | front _ _ _ none => cases none
      | ends q' r t' z joined hs count lo _ large lowEnd highEnd =>
        have eq : q=q' := (List.cons.inj joined).1
        subst q'
        exact ⟨⟨count,lo,large.2,r,z,hs,lowEnd,highEnd⟩,large.1⟩
    · rintro ⟨tests,big⟩
      obtain ⟨r,z,hs,lo,hi⟩ := tests.endCut
      refine .ends q r t z rfl hs tests.len tests.low ?_ ⟨big,tests.large⟩ lo hi dominates ?_
      · change A ≤ scoreSum f s+f q
        linarith only [tests.large,big]
      · have henv := env (s++[]) r z (by simp only [hs])
        simp only [Pieces.rowScore,pieces,hs,List.append_nil,ScoreSieveScoreGeometry.scoreSum_append,
          ScoreSieveScoreGeometry.scoreSum_cons] at henv ⊢
        linarith only [henv,lo]

theorem scaled_scoreSum (δ : ℝ) {charge : ℕ → ℤ} {xs : List ℕ}
    (nonneg : ∀ p ∈ xs, 0 ≤ charge p) :
    scoreSum (scaledIntCharge δ charge) xs = δ*(score charge xs:ℝ) := by
  induction xs with
  | nil => simp [score]
  | cons p ps ih =>
    have current : ((charge p).toNat:ℝ) = (charge p:ℝ) := by
      exact_mod_cast Int.toNat_of_nonneg (nonneg p List.mem_cons_self)
    simp only [ScoreSieveScoreGeometry.scoreSum_cons,scaledIntCharge,
      ih (fun q hq => nonneg q (List.mem_cons_of_mem p hq)),score,List.map_cons,List.sum_cons,Nat.cast_add,current]
    ring

def lowerCut (δ A : ℝ) (charge : ℕ → ℤ) (s : List ℕ) : ℕ := ⌈A/δ-(score charge s:ℝ)⌉₊

theorem lower_cut_exact {δ A : ℝ} {charge : ℕ → ℤ} {s : List ℕ} {p : ℕ}
    (pos : 0 < δ) (nonneg : ∀ q ∈ s, 0 ≤ charge q) (pPos : 0 ≤ charge p) :
    lowerCut δ A charge s ≤ (charge p).toNat ↔
      A ≤ scoreSum (scaledIntCharge δ charge) s+scaledIntCharge δ charge p := by
  have current : ((charge p).toNat:ℝ) = (charge p:ℝ) := by exact_mod_cast Int.toNat_of_nonneg pPos
  rw [lowerCut,Nat.ceil_le,current,scaled_scoreSum δ nonneg,scaledIntCharge,sub_le_iff_le_add,
    div_le_iff₀ pos]
  have eq : ((charge p:ℝ)+(score charge s:ℝ))*δ = δ*(score charge s:ℝ)+δ*(charge p:ℝ) := by ring
  rw [eq]

#print axioms front_route_iff
#print axioms front_route_iff_above
#print axioms mixed_route_iff
#print axioms mixed_route_local_iff
#print axioms mixed_empty_route_iff
#print axioms lower_cut_exact

end
end OppermannP2.ScoreSieveWordMasks
