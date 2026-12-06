import OppermannP2.Analytic.ScoreSieveScoreGeometry
import Batteries.Tactic.OpenPrivate

/-! Select the largest factor and then as little of the tail as needed.
The prefix envelope compensates for the size of the suffix pivot. -/
namespace OppermannP2.HeadTailSelector

open ScoreSieveScoreGeometry
open private crossing from OppermannP2.Analytic.ScoreSieveScoreGeometry

variable {ι : Type*}

/-- The target is the total score, including the mark, less the long cap.
A nonempty suffix is characterized by its first score and its remaining sum. -/
inductive Route (charge : ι → ℝ) (target : ℝ) {xs : List ι} (p : Pieces xs) : Prop
  | empty (word : xs = []) (pre : p.pre = []) (suffix : p.suf = [])
  | head (q : ι) (pre : p.pre = [q]) (suffix : p.suf = [])
      (enough : target ≤ charge q)
  | tail (q pivot : ι) (tail : List ι)
      (pre : p.pre = [q]) (suffix : p.suf = pivot :: tail)
      (before : charge q + scoreSum charge tail < target)
      (after : target ≤ charge q + scoreSum charge tail + charge pivot)

/-- The marked gross deficit pays for one copy of the pivot charge beyond
the suffix already selected. -/
theorem pivot_le_deficit_add_tail {charge : ι → ℝ} {before after : List ι} {q : ι}
    {budget mark gross : ℝ} (cap : mark + budget ≤ gross)
    (envelope : Envelope charge budget (before ++ q :: after)) :
    charge q < gross - (mark + scoreSum charge (before ++ q :: after)) +
      scoreSum charge after := by
  have test := envelope before q after rfl
  simp only [scoreSum_append,scoreSum_cons]
  linarith only [test,cap]

/-- The chosen head and suffix leave the long axis below its cap.
The short-axis bound improves by the gross deficit whenever a suffix is needed. -/
theorem select {charge : ι → ℝ} {xs : List ι}
    {budget mark gross longCap factorCap : ℝ} (budget0 : 0 ≤ budget)
    (factor0 : 0 ≤ factorCap) (markFit : mark ≤ longCap) (cap : mark + budget ≤ gross)
    (order : xs.Pairwise (fun x y => charge y ≤ charge x))
    (nonneg : ∀ q ∈ xs, 0 ≤ charge q) (one : ∀ q ∈ xs, charge q ≤ factorCap)
    (envelope : Envelope charge budget xs) :
    ∃ p : Pieces xs,
      Route charge (mark+scoreSum charge xs-longCap) p ∧
      mark+scoreSum charge p.mid ≤ longCap ∧
      p.rowScore charge ≤ max factorCap (3*(gross-longCap)/2) ∧
      (p.suf ≠ [] →
        p.rowScore charge + (gross-(mark+scoreSum charge xs)) < 3*(gross-longCap)/2) := by
  have totalRaw := scoreSum_le_budget budget0 nonneg envelope
  cases xs with
  | nil =>
    let p : Pieces ([] : List ι) := ⟨[],[],[],rfl⟩
    refine ⟨p,.empty rfl rfl rfl,?_,?_,?_⟩
    · simpa [p] using markFit
    · simpa [p,Pieces.rowScore] using factor0.trans (le_max_left factorCap _)
    · simp [p]
  | cons q qs =>
    let total := mark+scoreSum charge (q::qs)
    let target := total-longCap
    have totalGross : total ≤ gross := by
      dsimp only [total]
      linarith only [totalRaw,cap]
    by_cases fits : target ≤ charge q
    · let p : Pieces (q::qs) := ⟨[q],qs,[],by simp⟩
      have htarget : target = mark+charge q+scoreSum charge qs-longCap := by
        simp only [target,total,scoreSum_cons]
        linarith
      refine ⟨p,.head q rfl rfl fits,?_,?_,?_⟩
      · change mark+scoreSum charge qs ≤ longCap
        rw [htarget] at fits
        linarith only [fits]
      · have high := one q List.mem_cons_self
        simpa [p,Pieces.rowScore] using high.trans (le_max_left factorCap _)
      · simp [p]
    · have reach : target ≤ charge q+scoreSum charge qs.reverse := by
        simp only [target,total,scoreSum_reverse,scoreSum_cons]
        linarith only [markFit]
      obtain ⟨revTail,pivot,revMid,split,before,after⟩ :=
        crossing charge qs.reverse (lt_of_not_ge fits) reach
      have forward : qs = revMid.reverse ++ pivot :: revTail.reverse := by
        have rev := congrArg List.reverse split
        simpa [List.reverse_append,List.reverse_cons,List.append_assoc] using rev
      let p : Pieces (q::qs) := ⟨[q],revMid.reverse,pivot::revTail.reverse,by simp [forward]⟩
      have low : charge q+scoreSum charge revTail.reverse < target := by simpa using before
      have high : target ≤ charge q+scoreSum charge revTail.reverse+charge pivot := by
        simpa using after
      have boundHead : charge pivot ≤ charge q :=
        (List.pairwise_cons.mp order).1 pivot (by simp [forward])
      have boundTail : charge pivot < gross-total+scoreSum charge revTail.reverse := by
        have join : q::qs = ([q]++revMid.reverse)++pivot::revTail.reverse := by simp [forward]
        have env := join ▸ envelope
        have h := pivot_le_deficit_add_tail cap env
        rw [←join] at h
        exact h
      have read : p.rowScore charge = charge q+scoreSum charge revTail.reverse+charge pivot := by
        simp [p,Pieces.rowScore]
        linarith
      have excess : p.rowScore charge+(gross-total) < 3*(gross-longCap)/2 := by
        rw [read]
        unfold target at low
        linarith only [low,boundTail,boundHead]
      refine ⟨p,.tail q pivot revTail.reverse rfl rfl low high,?_,?_,fun _ => excess⟩
      · have balance := p.score_balance charge
        rw [read] at balance
        unfold target total at high
        linarith only [balance,high]
      · exact (show p.rowScore charge ≤ 3*(gross-longCap)/2 by
          linarith only [excess,totalGross]).trans (le_max_right _ _)

#print axioms pivot_le_deficit_add_tail
#print axioms select

end OppermannP2.HeadTailSelector
