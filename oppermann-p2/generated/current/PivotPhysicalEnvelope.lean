import PivotRectangleSupport
import OccupiedBoxGeometry
import PivotSmoothSupport
import Batteries.Tactic.OpenPrivate

/-! The physical comparison masks imply their charged, ordered joined
word. The envelope therefore applies before the common-divisor fold. -/

namespace OppermannP2.PivotPhysicalEnvelope

open Finset Real TentTailCount
open LegendreP2.FullScore (Cell)
open LegendreP2.NestedWeights (accepted)
open LegendreP2.NestedGeometry («after»)
open EulerScoreLaw (law charge delta)
open ScoreSievePhysicalAxes (ordinarySet markCap markChecked mem_ordinarySet)
open ScoreSievePhysicalPackets (rowWord columnWord mark row_word_prime mem_col_word)
open ScoreSieveWordMasks (actualKey charge_le_of_key_le)
open ScoreSieveShiftedAssembly (accepted_mono capAt)
open ScoreSieveLevels (base marked)
open ScoreSieveScoreGeometry (Pieces Envelope scoreSum)
open ScoreSievePhysicalFootprint (eulerCharge)
open HeadTailPhysicalCuts (WeakOrder columnLevel columnMode suffixMode)
open HeadTailCoefficient (Checks)
open TailHeight (height2 height2_log)
open ShiftedTailTransport PivotRectangleSupport
open private short_read_at from ShiftedTailTransport
open private pieces from OppermannP2.Analytic.HeadTail.HeadTailPhysicalCutsAudit
open private mark_gross word_envelope from OccupiedBoxGeometry
open scoped Classical

noncomputable section

private theorem accepted_drop_prefix {terminal : ℕ → ℤ} (prefixWord tail : List ℕ)
    {level : ℤ} {mode : Bool} (pass : accepted (fun l q => l-charge q)
      (fun l q => terminal q < l) level mode (prefixWord++tail)) :
    accepted (fun l q => l-charge q) (fun l q => terminal q < l)
      (level-(prefixWord.map charge).sum) («after» mode prefixWord) tail := by
  induction prefixWord generalizing level mode with
  | nil => simpa only [List.nil_append,List.map_nil,List.sum_nil,sub_zero,«after»] using pass
  | cons q rest ih =>
    have suffix : accepted (fun l q => l-charge q) (fun l q => terminal q < l)
        (level-charge q) (!mode) (rest++tail) := pass.2
    simpa only [List.map_cons,List.sum_cons,sub_sub,«after»] using ih suffix

private theorem column_level_le (n s c : ℕ) : columnLevel n s c ≤ markCap (reference n) (mark n c) := by
  by_cases unit : mark n c=1 <;> simp [columnLevel,capAt,markCap,unit,logReference]

private theorem charge_sum_cast (xs : List ℕ) :
    scoreSum eulerCharge xs = delta*((xs.map charge).sum:ℤ) := by
  induction xs with
  | nil => simp [scoreSum]
  | cons q qs ih =>
    rw [ScoreSieveScoreGeometry.scoreSum_cons,ih,List.map_cons,List.sum_cons,Int.cast_add,mul_add]
    rfl

private theorem suffix_cubic_to_gross {n s c q : ℕ} {terminal : ℕ → ℤ}
    (choices : ∀ p ∈ ordinarySet (reference n), ∃ w>0,(terminal p,w)∈law p)
    (hq : q ∈ ordinarySet (reference n))
    (gross : log (mark n c:ℝ)+delta*(markCap (reference n) (mark n c):ℝ) ≤ 0.55*logReference n)
    (prefixWord tail : List ℕ)
    (test : accepted (fun l q => l-charge q) (fun l q => terminal q < l)
      ((columnLevel n s c:ℤ)-(prefixWord.map charge).sum) true (q::tail)) :
    log (mark n c:ℝ)+scoreSum eulerCharge prefixWord+3*eulerCharge q ≤ 0.55*logReference n := by
  obtain ⟨w,hw,entry⟩ := choices q hq
  have cubic := EulerScoreLaw.terminal_support (mem_ordinarySet.mp hq).2.1 entry hw
  have checked := test.1 rfl
  have level : (columnLevel n s c:ℤ) ≤ (markCap (reference n) (mark n c):ℤ) := by
    exact_mod_cast column_level_le n s c
  have debit : (prefixWord.map charge).sum+3*charge q ≤ (markCap (reference n) (mark n c):ℤ) := by
    linarith only [cubic,checked,level]
  have realDebit : ((prefixWord.map charge).sum:ℝ)+3*(charge q:ℝ) ≤
      (markCap (reference n) (mark n c):ℝ) := by exact_mod_cast debit
  have scaled := mul_le_mul_of_nonneg_left realDebit (show 0 ≤ delta by norm_num [delta])
  rw [mul_add,show delta*(3*(charge q:ℝ)) = 3*(delta*(charge q:ℝ)) by ring] at scaled
  rw [charge_sum_cast]
  change log (mark n c:ℝ)+delta*((prefixWord.map charge).sum:ℤ)+3*(delta*(charge q:ℝ)) ≤ _
  calc
    _ = log (mark n c:ℝ)+(delta*((prefixWord.map charge).sum:ℤ)+3*(delta*(charge q:ℝ))) := by ring
    _ ≤ log (mark n c:ℝ)+delta*(markCap (reference n) (mark n c):ℝ) := add_le_add_right scaled _
    _ ≤ _ := gross

/-- The extra charge retained by the full marked selector is available
on a passing pair. Both the route and the shifted test are read on the
same physical word, with any repeated factor left in that word. -/
theorem passing_pair_envelope {n s m c : ℕ} {boundary : ℝ} {terminal : ℕ → ℤ} {k : Cell}
    {C : Cuts n false} (chart : RetainsTests n s boundary terminal k C)
    (height : 1 ≤ logReference n) (large : 3 ≤ cutoff n)
    (choices : ∀ p ∈ ordinarySet (reference n), ∃ w>0,(terminal p,w)∈law p)
    (hm : m ∈ tailRowsAt n boundary terminal k)
    (hc : c ∈ tailColsAt n boundary terminal k false)
    (pass : testsAt n s boundary terminal C m c) :
    ∃ rest : List ℕ, rowWord m = headPrime m :: pivotPrime m :: rest ∧
      let p := mark n c
      let mid := columnWord n c
      let xs := [headPrime m] ++ mid ++ pivotPrime m :: rest
      let B := delta*(markCap (reference n) p:ℝ)
      0 < p ∧ 0 ≤ B ∧ log (p:ℝ)+B ≤ 0.55*logReference n ∧
      (∀ q ∈ xs,q ∈ ordinarySet (reference n)) ∧
      xs.Pairwise (fun q r => charge r ≤ charge q) ∧
      HeadTailPhysical.Route (log (p:ℝ)) (boundary*logReference n)
        (⟨[headPrime m],mid,pivotPrime m :: rest,rfl⟩ : Pieces xs) ∧
      accepted (fun l q => l-charge q) (fun l q => terminal q < l)
        (columnLevel n s c:ℤ) (columnMode n c) xs ∧ Envelope eulerCharge B xs := by
  obtain ⟨rv,_,_,rest,word⟩ := short_read_at large hm
  obtain ⟨checked,order⟩ := (chart m hm c hc).mp pass
  let p := mark n c
  let mid := columnWord n c
  let xs := [headPrime m] ++ mid ++ pivotPrime m :: rest
  let B := delta*(markCap (reference n) p:ℝ)
  have shortOrd (q : ℕ) (hq : q ∈ headPrime m :: pivotPrime m :: rest) :
      q ∈ ordinarySet (reference n) := row_word_prime rv (word.symm ▸ hq)
  have ordinary (q : ℕ) (hq : q ∈ xs) : q ∈ ordinarySet (reference n) := by
    simp only [xs,List.mem_append,List.mem_singleton] at hq
    rcases hq with (same | middle) | suffix
    · exact shortOrd q (by simp [same])
    · exact (mem_col_word.mp middle).2
    · exact shortOrd q (List.mem_cons_of_mem (headPrime m) suffix)
  have keyOrder : xs.Pairwise (fun q r => actualKey terminal r ≤ actualKey terminal q) := by
    change (((rowWord m).take 1) ++ mid ++ (rowWord m).drop 1).Pairwise _ at order
    simpa only [word,xs,List.take_succ_cons,List.take_zero,List.drop_succ_cons,List.drop_zero] using order
  have charges : xs.Pairwise (fun q r => charge r ≤ charge q) :=
    keyOrder.imp_of_mem fun hq hr compare =>
      charge_le_of_key_le (mem_ordinarySet.mp (ordinary _ hr)).1
        (mem_ordinarySet.mp (ordinary _ hq)).1
        (choices _ (ordinary _ hr)) (choices _ (ordinary _ hq)) compare
  have relation := checked.route
  change HeadTailPhysical.Route (log (p:ℝ)) (boundary*logReference n) (pieces (rowWord m) mid) at relation
  rw [word] at relation
  have acceptedWord := checked.passes
  change accepted (fun l q => l-charge q) (fun l q => terminal q < l)
    (columnLevel n s c:ℤ) (columnMode n c) (((rowWord m).take 1) ++ mid ++ (rowWord m).drop 1) at acceptedWord
  have passed : accepted (fun l q => l-charge q) (fun l q => terminal q < l)
      (columnLevel n s c:ℤ) (columnMode n c) xs := by
    simpa only [word,xs,List.take_succ_cons,List.take_zero,List.drop_succ_cons,List.drop_zero] using acceptedWord
  have offset : columnLevel n s c = markCap (reference n) p-s := by
    change columnLevel n s c = markCap (reference n) (mark n c)-s
    by_cases unit : mark n c=1 <;> simp [columnLevel,capAt,markCap,unit,logReference]
  have restored : accepted (fun l q => l-charge q) (fun l q => terminal q < l)
      (markCap (reference n) p:ℤ) (markChecked p) xs := by
    rw [offset] at passed
    exact accepted_mono (by exact_mod_cast Nat.sub_le (markCap (reference n) p) s) passed
  have legal : p ∈ ScoreSievePhysicalAxes.allMarks (reference n) := checked.mark
  have Lp : 0 < logReference n := by linarith only [height]
  obtain ⟨pp,gross⟩ := mark_gross Lp legal
  have env := word_envelope height charges ordinary choices restored
  have b0 : 0 ≤ B := by unfold B; positivity
  exact ⟨rest,word,pp,b0,gross,ordinary,charges,relation,passed,env⟩

/-- The physical charged-word readout applies on the entire upper
height range used by the anchored positive moment. -/
theorem passing_pair_envelope_at1100 {n s m c : ℕ} {terminal : ℕ → ℤ} {k : Cell}
    {C : Cuts n false} (chart : RetainsTests n s 0.4444 terminal k C)
    (height : 1100 ≤ height2 n) (large : 3 ≤ cutoff n)
    (choices : ∀ p ∈ ordinarySet (reference n), ∃ w>0,(terminal p,w)∈law p)
    (hm : m ∈ tailRowsAt n 0.4444 terminal k)
    (hc : c ∈ tailColsAt n 0.4444 terminal k false)
    (pass : testsAt n s 0.4444 terminal C m c) :
    ∃ rest : List ℕ, rowWord m = headPrime m :: pivotPrime m :: rest ∧
      let p := mark n c
      let mid := columnWord n c
      let xs := [headPrime m] ++ mid ++ pivotPrime m :: rest
      let B := delta*(markCap (reference n) p:ℝ)
      0 < p ∧ 0 ≤ B ∧ log (p:ℝ)+B ≤ 0.55*logReference n ∧
      (∀ q ∈ xs,q ∈ ordinarySet (reference n)) ∧
      xs.Pairwise (fun q r => charge r ≤ charge q) ∧
      HeadTailPhysical.Route (log (p:ℝ)) (0.4444*logReference n)
        (⟨[headPrime m],mid,pivotPrime m :: rest,rfl⟩ : Pieces xs) ∧
      accepted (fun l q => l-charge q) (fun l q => terminal q < l)
        (columnLevel n s c:ℤ) (columnMode n c) xs ∧ Envelope eulerCharge B xs := by
  have lower : 1 ≤ logReference n := by
    rw [←height2_log]
    have cap := mul_le_mul_of_nonneg_right height (log_nonneg (by norm_num : (1:ℝ)≤2))
    linarith only [cap,Real.log_two_gt_d9]
  exact passing_pair_envelope chart lower large choices hm hc pass

/-- A checked pivot spends its cubic charge. If it is unchecked, the
next factor spends its cubic charge after the pivot has been debited. -/
theorem charged_suffix_tests {n s m c : ℕ} {terminal : ℕ → ℤ} (rest : List ℕ)
    (choices : ∀ p ∈ ordinarySet (reference n), ∃ w>0,(terminal p,w)∈law p)
    (ordinary : ∀ q ∈ [headPrime m] ++ columnWord n c ++ pivotPrime m :: rest,
      q ∈ ordinarySet (reference n))
    (gross : log (mark n c:ℝ)+delta*(markCap (reference n) (mark n c):ℝ) ≤ 0.55*logReference n)
    (passed : accepted (fun l q => l-charge q) (fun l q => terminal q < l)
      (columnLevel n s c:ℤ) (columnMode n c) ([headPrime m] ++ columnWord n c ++ pivotPrime m :: rest)) :
    let spent := log (mark n c:ℝ)+eulerCharge (headPrime m)+scoreSum eulerCharge (columnWord n c)
    (suffixMode n c=true → spent+3*eulerCharge (pivotPrime m) ≤ 0.55*logReference n) ∧
    (suffixMode n c=false → ∀ q tail,rest=q::tail →
      spent+eulerCharge (pivotPrime m)+3*eulerCharge q ≤ 0.55*logReference n) := by
  intro spent
  let pre := [headPrime m] ++ columnWord n c
  have suffix := accepted_drop_prefix pre (pivotPrime m :: rest) passed
  have modeEq : «after» (columnMode n c) pre = suffixMode n c := rfl
  rw [modeEq] at suffix
  constructor
  · intro checked
    rw [checked] at suffix
    have h := suffix_cubic_to_gross choices (ordinary _ (by simp)) gross pre rest suffix
    simpa only [pre,spent,ScoreSieveScoreGeometry.scoreSum_append,
      ScoreSieveScoreGeometry.scoreSum_cons,ScoreSieveScoreGeometry.scoreSum_nil,add_zero,add_assoc] using h
  · intro unchecked q tail remains
    have qmem : q ∈ pre++pivotPrime m :: rest := by simp [remains]
    rw [unchecked,remains] at suffix
    have next : accepted (fun l q => l-charge q) (fun l q => terminal q < l)
        ((columnLevel n s c:ℤ)-((pre++[pivotPrime m]).map charge).sum) true (q::tail) := by
      simpa only [List.map_append,List.sum_append,List.map_cons,List.map_nil,List.sum_cons,List.sum_nil,
        add_zero,←sub_sub,Bool.not_false] using suffix.2
    have h := suffix_cubic_to_gross choices (ordinary _ qmem) gross (pre++[pivotPrime m]) tail next
    simpa only [pre,spent,ScoreSieveScoreGeometry.scoreSum_append,
      ScoreSieveScoreGeometry.scoreSum_cons,ScoreSieveScoreGeometry.scoreSum_nil,add_zero,add_assoc] using h

/-- The shortest tail crossing gives two different margins from a
single actual accepted word, one for the pair and one for the residual. -/
theorem routed_charge_margins {markLog cap total budget : ℝ} {head pivot : ℕ} {mid rest : List ℕ}
    (b0 : 0 ≤ budget) (gross : markLog+budget ≤ total)
    (route : HeadTailPhysical.Route markLog cap
      (⟨[head],mid,pivot::rest,rfl⟩ : Pieces ([head]++mid++pivot::rest)))
    (envelope : Envelope eulerCharge budget ([head]++mid++pivot::rest)) :
    let H := eulerCharge head
    let T := eulerCharge pivot
    let C := markLog+scoreSum eulerCharge mid
    let V := scoreSum eulerCharge rest
    let D := total-(C+H+T+V)
    0 ≤ D ∧ cap < C+T ∧ H+T < total-cap ∧ H+V < total-cap-D := by
  intro H T C V D
  let word := [head]++mid++pivot::rest
  have sum_eq : markLog+scoreSum eulerCharge word = C+H+T+V := by
    simp only [word,ScoreSieveScoreGeometry.scoreSum_append,ScoreSieveScoreGeometry.scoreSum_cons,
      ScoreSieveScoreGeometry.scoreSum_nil,add_zero,H,T,C,V]
    ring
  have budgetBound := ScoreSieveScoreGeometry.scoreSum_le_budget b0
    (fun q _ => by
      change 0 ≤ delta*(charge q:ℝ)
      unfold charge
      positivity) envelope
  have D0 : 0 ≤ D := by dsimp only [D]; linarith only [gross,budgetBound,sum_eq]
  have before : H+V < markLog+scoreSum eulerCharge word-cap := by
    cases route with
    | long_only _ none _ _ => simp at none
    | split _ chosen =>
      cases chosen with
      | empty _ none _ => simp at none
      | head _ _ none _ => simp at none
      | tail q x tail hp hs small _ =>
        have eh : head=q := (List.cons.inj hp).1
        have ex : pivot=x := (List.cons.inj hs).1
        have et : rest=tail := (List.cons.inj hs).2
        simpa only [H,V,word,←eh,←ex,←et] using small
  have cross : cap < C+T := by linarith only [before,sum_eq]
  have pivotCap := HeadTailSelector.pivot_le_deficit_add_tail (before := [head]++mid)
    (q := pivot) («after» := rest) gross envelope
  change T < total-(markLog+scoreSum eulerCharge word)+V at pivotCap
  rw [sum_eq] at pivotCap
  have capBound : T ≤ V+D := by dsimp only [D]; linarith only [pivotCap]
  have budgetEq : D+H+T+C+V=total := by dsimp only [D]; ring
  obtain ⟨residual,pair⟩ := PivotSmoothSupport.routed_head_bounds budgetEq cross capBound
  exact ⟨D0,cross,pair,residual⟩

#print axioms passing_pair_envelope
#print axioms passing_pair_envelope_at1100
#print axioms charged_suffix_tests
#print axioms routed_charge_margins

end
end OppermannP2.PivotPhysicalEnvelope
