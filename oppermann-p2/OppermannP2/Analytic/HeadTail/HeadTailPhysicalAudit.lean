import OppermannP2.Analytic.HeadTail.HeadTailSelectorAudit
import OppermannP2.Analytic.ScoreSievePhysicalFootprint
import OppermannP2.Analytic.ScoreSieveShiftedAssembly

/-! Physical scales for the head-and-tail selector on actual Euler words. -/
namespace OppermannP2.HeadTailPhysical

open Real ScoreSieveScoreGeometry ScoreSievePhysicalFootprint ScoreSieveFirstLayer
open ScoreSieveDyadicBudget (gross)
open EulerScoreLaw (charge charge_mono delta law)
open LegendreP2.NestedWeights (accepted)
open private level_geometry log_prod_bounds from OppermannP2.Analytic.ScoreSievePhysicalFootprint

noncomputable section

/-- Words already fitting the long axis use no short factors. Every
other word uses the head and the shortest sufficient suffix. -/
inductive Route (mark cap : ℝ) {xs : List ℕ} (parts : Pieces xs) : Prop
  | long_only (fits : mark+scoreSum eulerCharge xs ≤ cap)
      (pre : parts.pre = []) (mid : parts.mid = xs) (suf : parts.suf = [])
  | split (exceeds : cap < mark+scoreSum eulerCharge xs)
      (chosen : HeadTailSelector.Route eulerCharge (mark+scoreSum eulerCharge xs-cap) parts)

/-- Split a shifted accepted word with an actual mark and normalized long cap.
A singleton short axis uses the prime cutoff without grid rounding. -/
theorem select_euler {X B : ℝ} (xp : 0 < X) (height : 1000 ≤ log X)
    {xs : List ℕ} {p cap shift : ℕ} {terminal : ℕ → ℤ} {checked : Bool}
    (level : ValidLevel X p cap) (mode : checked = false → p=1)
    (mark_fit : log (p:ℝ) ≤ B*log X)
    (ordinary : ∀ q∈xs, q∈primesBelow (exp ((31/250:ℝ)*log X)))
    (choices : ∀ q∈xs, ∃ w>0, (terminal q,w)∈law q)
    (ordered : xs.Pairwise (· ≥ ·))
    (accept : accepted (fun l q => l-charge q) (fun l q => terminal q < l)
      ((cap-shift : ℕ) : ℤ) checked xs) :
    ∃ parts : Pieces xs,
      Route (log (p:ℝ)) (B*log X) parts ∧
      (columnFactor parts p:ℝ) ≤ X^B ∧
      (rowFactor parts:ℝ) ≤ X^(max (31/250:ℝ) (3*(gross-B)/2)) ∧
      (rowFactor parts:ℝ)*(columnFactor parts p:ℝ) ≤ X^gross := by
  let L := log X
  let t := log (p:ℝ)
  let G := gross*L
  let b := B*L
  let u : ℝ := 31/250
  let Q := max u (3*(gross-B)/2)
  let budget := delta*(cap:ℝ)
  have lpos : 0 < L := by dsimp only [L]; linarith only [height]
  obtain ⟨pPos,_,_,levGross,_⟩ := level_geometry height level
  have tPos : (0:ℝ) < p := Nat.cast_pos.mpr pPos
  have princ (q : ℕ) (hq : q∈xs) :=
    ((primesBelow_spec (exp (u*L))).complete q).mp (ordinary q hq)
  have qPos (q : ℕ) (hq : q∈xs) : 0 < (q:ℝ) := Nat.cast_pos.mpr (princ q hq).1.pos
  have q3 (q : ℕ) (hq : q∈xs) : 3 ≤ q := (princ q hq).2.1
  have logq (q : ℕ) (hq : q∈xs) : log (q:ℝ) ≤ u*L := by
    have h := log_le_log (qPos q hq) (princ q hq).2.2.le
    rwa [log_exp] at h
  have nonneg (q : ℕ) (_ : q∈xs) : 0 ≤ eulerCharge q := by
    change 0 ≤ delta*(charge q:ℝ)
    unfold charge
    positivity
  have qCap (q : ℕ) (hq : q∈xs) : eulerCharge q ≤ u*L+delta :=
    (charge_rounding (q3 q hq)).2.trans (add_le_add_left (logq q hq) _)
  have charges : xs.Pairwise (fun a z => charge z ≤ charge a) :=
    ordered.imp fun h => charge_mono h
  have scaled : xs.Pairwise (fun a z => eulerCharge z ≤ eulerCharge a) :=
    charges.imp (fun h => mul_le_mul_of_nonneg_left (by exact_mod_cast h) (by norm_num : 0 ≤ delta))
  have restored := ScoreSieveShiftedAssembly.accepted_mono
    (by exact_mod_cast Nat.sub_le cap shift : ((cap-shift : ℕ) : ℤ) ≤ (cap : ℤ)) accept
  have env := accepted_envelope height level mode ordinary choices charges restored
  have budget0 : 0 ≤ budget := by dsimp [budget]; positivity
  have total := scoreSum_le_budget budget0 nonneg env
  have selected : ∃ parts : Pieces xs, Route t b parts ∧
      t+scoreSum eulerCharge parts.mid ≤ b ∧
      (parts.suf ≠ [] → parts.rowScore eulerCharge < 3*(G-b)/2) := by
    by_cases small : t+scoreSum eulerCharge xs ≤ b
    · let parts : Pieces xs := ⟨[],xs,[],by simp⟩
      exact ⟨parts,.long_only small rfl rfl rfl,small,by simp [parts]⟩
    · have factor0 : 0 ≤ u*L+delta := by
        unfold u
        norm_num [delta]
        linarith only [lpos]
      obtain ⟨parts,route,cl,_,debit⟩ :=
        HeadTailSelector.select budget0 factor0 mark_fit levGross scaled nonneg qCap env
      refine ⟨parts,.split (lt_of_not_ge small) route,cl,fun hasSuf => ?_⟩
      have tail := debit hasSuf
      change parts.rowScore eulerCharge+(G-(t+scoreSum eulerCharge xs)) < 3*(G-b)/2 at tail
      change t+budget ≤ G at levGross
      linarith only [tail,total,levGross]
  obtain ⟨parts,route,col,tail⟩ := selected
  have mid_mem (q : ℕ) (hq : q∈parts.mid) : q∈xs := by rw [parts.join]; simp [hq]
  have pre_mem (q : ℕ) (hq : q∈parts.pre) : q∈xs := by rw [parts.join]; simp [hq]
  have suf_mem (q : ℕ) (hq : q∈parts.suf) : q∈xs := by rw [parts.join]; simp [hq]
  have nat_pos (q : ℕ) (hq : q∈xs) : 1 ≤ q := (by decide : 1 ≤ 3).trans (q3 q hq)
  have prodPos : 0 < (xs.prod:ℝ) := Nat.cast_pos.mpr (LegendreP2.NestedGeometry.prod_pos nat_pos)
  have midPos : 0 < (parts.mid.prod:ℝ) :=
    Nat.cast_pos.mpr (LegendreP2.NestedGeometry.prod_pos (fun q hq => nat_pos q (mid_mem q hq)))
  obtain ⟨srPos,lgPos⟩ := factors_pos parts pPos nat_pos
  have sPos : 0 < (rowFactor parts:ℝ) := Nat.cast_pos.mpr srPos
  have cPos : 0 < (columnFactor parts p:ℝ) := Nat.cast_pos.mpr lgPos
  have colLog : log (columnFactor parts p:ℝ) ≤ b := by
    have h := (log_prod_bounds fun q hq => q3 q (mid_mem q hq)).1
    rw [columnFactor,Nat.cast_mul,log_mul tPos.ne' midPos.ne']
    exact (add_le_add_right h t).trans col
  have preShape : parts.pre=[] ∨ ∃ q, parts.pre=[q] := by
    cases route with
    | long_only _ hp _ _ => exact Or.inl hp
    | split _ chosen =>
      cases chosen with
      | empty _ hp _ => exact Or.inl hp
      | head q hp _ _ => exact Or.inr ⟨q,hp⟩
      | tail q _ _ hp _ _ _ => exact Or.inr ⟨q,hp⟩
  have rowLog : log (rowFactor parts:ℝ) ≤ Q*L := by
    have fromU : u*L ≤ Q*L := mul_le_mul_of_nonneg_right (le_max_left _ _) lpos.le
    by_cases empty : parts.suf=[]
    · rcases preShape with no|⟨q,head⟩
      · simpa only [rowFactor,no,empty,List.prod_nil,mul_one,Nat.cast_one,log_one] using
          (mul_nonneg (le_trans (by norm_num [u] : 0 ≤ u) (le_max_left u _)) lpos.le)
      · have hq := pre_mem q (by simp [head])
        simpa only [rowFactor,head,empty,List.prod_cons,List.prod_nil,mul_one] using
          (logq q hq).trans fromU
    · have h := (log_prod_bounds (xs:=parts.pre++parts.suf) (fun q hq =>
        (List.mem_append.mp hq).elim (fun h' => q3 q (pre_mem q h')) (fun h' => q3 q (suf_mem q h')))).1
      have rowBound : log (rowFactor parts:ℝ) ≤ parts.rowScore eulerCharge := by
        simpa only [rowFactor,Pieces.rowScore,List.prod_append,scoreSum_append] using h
      have scaledBound : 3*(G-b)/2 ≤ Q*L := by
        calc
          _ = (3*(gross-B)/2)*L := by dsimp [G,b]; ring
          _ ≤ _ := mul_le_mul_of_nonneg_right (le_max_right _ _) lpos.le
      exact rowBound.trans ((tail empty).le.trans scaledBound)
  refine ⟨parts,route,?_,?_,?_⟩
  · rw [rpow_def_of_pos xp]
    apply (log_le_iff_le_exp cPos).mp
    simpa only [b,L,mul_comm] using colLog
  · change (rowFactor parts:ℝ) ≤ X^Q
    rw [rpow_def_of_pos xp]
    apply (log_le_iff_le_exp sPos).mp
    simpa only [L,mul_comm] using rowLog
  · rw [product_of_parts,rpow_def_of_pos xp]
    apply (log_le_iff_le_exp (mul_pos tPos prodPos)).mp
    rw [log_mul tPos.ne' prodPos.ne']
    have h := (log_prod_bounds q3).1
    change t+budget ≤ G at levGross
    change scoreSum eulerCharge xs ≤ budget at total
    change t+log (xs.prod:ℝ) ≤ L*gross
    unfold G at levGross
    linarith only [h,total,levGross]

/-- With no tail the head is needed precisely when the column fits by
itself but would exceed the cap if the head were returned to it. -/
theorem head_route_iff (mark cap : ℝ) (head : ℕ) (mid : List ℕ) :
    Route mark cap (⟨[head],mid,[],rfl⟩ : Pieces ([head]++mid++[])) ↔
      mark+scoreSum eulerCharge mid ≤ cap ∧
      cap < mark+scoreSum eulerCharge mid+eulerCharge head := by
  constructor
  · intro route
    cases route with
    | long_only _ impossible _ _ => simp at impossible
    | split exceeds chosen =>
      cases chosen with
      | empty _ impossible _ => simp at impossible
      | head q hpre _ enough =>
        have same : head = q := by simpa using hpre
        subst q
        simp only [List.append_nil,List.singleton_append,scoreSum_cons] at exceeds enough
        exact ⟨by linarith only [enough],by linarith only [exceeds]⟩
      | tail _ _ _ _ impossible _ _ => simp at impossible
  · rintro ⟨fits,strict⟩
    apply Route.split
    · simp only [List.append_nil,List.singleton_append,scoreSum_cons]
      linarith only [strict]
    · apply HeadTailSelector.Route.head head rfl rfl
      simp only [List.append_nil,List.singleton_append,scoreSum_cons]
      linarith only [fits]

/-- For a nonempty tail only the last selected factor enters the cross-axis
cut test. The other selected factors need only have nonnegative charge. -/
theorem tail_route_iff (mark cap : ℝ) (head pivot : ℕ) (mid tail : List ℕ) :
    Route mark cap (⟨[head],mid,pivot::tail,rfl⟩ : Pieces ([head]++mid++pivot::tail)) ↔
      mark+scoreSum eulerCharge mid ≤ cap ∧
      cap < mark+scoreSum eulerCharge mid+eulerCharge pivot := by
  constructor
  · intro route
    cases route with
    | long_only _ impossible _ _ => simp at impossible
    | split _ chosen =>
      cases chosen with
      | empty _ impossible _ => simp at impossible
      | head _ _ impossible _ => simp at impossible
      | tail q r rest hpre hsuf hbelow hreach =>
        have same : head = q := by simpa using hpre
        obtain ⟨samePivot,sameTail⟩ : pivot = r ∧ tail = rest := by simpa using hsuf
        subst q
        subst r
        subst rest
        simp only [scoreSum_append,scoreSum_cons,scoreSum_nil,add_zero] at hbelow hreach
        exact ⟨by linarith only [hreach],by linarith only [hbelow]⟩
  · rintro ⟨fits,strict⟩
    have head_nonneg (q : ℕ) : 0 ≤ eulerCharge q := by
      change 0 ≤ delta*(charge q:ℝ)
      unfold charge
      positivity
    have tail_nonneg : 0 ≤ scoreSum eulerCharge tail :=
      scoreSum_nonneg (fun q _ => head_nonneg q)
    apply Route.split
    · simp only [scoreSum_append,scoreSum_cons,scoreSum_nil,add_zero]
      linarith only [strict,head_nonneg head,tail_nonneg]
    · apply HeadTailSelector.Route.tail head pivot tail rfl rfl
      · simp only [scoreSum_append,scoreSum_cons,scoreSum_nil,add_zero]
        linarith only [strict]
      · simp only [scoreSum_append,scoreSum_cons,scoreSum_nil,add_zero]
        linarith only [fits]

/-- Close to the largest allowed short score, the head and last selected
tail factor both lie in a narrow interval about half the available gap. -/
theorem near_pair_of_tail {d deficit head tail pivot : ℝ}
    (before : head+tail < d-deficit) (ordered : pivot ≤ head)
    (pivot_cap : pivot ≤ tail+deficit) :
    let excess := 3*d/2-(head+tail+pivot)-deficit
    d/2-excess < pivot ∧ pivot ≤ head ∧ head < d/2+excess := by
  dsimp only
  exact ⟨by linarith only [before],ordered,by linarith only [before,pivot_cap]⟩

/-- At square-root window length the occupied boxes give all three
normalized reciprocal moments the same power saving. -/
theorem balanced_exponents {L long short : ℝ}
    (long_bound : long ≤ (9/20)*L) (short_bound : short ≤ (3/20)*L)
    (area_bound : long+short ≤ (11/20)*L) :
    (long-L/2)/2 ≤ -L/40 ∧
      L/4+long/2+short-5*L/8 ≤ -L/40 ∧
      -L/4+5*long/4+3*short/2-L/2 ≤ -L/40 := by
  exact ⟨by linarith only [long_bound],by linarith only [short_bound,area_bound],
    by linarith only [short_bound,area_bound]⟩

#print axioms select_euler
#print axioms head_route_iff
#print axioms tail_route_iff
#print axioms near_pair_of_tail
#print axioms balanced_exponents

end
end OppermannP2.HeadTailPhysical
