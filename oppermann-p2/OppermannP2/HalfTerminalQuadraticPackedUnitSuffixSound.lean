import OppermannP2.HalfTerminalQuadraticPackedUnitConstructSuffix
import OppermannP2.HalfTerminalQuadraticStateSuffix

/-! Direct physical interpretation of a checked packed suffix column. -/

namespace OppermannP2.HalfTerminalQuadratic.PackedUnitSuffixSound

open Finset LegendreP2 LegendreP2.FiniteSieve HalfJoint
open LegendreP2.FiniteSieve.SimdWords
open LegendreP2.Joint.Packed (view)
open LegendreP2.Joint.Terminal.Machine (unitValue)
open PackedUnitPrograms (Context RelativeCoordinate)
open PackedUnitStage (compile Endpoint CornerChecked exactStep)
open PackedUnitThin (Recipe Run)
open PackedUnitTruncation.MarkHigher1601 (unitRead)
open PackedUnitTruncation.Stage1601 (count)
open private lift localContext suffixRecipe suffixProgram from
  OppermannP2.HalfTerminalQuadraticPackedUnitConstructSuffix
open private Endpoint.at_address exact_le_truncation corner_at from
  OppermannP2.HalfTerminalQuadraticPackedUnitStage
open private child layer from OppermannP2.HalfTerminalQuadraticPackedUnitPrograms
open private hardAfter from OppermannP2.HalfTerminalQuadraticUpdate

set_option Elab.async false
set_option maxRecDepth 4500
set_option maxHeartbeats 0
noncomputable section
attribute [local irreducible] FiniteSieve.step

private def LegalPiece (ctx : Context) (m start stop : ℕ) (up : Bool) : Recipe → Prop
  | .truncation j => Endpoint ctx.group m j stop up ∧ PackedUnitPrograms.CorrectionChecked ctx j
  | .fallback => True
  | .neighbor => 0 < m
  | .corner code price => stop=start+1 ∧ CornerChecked ctx m up start code price

local instance (ctx : Context) (m start stop : ℕ) (up : Bool) (r : Recipe) :
    Decidable (LegalPiece ctx m start stop up r) := by
  cases r <;> unfold LegalPiece Endpoint CornerChecked PackedUnitPrograms.CorrectionChecked legal <;>
    infer_instance

def legalRuns (ctx : Context) (offset m : ℕ) (up : Bool) : ℕ → List Run → Bool
  | start, [] => decide (terminalHigh < start)
  | start, r::rs => if r.stop ≤ offset then legalRuns ctx offset m up start rs else
      decide (LegalPiece ctx m start r.stop up r.recipe) && legalRuns ctx offset m up r.stop rs

theorem legal_neighbor {ctx : Context} {offset m start : ℕ} {up : Bool} {r : Run} {rs : List Run}
    (inside : ¬r.stop ≤ offset) (done : legalRuns ctx offset m up start (r::rs)=true)
    (chosen : r.recipe=.neighbor) : 0 < m := by
  simp only [legalRuns,ite_eq_right inside,Bool.and_eq_true_iff,chosen] at done
  exact of_decide_eq_true done.1

structure Column (ctx : Context) (offset m : ℕ) (up : Bool) (word : ℕ) where
  runs : List Run
  legal : legalRuns ctx offset m up (max offset ((m+1)*ctx.group.score)) runs=true
  value : ctx.evaluateSuffix offset (suffixProgram ctx offset m up runs)=some word

def checkColumn (ctx : Context) (offset m : ℕ) (up : Bool) (runs : List Run) (word : ℕ) : Bool :=
  legalRuns ctx offset m up (max offset ((m+1)*ctx.group.score)) runs &&
    (ctx.evaluateSuffix offset (suffixProgram ctx offset m up runs)==some word)

def column_of_check {ctx : Context} {offset m word : ℕ} {up : Bool} {runs : List Run}
    (done : checkColumn ctx offset m up runs word=true) : Column ctx offset m up word :=
  ⟨runs,(Bool.and_eq_true_iff.mp done).1,beq_iff_eq.mp (Bool.and_eq_true_iff.mp done).2⟩

private def Bound (ctx : Context) (s m : ℕ) (up : Bool) (v : ℤ) : Prop :=
  (exactStep ctx).marks m s up ≤ v ∨
    fallbackAt HardReplay.base (unitRead ctx.saved).hard s m (ctx.group.score-944) up ≤ v ∨
    0 < m ∧ neighborAt (unitRead ctx.saved).hard s ((unitRead ctx.saved).marks (m-1) s up) up ≤ v

private theorem childrenRelative (g : Group) (w m j : ℕ) (up : Bool) :
    RelativeCoordinate (PackedUnitPrograms.accumulated g w m up j) := by
  have atLayer (k : ℕ) : RelativeCoordinate (layer g w m k up) := by
    have childAt : RelativeCoordinate (child w (m+k) (k*g.score) (FiniteSieve.flip up k)) := by
      unfold child
      by_cases keep : m+k<4
      · have tracked : m+k < 4 := keep
        simp only [ite_eq_left keep]
        generalize m+k=i at tracked ⊢
        interval_cases i <;> cases FiniteSieve.flip up k <;> simp [RelativeCoordinate,PackedProgram.slot]
      · cases FiniteSieve.flip up k <;>
          simp [keep,PackedUnitPrograms.residual,RelativeCoordinate,PackedProgram.slot]
    unfold layer
    split <;> exact childAt
  induction j with
  | zero => exact atLayer 0
  | succ j earlier => exact ⟨earlier,atLayer (j+1)⟩

private theorem recipeRelative (ctx : Context) (m : ℕ) (up : Bool) (r : Recipe) :
    RelativeCoordinate (suffixRecipe ctx m up r) := by
  cases r with
  | truncation j =>
    simp only [suffixRecipe,compile,RelativeCoordinate,true_and,and_true,PackedUnitPrograms.truncation]
    refine ⟨childrenRelative ctx.group ctx.previousWeight m j up,?_⟩
    unfold PackedUnitPrograms.correction
    split
    · simp only [PackedUnitPrograms.residual,RelativeCoordinate,true_and,and_true]
      omega
    · trivial
  | fallback =>
    cases up <;>
      simp [suffixRecipe,compile,RelativeCoordinate,PackedUnitPrograms.fallback,PackedUnitPrograms.residual]
  | neighbor =>
    simp only [suffixRecipe,compile,PackedUnitPrograms.neighbor,RelativeCoordinate,true_and,and_true]
    omega
  | corner => trivial

private theorem programRelative (ctx : Context) (offset m : ℕ) (up : Bool) (runs : List Run) :
    RelativeCoordinate (suffixProgram ctx offset m up runs) := by
  induction runs with
  | nil => trivial
  | cons r rs earlier =>
    unfold suffixProgram
    split
    · exact earlier
    · exact ⟨recipeRelative ctx m up r.recipe,earlier⟩

private theorem recipeBound {ctx : Context} {s m start stop : ℕ} {up : Bool} {r : Recipe}
    (valid : LegalPiece ctx m start stop up r) (same : 0 < ctx.group.score) (small : m < 4)
    (live : s ≤ terminalHigh) (active : (m+1)*ctx.group.score ≤ s)
    (first : start ≤ s) (last : s < stop) :
    Bound ctx s m up (unitValue (fun c i => digit (ctx.regs c) i) count s (suffixRecipe ctx m up r)) := by
  have fits : s<count := live.trans_lt (by decide)
  have notEarly : ¬s<(m+1)*ctx.group.score := not_lt_of_ge active
  cases r with
  | truncation j =>
    obtain ⟨legal,room⟩ := Endpoint.at_address valid.1 same last
    have top : s < terminalHigh+1-j*ctx.group.score := by omega
    have extra (less : j < ctx.group.size)
        (cost : channelResidual s m < ((j+1:ℕ):ℤ)*(ctx.group.score-944:ℕ)) :
        s+(j+1)*ctx.group.score < count := by
      have layer := legal.2.2 less cost
      have atMost := layer.trans ((min_le_right 5 _).trans (min_le_right ctx.group.size _))
      have mul := (Nat.le_div_iff_mul_le same).mp atMost
      exact (show s+(j+1)*ctx.group.score ≤ terminalHigh by omega).trans_lt (by decide)
    simp only [suffixRecipe,compile,unitValue,ite_eq_right notEarly,ite_eq_left top]
    rw [PackedUnitPrograms.truncation_at (room.trans_lt (by decide)) extra valid.2]
    exact Or.inl (exact_le_truncation legal)
  | fallback =>
    simp only [suffixRecipe,compile,unitValue,ite_eq_right notEarly,ite_eq_left (Nat.lt_succ_of_le live)]
    rw [PackedUnitPrograms.fallback_at]
    exact Or.inr (Or.inl le_rfl)
  | neighbor =>
    simp only [suffixRecipe,compile,unitValue,ite_eq_right notEarly,ite_eq_left (Nat.lt_succ_of_le live)]
    rw [PackedUnitPrograms.neighbor_at fits (by omega : m-1<4)]
    exact Or.inr (Or.inr ⟨valid,le_rfl⟩)
  | corner code price =>
    have address : s=start := by have equal := valid.1; omega
    subst s
    simp only [suffixRecipe,compile,unitValue,ite_eq_right notEarly,ite_eq_left (Nat.lt_succ_of_le live)]
    exact Or.inl (corner_at valid.2)

private theorem programBound {ctx : Context} {offset s m start : ℕ} {up : Bool} {runs : List Run}
    (valid : legalRuns ctx offset m up start runs=true) (same : 0 < ctx.group.score) (small : m < 4)
    (live : s ≤ terminalHigh) (active : (m+1)*ctx.group.score ≤ s)
    (_window : offset ≤ s) (first : start ≤ s) :
    Bound ctx s m up (unitValue (fun c i => digit (ctx.regs c) i) count s (suffixProgram ctx offset m up runs)) := by
  induction runs generalizing start with
  | nil =>
    have impossible : terminalHigh < start := of_decide_eq_true valid
    omega
  | cons r rs earlier =>
    by_cases past : r.stop ≤ offset
    · simp only [legalRuns,ite_eq_left past] at valid
      simpa only [suffixProgram,ite_eq_left past] using earlier valid first
    · simp only [legalRuns,ite_eq_right past,Bool.and_eq_true_iff] at valid
      simp only [suffixProgram,ite_eq_right past,unitValue]
      split
      · exact recipeBound (of_decide_eq_true valid.1) same small live active first (by assumption)
      · exact earlier valid.2 (by omega)

private theorem columnBound {ctx : Context} {offset s m word : ℕ} {up : Bool}
    (checked : Column ctx offset m up word) (same : 0 < ctx.group.score) (small : m < 4)
    (live : s ≤ terminalHigh) (window : offset ≤ s) (active : (m+1)*ctx.group.score ≤ s) :
    Bound ctx s m up (view word (s-offset)) := by
  rw [ctx.evalSuffix_view window (live.trans_lt (by decide))
    (programRelative ctx offset m up checked.runs) checked.value]
  exact programBound checked.legal same small live active window (max_le window active)

private theorem shifted_read {offset s : ℕ} (window : offset ≤ s) (word : ℕ) :
    digit (word <<< (SimdWords.width*offset)) s=digit word (s-offset) := calc
    digit (word <<< (SimdWords.width*offset)) s =
      digit (word <<< (SimdWords.width*offset)) (offset+(s-offset)) :=
      congrArg (digit _) (Nat.add_sub_of_le window).symm
    _ = digit (drop (word <<< (SimdWords.width*offset)) offset) (s-offset) := (digit_drop _ _ _).symm
    _ = digit word (s-offset) := congrArg (fun packed => digit packed (s-offset))
      (show drop (word <<< (SimdWords.width*offset)) offset=word from Nat.shiftLeft_shiftRight _ _)

private theorem lifted_read {offset s m : ℕ} (window : offset ≤ s) (state : PackedStage) (up : Bool) :
    (unitRead (lift offset state)).marks m s up=view (state.word m up) (s-offset) := by
  have word : (lift offset state).word m up=state.word m up <<< (SimdWords.width*offset) := by
    cases m with
    | zero => cases up <;> rfl
    | succ m =>
      cases m with
      | zero => cases up <;> rfl
      | succ m => cases m <;> cases up <;> rfl
  change view ((lift offset state).word m up) s=_
  rw [word,view,view,shifted_read window]

private theorem lifted_hard {offset s : ℕ} (window : offset ≤ s) (state : PackedStage) :
    (unitRead (lift offset state)).hard.pos s=(digit state.hard.a (s-offset):ℤ) ∧
      (unitRead (lift offset state)).hard.neg s=-(digit state.hard.b (s-offset):ℤ) := by
  change ((digit (state.hard.a <<< (SimdWords.width*offset)) s:ℤ)=_) ∧
    (-(digit (state.hard.b <<< (SimdWords.width*offset)) s:ℤ)=_)
  rw [shifted_read window state.hard.a,shifted_read window state.hard.b]
  exact ⟨rfl,rfl⟩

private theorem ordinaryHard_bound (g : Group) (top Q M s : ℕ) (h : Table) :
    (hardAfter top Q M g h).pos s ≤ (step Q top g h).pos s ∧
      (hardAfter top Q M g h).neg s=(step Q top g h).neg s := by
  refine ⟨?_,rfl⟩
  simp only [hardAfter]
  split
  · apply (min_le_left _ _).trans
    split <;> first | exact min_le_left _ _ | exact le_rfl
  · split <;> first | exact min_le_left _ _ | exact le_rfl

private theorem physical_column_of_offers {offset : ℕ} {n A lo : ℕ} {B P : Finset ℕ} {w : ℕ → ℝ}
    {p : PackedUnitBatch.Program} {before saved : PackedStage} {old : TerminalWords}
    (agreement : old.SameSuffix (unitRead (lift offset before)) offset)
    (reference : (old.advance HardReplay.base false Grid.Q p.previousLevel p.previousWeight p.occupancy p.group).Sound
      Grid.Q n A lo p.group.score false B P w)
    (hard : ∀ {d s},offset ≤ s → TerminalCell lo (B∪P) d s →
      hardMass Grid.Q n A d (B∪P) ≤ (unitRead (lift offset saved)).hard.pos s ∧
      -hardMass Grid.Q n A d (B∪P) ≤ (unitRead (lift offset saved)).hard.neg s)
    (base : ∀ {d s}, TerminalCell lo B d s → hardMass Grid.Q n A d B ≤ HardReplay.base.pos s)
    (cap : ∀ p'∈P,0 ≤ w p' ∧ w p' ≤ (p.group.score-944:ℕ))
    {d s m : ℕ} (above : offset ≤ s) (cell : TerminalCell lo (B∪P) d s)
    (small : m < 4) (active : (m+1)*p.group.score ≤ s) (up : Bool)
    (offer : ∀ i < 4, (i+1)*p.group.score ≤ s →
      Bound (localContext p offset before saved) s i up ((unitRead (lift offset saved)).marks i s up)) :
    signed Grid.Q n A d (jointWeight n A B P w (channelResidual s m)) up ≤
      (unitRead (lift offset saved)).marks m s up := by
  have actual (i : ℕ) (legal : i < 4) (reachable : (i+1)*p.group.score ≤ s) :
      signed Grid.Q n A d (jointWeight n A B P w (channelResidual s i)) up ≤
        (exactStep (localContext p offset before saved)).marks i s up := by
    have known := reference.marked cell legal (Or.inr reachable) up
    have equality := agreement.marked_eq above cell.live HardReplay.base false up
      Grid.Q p.previousLevel p.previousWeight p.occupancy i p.group
    rw [equality] at known
    exact known
  induction m with
  | zero =>
    rcases offer 0 small active with exact | fallback | ⟨bad,_⟩
    · exact (actual 0 small active).trans (Int.cast_le.mpr exact)
    · obtain ⟨p,n⟩ := hard above cell
      exact (fallbackAt_sound w _ _ cap (base cell.previous) p n).trans (Int.cast_le.mpr fallback)
    · omega
  | succ m earlier =>
    rcases offer (m+1) small active with exact | fallback | ⟨_,neighbor⟩
    · exact (actual (m+1) small active).trans (Int.cast_le.mpr exact)
    · obtain ⟨p,n⟩ := hard above cell
      exact (fallbackAt_sound w _ _ cap (base cell.previous) p n).trans (Int.cast_le.mpr fallback)
    · have reached := (Nat.mul_le_mul_right p.group.score (Nat.le_succ (m+1))).trans active
      obtain ⟨p,n⟩ := hard above cell
      exact (neighborAt_sound w _ _ (earlier (by omega) reached) p n).trans (Int.cast_le.mpr neighbor)

theorem physical_column {offset : ℕ} {n A lo : ℕ} {B P : Finset ℕ} {w : ℕ → ℝ}
    {p : PackedUnitBatch.Program} {before saved : PackedStage} {old : TerminalWords}
    (positive : 0 < p.group.score)
    (agreement : old.SameSuffix (unitRead (lift offset before)) offset)
    (reference : (old.advance HardReplay.base false Grid.Q p.previousLevel p.previousWeight p.occupancy p.group).Sound
      Grid.Q n A lo p.group.score false B P w)
    (hard : ∀ {d s},offset ≤ s → TerminalCell lo (B∪P) d s →
      hardMass Grid.Q n A d (B∪P) ≤ (unitRead (lift offset saved)).hard.pos s ∧
      -hardMass Grid.Q n A d (B∪P) ≤ (unitRead (lift offset saved)).hard.neg s)
    (base : ∀ {d s}, TerminalCell lo B d s → hardMass Grid.Q n A d B ≤ HardReplay.base.pos s)
    (cap : ∀ p'∈P,0 ≤ w p' ∧ w p' ≤ (p.group.score-944:ℕ))
    (columns : ∀ m < 4,∀ up,Column (localContext p offset before saved) offset m up (saved.word m up))
    {d s m : ℕ} (above : offset ≤ s) (cell : TerminalCell lo (B∪P) d s)
    (small : m < 4) (active : (m+1)*p.group.score ≤ s) (up : Bool) :
    signed Grid.Q n A d (jointWeight n A B P w (channelResidual s m)) up ≤
      (unitRead (lift offset saved)).marks m s up := by
  have offer (i : ℕ) (legal : i < 4) (reachable : (i+1)*p.group.score ≤ s) :
      Bound (localContext p offset before saved) s i up ((unitRead (lift offset saved)).marks i s up) := by
    rw [lifted_read above]
    exact columnBound (columns i legal up) positive legal cell.live above reachable
  exact physical_column_of_offers agreement reference hard base cap above cell small active up offer

#print axioms physical_column

abbrev HardChecked (offset : ℕ) (g : Group) (before saved : PackedStage) : Prop :=
  let span := terminalHigh-offset
  Simd.stage (Simd.Cache.words (span+1) (Simd.Cache.make (span+1))) span g before.hard=some saved.hard

private theorem hardRead {offset span s : ℕ} {t : Table} {saved : PackedStage}
    (agrees : Simd.Agrees Simd.words span (tableSuffix offset t) saved.hard)
    (above : offset ≤ s) (fit : s-offset ≤ span) :
    t.pos s=(digit saved.hard.a (s-offset):ℤ) ∧ t.neg s=-(digit saved.hard.b (s-offset):ℤ) := by
  have bounds : t.pos (offset+(s-offset))=(digit saved.hard.a (s-offset):ℤ) ∧
      t.neg (offset+(s-offset))=-(digit saved.hard.b (s-offset):ℤ) :=
    agrees (s-offset) fit
  rwa [Nat.add_sub_of_le above] at bounds

theorem physical_hard {offset : ℕ} {n A lo : ℕ} {B P : Finset ℕ} {w : ℕ → ℝ}
    {p : PackedUnitBatch.Program} {before saved : PackedStage} {old : TerminalWords}
    (positive : 0 < p.group.score)
    (agreement : old.SameSuffix (unitRead (lift offset before)) offset)
    (reference : (old.advance HardReplay.base false Grid.Q p.previousLevel p.previousWeight p.occupancy p.group).Sound
      Grid.Q n A lo p.group.score false B P w)
    (checked : HardChecked offset p.group before saved) {d s : ℕ}
    (above : offset ≤ s) (cell : TerminalCell lo (B∪P) d s) :
    hardMass Grid.Q n A d (B∪P) ≤ (unitRead (lift offset saved)).hard.pos s ∧
      -hardMass Grid.Q n A d (B∪P) ≤ (unitRead (lift offset saved)).hard.neg s := by
  let span := terminalHigh-offset
  have oldHard : Simd.Agrees Simd.words span (tableSuffix offset old.hard) before.hard := by
    intro i _
    have visible := lifted_hard (Nat.le_add_right offset i) before
    rw [Nat.add_sub_cancel_left] at visible
    exact ⟨(agreement.pos _ (Nat.le_add_right offset i)).trans visible.1,
      (agreement.neg _ (Nat.le_add_right offset i)).trans visible.2⟩
  have stepEq : Simd.stage Simd.words span p.group before.hard=some saved.hard := by
    change Simd.stage (Simd.Cache.words (span+1) (Simd.Cache.make (span+1))) span p.group before.hard=
      some saved.hard at checked
    rwa [Simd.Cache.words_eq,Simd.leanWords_eq] at checked
  have next := unitHardStage_suffix_agrees Simd.words_correct positive oldHard stepEq
  have exactTop : offset+span=terminalHigh := Nat.add_sub_of_le (above.trans cell.live)
  have fit : s-offset ≤ span := Nat.sub_le_sub_right cell.live _
  rw [exactTop] at next
  have bounds := hardRead (saved:=saved) next above fit
  have stored := lifted_hard above saved
  have ⟨upper,lower⟩ := reference.hard cell
  have ⟨better,same⟩ := ordinaryHard_bound p.group terminalHigh Grid.Q p.occupancy s old.hard
  rw [stored.1,stored.2,←bounds.1,←bounds.2]
  exact ⟨upper.trans (Int.cast_le.mpr better),lower.trans_eq (congrArg (fun x : ℤ => (x:ℝ)) same)⟩

theorem physical_suffix {offset : ℕ} {n A lo : ℕ} {B P : Finset ℕ} {w : ℕ → ℝ}
    {p : PackedUnitBatch.Program} {before saved : PackedStage} {old : TerminalWords}
    (positive : 0 < p.group.score)
    (agreement : old.SameSuffix (unitRead (lift offset before)) offset)
    (reference : (old.advance HardReplay.base false Grid.Q p.previousLevel p.previousWeight p.occupancy p.group).Sound
      Grid.Q n A lo p.group.score false B P w)
    (checked : HardChecked offset p.group before saved)
    (base : ∀ {d s}, TerminalCell lo B d s → hardMass Grid.Q n A d B ≤ HardReplay.base.pos s)
    (cap : ∀ p'∈P,0 ≤ w p' ∧ w p' ≤ (p.group.score-944:ℕ))
    (columns : ∀ m < 4,∀ up,Column (localContext p offset before saved) offset m up (saved.word m up)) :
    ∃ completed : TerminalWords, completed.Sound Grid.Q n A lo p.group.score false B P w ∧
      completed.SameSuffix (unitRead (lift offset saved)) offset := by
  let referenceState := old.advance HardReplay.base false Grid.Q p.previousLevel p.previousWeight p.occupancy p.group
  let stored := unitRead (lift offset saved)
  refine ⟨referenceState.patchSuffix stored offset,?_,TerminalWords.patchSuffix_agrees _ _ _⟩
  apply TerminalWords.patchSuffix_sound reference
    (fun above cell => physical_hard positive agreement reference checked above cell)
  intro d s m above cell small reachable up
  exact physical_column positive agreement reference
    (fun a c => physical_hard positive agreement reference checked a c) base cap
    columns above cell small (reachable.resolve_left (by decide)) up

#print axioms physical_suffix

end
end OppermannP2.HalfTerminalQuadratic.PackedUnitSuffixSound
