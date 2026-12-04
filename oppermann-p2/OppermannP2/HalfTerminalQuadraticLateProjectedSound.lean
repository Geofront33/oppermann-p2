import OppermannP2.HalfTerminalQuadraticLatePackedStep

/-! Soundness of the late replay with only the marked columns used by its offers. -/

namespace OppermannP2.HalfTerminalQuadratic.OrdinaryPackedRuns

open Finset LegendreP2 LegendreP2.FiniteSieve
open LegendreP2.Joint (linear)
open LegendreP2.Joint.Direct25 (term)
open LegendreP2.Joint.Packed (view)
open LegendreP2.Joint.Terminal.Machine (unitValue)
open SimdWords (digit)
open PackedProgram (slot)
open PackedUnitTruncation (accumulated accumulated_terms)
open RebatedPackedRuns (Context truncationCheck fallbackExpr neighborExpr)
open private truncation_sound from OppermannP2.HalfTerminalQuadraticRebatedPackedRuns
open private offers fallback le_local from OppermannP2.HalfTerminalQuadraticOrdinaryPackedRuns
open private unchargedTruncations fold_min_le fold_min_le_start from OppermannP2.HalfTerminalQuadraticSimpleRebate
open private addterm_mono from OppermannP2.HalfTerminalQuadraticPackedStage
open private translatedOffer channelOffers from OppermannP2.HalfTerminalQuadraticRebatedAdvance

set_option Elab.async false
set_option maxHeartbeats 0

/-- The two orientations of levels zero and one, and the positive second level. -/
def keptLateLane (m : ℕ) (up : Bool) : Prop := m < 2 ∨ (m = 2 ∧ up = true)

instance (m : ℕ) (up : Bool) : Decidable (keptLateLane m up) := by
  unfold keptLateLane
  infer_instance

private theorem keptLateLane_of_le {m last : ℕ} {up : Bool}
    (kept : keptLateLane last up) (le : m ≤ last) : keptLateLane m up := by
  unfold keptLateLane at *
  obtain earlier | ⟨same,sign⟩ := kept
  · exact Or.inl (le.trans_lt earlier)
  · by_cases last : m=2
    · exact Or.inr ⟨last,sign⟩
    · exact Or.inl (by omega)

private theorem keptLateLane_lt_four {m : ℕ} {up : Bool} (kept : keptLateLane m up) : m < 4 := by
  rcases kept with low | ⟨two,_⟩ <;> omega

private def Recipe.projected (initial : Bool) (level score m : ℕ) (up : Bool) (first : ℕ) : Recipe → Prop
  | .fallback => True
  | .neighbor => keptLateLane (m-1) up
  | .truncation degree => ∀ k : Fin (degree+1), keptLateLane (m+k) (flip up k)
  | .quadratic _ =>
    keptLateLane m true ∧
    keptLateLane (TerminalWords.lastChannel initial level (first+score)) false ∧
    keptLateLane (TerminalWords.lastChannel initial level (first+2*score)) true

private instance (initial : Bool) (level score m first : ℕ) (up : Bool) (recipe : Recipe) :
    Decidable (recipe.projected initial level score m up first) := by
  cases recipe <;> unfold Recipe.projected <;> infer_instance

private def checkProjectedLanes (initial : Bool) (level score m : ℕ) (up : Bool) : ℕ → List Piece → Bool
  | _, [] => true
  | first, piece::rest => decide (piece.recipe.projected initial level score m up first) &&
      checkProjectedLanes initial level score m up piece.stop rest

/-- Check the dependencies of the chosen recipes at their actual addresses. -/
def checkProjectedRuns (ctx : Context) (m : ℕ) (up : Bool) : ℕ → List Piece → Bool :=
  checkProjectedLanes ctx.initial ctx.level ctx.group.score m up

/-- Agreement of packed observations and their physical witness on the retained columns. -/
structure ProjectedAlignment (packed : PackedState) (full : TerminalWords) : Prop where
  hard : full.hard = packed.read.hard
  marks : ∀ m s up, keptLateLane m up → full.marks m s up = packed.read.marks m s up

private theorem readAt_eq_of_projection {packed : PackedState} {full : TerminalWords}
    (aligned : ProjectedAlignment packed full) (trim level address target : ℕ) (initial up : Bool)
    (kept : keptLateLane (TerminalWords.lastChannel initial level address) up) :
    Rebate.readAt trim full initial level address target up =
      Rebate.readAt trim packed.read initial level address target up := by
  let last := TerminalWords.lastChannel initial level address
  have marks (m : ℕ) (within : m ≤ last) :
      full.marks m address up = packed.read.marks m address up :=
    aligned.marks m address up (keptLateLane_of_le kept within)
  unfold Rebate.readAt Rebate.signedWordAt
  rw [aligned.hard]
  change ((List.range (last+1)).flatMap
      (channelOffers trim packed.read.hard full.marks address last target up)).foldl min _ =
    ((List.range (last+1)).flatMap
      (channelOffers trim packed.read.hard packed.read.marks address last target up)).foldl min _
  have offersAgree : (List.range (last+1)).flatMap
      (channelOffers trim packed.read.hard full.marks address last target up) =
      (List.range (last+1)).flatMap
      (channelOffers trim packed.read.hard packed.read.marks address last target up) := by
    apply List.flatMap_congr
    intro m found
    have le : m ≤ last := Nat.lt_succ_iff.mp (List.mem_range.mp found)
    dsimp only [channelOffers, translatedOffer]
    rw [marks m le]
    by_cases h : m < last ∧ Rebate.residual trim address m ≤ (target : ℤ) ∧
        (target : ℤ) ≤ Rebate.residual trim address (m+1)
    · simp only [ite_eq_left h,marks (m+1) (Nat.succ_le_of_lt h.1)]
    · simp only [ite_eq_right h]
  rw [offersAgree]
  split
  · unfold translatedOffer
    rw [marks 0 (Nat.zero_le _)]
  · rfl

private theorem late_projected_truncation_at {ctx : Context} {regs : ℕ → ℕ} {n m j s last : ℕ} {up : Bool}
    (space : s+j*ctx.group.score<n) (ordered : s≤last) (checked : truncationCheck ctx m j last up=true)
    (childrenBound : ∀ k ≤ j, ctx.read (m+k) (s+k*ctx.group.score) (flip up k) ≤
      view (regs (slot (m+k) (flip up k))) (s+k*ctx.group.score)) :
    (next ctx).marks m s up ≤ unitValue (fun c i => digit (regs c) i) n s (accumulated ctx.group up m j) := by
  obtain ⟨valid,correction⟩ := truncation_sound ordered checked
  let values (k : ℕ) := view (regs (slot (m+k) (flip up k))) (s+k*ctx.group.score)
  let children (k : ℕ) := ctx.read (m+k) (s+k*ctx.group.score) (flip up k)
  rw [accumulated_terms (value:=values) (fun _ _ => rfl) space]
  have terms : (∑ k ∈ range (j+1), term Grid.Q ctx.group children k) ≤
      ∑ k ∈ range (j+1), term Grid.Q ctx.group values k := by
    apply sum_le_sum
    intro k used
    have within := Nat.lt_succ_iff.mp (mem_range.mp used)
    unfold term
    split
    · exact childrenBound 0 (Nat.zero_le _)
    · exact addterm_mono Grid.Q (by decide) ctx.group k (childrenBound k within)
  have residual (small : j<ctx.group.size) :
      ((j+1:ℕ):ℤ)*(ctx.group.score-2*ctx.trim:ℕ) ≤ Rebate.residual ctx.trim s m := by
    have atEnd := (of_decide_eq_true checked).2.2 small
    have monotone : Rebate.residual ctx.trim last m ≤ Rebate.residual ctx.trim s m := by
      unfold Rebate.residual
      omega
    exact atEnd.trans monotone
  have member : Rebate.truncated ctx.trim ctx.old ctx.base ctx.initial up Grid.Q ctx.previousWeight s m j ctx.group
      (Rebate.correction ctx.trim ctx.old Grid.Q s m j ctx.group) ∈ offers ctx m s up := by
    apply List.mem_append_left
    unfold unchargedTruncations
    exact List.mem_map.mpr ⟨j,List.mem_filter.mpr
      ⟨List.mem_range.mpr (Nat.lt_succ_of_le valid.1), Bool.and_eq_true_iff.mpr
        ⟨decide_eq_true valid, decide_eq_true (fun h => not_lt_of_ge (residual h.1) h.2)⟩⟩,rfl⟩
  refine le_local.trans ((fold_min_le (List.mem_cons_of_mem _ member)).trans ?_)
  simpa only [Rebate.truncated,correction,add_zero,children,Context.read] using terms

private theorem projected_recipe_bound {ctx : Context} {packed : PackedState} {full : TerminalWords}
    {n m first stop s : ℕ} {up : Bool} {recipe : Recipe} (input : LateInputs ctx n)
    (oldEq : ctx.old = packed.read) (aligned : ProjectedAlignment packed full)
    (live : s < n) (physical : s ≤ terminalHigh) (lower : first ≤ s) (upper : s < stop)
    (valid : recipe.Valid ctx n m first stop up)
    (projected : recipe.projected ctx.initial ctx.level ctx.group.score m up first)
    (prior : 0 < m → (next {ctx with old := full}).marks (m-1) s up ≤ view (input.regs 21) s) :
    (next {ctx with old := full}).marks m s up ≤
      unitValue (fun c i => digit (input.regs c) i) n s (recipe.expression ctx m up) := by
  have hardSame : hard {ctx with old := full}=hard ctx := by
    unfold hard
    rw [aligned.hard,oldEq]
  cases recipe with
  | fallback =>
    have residual : 33537-(ctx.trim:ℤ)+2*ctx.trim*m-s=Rebate.residual ctx.trim s m := by
      unfold Rebate.residual
      ring
    have value : unitValue (fun c i => digit (input.regs c) i) n s (fallbackExpr ctx m up)=
        fallback {ctx with old := full} m s up := by
      cases up
      · simp only [fallbackExpr,fallback,Rebate.fallbackAt,Bool.false_eq_true,ite_false,unitValue,Nat.add_zero,
          residual,zero_sub,input.hardPos s physical,input.hardNeg s physical,hardSame]
      · simp only [fallbackExpr,fallback,Rebate.fallbackAt,ite_true,unitValue,Nat.add_zero,residual,input.basePos s physical,
          input.hardPos s physical,input.hardNeg s physical,hardSame]
        rw [linear,ite_eq_left (Int.natCast_nonneg _)]
    rw [Recipe.expression,value]
    exact le_local.trans (fold_min_le_start _ _)
  | neighbor =>
    cases m with
    | zero => exact False.elim (Nat.lt_irrefl _ valid)
    | succ m =>
      have value : unitValue (fun c i => digit (input.regs c) i) n s (neighborExpr ctx 21 up)=
          Rebate.neighborAt ctx.trim (hard {ctx with old := full}) s (view (input.regs 21) s) up := by
        simp only [neighborExpr,Rebate.neighborAt,unitValue,Nat.add_zero,ite_eq_left live,
          view,input.hardPos s physical,input.hardNeg s physical,hardSame]
      rw [Recipe.expression,value]
      have earlier := prior (Nat.succ_pos m)
      exact (min_le_right _ _).trans (add_le_add_left earlier _)
  | truncation degree =>
    obtain ⟨_,space,room,checked⟩ := valid
    have dep : ∀ k ≤ degree, keptLateLane (m+k) (flip up k) :=
      fun k hk => projected ⟨k,Nat.lt_succ_of_le hk⟩
    rw [Recipe.expression]
    have beforeStop : s ≤ stop - 1 := by omega
    apply late_projected_truncation_at (ctx := {ctx with old := full})
      ((Nat.add_le_add_right beforeStop _).trans_lt space) beforeStop checked
    intro k hk
    have small := keptLateLane_lt_four (dep k hk)
    have atAddress : s+k*ctx.group.score ≤ terminalHigh :=
      (Nat.add_le_add beforeStop (Nat.mul_le_mul_right _ hk)).trans room
    have same : ({ctx with old := full} : Context).read (m+k) (s+k*ctx.group.score) (flip up k) =
        ctx.read (m+k) (s+k*ctx.group.score) (flip up k) := by
      simp only [Context.read,Rebate.childAt,ite_eq_left small,oldEq]
      exact aligned.marks _ _ _ (dep k hk)
    rw [same]
    exact input.child _ small _ atAddress _
  | quadratic word =>
    obtain ⟨singleton,rfl,residual,degree,bound⟩ := valid
    have same : s=first := by omega
    subst s
    have needs : keptLateLane m true ∧
        keptLateLane (TerminalWords.lastChannel ctx.initial ctx.level (first+ctx.group.score)) false ∧
        keptLateLane (TerminalWords.lastChannel ctx.initial ctx.level (first+2*ctx.group.score)) true := projected
    have agree : quadraticValue {ctx with old := full} m first = quadraticValue ctx m first := by
      simp only [quadraticValue, Rebate.quadratic, oldEq, aligned.marks m first true needs.1]
      rw [readAt_eq_of_projection aligned _ _ _ _ _ false needs.2.1,
          readAt_eq_of_projection aligned _ _ _ _ _ true needs.2.2]
    exact (quadratic_bound (ctx := {ctx with old := full}) ⟨residual,degree⟩).trans
      (agree.trans_le bound)

private theorem projected_runs_bound {ctx : Context} {packed : PackedState} {full : TerminalWords}
    {n m first s : ℕ} {up : Bool} {runs : List Piece} (input : LateInputs ctx n)
    (oldEq : ctx.old = packed.read) (aligned : ProjectedAlignment packed full)
    (live : s < n) (physical : s ≤ terminalHigh) (lower : first ≤ s)
    (valid : checkRuns ctx n m up first runs = true)
    (projected : checkProjectedRuns ctx m up first runs = true)
    (prior : 0 < m → (next {ctx with old := full}).marks (m-1) s up ≤ view (input.regs 21) s) :
    (next {ctx with old := full}).marks m s up ≤
      unitValue (fun c i => digit (input.regs c) i) n s (runsExpr ctx m up runs) := by
  induction runs generalizing first with
  | nil => exact False.elim (by have ends := of_decide_eq_true valid; omega)
  | cons piece rest ih =>
    obtain ⟨pieceValid,tailValid⟩ := Bool.and_eq_true_iff.mp valid
    obtain ⟨pieceDeps,tailDeps⟩ := Bool.and_eq_true_iff.mp projected
    rw [runsExpr,unitValue]
    split
    · exact projected_recipe_bound input oldEq aligned live physical lower ‹s < piece.stop›
        (of_decide_eq_true pieceValid).2 (of_decide_eq_true pieceDeps) prior
    · exact ih (Nat.le_of_not_gt ‹¬s < piece.stop›) tailValid tailDeps

private theorem projected_column_bound {ctx : Context} {packed : PackedState} {full : TerminalWords}
    {n m s word : ℕ} {up : Bool} {runs : List Piece} {input : LateInputs ctx n}
    (oldEq : ctx.old = packed.read) (aligned : ProjectedAlignment packed full)
    (checked : LateReadColumn ctx n input.regs m up runs word)
    (deps : checkProjectedRuns ctx m up ((m+1)*ctx.group.score) runs = true)
    (live : s < n) (physical : s ≤ terminalHigh) (active : (m+1)*ctx.group.score ≤ s)
    (prior : 0 < m → (next {ctx with old := full}).marks (m-1) s up ≤ view (input.regs 21) s) :
    (next {ctx with old := full}).marks m s up ≤ view word s := by
  rw [checked.2 s live]
  simp only [columnExpr,unitValue,ite_eq_right (not_lt_of_ge active)]
  exact projected_runs_bound input oldEq aligned live physical active checked.1 deps prior

private theorem projected_marks_of_columns {ctx : Context} {packed : PackedState} {full : TerminalWords}
    {n : ℕ} (input : LateInputs ctx n) (oldEq : ctx.old = packed.read) (aligned : ProjectedAlignment packed full)
    {word neighbor : ℕ → Bool → ℕ} {runs : ℕ → Bool → List Piece}
    (prior : ∀ m, 0 < m → ∀ up, neighbor m up = word (m-1) up)
    (deps : ∀ m up, keptLateLane m up → checkProjectedRuns ctx m up ((m+1)*ctx.group.score) (runs m up) = true)
    (columns : ∀ m up, keptLateLane m up →
      LateReadColumn ctx n (input.withNeighbor (neighbor m up)).regs m up (runs m up) (word m up))
    {m s : ℕ} (live : s < n) (physical : s ≤ terminalHigh)
    (active : (m+1)*ctx.group.score ≤ s) {up : Bool} (kept : keptLateLane m up) :
    (next {ctx with old := full}).marks m s up ≤ view (word m up) s := by
  induction m with
  | zero =>
    exact projected_column_bound oldEq aligned (columns 0 up kept) (deps 0 up kept)
      live physical active (by omega)
  | succ m ih =>
    apply projected_column_bound oldEq aligned (columns (m+1) up kept) (deps (m+1) up kept) live physical active
    intro _
    change (next {ctx with old := full}).marks m s up ≤ view (neighbor (m+1) up) s
    rw [prior (m+1) (Nat.succ_pos _) up]
    exact ih ((Nat.mul_le_mul_right ctx.group.score (Nat.le_succ (m+1))).trans active)
      (keptLateLane_of_le kept (Nat.le_succ m))

end OppermannP2.HalfTerminalQuadratic.OrdinaryPackedRuns

namespace OppermannP2.HalfTerminalQuadratic.OrdinaryPlan

open LegendreP2 LegendreP2.FiniteSieve
open LegendreP2.Joint.Packed (view)
open OrdinaryPackedRuns
open private fallback le_local from OppermannP2.HalfTerminalQuadraticOrdinaryPackedRuns
open private fold_min_le_start from OppermannP2.HalfTerminalQuadraticSimpleRebate

set_option Elab.async false
set_option maxHeartbeats 0

variable (plan : OrdinaryPlan)

/-- A full physical sieve state witnesses the five packed marked columns. -/
def ProjectedState (n A lo j : ℕ) (packed : PackedState) : Prop :=
  ∃ words : TerminalWords, plan.State n A lo j words ∧ ProjectedAlignment packed words

theorem projectedState_of_full {n A lo j : ℕ} {packed : PackedState}
    (state : plan.State n A lo j packed.read) : plan.ProjectedState n A lo j packed :=
  ⟨packed.read,state,⟨rfl,fun _ _ _ _ => rfl⟩⟩

/-- Check just the retained columns, and complete the mathematical state by its fallback bounds. -/
theorem step_of_projected_readouts {j n A lo hi : ℕ} {previous result : PackedState} {runs : ℕ → Bool → List Piece}
    {neighbor : ℕ → Bool → ℕ}
    (hardCheck : Simd.stage HardReplay.ops terminalHigh (plan.group j) previous.hardWords=some result.hardWords)
    (agrees : ∀ m, 0 < m → ∀ up, neighbor m up = result.marks (m-1) up)
    (deps : ∀ m up, keptLateLane m up →
      checkProjectedRuns (plan.packedContext j previous) m up ((m+1)*(plan.group j).score) (runs m up) = true)
    (columns : ∀ m up, keptLateLane m up →
      LateReadColumn (plan.packedContext j previous) packedSize
        ((plan.packedLateInputs hardCheck).withNeighbor (neighbor m up)).regs
        m up (runs m up) (result.marks m up))
    (positive : 0 < j) (within : j < plan.count)
    (large : 2^60 ≤ n) (fits : lo ≤ 33536) (band : InFiniteScore lo hi n) (scope : hi ≤ 31296)
    (side : A=n^2 ∨ A=n*(n+1)) (prior : plan.ProjectedState n A lo j previous) :
    plan.ProjectedState n A lo (j+1) result := by
  obtain ⟨full,fullState,aligned⟩ := prior
  let ctx := plan.packedContext j previous
  let reference := {ctx with old := full}
  let witness : TerminalWords := ⟨result.read.hard,fun m s up =>
    if keptLateLane m up then result.read.marks m s up else fallback reference m s up⟩
  refine ⟨witness,?_,⟨rfl,?_⟩⟩
  · have source := plan.step_sound within band scope side fullState (base:=Rebate800Initial.hard) (fun cell => by
      rw [plan.prior_zero,←Rebate800Schedule.priorAt_zero] at cell ⊢
      exact (Rebate800Initial.base_bounds large fits band cell).1)
    unfold State at source ⊢
    rw [←plan.score_succ,show decide (j+1=0)=false by simp] at source ⊢
    have directed : Rebate.Sound 400 Grid.Q n A lo (plan.group j).score false (plan.priorAt 0)
        (plan.markedAt (j+1)) plan.weight (next reference) := by
      simpa only [next,reference,ctx,packedContext,Nat.ne_of_gt positive,decide_false] using source
    refine ⟨?_,?_⟩
    · intro d s cell
      obtain ⟨pos,neg⟩ := plan.packedHard_at hardCheck s cell.live
      have same : (next reference).hard = hard ctx := by
        change Rebate.ordinaryHard Grid.Q terminalHigh (plan.group j) full.hard = hard ctx
        rw [aligned.hard]
        rfl
      have bounded := directed.hard cell
      rw [same] at bounded
      simpa only [ctx,witness,PackedState.read,saved,pos,neg] using bounded
    · intro d s m cell small allowed up
      have active := allowed.resolve_left (by decide : ¬false=true)
      have estimate := directed.marked cell small allowed up
      by_cases kept : keptLateLane m up
      · have marks := projected_marks_of_columns (plan.packedLateInputs hardCheck) rfl aligned agrees deps columns
          (cell.live.trans_lt (by decide)) cell.live active kept
        exact estimate.trans (by simpa only [witness,ite_eq_left kept,PackedState.read,saved] using
          (show ((next reference).marks m s up : ℝ) ≤ (view (result.marks m up) s : ℝ) from by exact_mod_cast marks))
      · have marks : (next reference).marks m s up ≤ fallback reference m s up :=
          le_local.trans (fold_min_le_start _ _)
        exact estimate.trans (by simpa only [witness,ite_eq_right kept] using
          (show ((next reference).marks m s up : ℝ) ≤ (fallback reference m s up : ℝ) from by exact_mod_cast marks))
  · intro m s up kept
    simp only [witness,ite_eq_left kept]

theorem step_of_projected_columns {j n A lo hi : ℕ} {previous result : PackedState} {runs : ℕ → Bool → List Piece}
    {neighbor : ℕ → Bool → ℕ}
    (_late : terminalHigh < 5*(plan.group j).score)
    (hardCheck : Simd.stage HardReplay.ops terminalHigh (plan.group j) previous.hardWords=some result.hardWords)
    (agrees : ∀ m, 0 < m → ∀ up, neighbor m up = result.marks (m-1) up)
    (deps : ∀ m up, keptLateLane m up →
      checkProjectedRuns (plan.packedContext j previous) m up ((m+1)*(plan.group j).score) (runs m up) = true)
    (columns : ∀ m up, keptLateLane m up →
      checkLateColumn ((plan.packedLateInputs hardCheck).withNeighbor (neighbor m up))
        m up (runs m up) (result.marks m up))
    (positive : 0 < j) (within : j < plan.count)
    (large : 2^60 ≤ n) (fits : lo ≤ 33536) (band : InFiniteScore lo hi n) (scope : hi ≤ 31296)
    (side : A=n^2 ∨ A=n*(n+1)) (prior : plan.ProjectedState n A lo j previous) :
    plan.ProjectedState n A lo (j+1) result :=
  plan.step_of_projected_readouts hardCheck agrees deps
    (fun m up kept => checkLateColumn_read (columns m up kept)) positive within large fits band scope side prior

#print axioms step_of_projected_readouts
#print axioms step_of_projected_columns

end OppermannP2.HalfTerminalQuadratic.OrdinaryPlan
