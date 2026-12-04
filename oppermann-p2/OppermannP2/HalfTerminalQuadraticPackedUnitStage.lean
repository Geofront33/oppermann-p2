import OppermannP2.HalfTerminalQuadraticPackedUnitPrograms

/-! Common proof for a tape assembled from valid packed candidates and scalar exceptions. -/

namespace OppermannP2.HalfTerminalQuadratic.PackedUnitStage

open Finset LegendreP2 LegendreP2.FiniteSieve HalfJoint
open LegendreP2.FiniteSieve.Packed (Pair)
open LegendreP2.FiniteSieve.SimdWords (splat)
open LegendreP2.Joint.Packed (Expr bias biasWord view)
open LegendreP2.Joint.Terminal.Machine (unitValue)
open PackedUnitTruncation.MarkHigher1601 (unitRead)
open PackedUnitTruncation.Stage1601 (count)
open PackedUnitPrograms (Context basePair CorrectionChecked)
open PackedUnitRoutes (assembleRuns assembleRuns_cons_view)
open private truncated_le_compactTruncated from OppermannP2.HalfTerminalQuadraticPackedStage
open private foldMin_le_member from OppermannP2.HalfTerminalQuadraticStepCheck

set_option Elab.async false
set_option maxRecDepth 40000
set_option maxHeartbeats 0
noncomputable section

abbrev exactStep (ctx : Context) :=
  (unitRead ctx.old).advance HardReplay.base false Grid.Q ctx.level ctx.previousWeight ctx.occupancy ctx.group

inductive Source where
  | truncation (degree word : ℕ)
  | fallback (word : ℕ)
  | neighbor (word : ℕ)
  | corner (code : ℕ) (price : ℤ)

structure Piece where
  stop : ℕ
  source : Source

def constant (z : ℤ) : ℕ := splat count ((bias:ℤ)+z).toNat

def Source.word : Source → ℕ
  | .truncation _ word | .fallback word | .neighbor word => word
  | .corner _ price => constant price

def compile (ctx : Context) (m : ℕ) (up : Bool) (source : Source) : Expr :=
  let (stop, expression) := match source with
  | .truncation degree _ => (terminalHigh+1-degree*ctx.group.score,
      PackedUnitPrograms.truncation ctx.group ctx.previousWeight m degree up)
  | .fallback _ => (terminalHigh+1,PackedUnitPrograms.fallback ctx.group m up)
  | .neighbor _ => (terminalHigh+1,PackedUnitPrograms.neighbor (m-1) up)
  | .corner _ price => (terminalHigh+1,.num price)
  .left ((m+1)*ctx.group.score) (.num 0) (.left stop expression (.num 0))

def packed (ctx : Context) (m : ℕ) (pieces : List Piece) : ℕ :=
  assembleRuns (biasWord count) (((m+1)*ctx.group.score,biasWord count)::
    pieces.map (fun piece => (piece.stop,piece.source.word)))

def Endpoint (g : Group) (m j stop : ℕ) (up : Bool) : Prop :=
  j ≤ 5 ∧ j ≤ g.size ∧ legal up j g.size ∧ stop-1+j*g.score ≤ terminalHigh ∧
    (j < g.size → channelResidual (stop-1) m < ((j+1:ℕ):ℤ)*(g.score-944:ℕ) →
      j+1 ≤ 5 ∧ stop-1+(j+1)*g.score ≤ terminalHigh)

private theorem Endpoint.at_address {g : Group} {s m j stop : ℕ} {up : Bool}
    (cut : Endpoint g m j stop up) (positive : 0 < g.score) (live : s < stop) :
    truncationAvailable g s m j up ∧ s+j*g.score ≤ terminalHigh := by
  have earlier : s ≤ stop-1 := by omega
  obtain ⟨five,size,parity,room,extra⟩ := cut
  have fits : s+j*g.score ≤ terminalHigh := (Nat.add_le_add_right earlier _).trans room
  have layerBound {k : ℕ} (five : k ≤ 5) (size : k ≤ g.size) (fit : s+k*g.score ≤ terminalHigh) :
      k ≤ stageDegree g s := by
    unfold stageDegree
    exact le_min five (le_min size ((Nat.le_div_iff_mul_le positive).mpr (by omega)))
  refine ⟨⟨layerBound five size fits,parity,?_⟩,fits⟩
  intro less cost
  have tail : channelResidual (stop-1) m ≤ channelResidual s m := by unfold channelResidual; omega
  obtain ⟨allowed,large⟩ := extra less (tail.trans_lt cost)
  exact layerBound allowed (Nat.succ_le_of_lt less) ((Nat.add_le_add_right earlier _).trans large)

private def trial (ctx : Context) (m : ℕ) (z : ℤ) : TerminalWords :=
  ⟨(exactStep ctx).hard,fun k s up => if k=m then z else (exactStep ctx).marks k s up⟩

def CornerChecked (ctx : Context) (m : ℕ) (up : Bool) (s code : ℕ) (price : ℤ) : Prop :=
  (markOfferFromCode code).any (fun choice =>
    chosenMarkOffer (unitRead ctx.old) (trial ctx m price) HardReplay.base false up Grid.Q
      ctx.level ctx.previousWeight ctx.occupancy ctx.group s m choice)=true

def Evaluated (ctx : Context) (m : ℕ) (up : Bool) (source : Source) : Prop :=
  ctx.evaluate (compile ctx m up source)=some source.word

inductive PieceChecked (ctx : Context) (m : ℕ) (up : Bool) (start stop : ℕ) : Source → Prop
  | truncation {j word}
      (legal : Endpoint ctx.group m j stop up) (correction : CorrectionChecked ctx j)
      (price : Evaluated ctx m up (.truncation j word)) : PieceChecked ctx m up start stop (.truncation j word)
  | fallback {word} (price : Evaluated ctx m up (.fallback word)) :
      PieceChecked ctx m up start stop (.fallback word)
  | neighbor {word} (positive : 0 < m) (price : Evaluated ctx m up (.neighbor word)) :
      PieceChecked ctx m up start stop (.neighbor word)
  | corner {code price} (singleton : stop=start+1)
      (low : 0 ≤ (bias:ℤ)+price) (high : (bias:ℤ)+price < SimdWords.radix)
      (accepted : CornerChecked ctx m up start code price) : PieceChecked ctx m up start stop (.corner code price)

inductive RunsChecked (ctx : Context) (m : ℕ) (up : Bool) : ℕ → List Piece → Prop
  | done {start} (past : terminalHigh < start) : RunsChecked ctx m up start []
  | next {start stop source tail} (checked : PieceChecked ctx m up start stop source)
      (later : RunsChecked ctx m up stop tail) :
      RunsChecked ctx m up start (⟨stop,source⟩::tail)

structure ColumnChecked (ctx : Context) (m : ℕ) (up : Bool) where
  pieces : List Piece
  checked : RunsChecked ctx m up ((m+1)*ctx.group.score) pieces
  assembly : packed ctx m pieces=ctx.saved.word m up

private def Price (ctx : Context) (m s : ℕ) (up : Bool) (value : ℤ) : Prop :=
  (exactStep ctx).marks m s up ≤ value ∨
    fallbackAt HardReplay.base (unitRead ctx.saved).hard s m (ctx.group.score-944) up ≤ value ∨
    0 < m ∧ neighborAt (unitRead ctx.saved).hard s ((unitRead ctx.saved).marks (m-1) s up) up ≤ value

private theorem corner_at {ctx : Context} {m s code : ℕ} {up : Bool} {z : ℤ}
    (ready : CornerChecked ctx m up s code z) : (exactStep ctx).marks m s up ≤ z := by
  unfold CornerChecked at ready
  cases known : markOfferFromCode code with
  | none => simp [known] at ready
  | some choice =>
    have yes : chosenMarkOffer (unitRead ctx.old) (trial ctx m z) HardReplay.base false up Grid.Q
        ctx.level ctx.previousWeight ctx.occupancy ctx.group s m choice=true := by simpa [known] using ready
    have price := chosenMarkOffer_sound yes
    cases m with
    | zero =>
      change localMark (unitRead ctx.old) HardReplay.base (exactStep ctx).hard false up Grid.Q ctx.level
        ctx.previousWeight s 0 ctx.occupancy ctx.group ≤ z
      simpa only [storedMarkOffer,trial,ite_true] using price
    | succ m =>
      change min (localMark (unitRead ctx.old) HardReplay.base (exactStep ctx).hard false up Grid.Q ctx.level
        ctx.previousWeight s (m+1) ctx.occupancy ctx.group)
        (neighborAt (exactStep ctx).hard s ((exactStep ctx).marks m s up) up) ≤ z
      simpa only [storedMarkOffer,trial,ite_true,ite_eq_right (Nat.ne_of_lt (Nat.lt_succ_self m))] using price

private theorem exact_le_truncation {ctx : Context} {s m j : ℕ} {up : Bool}
    (enabled : truncationAvailable ctx.group s m j up) :
    (exactStep ctx).marks m s up ≤ (unitRead ctx.old).compactTruncated HardReplay.base false up Grid.Q
      ctx.previousWeight s m j ctx.group := by
  let old := unitRead ctx.old
  let fee := old.truncated HardReplay.base false up Grid.Q ctx.previousWeight s m j ctx.group
    (old.correction Grid.Q s m j ctx.group)
  have found : fee∈truncationOffers old HardReplay.base false up Grid.Q ctx.previousWeight s m ctx.group := by
    unfold truncationOffers
    exact List.mem_map.mpr ⟨j,List.mem_filter.mpr
      ⟨List.mem_range.mpr (Nat.lt_succ_of_le enabled.1),decide_eq_true enabled⟩,rfl⟩
  have localBound :
      localMark old HardReplay.base (exactStep ctx).hard false up Grid.Q ctx.level ctx.previousWeight
        s m ctx.occupancy ctx.group ≤ fee :=
    foldMin_le_member _ _ _ (List.mem_append_left _ found)
  have truncBound := localBound.trans (truncated_le_compactTruncated old HardReplay.base false up
    (by decide : 0 < Grid.Q) ctx.previousWeight s m j ctx.group)
  cases m with
  | zero => exact truncBound
  | succ m => exact (min_le_left _ _).trans truncBound

private theorem piece_sound {ctx : Context} {m s start stop : ℕ} {up : Bool} {source : Source}
    (positive : 0 < ctx.group.score) (small : m < 4) (active : (m+1)*ctx.group.score ≤ s)
    (fromStart : start ≤ s) (beforeStop : s < stop) (physical : s ≤ terminalHigh)
    (checked : PieceChecked ctx m up start stop source) :
    Price ctx m s up (view source.word s) := by
  have live : s < count := physical.trans_lt (by decide)
  have atHigh : s < terminalHigh+1 := Nat.lt_succ_of_le physical
  cases checked with
  | truncation legal correction receipt =>
    rename_i j word
    obtain ⟨available,room⟩ := legal.at_address positive beforeStop
    have stopFits : s < terminalHigh+1-j*ctx.group.score := by omega
    have extra (less : j < ctx.group.size)
        (cost : channelResidual s m < ((j+1:ℕ):ℤ)*(ctx.group.score-944:ℕ)) :
        s+(j+1)*ctx.group.score < count := by
      have allowedLayer := available.2.2 less cost
      have mul := (Nat.le_div_iff_mul_le positive).mp (allowedLayer.trans
        ((min_le_right 5 _).trans (min_le_right ctx.group.size _)))
      have inside : s+(j+1)*ctx.group.score ≤ terminalHigh := by omega
      exact inside.trans_lt (by decide)
    have value := ctx.eval_view live receipt
    simp only [compile,unitValue,ite_eq_right (not_lt_of_ge active),ite_eq_left stopFits] at value
    rw [PackedUnitPrograms.truncation_at (room.trans_lt (by decide)) extra correction] at value
    exact Or.inl ((exact_le_truncation available).trans (le_of_eq value.symm))
  | fallback receipt =>
    have value := ctx.eval_view live receipt
    simp only [compile,unitValue,ite_eq_right (not_lt_of_ge active),ite_eq_left atHigh] at value
    rw [PackedUnitPrograms.fallback_at] at value
    exact Or.inr (Or.inl (le_of_eq value.symm))
  | neighbor higher receipt =>
    have value := ctx.eval_view live receipt
    simp only [compile,unitValue,ite_eq_right (not_lt_of_ge active),ite_eq_left atHigh] at value
    rw [PackedUnitPrograms.neighbor_at live (by omega)] at value
    exact Or.inr (Or.inr ⟨higher,le_of_eq value.symm⟩)
  | corner singleton low high receipt =>
    rename_i code price
    have same : s=start := by omega
    subst s
    have raw : ((bias:ℤ)+price).toNat < SimdWords.radix := by
      exact_mod_cast (show (((bias:ℤ)+price).toNat:ℤ) < SimdWords.radix by rwa [Int.toNat_of_nonneg low])
    have value : view (constant price) start=price := by
      unfold constant view
      rw [SimdWords.digit_splat _ _ _ raw,ite_eq_left live,Int.toNat_of_nonneg low]
      ring
    exact Or.inl (by simpa only [Source.word,value] using corner_at receipt)

private theorem runs_sound {ctx : Context} {m s start : ℕ} {up : Bool} {pieces : List Piece}
    (positive : 0 < ctx.group.score) (small : m < 4) (active : (m+1)*ctx.group.score ≤ s)
    (fromStart : start ≤ s) (physical : s ≤ terminalHigh) (checked : RunsChecked ctx m up start pieces) :
    Price ctx m s up (view (assembleRuns (biasWord count)
      (pieces.map (fun piece => (piece.stop,piece.source.word)))) s) := by
  induction checked with
  | done past => omega
  | next now later ih =>
    simp only [List.map_cons,assembleRuns_cons_view]
    split
    · exact piece_sound positive small active fromStart (by assumption) physical now
    · exact ih (Nat.le_of_not_gt (by assumption))

private theorem column_price {ctx : Context} {m s : ℕ} {up : Bool} (positive : 0 < ctx.group.score)
    (small : m < 4) (active : (m+1)*ctx.group.score ≤ s) (physical : s ≤ terminalHigh)
    (column : ColumnChecked ctx m up) :
    Price ctx m s up ((unitRead ctx.saved).marks m s up) := by
  change Price ctx m s up (view (ctx.saved.word m up) s)
  rw [←column.assembly,packed,assembleRuns_cons_view,ite_eq_right (not_lt_of_ge active)]
  exact runs_sound positive small active active physical column.checked

theorem physical_stage {ctx : Context} {n A lo : ℕ} {B P : Finset ℕ} {w : ℕ→ℝ}
    (positive : 0 < ctx.group.score)
    (expanded : (exactStep ctx).Sound Grid.Q n A lo ctx.group.score false B P w)
    (hard : ∀ {d s},TerminalCell lo (B∪P) d s →
      hardMass Grid.Q n A d (B∪P) ≤ (unitRead ctx.saved).hard.pos s ∧
      -hardMass Grid.Q n A d (B∪P) ≤ (unitRead ctx.saved).hard.neg s)
    (base : ∀ {d s},TerminalCell lo B d s → hardMass Grid.Q n A d B ≤ HardReplay.base.pos s)
    (weights : ∀ p∈P,0 ≤ w p ∧ w p ≤ (ctx.group.score-944:ℕ))
    (columns : ∀ m < 4,∀ up,ColumnChecked ctx m up) :
    (unitRead ctx.saved).Sound Grid.Q n A lo ctx.group.score false B P w := by
  constructor
  · exact hard
  · intro d s m cell small active up
    have live : (m+1)*ctx.group.score ≤ s := active.resolve_left (by decide)
    clear active
    induction m with
    | zero =>
      rcases column_price positive small live cell.live (columns 0 small up) with exact | fallback | ⟨bad,_⟩
      · exact (expanded.marked cell small (Or.inr live) up).trans (Int.cast_le.mpr exact)
      · obtain ⟨p,n⟩ := hard cell
        exact (fallbackAt_sound w _ _ weights (base cell.previous) p n).trans (Int.cast_le.mpr fallback)
      · omega
    | succ m prior =>
      rcases column_price positive small live cell.live (columns (m+1) small up) with exact | fallback | ⟨_,neighbor⟩
      · exact (expanded.marked cell small (Or.inr live) up).trans (Int.cast_le.mpr exact)
      · obtain ⟨p,n⟩ := hard cell
        exact (fallbackAt_sound w _ _ weights (base cell.previous) p n).trans (Int.cast_le.mpr fallback)
      · have earlier : (m+1)*ctx.group.score ≤ s :=
          (Nat.mul_le_mul_right _ (Nat.le_succ _)).trans live
        obtain ⟨p,n⟩ := hard cell
        have inherited := neighborAt_sound w _ _ (prior (by omega) earlier) p n
        exact inherited.trans (Int.cast_le.mpr neighbor)

#print axioms physical_stage

end
end OppermannP2.HalfTerminalQuadratic.PackedUnitStage
