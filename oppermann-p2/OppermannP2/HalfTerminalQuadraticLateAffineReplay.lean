import OppermannP2.HalfTerminalQuadraticLatePackedScan

/-! Reuse the two address-weighted hard columns when evaluating late fallback recipes. -/

namespace OppermannP2.HalfTerminalQuadratic.OrdinaryPlan

open LegendreP2 LegendreP2.FiniteSieve
open LegendreP2.Joint (linear)
open LegendreP2.Joint.Packed (Expr view bias biasWord)
open LegendreP2.Joint.Terminal.Machine (coords coords_get unitValue)
open LegendreP2.FiniteSieve.Packed (Pair)
open LegendreP2.FiniteSieve.SimdWords
open LegendreP2.FiniteSieve.Simd.Cache (Masks blend)
open OrdinaryPackedRuns
open RebatedPackedRuns (Context fallbackExpr)
open private evalPair evalPair_read evaluateFull evaluateFull_eq zeroPair neighbors from OppermannP2.HalfTerminalQuadraticOrdinaryPackedScan
open private laneProduct laneProduct_eq plainMul plainMul_eq constantHard constantHard_eq literal literal_eq from
  OppermannP2.HalfTerminalQuadraticPackedCache
open private constantHard_get from LegendreP2.JointTerminalFastExpr
open private literal_get from LegendreP2.JointWordExpr
open private packed_value from OppermannP2.HalfTerminalQuadraticRebatedPackedRuns

set_option Elab.async false
set_option maxRecDepth 65000
set_option maxHeartbeats 0
set_option exponentiation.threshold 1000000

noncomputable section

private abbrev masks : Masks := Simd.Cache.literal

/-- The two products of the common physical address with the signed hard columns. -/
structure FallbackCoordinates where
  positive : ℕ
  negative : ℕ

def initFallbackCoordinates (hard : Pair) : Option FallbackCoordinates := do
  let coordinate := coords - masks.signedBias
  return ⟨←laneProduct masks hard.a coordinate, ←laneProduct masks hard.b coordinate⟩

/-- Bound information for `C - address`, or its negative, using the same cached coordinates. -/
def fastCoordinateHard (hard : Pair) (cache : FallbackCoordinates) (C : ℕ) (reverse : Bool) : Option ℕ := do
  let cp ← plainMul masks hard.a C
  let cn ← plainMul masks hard.b C
  let positive ← if reverse then masks.offset cache.positive cp else masks.offset cp cache.positive
  let negative ← if reverse then masks.offset cache.negative cn else masks.offset cn cache.negative
  return if reverse then blend C negative positive else blend C positive negative

private def fastFallback (ctx : Context) (base : ℕ) (hard : Pair) (cache : FallbackCoordinates)
    (m : ℕ) (up : Bool) : Option ℕ := do
  let start := 33537-ctx.trim+2*ctx.trim*m
  if up then
    let step := ctx.group.score-2*ctx.trim
    if step ≤ start then
      let fromBase ← constantHard masks (step:ℤ) base 0
      let fromHard ← fastCoordinateHard hard cache (start-step) false
      masks.signedAdd fromBase fromHard
    else none
  else fastCoordinateHard hard cache start true

private def fastRecipe (ctx : Context) (hard : Pair) (cache : FallbackCoordinates)
    (regs : ℕ → ℕ) (m : ℕ) (up : Bool) : Recipe → Option ℕ
  | .fallback => fastFallback ctx (regs 0) hard cache m up
  | other => evaluateFull regs (other.expression ctx m up)

private def fastRuns (ctx : Context) (hard : Pair) (cache : FallbackCoordinates)
    (regs : ℕ → ℕ) (m : ℕ) (up : Bool) : List Piece → Option ℕ
  | [] => literal masks 0
  | piece::rest => do
    let word ← fastRecipe ctx hard cache regs m up piece.recipe
    let suffix ← fastRuns ctx hard cache regs m up rest
    return blend piece.stop word suffix

/-- Replay one column using a shared pair of address products. -/
def evalFusedLateColumn (ctx : Context) (hard : Pair) (cache : FallbackCoordinates)
    (regs : ℕ → ℕ) (m : ℕ) (up : Bool) (pieces : List Piece) : Option ℕ := do
  let start := (m+1)*ctx.group.score
  if checkRuns ctx packedSize m up start pieces then
    let word ← fastRuns ctx hard cache regs m up pieces
    let zeroWord ← literal masks 0
    return blend start zeroWord word
  else none

private def evalAffineColumn (schedule : OrdinaryPlan) (j : ℕ) (prior : PackedState) (hard : Pair)
    (cache : FallbackCoordinates) (runs : ℕ → Bool → List Piece) (m : ℕ) (neighbor : Pair) (up : Bool) : Option ℕ :=
  let regs := stageRegisters prior ⟨hard,fun _ _ => 0⟩ (fun _ _ => 0)
  evalFusedLateColumn (schedule.packedContext j prior) hard cache
    (fun c => if c=21 then signedWord neighbor up else regs c) m up (runs m up)

def fastFallbackStep (schedule : OrdinaryPlan) (j : ℕ) (prior : PackedState)
    (runs : ℕ → Bool → List Piece) : Option PackedState := do
  let hardWords ← Simd.stage HardReplay.ops terminalHigh (schedule.group j) prior.hardWords
  let cache ← initFallbackCoordinates hardWords
  let build := schedule.evalAffineColumn j prior hardWords cache runs
  let a ← evalPair (build 0 zeroPair)
  let b ← evalPair (build 1 a)
  let c ← evalPair (build 2 b)
  let d ← evalPair (build 3 c)
  let marks : FourPairs := ⟨a,b,c,d⟩
  return ⟨hardWords,marks.word⟩

def scanFastFallback (schedule : OrdinaryPlan) (observe : ℕ → PackedState → Bool) (j : ℕ) (prior : PackedState) :
    List (ℕ → Bool → List Piece) → Option PackedState
  | [] => some prior
  | runs::rest => do
    let result ← schedule.fastFallbackStep j prior runs
    if observe (j+1) result then scanFastFallback schedule observe (j+1) result rest else none


private theorem masks_eq : masks=Simd.Cache.make packedSize := Simd.Cache.literal_eq

private theorem coordSub : checkedSub packedSize coords (biasWord packedSize) =
    some (coords - masks.signedBias) := by decide +kernel

private theorem coordinate_digit {s : ℕ} (live : s<packedSize) : digit (coords - masks.signedBias) s = s := by
  have difference := checkedSub_get coordSub s
  have raw := coords_get live
  have offset : digit (biasWord packedSize) s=bias := by
    rw [biasWord,digit_splat _ _ _ (by decide),ite_eq_left live]
  unfold view at raw
  rw [offset] at difference
  omega

private theorem product_get {a b w s : ℕ} (c : laneProduct masks a b=some w) (live : s<packedSize) :
    digit w s=digit a s*digit b s := by
  rw [masks_eq,laneProduct_eq] at c
  exact checkedHadamard_get c live

private theorem cache_get {h : Pair} {f : FallbackCoordinates} {s : ℕ}
    (ready : initFallbackCoordinates h=some f) (live : s<packedSize) :
    digit f.positive s = digit h.a s*s ∧ digit f.negative s=digit h.b s*s := by
  simp only [initFallbackCoordinates,bind,pure,Option.bind_eq_some_iff,Option.some.injEq] at ready
  obtain ⟨p,hp,n,hn,rfl⟩ := ready
  rw [product_get hp live,product_get hn live,coordinate_digit live]
  exact ⟨rfl,rfl⟩

private theorem scalar_get {a c w s : ℕ} (done : plainMul masks a c=some w) :
    digit w s=digit a s*c := by
  rw [masks_eq,plainMul_eq] at done
  exact LegendreP2.Joint.Packed.plainMul_get done

private theorem offset_read {a b w s : ℕ} (done : masks.offset a b=some w) (live : s<packedSize) :
    view w s=(digit a s:ℤ)-digit b s := by
  rw [masks_eq,Simd.Cache.offset_eq] at done
  exact LegendreP2.Joint.Packed.offset_get done live

private theorem blend_read (cut a b s : ℕ) :
    view (blend cut a b) s = if s<cut then view a s else view b s := by
  unfold view
  rw [Simd.Cache.blend_eq,mix_get]
  split <;> rfl

theorem fastCoordinateHard_get {h : Pair} {f : FallbackCoordinates} {c s w : ℕ} {reverse : Bool}
    (ready : initFallbackCoordinates h=some f) (done : fastCoordinateHard h f c reverse=some w)
    (live : s<packedSize) :
    view w s=linear (if reverse then (s:ℤ)-c else (c:ℤ)-s) (digit h.a s) (-(digit h.b s:ℤ)) := by
  obtain ⟨hp,hn⟩ := cache_get ready live
  cases reverse with
  | false =>
    simp only [fastCoordinateHard,Bool.false_eq_true,ite_false,bind,pure,Option.bind_eq_some_iff,
      Option.some.injEq] at done
    obtain ⟨cp,cpDone,cn,cnDone,p,pDone,n,nDone,rfl⟩ := done
    simp only [Bool.false_eq_true,ite_false,blend_read]
    by_cases low : s<c
    · rw [ite_eq_left low,offset_read pDone live,scalar_get cpDone,hp,linear,ite_eq_left (by omega)]
      push_cast
      ring
    · rw [ite_eq_right low,offset_read nDone live,scalar_get cnDone,hn]
      by_cases same : s=c
      · subst s
        simp [linear]
      · rw [linear,ite_eq_right (by omega)]
        push_cast
        ring
  | true =>
    simp only [fastCoordinateHard,ite_true,bind,pure,Option.bind_eq_some_iff,Option.some.injEq] at done
    obtain ⟨cp,cpDone,cn,cnDone,p,pDone,n,nDone,rfl⟩ := done
    simp only [ite_true,blend_read]
    by_cases low : s<c
    · rw [ite_eq_left low,offset_read nDone live,scalar_get cnDone,hn,linear,ite_eq_right (by omega)]
      push_cast
      ring
    · rw [ite_eq_right low,offset_read pDone live,scalar_get cpDone,hp,linear,ite_eq_left (by omega)]
      push_cast
      ring


private theorem literal_read {z : ℤ} {s w : ℕ} (done : literal masks z=some w) (live : s<packedSize) :
    view w s=z := by
  rw [masks_eq,literal_eq] at done
  exact literal_get done live

private theorem constant_read {z : ℤ} {p n s w : ℕ} (done : constantHard masks z p n=some w)
    (live : s<packedSize) : view w s=linear z (digit p s) (-(digit n s:ℤ)) := by
  rw [masks_eq,constantHard_eq] at done
  exact constantHard_get live done

private theorem signedAdd_read {a b s w : ℕ} (done : masks.signedAdd a b=some w) (live : s<packedSize) :
    view w s=view a s+view b s := by
  rw [masks_eq,Simd.Cache.signedAdd_eq] at done
  exact LegendreP2.Joint.Packed.add_get done live

private theorem fallback_get {ctx : Context} {h : Pair} {f : FallbackCoordinates} {m s w : ℕ}
    {up : Bool} {regs : ℕ → ℕ} (trim : ctx.trim ≤ 33537)
    (pos : regs 2=h.a) (neg : regs 3=h.b)
    (ready : initFallbackCoordinates h=some f) (done : fastFallback ctx (regs 0) h f m up=some w)
    (live : s<packedSize) :
    view w s=unitValue (fun c i => digit (regs c) i) packedSize s (fallbackExpr ctx m up) := by
  let start := 33537-ctx.trim+2*ctx.trim*m
  have castStart : ((33537-ctx.trim+2*ctx.trim*m:ℕ):ℤ)=33537-ctx.trim+2*ctx.trim*m := by
    simp only [Nat.cast_add,Nat.cast_sub trim,Nat.cast_mul,Nat.cast_ofNat]
  cases up with
  | false =>
    simp only [fastFallback,Bool.false_eq_true,ite_false] at done
    rw [fastCoordinateHard_get ready done live]
    simp only [fallbackExpr,Bool.false_eq_true,ite_false,ite_true,unitValue,Nat.add_zero,castStart,pos,neg]
    congr 1
    ring
  | true =>
    let step := ctx.group.score-2*ctx.trim
    change (if step ≤ start then _ else none)=some w at done
    split at done
    · rename_i enough
      simp only [bind,Option.bind_eq_some_iff] at done
      obtain ⟨base, hb, other, ho, sum⟩ := done
      rw [signedAdd_read sum live,constant_read hb live,fastCoordinateHard_get ready ho live]
      have castDiff : ((33537-ctx.trim+2*ctx.trim*m-(ctx.group.score-2*ctx.trim):ℕ):ℤ)=
          (33537-ctx.trim+2*ctx.trim*m)-(ctx.group.score-2*ctx.trim:ℕ) := by
        rw [Nat.cast_sub enough,castStart]
      simp only [fallbackExpr,ite_true,Bool.false_eq_true,ite_false,unitValue,Nat.add_zero,pos,neg,
        castDiff]
      have same : (33537-(ctx.trim:ℤ)+2*ctx.trim*m)-(ctx.group.score-2*ctx.trim:ℕ)-s =
          33537-(ctx.trim:ℤ)+2*ctx.trim*m-s-(ctx.group.score-2*ctx.trim:ℕ) := by ring
      rw [same]
      have nonnegative : 0 ≤ ((ctx.group.score-2*ctx.trim:ℕ):ℤ) := Int.natCast_nonneg _
      simp only [linear,ite_eq_left nonnegative]
    · contradiction

private theorem fastRuns_get {ctx : Context} {h : Pair} {f : FallbackCoordinates} {m s w : ℕ}
    {up : Bool} {regs : ℕ → ℕ} {runs : List Piece} (trim : ctx.trim ≤ 33537)
    (pos : regs 2=h.a) (neg : regs 3=h.b) (coord : regs 20=coords)
    (ready : initFallbackCoordinates h=some f) (done : fastRuns ctx h f regs m up runs=some w)
    (live : s<packedSize) :
    view w s=unitValue (fun c i => digit (regs c) i) packedSize s (runsExpr ctx m up runs) := by
  induction runs generalizing w with
  | nil => exact literal_read done live
  | cons piece rest ih =>
    simp only [fastRuns,bind,pure,Option.bind_eq_some_iff,Option.some.injEq] at done
    obtain ⟨head, headDone, tail, tailDone, rfl⟩ := done
    rw [blend_read,runsExpr,unitValue]
    split
    · obtain ⟨stop, recipe⟩ := piece
      cases recipe
      · exact fallback_get trim pos neg ready headDone live
      · exact packed_value (by decide) coord live (by rw [←evaluate,←evaluateFull_eq]; exact headDone)
      · exact packed_value (by decide) coord live (by rw [←evaluate,←evaluateFull_eq]; exact headDone)
      · exact packed_value (by decide) coord live (by rw [←evaluate,←evaluateFull_eq]; exact headDone)
    · exact ih tailDone


theorem evalFusedLateColumn_read {ctx : Context} {h : Pair} {f : FallbackCoordinates}
    {m w : ℕ} {up : Bool} {regs : ℕ → ℕ} {pieces : List Piece} (trim : ctx.trim ≤ 33537)
    (pos : regs 2=h.a) (neg : regs 3=h.b) (coord : regs 20=coords)
    (ready : initFallbackCoordinates h=some f)
    (done : evalFusedLateColumn ctx h f regs m up pieces=some w) :
    LateReadColumn ctx packedSize regs m up pieces w := by
  dsimp only [evalFusedLateColumn] at done
  split at done
  · rename_i checked
    simp only [bind,pure,Option.bind_eq_some_iff,Option.some.injEq] at done
    obtain ⟨rest, restDone, zeroWord, zeroDone, rfl⟩ := done
    refine ⟨checked, ?_⟩
    intro s live
    rw [columnExpr,unitValue,blend_read]
    split
    · exact literal_read zeroDone live
    · exact fastRuns_get trim pos neg coord ready restDone live
  · contradiction

private theorem evalAffineColumn_read {schedule : OrdinaryPlan} {j m w : ℕ} {up : Bool}
    {prior result : PackedState} {f : FallbackCoordinates} {runs : ℕ → Bool → List Piece} {neighbor : Pair}
    (hardCheck : Simd.stage HardReplay.ops terminalHigh (schedule.group j) prior.hardWords=some result.hardWords)
    (ready : initFallbackCoordinates result.hardWords=some f)
    (done : schedule.evalAffineColumn j prior result.hardWords f runs m neighbor up=some w) :
    LateReadColumn (schedule.packedContext j prior) packedSize
      ((schedule.packedLateInputs hardCheck).withNeighbor (signedWord neighbor up)).regs m up (runs m up) w := by
  exact evalFusedLateColumn_read (show 400 ≤ 33537 by decide) rfl rfl rfl ready done

theorem fastFallbackStep_sound {schedule : OrdinaryPlan} {j n A lo hi : ℕ} {prior result : PackedState}
    {runs : ℕ → Bool → List Piece} (accepted : schedule.fastFallbackStep j prior runs=some result)
    (late : terminalHigh < 5*(schedule.group j).score) (positive : 0 < j) (within : j < schedule.count)
    (large : 2^60 ≤ n) (fits : lo ≤ 33536) (band : InFiniteScore lo hi n) (scope : hi ≤ 31296)
    (side : A=n^2 ∨ A=n*(n+1)) (before : schedule.State n A lo j prior.read) :
    schedule.State n A lo (j+1) result.read := by
  simp only [fastFallbackStep,bind,pure,Option.bind_eq_some_iff,Option.some.injEq] at accepted
  obtain ⟨hardWords,hardCheck,cache,ready,a,ha,b,hb,c,hc,d,hd,rfl⟩ := accepted
  let marks : FourPairs := ⟨a,b,c,d⟩
  have agrees (m : ℕ) (nonzero : 0 < m) (up : Bool) : neighbors marks m up=marks.word (m-1) up :=
    ite_eq_right (Nat.ne_of_gt nonzero)
  have columns : ∀ m<4, ∀ up,
      LateReadColumn (schedule.packedContext j prior) packedSize
        ((schedule.packedLateInputs (result:=⟨hardWords,marks.word⟩) hardCheck).withNeighbor
          (neighbors marks m up)).regs m up (runs m up) (marks.word m up) := by
    intro m small up
    interval_cases m
    · exact evalAffineColumn_read hardCheck ready (evalPair_read ha up)
    · exact evalAffineColumn_read hardCheck ready (evalPair_read hb up)
    · exact evalAffineColumn_read hardCheck ready (evalPair_read hc up)
    · exact evalAffineColumn_read hardCheck ready (evalPair_read hd up)
  exact schedule.step_of_late_reads_with late hardCheck agrees columns positive within large fits band scope side before

theorem scanFastFallback_sound (schedule : OrdinaryPlan)
    {j n A lo hi : ℕ} {prior result : PackedState} {runs : List (ℕ → Bool → List Piece)}
    {observe : ℕ → PackedState → Bool} (accepted : schedule.scanFastFallback observe j prior runs=some result)
    (late : ∀ k, j ≤ k → k < j+runs.length → terminalHigh < 5*(schedule.group k).score)
    (positive : 0 < j) (within : j+runs.length ≤ schedule.count)
    (large : 2^60 ≤ n) (fits : lo ≤ 33536) (band : InFiniteScore lo hi n) (scope : hi ≤ 31296)
    (side : A=n^2 ∨ A=n*(n+1)) (before : schedule.State n A lo j prior.read) :
    schedule.State n A lo (j+runs.length) result.read ∧
      ∀ k, j < k → k ≤ j+runs.length → ∃ atStage : PackedState,
        schedule.State n A lo k atStage.read ∧ observe k atStage=true := by
  induction runs generalizing j prior with
  | nil =>
    obtain rfl : prior=result := Option.some.inj accepted
    exact ⟨by simpa using before,by intro k lo hi; simp only [List.length_nil,Nat.add_zero] at hi; omega⟩
  | cons first rest ih =>
    obtain ⟨step,transition,continued⟩ := Option.bind_eq_some_iff.mp accepted
    split at continued
    next read =>
      have later := fastFallbackStep_sound transition (late j le_rfl (by simp)) positive
        (by simpa using lt_of_lt_of_le (show j < j+(first::rest).length by simp) within) large fits band scope side before
      have shifted : j+1+rest.length = j+(first::rest).length := by simp [Nat.add_assoc,Nat.add_comm]
      obtain ⟨finish,observed⟩ := ih continued
        (fun k lo hi => late k ((Nat.le_succ j).trans lo) (shifted ▸ hi))
        (Nat.succ_pos j) (shifted ▸ within) later
      refine ⟨shifted ▸ finish,?_⟩
      intro k lo hi
      by_cases atFirst : k=j+1
      · subst k
        exact ⟨step,later,read⟩
      · exact observed k (by omega) (shifted ▸ hi)
    · contradiction

#print axioms fastFallbackStep_sound
#print axioms scanFastFallback_sound

end
end OppermannP2.HalfTerminalQuadratic.OrdinaryPlan
