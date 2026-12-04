import OppermannP2.HalfTerminalQuadraticPackedUnitCandidate1601
import OppermannP2.HalfTerminalQuadraticPackedReadout

/-! Shared packed stage-1601 routes for both signs of marked channel zero. -/

namespace OppermannP2.HalfTerminalQuadratic.PackedUnitTruncation.MarkZero1601

open Lean Elab Term LegendreP2 LegendreP2.FiniteSieve HalfJoint
open LegendreP2.FiniteSieve.Packed (Pair)
open LegendreP2.FiniteSieve.SimdWords (digit splat mix_get)
open LegendreP2.Joint.Packed (bias biasWord view)
open LegendreP2.Joint.Terminal.Machine (coords coords_get fastShared_get unitValue)
open PackedProgram (slot)
open Pilot (firstMarked firstMarkedPrimes firstMarked_cert)
open Stage1601 (count)
open private packedWord baseRegs seedRegs seed_read from OppermannP2.HalfTerminalQuadraticPackedUnitCandidate1601
open private checkReceiptEquality from OppermannP2.HalfTerminalFiveReceiptArithmetic
open private foldMin_le_member from OppermannP2.HalfTerminalQuadraticStepCheck
open private addterm_up from LegendreP2.SimdStage

set_option Elab.async false
set_option maxRecDepth 65000
set_option maxHeartbeats 0
set_option exponentiation.threshold 10000000
noncomputable section

elab "markZeroUnitColumn%" column:num : term => do
  let some directory := (System.FilePath.mk (←getFileName)).parent
    | throwError "missing packed mark-zero source directory"
  let path := directory / ".." / "data/handoff-2026-12-03/quadratic/bridge-to-d9/odd-choice-pilot/unit-mark0" /
    "unit-mark0-pair.bin"
  let raw ← IO.FS.readBinFile path
  let index := column.getNat
  unless raw.size=16*8*count && index < 16 do throwError "incorrect mark-zero packed column"
  let shifted := packedWord raw (index*8*count) 0 count
  return mkRawNatLit (if index < 3 then shifted-biasWord count else shifted)

elab "checkMarkZeroUnit%" label:str result:term : term <= expected => do
  let rhs ← elabTerm result none
  synthesizeSyntheticMVarsNoPostponing
  let start ← IO.monoNanosNow
  let receipt ← checkReceiptEquality expected (← instantiateMVars rhs)
  let stop ← IO.monoNanosNow
  IO.println s!"Compressed mark-zero {label.getString} {(stop-start)/1000} microseconds"
  return receipt

private def hardPos : ℕ := markZeroUnitColumn% 0
private def hardNeg : ℕ := markZeroUnitColumn% 1
private def correction1 : ℕ := markZeroUnitColumn% 2
private def upperSeed0 : ℕ := markZeroUnitColumn% 3
private def upperSeed1 : ℕ := markZeroUnitColumn% 4
private def upperSeed2 : ℕ := markZeroUnitColumn% 5
private def upperSeed3 : ℕ := markZeroUnitColumn% 6
private def upperSeed4 : ℕ := markZeroUnitColumn% 7
private def upper4 : ℕ := markZeroUnitColumn% 8
private def upper2 : ℕ := markZeroUnitColumn% 9
private def lower1 : ℕ := markZeroUnitColumn% 10
private def upper0 : ℕ := markZeroUnitColumn% 11
private def fallbackUpper : ℕ := markZeroUnitColumn% 12
private def fallbackLower : ℕ := markZeroUnitColumn% 13
def upper : ℕ := markZeroUnitColumn% 14
def lower : ℕ := markZeroUnitColumn% 15

def hard : Pair := ⟨hardPos,hardNeg⟩
private def masks := Simd.Cache.make count
private def evaluate := PackedCache.evaluateShared count masks

theorem hardChecked :
    Simd.stage HardReplay.ops terminalHigh firstMarked HardReplay.Through1600.output=some hard :=
  checkMarkZeroUnit% "ordinary hard pair" (some hard)

private theorem correctionChecked :
    masks.mulDiv HardReplay.Through1600.output.a (firstMarked.high 1) true=some correction1 :=
  checkMarkZeroUnit% "one-factor hard correction" (some correction1)

private theorem seedUp0 : evaluate baseRegs (seedExpr 0 true)=some upperSeed0 :=
  checkMarkZeroUnit% "seed upper 0" (some upperSeed0)
private theorem seedUp1 : evaluate baseRegs (seedExpr 1 false)=some upperSeed1 :=
  checkMarkZeroUnit% "seed upper 1" (some upperSeed1)
private theorem seedUp2 : evaluate baseRegs (seedExpr 2 true)=some upperSeed2 :=
  checkMarkZeroUnit% "seed upper 2" (some upperSeed2)
private theorem seedUp3 : evaluate baseRegs (seedExpr 3 false)=some upperSeed3 :=
  checkMarkZeroUnit% "seed upper 3" (some upperSeed3)
private theorem seedUp4 : evaluate baseRegs (seedExpr 4 true)=some upperSeed4 :=
  checkMarkZeroUnit% "seed upper 4" (some upperSeed4)

private def upperRegs : ℕ→ℕ
  | 4 => upperSeed0
  | 7 => upperSeed1
  | 8 => upperSeed2
  | 11 => upperSeed3
  | 12 => upperSeed4
  | 14 => correction1
  | 20 => coords
  | _ => 0

private def fallbackRegs : ℕ→ℕ
  | 2 => hard.a
  | 3 => hard.b
  | c => baseRegs c

def fallbackExpr (m : ℕ) (up : Bool) : Joint.Packed.Expr :=
  let a := residual m
  if up then .add (.hard (.num 657) 0 1 0) (.hard (.sub a (.num 657)) 2 3 0)
  else .hard (.sub (.num 0) a) 2 3 0

private def correctionExpr : Joint.Packed.Expr :=
  .add (.get 4 0) (.hard (.sub (.num 657) (residual 0)) 14 19 1601)

private theorem ready4 : evaluate upperRegs (accumulated firstMarked true 0 4)=some upper4 :=
  checkMarkZeroUnit% "upper order 4" (some upper4)
private theorem ready2 : evaluate upperRegs (accumulated firstMarked true 0 2)=some upper2 :=
  checkMarkZeroUnit% "upper order 2" (some upper2)
private theorem ready1 : evaluate seedRegs (accumulated firstMarked false 0 1)=some lower1 :=
  checkMarkZeroUnit% "lower order 1" (some lower1)
private theorem ready0 : evaluate upperRegs correctionExpr=some upper0 :=
  checkMarkZeroUnit% "upper order 0 with correction" (some upper0)
private theorem readyFallbackU : evaluate fallbackRegs (fallbackExpr 0 true)=some fallbackUpper :=
  checkMarkZeroUnit% "upper fallback" (some fallbackUpper)
private theorem readyFallbackL : evaluate fallbackRegs (fallbackExpr 0 false)=some fallbackLower :=
  checkMarkZeroUnit% "lower fallback" (some fallbackLower)

private def specialA : ℕ := splat count (bias+2389868113468934)
private def specialB : ℕ := splat count (bias+2389696664499771)
private def blend := Simd.Cache.blend

theorem upperChecked :
    blend 26281 upper4 (blend 29496 upper2 (blend 29497 specialA (blend 29498 specialB
      (blend 32409 fallbackUpper (blend 32447 upper0 fallbackUpper)))))=upper :=
  checkMarkZeroUnit% "assembled upper" upper

theorem lowerChecked :
    blend 27897 Stage1601.candidate (blend 31098 lower1 fallbackLower)=lower :=
  checkMarkZeroUnit% "assembled lower" lower

theorem blend_view (cut x y s : ℕ) :
    view (blend cut x y) s=if s < cut then view x s else view y s := by
  simp only [blend,Simd.Cache.blend_eq,view,mix_get]
  split <;> rfl

private theorem eval_view {regs : ℕ→ℕ} {out s : ℕ} {e : Joint.Packed.Expr} (live : s < count)
    (coordinate : regs 20=coords) (checked : evaluate regs e=some out) :
    view out s=unitValue (fun c i=>digit (regs c) i) count s e := by
  unfold evaluate masks at checked
  rw [PackedCache.evaluateShared_eq] at checked
  apply fastShared_get regs e (by decide) live _ checked
  rw [coordinate]
  exact coords_get live

private theorem seed_upper_read {j s : ℕ} (fit : s < count) (layer : j ≤ 4) :
    view (upperRegs (slot j (flip true j))) s=(TerminalWords.seed HardReplay.base).marks j s (flip true j) := by
  have raw (m : ℕ) (up : Bool) {out : ℕ} (ready : evaluate baseRegs (seedExpr m up)=some out) :
      view out s=(TerminalWords.seed HardReplay.base).marks m s up :=
    (eval_view fit rfl ready).trans (seed_at (base:=HardReplay.base) rfl rfl up)
  interval_cases j
  · exact raw 0 true seedUp0
  · exact raw 1 false seedUp1
  · exact raw 2 true seedUp2
  · exact raw 3 false seedUp3
  · exact raw 4 true seedUp4

private abbrev baseSet := (5793:ℕ).primesBelow
private abbrev initial := TerminalWords.seed HardReplay.base

theorem ordinary_at {m j s out : ℕ} {up : Bool} {regs : ℕ→ℕ}
    (room : s+j*1601 ≤ terminalHigh) (size : j ≤ 4) (legalWord : legal up j firstMarked.size)
    (gapless : j < 4 → ((j+1:ℕ):ℤ)*(657:ℤ) ≤ channelResidual s m)
    (coordsHere : regs 20=coords)
    (ready : evaluate regs (accumulated firstMarked up m j)=some out)
    (reads : ∀ k ≤ j,∀ t < count,view (regs (slot (m+k) (flip up k))) t=initial.marks (m+k) t (flip up k)) :
    HardReplay.mark1601.marks m s up ≤ view out s := by
  have depthBound : j ≤ stageDegree firstMarked s := by
    change j ≤ min 5 (min 4 ((34047-s)/1601))
    unfold terminalHigh at room
    exact le_min (size.trans (by decide)) (le_min size ((Nat.le_div_iff_mul_le (by decide)).mpr (by omega)))
  have allowed : truncationAvailable firstMarked s m j up := by
    refine ⟨depthBound,legalWord,?_⟩
    intro small excess
    exact (not_lt_of_ge (gapless small) excess).elim
  have correction : initial.correction Grid.Q s m j firstMarked=0 := by
    unfold TerminalWords.correction
    split
    · next small =>
        have fee : (↑(j+1):ℤ)*(↑(firstMarked.score-944):ℤ) ≤ channelResidual s m := gapless small
        rw [max_eq_left (sub_nonpos.mpr fee),zero_mul]
    · rfl
  have fits : s+j*firstMarked.score < count := by
    change s+j*1601 < 34176
    exact room.trans_lt (by decide)
  have live := (Nat.le_add_right s (j*firstMarked.score)).trans_lt fits
  have termRead (k : ℕ) (hk : k ≤ j) :
      (digit (regs (slot (m+k) (flip up k))) (s+k*firstMarked.score):ℤ)-bias=
        initial.childAt HardReplay.base true 0 (s+k*firstMarked.score) (m+k) (flip up k) := by
    have earlier : s+k*firstMarked.score ≤ s+j*firstMarked.score := by gcongr
    have physical : s+k*firstMarked.score ≤ terminalHigh := earlier.trans room
    simpa only [view,seed_child physical] using reads k hk _ (earlier.trans_lt fits)
  have result := (eval_view live coordsHere ready).trans (accumulated_terms termRead fits)
  have quote : view out s=initial.truncated HardReplay.base true up Grid.Q 0 s m j firstMarked
      (initial.correction Grid.Q s m j firstMarked) := by
    simpa only [TerminalWords.truncated,correction,add_zero] using result
  rw [quote]
  have found : initial.truncated HardReplay.base true up Grid.Q 0 s m j firstMarked
      (initial.correction Grid.Q s m j firstMarked) ∈
      truncationOffers initial HardReplay.base true up Grid.Q 0 s m firstMarked := by
    unfold truncationOffers
    exact List.mem_map.mpr ⟨j,List.mem_filter.mpr
      ⟨List.mem_range.mpr (Nat.lt_succ_of_le allowed.1),decide_eq_true allowed⟩,rfl⟩
  have localBound : localMark initial HardReplay.base HardReplay.mark1601.hard true up Grid.Q 0 0 s m 4
      firstMarked ≤ initial.truncated HardReplay.base true up Grid.Q 0 s m j firstMarked
        (initial.correction Grid.Q s m j firstMarked) :=
    foldMin_le_member _ _ _ (List.mem_append_left _ found)
  cases m with
  | zero => exact localBound
  | succ m => exact (min_le_left _ _).trans localBound

private def hardTable := Simd.wordTable Simd.words hard

theorem fallback_at {s m out : ℕ} (live : s ≤ terminalHigh) (up : Bool)
    (ready : evaluate fallbackRegs (fallbackExpr m up)=some out) :
    view out s=fallbackAt HardReplay.base hardTable s m 657 up := by
  have fit : s < count := live.trans_lt (by decide)
  have coordsHere : fallbackRegs 20=coords := rfl
  have same : (33065:ℤ)+944*m-s=channelResidual s m := by unfold channelResidual; ring
  cases up
  · rw [eval_view fit coordsHere ready]
    simp [fallbackExpr,unitValue,residual,fallbackAt,hardTable,Simd.wordTable,Simd.words,
      fallbackRegs,same]
  · rw [eval_view fit coordsHere ready]
    simp [fallbackExpr,unitValue,residual,fallbackAt,hardTable,HardReplay.base,Simd.wordTable,
      Simd.words,fallbackRegs,baseRegs,LegendreP2.Joint.linear,same]

theorem hard_sound {n A lo hi d s : ℕ} (large : 2^60 ≤ n) (fits : lo ≤ 33536)
    (band : InFiniteScore lo hi n) (cell : TerminalCell lo (baseSet∪firstMarkedPrimes) d s) :
    hardMass Grid.Q n A d (baseSet∪firstMarkedPrimes) ≤ hardTable.pos s ∧
      -hardMass Grid.Q n A d (baseSet∪firstMarkedPrimes) ≤ hardTable.neg s := by
  have checked := hardChecked
  rw [HardReplay.ops_eq,Simd.leanWords_eq] at checked
  have same : Simd.Agrees Simd.words terminalHigh HardReplay.base HardReplay.Through1600.output :=
    fun _ _ => ⟨rfl,rfl⟩
  obtain ⟨p,m⟩ := Simd.stage_agrees Simd.words_correct (by decide) same checked s cell.live
  have available {x t : ℕ} (entry : TerminalCell lo baseSet x t) :
      hardMass Grid.Q n A x baseSet ≤ HardReplay.base.pos t ∧
      -hardMass Grid.Q n A x baseSet ≤ HardReplay.base.neg t := by
    simpa only [HardReplay.base,Simd.wordTable,Simd.words,Int.cast_neg] using
      HardReplay.physical_hard (A:=A) large fits band entry
  have apart : Disjoint baseSet firstMarkedPrimes := by
    apply Finset.disjoint_left.mpr
    intro q earlier fresh
    have small := (Nat.mem_primesBelow.mp earlier).1
    simp only [Pilot.firstMarkedPrimes,Finset.mem_insert,Finset.mem_singleton] at fresh
    omega
  have result := terminal_hard_step_sound (by decide) firstMarked_cert apart
    (fun _ hp => (Nat.mem_primesBelow.mp hp).2) cell HardReplay.base available
  rwa [p,m] at result

theorem physical_fallback {n A lo hi d s m : ℕ} {w : ℕ→ℝ}
    (large : 2^60 ≤ n) (fits : lo ≤ 33536) (band : InFiniteScore lo hi n)
    (weight : ∀ p∈firstMarkedPrimes,w p=(657:ℝ))
    (cell : TerminalCell lo (baseSet∪firstMarkedPrimes) d s) (up : Bool) :
    signed Grid.Q n A d (jointWeight n A baseSet firstMarkedPrimes w (channelResidual s m)) up ≤
      fallbackAt HardReplay.base hardTable s m 657 up := by
  have original : hardMass Grid.Q n A d baseSet ≤ HardReplay.base.pos s := by
    simpa only [HardReplay.base,Simd.wordTable,Simd.words] using
      (HardReplay.physical_hard (A:=A) large fits band cell.previous).1
  obtain ⟨p,m⟩ := hard_sound (A:=A) large fits band cell
  exact fallbackAt_sound w HardReplay.base hardTable (fun q h => by rw [weight q h]; norm_num)
    original p m

private theorem fallback_sound {n A lo hi d s : ℕ} {w : ℕ→ℝ}
    (large : 2^60 ≤ n) (fits : lo ≤ 33536) (band : InFiniteScore lo hi n)
    (weight : ∀ p∈firstMarkedPrimes,w p=(657:ℝ))
    (cell : TerminalCell lo (baseSet∪firstMarkedPrimes) d s) (up : Bool) :
    signed Grid.Q n A d (jointWeight n A baseSet firstMarkedPrimes w (channelResidual s 0)) up ≤
      view (if up then fallbackUpper else fallbackLower) s := by
  cases up
  · change _ ≤ (view fallbackLower s:ℝ)
    rw [fallback_at cell.live false readyFallbackL]
    exact physical_fallback large fits band weight cell false
  · change _ ≤ (view fallbackUpper s:ℝ)
    rw [fallback_at cell.live true readyFallbackU]
    exact physical_fallback large fits band weight cell true

private theorem correction_read {s : ℕ} (fit : s < count) :
    (digit correction1 s:ℤ)=addterm Grid.Q firstMarked (HardReplay.base.pos s) 1 := by
  have eq : Simd.leanWords.mulDiv count HardReplay.Through1600.output.a
      (firstMarked.high 1) true=some correction1 := by
    simpa only [masks,Simd.Cache.mulDiv_eq,Simd.leanWords] using correctionChecked
  have h : Simd.words.mulDiv count HardReplay.Through1600.output.a (firstMarked.high 1) true=some correction1 := by
    rw [←Simd.leanWords_eq]
    exact eq
  have value := Simd.words_correct.mulDiv_get h fit
  change digit correction1 s=((digit HardReplay.Through1600.output.a s * firstMarked.high 1
    + (Grid.Q-1))/Grid.Q) at value
  change (digit correction1 s:ℤ)=addterm Grid.Q firstMarked (digit HardReplay.Through1600.output.a s) 1
  rw [addterm_up,value]

private theorem orderZero_at {s : ℕ} (late : 32409 ≤ s) (fits : s < 32447) :
    HardReplay.mark1601.marks 0 s true ≤ view upper0 s := by
  have live : s < count := by change s < 34176; omega
  have fit : s+1601 < count := by change s+1601 < 34176; omega
  have nonnegative : 0 ≤ (657:ℤ)-channelResidual s 0 := by unfold channelResidual; omega
  have allowed : truncationAvailable firstMarked s 0 0 true := by
    refine ⟨Nat.zero_le _,by decide,fun _ _ => ?_⟩
    change 1 ≤ min 5 (min 4 ((34047-s)/1601))
    exact le_min (by decide) (le_min (by decide) ((Nat.le_div_iff_mul_le (by decide)).mpr (by omega)))
  have parent : view upperSeed0 s=initial.marks 0 s true := seed_upper_read (j:=0) live (by decide)
  have stepFee : initial.truncated HardReplay.base true true Grid.Q 0 s 0 0 firstMarked
      (initial.correction Grid.Q s 0 0 firstMarked)=view upper0 s := by
    rw [eval_view live rfl ready0]
    simp only [correctionExpr,unitValue,Nat.add_zero,ite_eq_left live,upperRegs,TerminalWords.truncated,
      Nat.zero_add,Finset.sum_range_one,LegendreP2.Joint.Direct25.term,ite_true,Nat.zero_mul,
      TerminalWords.childAt,show (0:ℕ) < 4 by decide,TerminalWords.correction,
      show 0 < firstMarked.size by decide,show firstMarked.score=1601 by rfl,
      show flip true 0=true by rfl,residual]
    change initial.marks 0 s true+max 0 (657-channelResidual s 0)*
        addterm Grid.Q firstMarked (HardReplay.base.pos (s+1601)) 1 =
      view upperSeed0 s+LegendreP2.Joint.linear ((657:ℤ)-(33065+944*↑(0:ℕ)-s))
        (digit correction1 (s+1601)) (-↑(digit 0 (s+1601)))
    rw [←parent,correction_read fit,max_eq_right nonnegative]
    rw [show (657:ℤ)-(33065+944*↑(0:ℕ)-s)=657-channelResidual s 0 by simp [channelResidual]]
    rw [LegendreP2.Joint.linear,ite_eq_left nonnegative]
  rw [←stepFee]
  simp only [HardReplay.mark1601,TerminalWords.advance,nextMark.eq_1,localMark]
  apply foldMin_le_member
  apply List.mem_append_left
  exact List.mem_map.mpr ⟨0,List.mem_filter.mpr
    ⟨List.mem_range.mpr (Nat.lt_succ_of_le (Nat.zero_le _)),decide_eq_true allowed⟩,rfl⟩

private def trial (value : ℤ) : TerminalWords :=
  ⟨HardReplay.mark1601.hard,fun _ _ _=>value⟩

private theorem cornerA :
    chosenMarkOffer initial (trial 2389868113468934) HardReplay.base true true Grid.Q 0 0 4
      firstMarked 29496 0 (.quadratic 2)=true :=
  checkMarkZeroUnit% "quadratic corner" true

private theorem cornerB :
    chosenMarkOffer initial (trial 2389696664499771) HardReplay.base true true Grid.Q 0 0 4
      firstMarked 29497 0 .occupied=true :=
  checkMarkZeroUnit% "occupied corner" true

private theorem cornerWordA : HardReplay.mark1601.marks 0 29496 true ≤ view specialA 29496 := by
  have bound := chosenMarkOffer_sound cornerA
  have word : view specialA 29496=2389868113468934 := by
    unfold view specialA
    rw [SimdWords.digit_splat _ _ _ (by decide),ite_eq_left (by decide)]
    norm_num
  rw [word]
  exact bound

private theorem cornerWordB : HardReplay.mark1601.marks 0 29497 true ≤ view specialB 29497 := by
  have bound := chosenMarkOffer_sound cornerB
  have word : view specialB 29497=2389696664499771 := by
    unfold view specialB
    rw [SimdWords.digit_splat _ _ _ (by decide),ite_eq_left (by decide)]
    norm_num
  rw [word]
  exact bound

theorem column_sound {n A lo hi d s : ℕ} {w : ℕ→ℝ}
    (large : 2^60 ≤ n) (fits : lo ≤ 33536) (band : InFiniteScore lo hi n)
    (weight : ∀ p∈firstMarkedPrimes,w p=(657:ℝ))
    (cell : TerminalCell lo (baseSet∪firstMarkedPrimes) d s) (active : 1601 ≤ s) (up : Bool) :
    signed Grid.Q n A d (jointWeight n A baseSet firstMarkedPrimes w (channelResidual s 0)) up ≤
      view (if up then upper else lower) s := by
  have marked := (HardReplay.physical_mark1601 (A:=A) large fits band weight).marked
    (m:=0) cell (by decide) (Or.inr (by simpa using active)) up
  have cutoff : s ≤ 34047 := cell.live
  cases up
  · change _ ≤ (view lower s:ℝ)
    rw [←lowerChecked,blend_view,blend_view]
    split_ifs with early middle
    · exact Stage1601.physical_candidate large fits band weight cell active (by unfold terminalHigh; omega)
    · refine marked.trans (Int.cast_le.mpr
        (ordinary_at (m:=0) (j:=1) (up:=false) (regs:=seedRegs) ?_ (by decide) (by decide) ?_ rfl ready1 ?_))
      · unfold terminalHigh; omega
      · intro _
        unfold channelResidual
        omega
      · intro k within t fit
        simpa only [Nat.zero_add] using seed_read fit (within.trans (by decide))
    · exact fallback_sound large fits band weight cell false
  · change _ ≤ (view upper s:ℝ)
    rw [←upperChecked]
    simp only [blend_view]
    split_ifs with first second third fourth fifth sixth
    · refine marked.trans (Int.cast_le.mpr
        (ordinary_at (m:=0) (j:=4) (up:=true) (regs:=upperRegs) ?_ (by decide) (by decide) ?_ rfl ready4 ?_))
      · unfold terminalHigh; omega
      · intro impossible
        omega
      · intro k within t fit
        simpa only [Nat.zero_add] using seed_upper_read fit within
    · refine marked.trans (Int.cast_le.mpr
        (ordinary_at (m:=0) (j:=2) (up:=true) (regs:=upperRegs) ?_ (by decide) (by decide) ?_ rfl ready2 ?_))
      · unfold terminalHigh; omega
      · intro _
        unfold channelResidual
        omega
      · intro k within t fit
        simpa only [Nat.zero_add] using seed_upper_read fit (within.trans (by decide))
    · have point : s=29496 := by omega
      subst s
      exact marked.trans (Int.cast_le.mpr cornerWordA)
    · have point : s=29497 := by omega
      subst s
      exact marked.trans (Int.cast_le.mpr cornerWordB)
    · exact fallback_sound large fits band weight cell true
    · exact marked.trans (Int.cast_le.mpr (orderZero_at (by omega) sixth))
    · exact fallback_sound large fits band weight cell true

/-- A physical state whose first marked channel uses the shared packed pair. -/
def verifiedWords : TerminalWords :=
  ⟨hardTable,fun m s up =>
    if m=0 then view (if up then upper else lower) s else fallbackAt HardReplay.base hardTable s m 657 up⟩

theorem verifiedWords_sound {n A lo hi : ℕ} {w : ℕ→ℝ}
    (large : 2^60≤n) (fits : lo≤33536) (band : InFiniteScore lo hi n)
    (weight : ∀ p∈firstMarkedPrimes,w p=(657:ℝ)) :
    verifiedWords.Sound Grid.Q n A lo 1601 false baseSet firstMarkedPrimes w := by
  constructor
  · exact fun c => hard_sound large fits band c
  · intro d s m cell _ live up
    by_cases zero : m=0
    · subst m
      have active : 1601 ≤ s := by simpa using live
      simpa only [verifiedWords,ite_true] using column_sound large fits band weight cell active up
    · simp only [verifiedWords,ite_eq_right zero]
      have original : hardMass Grid.Q n A d baseSet≤HardReplay.base.pos s := by
        simpa only [HardReplay.base,Simd.wordTable,Simd.words] using
          (HardReplay.physical_hard (A:=A) large fits band cell.previous).1
      obtain ⟨p,m⟩ := hard_sound (A:=A) large fits band cell
      exact fallbackAt_sound w HardReplay.base hardTable (fun q h => by rw [weight q h]; norm_num)
        original p m

theorem verifiedWords_offer (s span : ℕ) :
    rawOffer verifiedWords s span=view upper s+(span:ℤ)*digit hard.a s := by
  rfl

#print axioms ordinary_at
#print axioms fallback_sound
#print axioms column_sound
#print axioms verifiedWords_sound

#print axioms hardChecked
#print axioms upperChecked
#print axioms lowerChecked

end
end OppermannP2.HalfTerminalQuadratic.PackedUnitTruncation.MarkZero1601
