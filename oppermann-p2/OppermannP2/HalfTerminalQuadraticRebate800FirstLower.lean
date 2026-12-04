import OppermannP2.HalfTerminalQuadraticPackedUnitSchedule
import OppermannP2.HalfTerminalQuadraticRebate800Initial

/-! The full lower sign of the first marked channel at rebate 800. -/

namespace OppermannP2.HalfTerminalQuadratic.Rebate800FirstLower

open Lean Elab Term Finset LegendreP2 LegendreP2.FiniteSieve
open HalfJoint (hardMass signed jointWeight)
open LegendreP2.FiniteSieve.SimdWords (digit mix_get)
open LegendreP2.Joint.Packed (bias view)
open LegendreP2.Joint.Terminal.Machine (coords coords_get fastShared_get unitValue)
open PackedProgram (slot)
open Pilot (firstMarked firstMarkedPrimes)
open PackedUnitTruncation (accumulated accumulated_terms)
open PackedUnitTruncation.Stage1601 (count)
open Rebate800Schedule (priorAt markedAt weight priorAt_zero)
open private packedWord baseRegs from OppermannP2.HalfTerminalQuadraticPackedUnitCandidate1601
open private hardTable fallbackRegs from OppermannP2.HalfTerminalQuadraticPackedUnitMarkZero1601
open private firstBlock from OppermannP2.HalfTerminalQuadraticPackedUnitSchedule
open private bank_block from OppermannP2.HalfTerminalQuadraticRebate800Schedule
open private foldMin_le_member from OppermannP2.HalfTerminalQuadraticStepCheck
open private checkReceiptEquality from OppermannP2.HalfTerminalFiveReceiptArithmetic

set_option Elab.async false
set_option maxRecDepth 65000
set_option maxHeartbeats 0
set_option exponentiation.threshold 10000000

noncomputable section

private def residualExpr (trim m : ℕ) : Joint.Packed.Expr := .sub (.num (33537-(trim:ℤ)+2*trim*m)) .coord

def seedExpr (trim m : ℕ) (up : Bool) : Joint.Packed.Expr :=
  .hard (if up then residualExpr trim m else .sub (.num 0) (residualExpr trim m)) 0 1 0

theorem seedExpr_at {env : ℕ → ℕ → ℕ} {count s trim m : ℕ} {hard : Table}
    (positive : (env 0 s:ℤ)=hard.pos s) (negative : -(env 1 s:ℤ)=hard.neg s) (up : Bool) :
    unitValue env count s (seedExpr trim m up)=(Rebate.seed trim hard).marks m s up := by
  cases up <;> simp [seedExpr,residualExpr,unitValue,Rebate.seed,Rebate.residual,positive,negative] <;> congr 1 <;> ring

elab "rebate800LowerColumn%" column:num : term => do
  let some dir := (System.FilePath.mk (←getFileName)).parent | throwError "missing source directory"
  let path := dir / ".." / "data/handoff-2026-12-03/quadratic/bridge-to-d9/rebate800-phase/first-lower.bin"
  let raw ← IO.FS.readBinFile path
  let index := column.getNat
  unless raw.size=8*8*count && index<8 do throwError "invalid first rebate-800 lower column"
  return mkRawNatLit (packedWord raw (index*8*count) 0 count)

elab "checkRebate800Lower%" label:str result:term : term <= expected => do
  let rhs ← elabTerm result none
  synthesizeSyntheticMVarsNoPostponing
  let start ← IO.monoNanosNow
  let receipt ← checkReceiptEquality expected (← instantiateMVars rhs)
  IO.println s!"Rebate-800 first lower {label.getString} {((← IO.monoNanosNow)-start)/1000} microseconds"
  return receipt

private def seed0 : ℕ := rebate800LowerColumn% 0
private def seed1 : ℕ := rebate800LowerColumn% 1
private def seed2 : ℕ := rebate800LowerColumn% 2
private def seed3 : ℕ := rebate800LowerColumn% 3
private def orderOne : ℕ := rebate800LowerColumn% 4
private def orderThree : ℕ := rebate800LowerColumn% 5
private def fallback : ℕ := rebate800LowerColumn% 6
def lower : ℕ := rebate800LowerColumn% 7

private def evaluate := PackedCache.evaluateShared count (Simd.Cache.make count)
private def seed := Rebate.seed 400 HardReplay.base

private def seedRegs : ℕ → ℕ
  | 5 => seed0
  | 6 => seed1
  | 9 => seed2
  | 10 => seed3
  | 20 => coords
  | _ => 0

private theorem seed0_checked : evaluate baseRegs (seedExpr 400 0 false)=some seed0 :=
  checkRebate800Lower% "seed 0" (some seed0)
private theorem seed1_checked : evaluate baseRegs (seedExpr 400 1 true)=some seed1 :=
  checkRebate800Lower% "seed 1" (some seed1)
private theorem seed2_checked : evaluate baseRegs (seedExpr 400 2 false)=some seed2 :=
  checkRebate800Lower% "seed 2" (some seed2)
private theorem seed3_checked : evaluate baseRegs (seedExpr 400 3 true)=some seed3 :=
  checkRebate800Lower% "seed 3" (some seed3)
private theorem one_checked : evaluate seedRegs (accumulated firstMarked false 0 1)=some orderOne :=
  checkRebate800Lower% "order one" (some orderOne)
private theorem three_checked : evaluate seedRegs (accumulated firstMarked false 0 3)=some orderThree :=
  checkRebate800Lower% "order three" (some orderThree)

private def fallbackExpr : Joint.Packed.Expr := .hard (.sub (.num 0) (residualExpr 400 0)) 2 3 0

private theorem fallback_checked : evaluate fallbackRegs fallbackExpr=some fallback :=
  checkRebate800Lower% "fallback" (some fallback)

private def blend := Simd.Cache.blend

theorem assembled : blend 27897 orderThree (blend 31098 orderOne fallback)=lower :=
  checkRebate800Lower% "full lower" lower

private theorem eval_view {regs : ℕ → ℕ} {e : Joint.Packed.Expr} {out s : ℕ} (live : s<count)
    (coordinate : regs 20=coords) (checked : evaluate regs e=some out) :
    view out s=unitValue (fun c i => digit (regs c) i) count s e := by
  unfold evaluate at checked
  rw [PackedCache.evaluateShared_eq] at checked
  apply fastShared_get regs e (by decide) live _ checked
  rw [coordinate]
  exact coords_get live

private theorem seed_read {j s : ℕ} (live : s<count) (within : j≤3) :
    view (seedRegs (slot j (flip false j))) s=seed.marks j s (flip false j) := by
  have read (m : ℕ) (up : Bool) {out : ℕ} (checked : evaluate baseRegs (seedExpr 400 m up)=some out) :
      view out s=seed.marks m s up :=
    (eval_view live rfl checked).trans (seedExpr_at (hard:=HardReplay.base) rfl rfl up)
  interval_cases j
  · exact read 0 false seed0_checked
  · exact read 1 true seed1_checked
  · exact read 2 false seed2_checked
  · exact read 3 true seed3_checked

def stage : TerminalWords := Rebate.advanceLocal 400 seed HardReplay.base true Grid.Q 0 0 4 firstMarked

private theorem truncated_bound {s j out : ℕ} (within : j≤3) (odd : legal false j firstMarked.size)
    (room : s+j*1601≤terminalHigh) (uncharged : ((j+1:ℕ):ℤ)*801≤Rebate.residual 400 s 0)
    (checked : evaluate seedRegs (accumulated firstMarked false 0 j)=some out) :
    stage.marks 0 s false≤view out s := by
  have valid : Rebate.truncationAvailable 400 firstMarked s 0 j false := by
    refine ⟨?_,odd,fun _ exceeds => (not_lt_of_ge uncharged exceeds).elim⟩
    change j ≤ min 5 (min 4 ((34047-s)/1601))
    unfold terminalHigh at room
    exact le_min (within.trans (by decide)) (le_min (within.trans (by decide))
      ((Nat.le_div_iff_mul_le (by decide)).mpr (by omega)))
  have correction : Rebate.correction 400 seed Grid.Q s 0 j firstMarked=0 := by
    unfold Rebate.correction
    split
    · exact (congrArg (·*_) (max_eq_left (sub_nonpos.mpr uncharged))).trans (zero_mul _)
    · rfl
  have space : s+j*firstMarked.score<count := room.trans_lt (by decide)
  have live : s<count := (Nat.le_add_right s _).trans_lt space
  have reads (k : ℕ) (hk : k ≤ j) :
      (digit (seedRegs (slot (0+k) (flip false k))) (s+k*firstMarked.score):ℤ)-bias =
        Rebate.childAt 400 seed HardReplay.base true 0 (s+k*firstMarked.score) (0+k) (flip false k) := by
    have smaller : k<4 := hk.trans_lt (within.trans_lt (by decide))
    have reaches := (Nat.add_le_add_left (Nat.mul_le_mul_right firstMarked.score hk) s).trans_lt space
    simpa only [Nat.zero_add,Rebate.childAt,ite_eq_left smaller,view] using seed_read reaches (hk.trans within)
  have output := (eval_view live rfl checked).trans (accumulated_terms reads space)
  have termValue : view out s=Rebate.truncated 400 seed HardReplay.base true false
      Grid.Q 0 s 0 j firstMarked (Rebate.correction 400 seed Grid.Q s 0 j firstMarked) := by
    simpa only [Rebate.truncated,correction,add_zero] using output
  rw [termValue]
  simp only [stage,Rebate.advanceLocal,Rebate.markAt,Rebate.nextMark.eq_1,Rebate.localMark]
  apply foldMin_le_member
  apply List.mem_append_left
  unfold Rebate.truncationOffers
  exact List.mem_map.mpr ⟨j,List.mem_filter.mpr
    ⟨List.mem_range.mpr (Nat.lt_succ_of_le valid.1),decide_eq_true valid⟩,rfl⟩

private theorem fallback_at {s : ℕ} (live : s≤terminalHigh) :
    view fallback s=Rebate.fallbackAt 400 HardReplay.base hardTable s 0 801 false := by
  rw [eval_view (live.trans_lt (by decide)) rfl fallback_checked]
  simp [fallbackExpr,residualExpr,unitValue,Rebate.fallbackAt,Rebate.residual,
    hardTable,Simd.wordTable,Simd.words,fallbackRegs]

private theorem first_marked : markedAt 1=firstMarkedPrimes := by
  rw [←Rebate800Schedule.markedAt_step 0,show markedAt 0=∅ by simp [markedAt],empty_union,
    bank_block (j:=0) (by decide),firstBlock]

private theorem prime_weight {p : ℕ} (used : p∈firstMarkedPrimes) : weight p=(801:ℝ) := by
  have entered : p∈Rebate800Schedule.block 0 := by
    rwa [bank_block (j:=0) (by decide),firstBlock]
  exact (Rebate800Schedule.weight_on_block (by decide) entered).trans rfl

private theorem base_bounds {n A lo hi e t : ℕ} (large : 2^60 ≤ n) (fits : lo ≤ 33536)
    (band : InFiniteScore lo hi n) (entry : TerminalCell lo (priorAt 0) e t) :
    hardMass Grid.Q n A e (priorAt 0) ≤ HardReplay.base.pos t ∧
      -hardMass Grid.Q n A e (priorAt 0) ≤ HardReplay.base.neg t := by
  rw [priorAt_zero] at entry ⊢
  simpa only [HardReplay.base,Simd.wordTable,Simd.words,Int.cast_neg] using
    HardReplay.physical_hard (A:=A) large fits band entry

theorem stage_sound {n A lo hi : ℕ} (large : 2^60 ≤ n) (fits : lo ≤ 33536) (band : InFiniteScore lo hi n) :
    Rebate.Sound 400 Grid.Q n A lo 1601 false (priorAt 0) (markedAt 1) weight stage := by
  have seedSound : Rebate.Sound 400 Grid.Q n A lo 0 true (priorAt 0) ∅ weight seed :=
    Rebate.seed_sound weight HardReplay.base fun entry => base_bounds large fits band entry
  have separated : Disjoint (priorAt 0∪∅) firstMarkedPrimes := by
    rw [priorAt_zero,union_empty]
    apply Finset.disjoint_left.mpr
    intro p earlier fresh
    have small := (Nat.mem_primesBelow.mp earlier).1
    simp only [Pilot.firstMarkedPrimes,Finset.mem_insert,Finset.mem_singleton] at fresh
    omega
  have oldPrimes (p : ℕ) (used : p∈priorAt 0∪∅) : p.Prime := by
    rw [priorAt_zero,union_empty] at used
    exact (Nat.mem_primesBelow.mp used).2
  have countHits (x : ℕ) : (Joint.hits firstMarkedPrimes x).card ≤ 4 :=
    (Finset.card_le_card (Finset.filter_subset ..)).trans (by decide)
  have physical := Rebate.advance_sound (previousWeight:=0) (M:=4) (by decide) seedSound
    Pilot.firstMarked_cert (by decide) (by decide) separated oldPrimes (by decide) (Or.inl rfl)
    (by decide) (fun _ => by decide) (by simp) (by decide) (fun _ used => prime_weight used)
    (fun x _ => countHits x) HardReplay.base (fun entry => (base_bounds large fits band entry).1)
  simpa only [first_marked,empty_union,stage,show firstMarked.score=1601 by rfl] using Rebate.advanceLocal_sound physical

theorem lower_sound {n A lo hi d s : ℕ} (large : 2^60≤n) (fits : lo≤33536)
    (band : InFiniteScore lo hi n)
    (cell : TerminalCell lo (priorAt 0 ∪ markedAt 1) d s) (active : 1601 ≤ s) :
    signed Grid.Q n A d (jointWeight n A (priorAt 0) (markedAt 1) weight (Rebate.residual 400 s 0)) false ≤
      view lower s := by
  have directed := (stage_sound (A:=A) large fits band).marked (m:=0) cell (by decide) (Or.inr (by simpa using active)) false
  rw [←assembled]
  have atBlend (cut x y : ℕ) : view (blend cut x y) s=if s<cut then view x s else view y s := by
    simp only [blend,Simd.Cache.blend_eq,view,mix_get]
    split <;> rfl
  simp only [atBlend]
  split_ifs with first second
  · apply directed.trans
    exact Int.cast_le.mpr (truncated_bound (j:=3) (by decide) (by decide) (by unfold terminalHigh; omega)
      (by unfold Rebate.residual; omega) three_checked)
  · apply directed.trans
    exact Int.cast_le.mpr (truncated_bound (j:=1) (by decide) (by decide) (by unfold terminalHigh; omega)
      (by unfold Rebate.residual; omega) one_checked)
  · rw [fallback_at cell.live]
    have atFirst : TerminalCell lo ((5793:ℕ).primesBelow ∪ firstMarkedPrimes) d s := by
      simpa only [priorAt_zero,first_marked] using cell
    obtain ⟨positive,negative⟩ := PackedUnitTruncation.MarkZero1601.hard_sound (A:=A) large fits band atFirst
    have caps (p : ℕ) (used : p∈markedAt 1) : 0≤weight p ∧ weight p≤(801:ℕ) := by
      rw [first_marked] at used
      rw [prime_weight used]
      norm_num
    exact Rebate.fallbackAt_sound (up:=false) weight HardReplay.base hardTable caps
      (base_bounds large fits band cell.previous).1 (by simpa only [priorAt_zero,first_marked] using positive)
      (by simpa only [priorAt_zero,first_marked] using negative)

#print axioms assembled
#print axioms lower_sound

end
end OppermannP2.HalfTerminalQuadratic.Rebate800FirstLower
