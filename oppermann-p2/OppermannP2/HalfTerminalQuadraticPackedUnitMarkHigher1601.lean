import OppermannP2.HalfTerminalQuadraticPackedUnitMarkZero1601
import OppermannP2.HalfTerminalQuadraticPackedUnitRoutes

/-! Common unit-axis route for marked channels one through three at score 1601. -/

namespace OppermannP2.HalfTerminalQuadratic.PackedUnitTruncation.MarkHigher1601

open Lean Elab Term LegendreP2 LegendreP2.FiniteSieve HalfJoint
open LegendreP2.FiniteSieve.Packed (Pair)
open LegendreP2.FiniteSieve.SimdWords (splat)
open LegendreP2.Joint.Packed (bias view)
open LegendreP2.Joint.Terminal.Machine (coords)
open PackedProgram (slot)
open Pilot (firstMarked firstMarkedPrimes)
open Stage1601 (count)
open PackedUnitRoutes (assembleRuns assembleRuns_cons_view)
open MarkZero1601 (fallbackExpr fallback_at ordinary_at blend_view)
open private packedWord baseRegs seed0 seed1 seed2 seed3 ready0 ready1 ready2 ready3
  from OppermannP2.HalfTerminalQuadraticPackedUnitCandidate1601
open private evaluate eval_view fallbackRegs hardTable blend upperSeed0 upperSeed1 upperSeed2 upperSeed3 upperSeed4
  seedUp0 seedUp1 seedUp2 seedUp3 seedUp4 from OppermannP2.HalfTerminalQuadraticPackedUnitMarkZero1601
open private checkReceiptEquality from OppermannP2.HalfTerminalFiveReceiptArithmetic

set_option Elab.async false
set_option maxRecDepth 65000
set_option maxHeartbeats 0
set_option exponentiation.threshold 10000000
noncomputable section

structure Tape where
  upper4 : ℕ
  upper2 : ℕ
  lower3 : ℕ
  lower1 : ℕ
  fallbackU : ℕ
  fallbackL : ℕ
  upper : ℕ
  lower : ℕ

private def payload : TermElabM ByteArray := do
  let some directory := (System.FilePath.mk (←getFileName)).parent
    | throwError "missing packed higher-mark source directory"
  let path := directory / ".." / "data/handoff-2026-12-03/quadratic/bridge-to-d9/odd-choice-pilot/unit-higher" /
    "unit-mark-higher.bin"
  let raw ← IO.FS.readBinFile path
  unless raw.size=30*8*count do throwError "incorrect packed higher-mark table length"
  return raw

private def column (raw : ByteArray) (index : ℕ) := mkRawNatLit (packedWord raw (index*8*count) 0 count)

elab "higherUnitSeed%" index:num : term => do
  return column (←payload) index.getNat

elab "higherUnitTape%" index:num : term => do
  let raw ← payload
  return mkAppN (mkConst ``Tape.mk) (Array.ofFn (fun i : Fin 8 => column raw (6+8*index.getNat+i.val)))

elab "checkHigherUnit%" label:str result:term : term <= expected => do
  let rhs ← elabTerm result none
  synthesizeSyntheticMVarsNoPostponing
  let start ← IO.monoNanosNow
  let receipt ← checkReceiptEquality expected (← instantiateMVars rhs)
  let stop ← IO.monoNanosNow
  IO.println s!"Compressed higher mark {label.getString} {(stop-start)/1000} microseconds"
  return receipt

private def seed4L : ℕ := higherUnitSeed% 0
private def seed5U : ℕ := higherUnitSeed% 1
private def seed5L : ℕ := higherUnitSeed% 2
private def seed6U : ℕ := higherUnitSeed% 3
private def seed6L : ℕ := higherUnitSeed% 4
private def seed7U : ℕ := higherUnitSeed% 5

private def regs : ℕ→ℕ
  | 4 => upperSeed0
  | 5 => seed0
  | 6 => seed1
  | 7 => upperSeed1
  | 8 => upperSeed2
  | 9 => seed2
  | 10 => seed3
  | 11 => upperSeed3
  | 12 => upperSeed4
  | 13 => seed4L
  | 14 => seed5U
  | 15 => seed5L
  | 16 => seed6U
  | 17 => seed6L
  | 18 => seed7U
  | 20 => coords
  | _ => 0

private theorem ready4L : evaluate baseRegs (seedExpr 4 false)=some seed4L :=
  checkHigherUnit% "seed 4 lower" (some seed4L)
private theorem ready5U : evaluate baseRegs (seedExpr 5 true)=some seed5U :=
  checkHigherUnit% "seed 5 upper" (some seed5U)
private theorem ready5L : evaluate baseRegs (seedExpr 5 false)=some seed5L :=
  checkHigherUnit% "seed 5 lower" (some seed5L)
private theorem ready6U : evaluate baseRegs (seedExpr 6 true)=some seed6U :=
  checkHigherUnit% "seed 6 upper" (some seed6U)
private theorem ready6L : evaluate baseRegs (seedExpr 6 false)=some seed6L :=
  checkHigherUnit% "seed 6 lower" (some seed6L)
private theorem ready7U : evaluate baseRegs (seedExpr 7 true)=some seed7U :=
  checkHigherUnit% "seed 7 upper" (some seed7U)

private abbrev initial := TerminalWords.seed HardReplay.base
private abbrev baseSet := (5793:ℕ).primesBelow

private theorem seed_read {j s : ℕ} {up : Bool} (fit : s < count)
    (layer : j ≤ 6 ∨ j=7 ∧ up=true) :
    view (regs (slot j up)) s=initial.marks j s up := by
  have raw (m : ℕ) (u : Bool) {out : ℕ} (ready : evaluate baseRegs (seedExpr m u)=some out) :
      view out s=initial.marks m s u :=
    (eval_view fit rfl ready).trans (seed_at (base:=HardReplay.base) rfl rfl u)
  have bound : j ≤ 7 := by rcases layer with h|⟨rfl,_⟩ <;> omega
  interval_cases j
  · cases up
    · exact raw 0 false ready0
    · exact raw 0 true seedUp0
  · cases up
    · exact raw 1 false seedUp1
    · exact raw 1 true ready1
  · cases up
    · exact raw 2 false ready2
    · exact raw 2 true seedUp2
  · cases up
    · exact raw 3 false seedUp3
    · exact raw 3 true ready3
  · cases up
    · exact raw 4 false ready4L
    · exact raw 4 true seedUp4
  · cases up
    · exact raw 5 false ready5L
    · exact raw 5 true ready5U
  · cases up
    · exact raw 6 false ready6L
    · exact raw 6 true ready6U
  · have sign : up=true := by simpa using layer
    subst up
    exact raw 7 true ready7U

private def constant (z : ℤ) : ℕ := splat count ((bias:ℤ)+z).toNat

private def cornerQ : ℕ→ℤ
  | 1 => 3021987894672261
  | 2 => 3654107675875587
  | 3 => 4286227457078913
  | _ => 0

private def cornerO : ℕ→ℤ
  | 1 => 3021948248380877
  | 2 => 3654199832261982
  | 3 => 4286451416143087
  | _ => 0

private abbrev neighborValue : ℤ := -91145065406
/-- The same packed route handles all three higher marked channels. -/
def assembleHigher (m : ℕ) (words : Tape) : Pair :=
  ⟨assembleRuns words.fallbackU
      [(26280,words.upper4),(29496,words.upper2),(29497,constant (cornerQ m)),(29498,constant (cornerO m))],
    assembleRuns words.fallbackL [(27897,words.lower3),(31097,words.lower1),(31098,constant neighborValue)]⟩

private def tape1 : Tape := higherUnitTape% 0
private def tape2 : Tape := higherUnitTape% 1
private def tape3 : Tape := higherUnitTape% 2
private def tape : ℕ→Tape
  | 1 => tape1
  | 2 => tape2
  | _ => tape3

structure Checked (m : ℕ) (words : Tape) : Prop where
  upper4 : evaluate regs (accumulated firstMarked true m 4)=some words.upper4
  upper2 : evaluate regs (accumulated firstMarked true m 2)=some words.upper2
  lower3 : evaluate regs (accumulated firstMarked false m 3)=some words.lower3
  lower1 : evaluate regs (accumulated firstMarked false m 1)=some words.lower1
  fallbackU : evaluate fallbackRegs (fallbackExpr m true)=some words.fallbackU
  fallbackL : evaluate fallbackRegs (fallbackExpr m false)=some words.fallbackL
  upper : (assembleHigher m words).a=words.upper
  lower : (assembleHigher m words).b=words.lower

private theorem checked1 : Checked 1 tape1 :=
  ⟨checkHigherUnit% "1 upper order 4" (some tape1.upper4),
   checkHigherUnit% "1 upper order 2" (some tape1.upper2),
   checkHigherUnit% "1 lower order 3" (some tape1.lower3),
   checkHigherUnit% "1 lower order 1" (some tape1.lower1),
   checkHigherUnit% "1 upper fallback" (some tape1.fallbackU),
   checkHigherUnit% "1 lower fallback" (some tape1.fallbackL),
   checkHigherUnit% "1 assembled upper" tape1.upper,checkHigherUnit% "1 assembled lower" tape1.lower⟩
private theorem checked2 : Checked 2 tape2 :=
  ⟨checkHigherUnit% "2 upper order 4" (some tape2.upper4),
   checkHigherUnit% "2 upper order 2" (some tape2.upper2),
   checkHigherUnit% "2 lower order 3" (some tape2.lower3),
   checkHigherUnit% "2 lower order 1" (some tape2.lower1),
   checkHigherUnit% "2 upper fallback" (some tape2.fallbackU),
   checkHigherUnit% "2 lower fallback" (some tape2.fallbackL),
   checkHigherUnit% "2 assembled upper" tape2.upper,checkHigherUnit% "2 assembled lower" tape2.lower⟩
private theorem checked3 : Checked 3 tape3 :=
  ⟨checkHigherUnit% "3 upper order 4" (some tape3.upper4),
   checkHigherUnit% "3 upper order 2" (some tape3.upper2),
   checkHigherUnit% "3 lower order 3" (some tape3.lower3),
   checkHigherUnit% "3 lower order 1" (some tape3.lower1),
   checkHigherUnit% "3 upper fallback" (some tape3.fallbackU),
   checkHigherUnit% "3 lower fallback" (some tape3.fallbackL),
   checkHigherUnit% "3 assembled upper" tape3.upper,checkHigherUnit% "3 assembled lower" tape3.lower⟩

theorem checked {m : ℕ} (positive : 1 ≤ m) (channel : m ≤ 3) : Checked m (tape m) := by
  interval_cases m
  · exact checked1
  · exact checked2
  · exact checked3

private theorem constant_at {z : ℤ} {s : ℕ} (live : s < count)
    (lo : 0 ≤ (bias:ℤ)+z) (hi : (bias:ℤ)+z < SimdWords.radix) :
    view (constant z) s=z := by
  have raw : ((bias:ℤ)+z).toNat < SimdWords.radix := by
    exact_mod_cast (show (((bias:ℤ)+z).toNat:ℤ) < SimdWords.radix by rwa [Int.toNat_of_nonneg lo])
  unfold constant view
  rw [SimdWords.digit_splat _ _ _ raw,ite_eq_left live,Int.toNat_of_nonneg lo]
  ring

private def trial (m : ℕ) (v : ℤ) : TerminalWords :=
  ⟨HardReplay.mark1601.hard,fun k s up =>
    if k=m then v else HardReplay.mark1601.marks k s up⟩

private theorem trial_bound {m s : ℕ} {v : ℤ} {choice : MarkOfferChoice}
    (check : chosenMarkOffer initial (trial m v) HardReplay.base true true Grid.Q 0 0 4
      firstMarked s m choice=true) :
    HardReplay.mark1601.marks m s true ≤ v := by
  have result := chosenMarkOffer_sound check
  cases m with
  | zero =>
    change localMark initial HardReplay.base HardReplay.mark1601.hard true true Grid.Q 0 0 s 0 4
      firstMarked ≤ v
    simpa only [storedMarkOffer,trial,ite_true] using result
  | succ m =>
    change min (localMark initial HardReplay.base HardReplay.mark1601.hard true true Grid.Q 0 0 s (m+1) 4
      firstMarked) (neighborAt HardReplay.mark1601.hard s (HardReplay.mark1601.marks m s true) true) ≤ v
    simpa only [storedMarkOffer,trial,ite_true,ite_eq_right (Nat.ne_of_lt (Nat.lt_succ_self m))]
      using result

private theorem quad1 : chosenMarkOffer initial (trial 1 (cornerQ 1)) HardReplay.base true true Grid.Q 0 0 4
    firstMarked 29496 1 (.quadratic 2)=true := checkHigherUnit% "1 quadratic corner" true
private theorem quad2 : chosenMarkOffer initial (trial 2 (cornerQ 2)) HardReplay.base true true Grid.Q 0 0 4
    firstMarked 29496 2 (.quadratic 2)=true := checkHigherUnit% "2 quadratic corner" true
private theorem quad3 : chosenMarkOffer initial (trial 3 (cornerQ 3)) HardReplay.base true true Grid.Q 0 0 4
    firstMarked 29496 3 (.quadratic 2)=true := checkHigherUnit% "3 quadratic corner" true
private theorem occupied1 : chosenMarkOffer initial (trial 1 (cornerO 1)) HardReplay.base true true Grid.Q 0 0 4
    firstMarked 29497 1 .occupied=true := checkHigherUnit% "1 occupied corner" true
private theorem occupied2 : chosenMarkOffer initial (trial 2 (cornerO 2)) HardReplay.base true true Grid.Q 0 0 4
    firstMarked 29497 2 .occupied=true := checkHigherUnit% "2 occupied corner" true
private theorem occupied3 : chosenMarkOffer initial (trial 3 (cornerO 3)) HardReplay.base true true Grid.Q 0 0 4
    firstMarked 29497 3 .occupied=true := checkHigherUnit% "3 occupied corner" true

private theorem quad_at {m : ℕ} (positive : 1 ≤ m) (channel : m ≤ 3) :
    HardReplay.mark1601.marks m 29496 true ≤ view (constant (cornerQ m)) 29496 := by
  have result : HardReplay.mark1601.marks m 29496 true ≤ cornerQ m := by
    interval_cases m
    · exact trial_bound quad1
    · exact trial_bound quad2
    · exact trial_bound quad3
  have value : view (constant (cornerQ m)) 29496=cornerQ m := by
    interval_cases m <;> exact constant_at (by decide) (by decide) (by decide)
  rwa [value]

private theorem occupied_at {m : ℕ} (positive : 1 ≤ m) (channel : m ≤ 3) :
    HardReplay.mark1601.marks m 29497 true ≤ view (constant (cornerO m)) 29497 := by
  have result : HardReplay.mark1601.marks m 29497 true ≤ cornerO m := by
    interval_cases m
    · exact trial_bound occupied1
    · exact trial_bound occupied2
    · exact trial_bound occupied3
  have value : view (constant (cornerO m)) 29497=cornerO m := by
    interval_cases m <;> exact constant_at (by decide) (by decide) (by decide)
  rwa [value]

private theorem first_neighbor_word : view MarkZero1601.lower 31097=neighborValue := by decide +kernel
private theorem neighbor_hard : hardTable.neg 31097=0 := by decide +kernel

private theorem neighbor_sound {n A lo hi d : ℕ} {w : ℕ→ℝ} (m : ℕ)
    (large : 2^60 ≤ n) (fits : lo ≤ 33536) (band : InFiniteScore lo hi n)
    (weight : ∀ p∈firstMarkedPrimes,w p=(657:ℝ))
    (cell : TerminalCell lo (baseSet∪firstMarkedPrimes) d 31097) :
    signed Grid.Q n A d (jointWeight n A baseSet firstMarkedPrimes w (channelResidual 31097 m)) false ≤
      (neighborValue:ℝ) := by
  obtain ⟨p,reverse⟩ := MarkZero1601.hard_sound (A:=A) large fits band cell
  induction m with
  | zero =>
    have quoted := MarkZero1601.column_sound (A:=A) large fits band weight cell (by decide) false
    change _ ≤ (view MarkZero1601.lower 31097:ℝ) at quoted
    rw [first_neighbor_word] at quoted
    exact quoted
  | succ m ih =>
    simpa only [neighborAt,ite_false,Bool.false_eq_true,LegendreP2.Joint.linear,
      show ¬ (0:ℤ) ≤ -944 by decide,neighbor_hard,mul_zero,add_zero] using
      neighborAt_sound (up:=false) w hardTable neighborValue ih p reverse

private theorem main_seed {m k j t : ℕ} {up : Bool} (channel : m ≤ 3) (within : k ≤ j)
    (order : j ≤ 3 ∨ j=4 ∧ up=true) (fit : t < count) :
    view (regs (slot (m+k) (flip up k))) t=initial.marks (m+k) t (flip up k) := by
  apply seed_read fit
  by_cases small : m+k ≤ 6
  · exact Or.inl small
  · have found : j=4 ∧ up=true := order.resolve_left (by omega)
    have index : m+k=7 := by omega
    have power : k=4 := by omega
    exact Or.inr ⟨index,by rw [found.2,power]; decide⟩

theorem column_sound {n A lo hi d s m : ℕ} {w : ℕ→ℝ}
    (positive : 1 ≤ m) (channel : m ≤ 3) (large : 2^60 ≤ n) (fits : lo ≤ 33536)
    (band : InFiniteScore lo hi n) (weight : ∀ p∈firstMarkedPrimes,w p=(657:ℝ))
    (cell : TerminalCell lo (baseSet∪firstMarkedPrimes) d s) (active : (m+1)*1601 ≤ s) (up : Bool) :
    signed Grid.Q n A d (jointWeight n A baseSet firstMarkedPrimes w (channelResidual s m)) up ≤
      (view (if up then (tape m).upper else (tape m).lower) s:ℝ) := by
  have receipts := checked positive channel
  have marked := (HardReplay.physical_mark1601 (A:=A) large fits band weight).marked
    (m:=m) cell (by omega) (Or.inr active) up
  cases up
  · change _ ≤ (view (tape m).lower s:ℝ)
    rw [←receipts.lower]
    simp only [assembleHigher,assembleRuns_cons_view]
    simp only [assembleRuns]
    split_ifs with first second third
    · refine marked.trans (Int.cast_le.mpr
        (ordinary_at (j:=3) (up:=false) (regs:=regs) ?_ (by decide) (by decide) ?_ rfl receipts.lower3 ?_))
      · unfold terminalHigh; omega
      · intro _
        unfold channelResidual
        omega
      · exact fun _ h _ fit => main_seed channel h (Or.inl le_rfl) fit
    · refine marked.trans (Int.cast_le.mpr
        (ordinary_at (j:=1) (up:=false) (regs:=regs) ?_ (by decide) (by decide) ?_ rfl receipts.lower1 ?_))
      · unfold terminalHigh; omega
      · intro _
        unfold channelResidual
        omega
      · exact fun _ h _ fit => main_seed channel h (Or.inl (by decide)) fit
    · have point : s=31097 := by omega
      subst s
      rw [constant_at (by decide) (by decide) (by decide)]
      exact neighbor_sound m large fits band weight cell
    · rw [fallback_at cell.live false receipts.fallbackL]
      exact MarkZero1601.physical_fallback large fits band weight cell false
  · change _ ≤ (view (tape m).upper s:ℝ)
    rw [←receipts.upper]
    simp only [assembleHigher,assembleRuns_cons_view]
    simp only [assembleRuns]
    split_ifs with first second third fourth
    · refine marked.trans (Int.cast_le.mpr
        (ordinary_at (j:=4) (up:=true) (regs:=regs) ?_ (by decide) (by decide) ?_ rfl receipts.upper4 ?_))
      · unfold terminalHigh; omega
      · intro impossible
        omega
      · exact fun _ h _ fit => main_seed channel h (Or.inr ⟨rfl,rfl⟩) fit
    · refine marked.trans (Int.cast_le.mpr
        (ordinary_at (j:=2) (up:=true) (regs:=regs) ?_ (by decide) (by decide) ?_ rfl receipts.upper2 ?_))
      · unfold terminalHigh; omega
      · intro _
        unfold channelResidual
        omega
      · exact fun _ h _ fit => main_seed channel h (Or.inl (by decide)) fit
    · have point : s=29496 := by omega
      subst s
      exact marked.trans (Int.cast_le.mpr (quad_at positive channel))
    · have point : s=29497 := by omega
      subst s
      exact marked.trans (Int.cast_le.mpr (occupied_at positive channel))
    · rw [fallback_at cell.live true receipts.fallbackU]
      exact MarkZero1601.physical_fallback large fits band weight cell true

def output : PackedStage :=
  ⟨MarkZero1601.hard,⟨MarkZero1601.upper,MarkZero1601.lower⟩,⟨tape1.upper,tape1.lower⟩,
   ⟨tape2.upper,tape2.lower⟩,⟨tape3.upper,tape3.lower⟩⟩

def unitRead (state : PackedStage) : TerminalWords :=
  ⟨Simd.wordTable Simd.words state.hard,fun m s up => view (state.word m up) s⟩

theorem output_sound {n A lo hi : ℕ} {w : ℕ→ℝ}
    (large : 2^60 ≤ n) (fits : lo ≤ 33536) (band : InFiniteScore lo hi n)
    (weight : ∀ p∈firstMarkedPrimes,w p=(657:ℝ)) :
    (unitRead output).Sound Grid.Q n A lo 1601 false baseSet firstMarkedPrimes w := by
  constructor
  · exact fun c => MarkZero1601.hard_sound large fits band c
  · intro d s m cell channel reachable up
    have active : (m+1)*1601 ≤ s := reachable.resolve_left (by decide)
    interval_cases m
    · exact MarkZero1601.column_sound large fits band weight cell (by simpa using active) up
    · exact column_sound (by decide : 1 ≤ 1) (by decide) large fits band weight cell active up
    · exact column_sound (by decide : 1 ≤ 2) (by decide) large fits band weight cell active up
    · exact column_sound (by decide : 1 ≤ 3) (by decide) large fits band weight cell active up

#print axioms checked
#print axioms column_sound
#print axioms output_sound

end
end OppermannP2.HalfTerminalQuadratic.PackedUnitTruncation.MarkHigher1601
