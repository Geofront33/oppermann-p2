import OppermannP2.HalfTerminalQuadraticStock64StageBlock
import OppermannP2.HalfTerminalQuadraticStock64HeadSplit

/-! Traverse only the stage and address breaks in one row's middle price law. -/

namespace OppermannP2.HalfTerminalQuadratic.ExtendedCover.Stock64

open Finset

set_option Elab.async false

def middleWidth (i : Fin 99) (k : ℕ) : ℕ :=
  let stage := headSlot k
  let remaining := headLevel stage+headStageWidth stage-k
  let panelRemaining := 192-(rowAddress i k-(headLevel stage+2245))%192
  min remaining panelRemaining

def middlePrice (i : Fin 99) (k : ℕ) : ℕ :=
  if k < tailStart then middleFee i k else tailFee i k

def middleDebitFrom (i : Fin 99) (first : ℕ) (steps : ℕ) : Option ℕ :=
  if first = tailStart then some 0 else
  match steps with
  | 0 => none
  | steps+1 =>
    let count := middleWidth i first
    if 5633 ≤ first ∧ first+count ≤ tailStart ∧ checkStageBlock i (headSlot first) first count=true then
      (middleDebitFrom i (first+count) steps).map fun later =>
        groupedBlockCap first count (stageAnchor i first) (stageIncrement i first)
          (middlePrice i (first+count))+later
    else none

theorem middle_debit_from_sound (i : Fin 99) (first steps : ℕ) {debit : ℕ}
    (accepted : middleDebitFrom i first steps=some debit) :
    (∑ j ∈ range (tailStart-first), centeredFeeSharperLower (first+j)
      (middlePrice i (first+j)) (middlePrice i (first+(j+1)))) ≤ debit := by
  induction steps generalizing first debit with
  | zero =>
    rw [middleDebitFrom] at accepted
    split at accepted
    · rename_i stop
      simp [stop] at *
    · contradiction
  | succ steps ih =>
    rw [middleDebitFrom] at accepted
    split at accepted
    · rename_i stop
      simp [stop] at *
    · let count := middleWidth i first
      dsimp only at accepted
      split at accepted
      · rename_i valid
        have check : checkStageBlock i (headSlot first) first count = true := valid.2.2
        have live (j : ℕ) (hj : j<count) : middlePrice i (first+j)=middleFee i (first+j) := by
          unfold middlePrice
          have upper : first+count ≤ tailStart := valid.2.1
          exact ite_eq_left (by omega)
        have group := charge_of_stage_block i (fee:=middlePrice i) (by have := valid.1; omega) check live
        obtain ⟨later, rest, total⟩ := Option.map_eq_some_iff.mp accepted
        have more := ih _ rest
        have size : tailStart-first=count+(tailStart-(first+count)) := by
          have upper : first+count ≤ tailStart := valid.2.1
          omega
        rw [size, Finset.sum_range_add]
        simpa only [←total, Nat.add_assoc] using Nat.add_le_add group more
      · contradiction

theorem middle_debit_sound (i : Fin 99) {steps debit : ℕ}
    (accepted : middleDebitFrom i 5633 steps=some debit) :
    middleHeadCharge (middlePrice i) ≤ debit := by
  have rest := middle_debit_from_sound i 5633 steps accepted
  unfold middleHeadCharge
  refine (le_of_eq (sum_congr rfl ?_)).trans rest
  intro j _
  rw [show 5634+j=5633+(j+1) by omega]

private structure PricedStageBlock where
  count : ℕ
  anchor : ℤ
  increment : ℤ

/-- Check the block and compute its initial fee and increment from the same chord. -/
private def pricedStageBlock (i : Fin 99) (start : ℕ) : Option PricedStageBlock :=
  let r := rowAt i
  let stage := headSlot start
  let level := headLevel stage
  let startAddress := rowAddress i start
  let addressOffset := startAddress-(level+2245)
  let panel := addressOffset/192
  let count := min (level+headStageWidth stage-start) (192-addressOffset%192)
  let last := start+count-1
  let chord := headChord stage panel
  let anchor := chord.feeStart startAddress (r.hi-r.lo) (r.hi-400)
  let increment := chord.feeStep (r.hi-r.lo) (r.hi-400)
  if 5633 ≤ start ∧ start+count ≤ tailStart ∧
      (0 < count ∧ 1920 ≤ stage ∧ level ≤ start ∧
      last < level+headStageWidth stage ∧
      panel = headPanel stage (rowAddress i last) ∧
      max (rowAddress i level) chord.first = startAddress ∧ 0 ≤ anchor ∧
      0 ≤ anchor+increment*((count-1:ℕ):ℤ)) then
    some ⟨count,anchor,increment⟩
  else none

/-- Return the first fee with the debit so the preceding block can charge its seam. -/
def middleDebitWithFirst (i : Fin 99) (start : ℕ) (steps : ℕ) : Option (ℕ × ℕ) :=
  if start = tailStart then some (tailFee i start, 0) else
    match steps with
    | 0 => none
    | steps+1 => do
      let block ← pricedStageBlock i start
      let (nextFee,later) ← middleDebitWithFirst i (start+block.count) steps
      return (block.anchor.toNat,
        groupedBlockCap start block.count block.anchor block.increment nextFee+later)

private theorem pricedStageBlock_eq (i : Fin 99) (start : ℕ) :
    pricedStageBlock i start =
      let count := middleWidth i start
      if 5633 ≤ start ∧ start+count ≤ tailStart ∧
          checkStageBlock i (headSlot start) start count = true then
        some ⟨count, stageAnchor i start, stageIncrement i start⟩
      else none := by
  dsimp only [pricedStageBlock, middleWidth]
  apply if_congr
  · rw [checkStageBlock, decide_eq_true_eq]
    rfl
  · rfl
  · rfl

theorem middleDebitWithFirst_eq (i : Fin 99) (start steps : ℕ) :
    middleDebitWithFirst i start steps =
      (middleDebitFrom i start steps).map (fun debit => (middlePrice i start, debit)) := by
  induction steps generalizing start with
  | zero =>
    rw [middleDebitWithFirst, middleDebitFrom]
    by_cases terminal : start = tailStart
    · simp [terminal, middlePrice]
    · simp [terminal]
  | succ steps ih =>
    rw [middleDebitWithFirst, middleDebitFrom]
    by_cases terminal : start = tailStart
    · simp [terminal, middlePrice]
    · simp only [ite_eq_right terminal, pricedStageBlock_eq]
      let count := middleWidth i start
      by_cases valid : 5633 ≤ start ∧ start+count ≤ tailStart ∧
          checkStageBlock i (headSlot start) start count = true
      · have positive : 0 < count := (of_decide_eq_true valid.2.2).1
        have before : start < tailStart := by have := valid.2.1; omega
        have price := stage_block_progression i valid.2.2 (j := 0) positive
        simp only [Nat.cast_zero, mul_zero, add_zero] at price
        have firstPrice : (stageAnchor i start).toNat = middlePrice i start := by
          rw [← price, middlePrice, ite_eq_left before]
          simp
        unfold count at valid
        simp only [ite_eq_left valid, Option.bind_eq_bind, Option.bind_some]
        rw [ih]
        cases middleDebitFrom i (start+middleWidth i start) steps <;> simp [firstPrice]
      · simp [count, valid]

section SharedPanelGeometry

set_option maxRecDepth 65000
set_option maxHeartbeats 0
set_option exponentiation.threshold 45000

/-- Each stage uses the same panel offsets as every other stage of its width. -/
private def relativeEndpoints (wide : Bool) (panel : ℕ) : ℕ × ℕ :=
  if wide then
    match panel with
    | 0 => (2245,2436)
    | 1 => (2437,2626)
    | 2 => (2633,2820)
    | 3 => (2821,3012)
    | 4 => (3013,3204)
    | 5 => (3205,3396)
    | 6 => (3397,3585)
    | 7 => (3618,3752)
    | 8 => (3790,3939)
    | 9 => (3982,4040)
    | _ => (0,0)
  else
    match panel with
    | 0 => (2245,2433)
    | 1 => (2439,2622)
    | 2 => (2633,2818)
    | 3 => (2834,3012)
    | 4 => (3013,3203)
    | 5 => (3230,3396)
    | 6 => (3428,3581)
    | 7 => (3618,3748)
    | 8 => (3790,3935)
    | 9 => (3982,4036)
    | _ => (0,0)

private structure BlockShape where
  panel : ℕ
  skip : ℕ
  count : ℕ
  advance : ℕ
  denominator : ℕ

private def makeBlock (wide : Bool) (q0 height skip count : ℕ) : Option BlockShape :=
  let q := q0+skip
  let panel := (q-2245)/192
  let edges := relativeEndpoints wide panel
  if 0 < count ∧ panel < 10 ∧ max q0 edges.1=q ∧
      (q+count-1-2245)/192=panel then
    some ⟨panel,skip,count,q-edges.1,max 1 (edges.2-edges.1)*height⟩
  else none

private def phaseShape (wide : Bool) (q0 height len : ℕ) : Option (List BlockShape) := do
  let count := min len (192-(q0-2245)%192)
  let first ← makeBlock wide q0 height 0 count
  if count < len then
    let second ← makeBlock wide q0 height count (len-count)
    some [first,second]
  else some [first]

private def phaseBlockStep (span j level : ℕ) (shape : BlockShape) (later : ℕ × ℕ) : Option (ℕ × ℕ) :=
  let c := headChord j shape.panel
  let change := c.combinedStep span
  let anchor := ceilDivInt (c.mark+span*c.hard+shape.advance*change) shape.denominator
  let inc := ceilDivInt change shape.denominator
  if 0 ≤ anchor ∧ 0 ≤ anchor+inc*((shape.count-1:ℕ):ℤ) then
    some (anchor.toNat,groupedBlockCap (level+shape.skip) shape.count anchor inc later.1+later.2)
  else none

private def phaseBlocks (span j level : ℕ) (later : ℕ × ℕ) : List BlockShape → Option (ℕ × ℕ)
  | [] => some later
  | piece::rest => do
    let ending ← phaseBlocks span j level later rest
    phaseBlockStep span j level piece ending

private def phaseDebits (span len : ℕ) (shapes : List BlockShape) (ending : ℕ × ℕ)
    (j level : ℕ) : ℕ → Option (ℕ × ℕ)
  | 0 => some ending
  | count+1 => do
    let later ← phaseDebits span len shapes ending (j+1) (level+len) count
    phaseBlocks span j level later shapes

private def middleDebitAcrossPhasesFrom (lo hi wideSteps tail : ℕ) : Option (ℕ × ℕ) := do
  let shapes4 ← phaseShape false (33537-lo) (hi-400) 4
  let shapes8 ← phaseShape true (33537-lo) (hi-400) 8
  let readyTail ← phaseDebits (hi-lo) 8 shapes8 (tail,0) 2112 6401 wideSteps
  phaseDebits (hi-lo) 4 shapes4 readyTail 1920 5633 192

/-- Charge the two consecutive score phases using one block shape per row and width. -/
def middleDebitAcrossPhasesThrough (i : Fin 99) (wideSteps terminalFee : ℕ) : Option ℕ :=
  let r := rowAt i
  (middleDebitAcrossPhasesFrom r.lo r.hi wideSteps terminalFee).map Prod.snd

def middleDebitAcrossPhases (i : Fin 99) : Option ℕ :=
  middleDebitAcrossPhasesThrough i 288 (tailFee i tailStart)

private def geometryCheck (j panel : ℕ) : Bool :=
  let edges := relativeEndpoints (2112 ≤ j) panel
  decide ((headChord j panel).first = headLevel j+edges.1 ∧
    (headChord j panel).last = headLevel j+edges.2)

private theorem earlyGeometry :
    ((List.range' 1920 192).all (fun j => (List.range 10).all (geometryCheck j))) = true :=
  by decide +kernel
private theorem laterGeometry :
    ((List.range' 2112 288).all (fun j => (List.range 10).all (geometryCheck j))) = true :=
  by decide +kernel

private def phaseStart (wide : Bool) : ℕ := if wide then 2112 else 1920
private def phaseEnd (wide : Bool) : ℕ := if wide then 2400 else 2112
private def phaseWidth (wide : Bool) : ℕ := if wide then 8 else 4

private theorem template_sound {wide : Bool} {j panel : ℕ}
    (early : phaseStart wide ≤ j) (late : j < phaseEnd wide) (pg : panel < 10) :
    let edges := relativeEndpoints wide panel
    (headChord j panel).first = headLevel j+edges.1 ∧
      (headChord j panel).last = headLevel j+edges.2 := by
  cases wide
  · simp only [phaseStart, Bool.false_eq_true, ite_false] at early
    simp only [phaseEnd, Bool.false_eq_true, ite_false] at late
    have found : j ∈ List.range' 1920 192 := List.mem_range'_1.mpr ⟨early,by omega⟩
    have check := List.all_eq_true.mp (List.all_eq_true.mp earlyGeometry j found) panel
      (List.mem_range.mpr pg)
    have h := of_decide_eq_true check
    rw [show decide (2112 ≤ j) = false from decide_eq_false (by omega)] at h
    exact h
  · simp only [phaseStart, ite_true] at early
    simp only [phaseEnd, ite_true] at late
    have found : j ∈ List.range' 2112 288 := List.mem_range'_1.mpr ⟨early,by omega⟩
    have check := List.all_eq_true.mp (List.all_eq_true.mp laterGeometry j found) panel
      (List.mem_range.mpr pg)
    have h := of_decide_eq_true check
    rw [show decide (2112 ≤ j) = true from decide_eq_true early] at h
    exact h

private theorem stage_geometry {wide : Bool} {j : ℕ}
    (early : phaseStart wide ≤ j) (late : j < phaseEnd wide) :
    1920 ≤ j ∧ 5633 ≤ headLevel j ∧ headLevel j+phaseWidth wide ≤ tailStart ∧
      headStageWidth j = phaseWidth wide ∧ headLevel (j+1)=headLevel j+phaseWidth wide := by
  cases wide
  · change 1920 ≤ j at early
    change j < 2112 at late
    change 1920 ≤ j ∧ 5633 ≤ headLevel j ∧ headLevel j+4 ≤ 8705 ∧
      headStageWidth j=4 ∧ headLevel (j+1)=headLevel j+4
    have level : headLevel j = 3201+4*(j-1312) := ite_eq_left late
    have widthEq : headStageWidth j=4 := ite_eq_left late
    rw [level,widthEq]
    refine ⟨early,by omega,by omega,rfl,?_⟩
    unfold headLevel
    split_ifs <;> omega
  · change 2112 ≤ j at early
    change j < 2400 at late
    change 1920 ≤ j ∧ 5633 ≤ headLevel j ∧ headLevel j+8 ≤ 8705 ∧
      headStageWidth j=8 ∧ headLevel (j+1)=headLevel j+8
    have later : ¬j<2112 := by omega
    have level : headLevel j = 6401+8*(j-2112) := ite_eq_right later
    have widthEq : headStageWidth j=8 := ite_eq_right later
    rw [level,widthEq]
    refine ⟨by omega,by omega,by omega,rfl,?_⟩
    unfold headLevel
    split_ifs <;> omega

private structure ShapeFits (wide : Bool) (q0 height : ℕ) (shape : BlockShape) : Prop where
  count_pos : 0 < shape.count
  panel_bound : shape.panel < 10
  first_panel : (q0+shape.skip-2245)/192 = shape.panel
  last_panel : (q0+shape.skip+shape.count-1-2245)/192 = shape.panel
  starts_here : max q0 (relativeEndpoints wide shape.panel).1 = q0+shape.skip
  advance_eq : shape.advance = q0+shape.skip-(relativeEndpoints wide shape.panel).1
  divisor_eq : shape.denominator =
    max 1 ((relativeEndpoints wide shape.panel).2-(relativeEndpoints wide shape.panel).1)*height

private theorem makeBlock_sound {wide : Bool} {q0 height skip count : ℕ} {shape : BlockShape}
    (valid : makeBlock wide q0 height skip count=some shape) :
    ShapeFits wide q0 height shape ∧ shape.skip=skip ∧ shape.count=count := by
  dsimp only [makeBlock] at valid
  split at valid
  · rename_i h
    cases Option.some.inj valid
    exact ⟨⟨h.1,h.2.1,rfl,h.2.2.2,h.2.2.1,rfl,rfl⟩,rfl,rfl⟩
  · contradiction

private def ShapesCover (len : ℕ) (wide : Bool) (q0 height : ℕ) : ℕ → List BlockShape → Prop
  | start, [] => start=len
  | start, s::rest => ShapeFits wide q0 height s ∧ s.skip=start ∧ start+s.count ≤ len ∧
      ShapesCover len wide q0 height (start+s.count) rest

private theorem phaseShape_sound {wide : Bool} {q0 height len : ℕ} {shapes : List BlockShape}
    (valid : phaseShape wide q0 height len=some shapes) :
    ShapesCover len wide q0 height 0 shapes := by
  dsimp only [phaseShape] at valid
  obtain ⟨first,hFirst,steps⟩ := Option.bind_eq_some_iff.mp valid
  obtain ⟨firstFit,starts,firstSize⟩ := makeBlock_sound hFirst
  split at steps
  · rename_i inner
    obtain ⟨second,hSecond,finish⟩ := Option.bind_eq_some_iff.mp steps
    obtain ⟨secondFit,next,secondSize⟩ := makeBlock_sound hSecond
    cases Option.some.inj finish
    refine ⟨firstFit, starts, ?_, secondFit, ?_, ?_, ?_⟩
    · rw [Nat.zero_add,firstSize]
      exact min_le_left _ _
    · rw [next, Nat.zero_add, firstSize]
    · rw [Nat.zero_add, firstSize, secondSize]
      exact Nat.add_sub_of_le (min_le_left _ _) |>.le
    · rw [Nat.zero_add, firstSize, secondSize]
      exact Nat.add_sub_of_le (min_le_left _ _)
  · rename_i outer
    cases Option.some.inj steps
    have full : min len (192-(q0-2245)%192)=len :=
      le_antisymm (min_le_left _ _) (Nat.le_of_not_lt outer)
    have count : first.count=len := firstSize.trans full
    exact ⟨firstFit,starts,by simp [count],by simp [count,ShapesCover]⟩

private theorem address_relative (i : Fin 99) (level shift : ℕ) :
    rowAddress i (level+shift) = level+(33537-(rowAt i).lo+shift) := by
  obtain ⟨_,hl,hh,_,_⟩ := rowAt_bounds i
  unfold rowAddress feeAddress
  omega

private theorem anchor_form {wide : Bool} (i : Fin 99) {j : ℕ} {shape : BlockShape}
    (early : phaseStart wide ≤ j) (late : j < phaseEnd wide)
    (fit : ShapeFits wide (33537-(rowAt i).lo) ((rowAt i).hi-400) shape)
    (inStage : shape.skip+shape.count ≤ phaseWidth wide) :
    let k := headLevel j+shape.skip
    let c := headChord j shape.panel
    let w := (rowAt i).hi-(rowAt i).lo
    let change := c.combinedStep w
    let a := ceilDivInt (c.mark+w*c.hard+shape.advance*change) shape.denominator
    let d := ceilDivInt change shape.denominator
    a=stageAnchor i k ∧ d=stageIncrement i k ∧
      headSlot k=j ∧ headPanel j (rowAddress i k)=shape.panel ∧
      headPanel j (rowAddress i (k+shape.count-1))=shape.panel ∧
      middleFirstAddress i k=rowAddress i k := by
  obtain ⟨jlo,_,_,wEq,_⟩ := stage_geometry early late
  obtain ⟨hFirst,hLast⟩ := template_sound early late fit.panel_bound
  let k := headLevel j+shape.skip
  let relative := 33537-(rowAt i).lo+shape.skip
  have kSlot : headSlot k=j := headSlot_at jlo (wEq ▸ (by have := fit.count_pos; omega))
  have aStart : rowAddress i k=headLevel j+relative := address_relative i _ _
  have aEnd : rowAddress i (k+shape.count-1)=headLevel j+(relative+shape.count-1) := by
    have hcount := fit.count_pos
    have position : k+shape.count-1=headLevel j+(shape.skip+shape.count-1) := by dsimp [k]; omega
    rw [position,address_relative]
    dsimp [relative]
    omega
  have panelAtStart : headPanel j (rowAddress i k)=shape.panel := by
    unfold headPanel
    rw [aStart,Nat.add_sub_add_left]
    exact fit.first_panel
  have panelAtEnd : headPanel j (rowAddress i (k+shape.count-1))=shape.panel := by
    unfold headPanel
    rw [aEnd,Nat.add_sub_add_left]
    exact fit.last_panel
  have chord : middleChord i k=headChord j shape.panel := by
    unfold middleChord
    rw [kSlot]
    exact congrArg (headChord j) panelAtStart
  have denominator : (headChord j shape.panel).denominator*((rowAt i).hi-400)=shape.denominator := by
    unfold HeadChord.denominator
    rw [hFirst,hLast,Nat.add_sub_add_left,fit.divisor_eq]
  have advance : (shape.advance:ℤ)=(rowAddress i k:ℤ)-(headChord j shape.panel).first := by
    rw [aStart,hFirst,fit.advance_eq]
    have permitted : (relativeEndpoints wide shape.panel).1 ≤ relative := by
      change _ ≤ 33537-(rowAt i).lo+shape.skip
      rw [← fit.starts_here]
      exact le_max_right _ _
    change ((relative-(relativeEndpoints wide shape.panel).1:ℕ):ℤ) =
      ((headLevel j+relative:ℕ):ℤ)-((headLevel j+(relativeEndpoints wide shape.panel).1:ℕ):ℤ)
    push_cast [Nat.cast_sub permitted]
    ring
  refine ⟨?_,?_,kSlot,panelAtStart,panelAtEnd,?_⟩
  · unfold stageAnchor
    dsimp only
    rw [chord,HeadChord.feeStart,denominator]
    congr 1
    rw [advance]
    unfold HeadChord.rawNumer HeadChord.markNumer HeadChord.hardNumer HeadChord.combinedStep
    ring
  · unfold stageIncrement
    dsimp only
    rw [chord,HeadChord.feeStep,denominator]
  · unfold middleFirstAddress
    rw [kSlot,chord,aStart,hFirst]
    have aLevel : feeAddress (rowAt i).lo (headLevel j) 0=headLevel j+(33537-(rowAt i).lo) := by
      simpa only [Nat.add_zero,rowAddress] using address_relative i (headLevel j) 0
    rw [aLevel, ← add_max,fit.starts_here]

/-- A suffix certifies both its first price and its total charge, including its terminal seam. -/
private def SuffixBound (fees : ℕ → ℕ) (start finish : ℕ) (result : ℕ × ℕ) : Prop :=
  result.1=fees start ∧
    (∑ x ∈ range (finish-start), centeredFeeSharperLower (start+x)
      (fees (start+x)) (fees (start+(x+1)))) ≤ result.2

private theorem phaseBlockStep_sound {wide : Bool} (i : Fin 99) {fees : ℕ → ℕ} {stage finish : ℕ}
    {shape : BlockShape} {later result : ℕ × ℕ}
    (early : phaseStart wide ≤ stage) (late : stage < phaseEnd wide)
    (fit : ShapeFits wide (33537-(rowAt i).lo) ((rowAt i).hi-400) shape)
    (within : shape.skip+shape.count ≤ phaseWidth wide)
    (finishAt : headLevel stage+shape.skip+shape.count ≤ finish)
    (agrees : ∀ k, 5633 ≤ k → k < finish → fees k = middleFee i k)
    (bound : SuffixBound fees (headLevel stage+shape.skip+shape.count) finish later)
    (accept : phaseBlockStep ((rowAt i).hi-(rowAt i).lo) stage (headLevel stage) shape later=some result) :
    SuffixBound fees (headLevel stage+shape.skip) finish result := by
  let start := headLevel stage+shape.skip
  obtain ⟨stageFirst,lower,upper,widthMatches,_⟩ := stage_geometry early late
  have countPositive := fit.count_pos
  obtain ⟨a,d,slot,panelFirst,panelLast,atFirst⟩ := anchor_form i early late fit within
  dsimp only [phaseBlockStep] at accept
  split at accept
  · rename_i signs
    have check : checkStageBlock i stage start shape.count = true := by
      apply decide_eq_true
      exact ⟨countPositive,stageFirst,by unfold start; omega,by unfold start; omega,
        panelFirst.trans panelLast.symm, atFirst, a ▸ signs.1, a ▸ d ▸ signs.2⟩
    have prices (x : ℕ) (xIn : x<shape.count) : fees (start+x)=middleFee i (start+x) := by
      exact agrees (start+x) (by unfold start; omega) (by unfold start; omega)
    obtain ⟨eq,lt⟩ := bound
    obtain rfl := Option.some.inj accept
    refine ⟨?_,?_⟩
    · dsimp only
      rw [a]
      have price := stage_block_progression i check (j:=0) countPositive
      simp only [Nat.cast_zero,mul_zero,add_zero] at price
      rw [← price, Int.toNat_natCast]
      exact (prices 0 countPositive).symm
    · have charge := charge_of_stage_block i (fee:=fees) (by unfold start; omega) check prices
      have length : finish-start=shape.count+(finish-(start+shape.count)) := by
        dsimp only [start] at *
        omega
      show (∑ x ∈ range (finish-start), _) ≤ _
      rw [length,sum_range_add]
      have nextPrice : fees (start+shape.count)=later.1 := eq.symm
      rw [nextPrice] at charge
      simpa only [start, Nat.add_assoc, a, d] using Nat.add_le_add charge lt
  · contradiction

private theorem phaseBlocks_sound {wide : Bool} (i : Fin 99) {fees : ℕ → ℕ} {stage finish skip : ℕ}
    {shapes : List BlockShape} {later result : ℕ × ℕ}
    (early : phaseStart wide ≤ stage) (late : stage < phaseEnd wide)
    (fits : ShapesCover (phaseWidth wide) wide (33537-(rowAt i).lo) ((rowAt i).hi-400) skip shapes)
    (finishAt : headLevel stage+phaseWidth wide ≤ finish)
    (agrees : ∀ k, 5633 ≤ k → k < finish → fees k = middleFee i k)
    (bound : SuffixBound fees (headLevel stage+phaseWidth wide) finish later)
    (accept : phaseBlocks ((rowAt i).hi-(rowAt i).lo) stage (headLevel stage) later shapes=some result) :
    SuffixBound fees (headLevel stage+skip) finish result := by
  induction shapes generalizing skip result with
  | nil =>
    obtain rfl : skip=phaseWidth wide := fits
    obtain rfl : later=result := Option.some.inj accept
    exact bound
  | cons first rest ih =>
    obtain ⟨fit,starts,live,restFits⟩ := fits
    obtain ⟨next,continuation,step⟩ := Option.bind_eq_some_iff.mp accept
    have suffix := ih restFits continuation
    subst skip
    rw [←Nat.add_assoc] at suffix
    exact phaseBlockStep_sound i early late fit live (by omega) agrees suffix step

private theorem phaseDebits_sound {wide : Bool} (i : Fin 99) {fees : ℕ → ℕ} {stage steps finish level : ℕ}
    {shapes : List BlockShape} {ending result : ℕ × ℕ}
    (early : phaseStart wide ≤ stage) (late : stage+steps ≤ phaseEnd wide)
    (levelEq : level=headLevel stage)
    (fits : ShapesCover (phaseWidth wide) wide (33537-(rowAt i).lo) ((rowAt i).hi-400) 0 shapes)
    (finishAt : headLevel (stage+steps) ≤ finish)
    (agrees : ∀ k, 5633 ≤ k → k < finish → fees k = middleFee i k)
    (bound : SuffixBound fees (headLevel (stage+steps)) finish ending)
    (accept : phaseDebits ((rowAt i).hi-(rowAt i).lo) (phaseWidth wide) shapes ending stage level steps=some result) :
    SuffixBound fees (headLevel stage) finish result := by
  induction steps generalizing stage level result with
  | zero =>
    obtain rfl : ending=result := Option.some.inj accept
    simpa only [Nat.add_zero] using bound
  | succ more ih =>
    obtain ⟨next,receipt,step⟩ := Option.bind_eq_some_iff.mp accept
    have advance := (stage_geometry early (by omega : stage<phaseEnd wide)).2.2.2.2
    have endEq : stage+1+more=stage+(more+1) := by omega
    have nextBound := ih (by omega) (by omega) (by rw [levelEq,← advance])
      (endEq ▸ finishAt) (endEq ▸ bound) receipt
    have remaining : headLevel stage+phaseWidth wide ≤ finish := by
      rw [←advance]
      exact Nat.le_trans (by
        have ordered : stage+1 ≤ stage+(more+1) := by omega
        unfold headLevel
        split_ifs <;> omega) finishAt
    rw [advance] at nextBound
    rw [levelEq] at step
    simpa only [Nat.add_zero] using
      phaseBlocks_sound i early (by omega) fits remaining agrees nextBound step

def middleFinishScore (wideSteps : ℕ) : ℕ := 6401+8*wideSteps

theorem middle_debit_across_phases_through_sound (i : Fin 99) (wideSteps : ℕ)
    {terminalFee debit : ℕ} {fees : ℕ → ℕ}
    (span : wideSteps ≤ 288)
    (agrees : ∀ k, 5633 ≤ k → k < middleFinishScore wideSteps → fees k = middleFee i k)
    (endFee : fees (middleFinishScore wideSteps)=terminalFee)
    (accepted : middleDebitAcrossPhasesThrough i wideSteps terminalFee=some debit) :
    (∑ x ∈ range (middleFinishScore wideSteps-5633),
      centeredFeeSharperLower (5633+x) (fees (5633+x)) (fees (5634+x))) ≤ debit := by
  obtain ⟨result,ready,rfl⟩ := Option.map_eq_some_iff.mp accepted
  unfold middleDebitAcrossPhasesFrom at ready
  obtain ⟨four,fourReady,rest⟩ := Option.bind_eq_some_iff.mp ready
  obtain ⟨eight,eightReady,rest⟩ := Option.bind_eq_some_iff.mp rest
  obtain ⟨ending,eightDebits,fourDebits⟩ := Option.bind_eq_some_iff.mp rest
  have endScore : headLevel (2112+wideSteps)=middleFinishScore wideSteps := by
    unfold headLevel middleFinishScore
    split_ifs <;> omega
  have zeroDue : SuffixBound fees (headLevel (2112+wideSteps)) (middleFinishScore wideSteps)
      (terminalFee,0) := by
    rw [endScore]
    simp [SuffixBound,endFee]
  have paidEight := phaseDebits_sound (wide:=true) i (stage:=2112) (steps:=wideSteps)
    (by decide) (by change 2112+wideSteps≤2400; omega) (by decide) (phaseShape_sound eightReady)
    endScore.le agrees zeroDue eightDebits
  have finishFits : headLevel (1920+192) ≤ middleFinishScore wideSteps := by
    unfold middleFinishScore
    change 6401 ≤ 6401+8*wideSteps
    omega
  have paidAll := phaseDebits_sound (wide:=false) i (stage:=1920) (steps:=192)
    (by decide) (by decide) (by decide) (phaseShape_sound fourReady)
    finishFits agrees paidEight fourDebits
  have bound := paidAll.2
  change (∑ j ∈ range (middleFinishScore wideSteps-5633), centeredFeeSharperLower (5633+j)
    (fees (5633+j)) (fees (5633+(j+1)))) ≤ result.2 at bound
  refine (le_of_eq (sum_congr rfl ?_)).trans bound
  intro j _
  rw [show 5634+j=5633+(j+1) by omega]

theorem middle_debit_across_phases_sound (i : Fin 99) {debit : ℕ}
    (accepted : middleDebitAcrossPhases i=some debit) :
    middleHeadCharge (middlePrice i) ≤ debit := by
  apply middle_debit_across_phases_through_sound i 288 (by decide)
    (fun k _ upper => ite_eq_left upper) (by rfl) accepted

end SharedPanelGeometry

#print axioms middle_debit_across_phases_sound
#print axioms middle_debit_sound
#print axioms middleDebitWithFirst_eq

end OppermannP2.HalfTerminalQuadratic.ExtendedCover.Stock64
