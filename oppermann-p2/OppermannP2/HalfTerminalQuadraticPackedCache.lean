import OppermannP2.HalfTerminalQuadraticPackedRun
import OppermannP2.HalfTerminalQuadraticPackedProduct

/-! Cached evaluation of the packed terminal expressions. -/

namespace OppermannP2.HalfTerminalQuadratic.PackedCache

open LegendreP2 LegendreP2.FiniteSieve LegendreP2.FiniteSieve.SimdWords
open LegendreP2.FiniteSieve.Simd.Cache (Masks make blend)
open LegendreP2.FiniteSieve.Packed (Pair)
open LegendreP2.Joint.Packed (Expr bias)
open LegendreP2.Joint.Terminal.Machine (eval lower competing fastEval fastShared)

set_option Elab.async false
set_option maxRecDepth 16000

private theorem splat_eq (count value : ℕ) : (make count).unit*value=splat count value := by
  change splat count 1*value=splat count value
  simp only [splat,one_mul,Nat.mul_comm]

private def fitsBits (masks : Masks) (bits word : ℕ) : Bool :=
  word &&& (masks.unit*(2^bits-1)) == word

private theorem fitsBits_eq (count bits word : ℕ) : fitsBits (make count) bits word=fits count bits word := by
  simp only [fitsBits,fits,splat_eq]

private theorem minimum_eq (count a b : ℕ) : (make count).minimum a b=guardedMin count a b := by
  rw [Simd.Cache.minimum_eq,min158_eq]

private def literal (masks : Masks) (z : ℤ) : Option ℕ :=
  let value := (bias:ℤ)+z
  if 0≤value ∧ value<(radix:ℤ) then some (masks.unit*value.toNat) else none

private theorem literal_eq (count : ℕ) (z : ℤ) : literal (make count) z=Joint.Packed.literal count z := by
  simp only [literal,Joint.Packed.literal,splat_eq]

private def read (count : ℕ) (masks : Masks) (regs : ℕ→ℕ) (column shift : ℕ) : Option ℕ :=
  some (blend (count-shift) (drop (regs column) shift) masks.signedBias)

private theorem read_eq (count : ℕ) (regs : ℕ→ℕ) (column shift : ℕ) :
    read count (make count) regs column shift=eval count regs (.get column shift) := by
  simp only [read,Simd.Cache.blend_eq,eval,lower,Expr.run,make,Joint.Packed.biasWord]

private def plainMul (masks : Masks) (word coefficient : ℕ) : Option ℕ :=
  if fitsBits masks 90 word && coefficient<2^32 then some (word*coefficient) else none

private theorem plainMul_eq (count word coefficient : ℕ) :
    plainMul (make count) word coefficient=Joint.Packed.plainMul count word coefficient := by
  simp only [plainMul,Joint.Packed.plainMul,fitsBits_eq]

private def constantHard (masks : Masks) (z : ℤ) (p n : ℕ) : Option ℕ := do
  if 0≤z then
    masks.offset (←plainMul masks p z.toNat) 0
  else
    masks.offset 0 (←plainMul masks n (-z).toNat)

private theorem constantHard_eq (count : ℕ) (z : ℤ) (p n : ℕ) :
    constantHard (make count) z p n=Joint.Terminal.Machine.constantHard count z p n := by
  simp only [constantHard,Joint.Terminal.Machine.constantHard,plainMul_eq,Simd.Cache.offset_eq]

private def laneProduct (masks : Masks) (x y : ℕ) : Option ℕ :=
  if !fitsBits masks 112 x || !fitsBits masks 16 y then none
  else if x=0 ∨ y=0 then some 0
  else some (PackedProduct.compute masks.unit x y 16)

private theorem laneProduct_eq (count x y : ℕ) :
    laneProduct (make count) x y=checkedHadamard count 16 x y := by
  have unit : (make count).unit=splat count 1 := rfl
  simp only [laneProduct,checkedHadamard,fitsBits_eq,show ¬(16:ℕ)>32 by decide,
    decide_false,Bool.false_or,unit]
  by_cases hx : fits count 112 x=true
  · by_cases hy : fits count 16 y=true
    · rw [(PackedProduct.compute_eq hx (by decide : 16 ≤ 16)).1]
      by_cases zero : x=0 ∨ y=0
      ·
        rcases zero with rfl | rfl
        · simp [hx,hy,PackedProduct.zero_left]
        · simp [hx,hy,PackedProduct.zero_right]
      · simp [hx,hy,zero]
    · simp [hx,Bool.eq_false_iff.mpr hy]
  · simp [Bool.eq_false_iff.mpr hx]

private def variableScale (masks : Masks) (z p n : ℕ) : Option ℕ := do
  let parts ← masks.parts z
  let positive ← laneProduct masks p parts.1
  let negative ← laneProduct masks n parts.2
  masks.offset positive negative

private theorem variableScale_eq (count z p n : ℕ) :
    variableScale (make count) z p n=Joint.Packed.variableScale count z p n := by
  simp only [variableScale,Joint.Packed.variableScale,Simd.Cache.parts_eq,Joint.Packed.leanParts_eq,
    laneProduct_eq,Simd.Cache.offset_eq]

/-- The Boolean records whether a hard operation can use its constant branch.
The coefficient of a variable hard operation is evaluated in the plain mode. -/
def evaluate (count : ℕ) (masks : Masks) (regs : ℕ→ℕ) (fast : Bool) : Expr → Option ℕ
  | .num z => literal masks z
  | .coord => read count masks regs 20 0
  | .get column shift => read count masks regs column shift
  | .add a b => do masks.signedAdd (←evaluate count masks regs fast a) (←evaluate count masks regs fast b)
  | .sub a b => do masks.offset (←evaluate count masks regs fast a) (←evaluate count masks regs fast b)
  | .least a b => do masks.minimum (←evaluate count masks regs fast a) (←evaluate count masks regs fast b)
  | .term lo hi a => do masks.scale lo hi (←evaluate count masks regs fast a)
  | .hard a p n shift =>
    match fast,a with
    | true,.num z => constantHard masks z (drop (regs p) shift) (drop (regs n) shift)
    | _,a => do variableScale masks (←evaluate count masks regs false a) (drop (regs p) shift) (drop (regs n) shift)
  | .left cut a b => do return blend cut (←evaluate count masks regs fast a) (←evaluate count masks regs fast b)

private theorem evaluate_eq_plain (count : ℕ) (regs : ℕ→ℕ) (e : Expr) :
    evaluate count (make count) regs false e=eval count regs e := by
  induction e <;>
    simp only [evaluate,literal_eq,read_eq,Simd.Cache.signedAdd_eq,Simd.Cache.offset_eq,minimum_eq,
      Simd.Cache.scale_eq,Joint.Packed.leanScale_eq,Simd.Cache.blend_eq,eval,lower,Expr.run,variableScale_eq, *]

theorem evaluate_eq_fast (count : ℕ) (regs : ℕ→ℕ) (e : Expr) :
    evaluate count (make count) regs true e=fastEval count regs e := by
  induction e <;>
    simp only [evaluate,fastEval,literal_eq,read_eq,Simd.Cache.signedAdd_eq,Simd.Cache.offset_eq,
      minimum_eq,Simd.Cache.scale_eq,Joint.Packed.leanScale_eq,Simd.Cache.blend_eq,eval,lower,Expr.run, *]
  rename_i a p n shift ih
  cases a <;>
    simp only [evaluate,constantHard_eq,variableScale_eq,evaluate_eq_plain,read_eq,eval,lower,Expr.run,
      Simd.Cache.signedAdd_eq,Simd.Cache.offset_eq,minimum_eq,Simd.Cache.scale_eq,Joint.Packed.leanScale_eq,
      Simd.Cache.blend_eq]

def evaluateShared (count : ℕ) (masks : Masks) (regs : ℕ→ℕ) : Expr→Option ℕ
  | .left cut left right => do
    if let some other:=competing left right then
      let old ← evaluateShared count masks regs right
      let new ← evaluate count masks regs true other
      return blend cut (←masks.minimum old new) old
    if let some other:=competing right left then
      let old ← evaluateShared count masks regs left
      let new ← evaluate count masks regs true other
      return blend cut old (←masks.minimum old new)
    return blend cut (←evaluateShared count masks regs left) (←evaluateShared count masks regs right)
  | e => evaluate count masks regs true e

theorem evaluateShared_eq (count : ℕ) (regs : ℕ→ℕ) (e : Expr) :
    evaluateShared count (make count) regs e=fastShared count regs e := by
  induction e <;>
    simp only [evaluateShared,fastShared,evaluate_eq_fast,minimum_eq,Simd.Cache.blend_eq, *]
  rfl

def step (half : ℕ) (masks : Masks) (coordinate : ℕ) (base : Pair)
    (old : PackedStage) (g : Group) (initial : Bool) (level previousWeight : ℕ) : Option PackedStage :=
  PackedStage.stepWith half masks coordinate base old g fun input m => do
    let count := half+1
    let upper ← evaluateShared count masks input (PackedProgram.markedColumn count g initial true level previousWeight m)
    let lower ← evaluateShared count masks input (PackedProgram.markedColumn count g initial false level previousWeight m)
    return ⟨upper,lower⟩

theorem step_eq (half coordinate : ℕ) (base : Pair) (old : PackedStage) (g : Group)
    (initial : Bool) (level previousWeight : ℕ) :
    step half (make (half+1)) coordinate base old g initial level previousWeight =
      PackedStage.step half (make (half+1)) coordinate base old g initial level previousWeight := by
  simp only [step,PackedStage.step,PackedStage.evaluatePair,evaluateShared_eq]

#print axioms evaluate_eq_fast
#print axioms evaluateShared_eq
#print axioms step_eq

end OppermannP2.HalfTerminalQuadratic.PackedCache
