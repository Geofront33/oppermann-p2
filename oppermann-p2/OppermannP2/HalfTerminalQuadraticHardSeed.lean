import OppermannP2.HalfTerminalQuadraticHard
import LegendreP2.JointTerminalSeedWords
import LegendreP2.ProofNumeral

/-! Pack and check the period-2310 seed for the actual half-window. -/

namespace OppermannP2.HalfTerminalQuadratic.HardReplay

open LegendreP2 LegendreP2.FiniteSieve SimdWords
open FiniteSieve.Packed (Pair)
open private Joint.Terminal.SeedWords.fastUpper_eq Joint.Terminal.SeedWords.digits_extend
  from LegendreP2.JointTerminalSeedWords

set_option compiler.relaxedMetaCheck true
set_option Elab.async false
set_option maxRecDepth 40000
set_option maxHeartbeats 0
set_option exponentiation.threshold 50000

private abbrev baseAddress := 27648

def fastSeed : Table :=
  Greaves.Wheel.Full.seed (fun s => Joint.Terminal.SeedWords.fastUpper ((s:ℤ)-33536)+1)

theorem fastSeed_eq : fastSeed=terminalWheel := by
  unfold fastSeed terminalWheel
  simp only [Joint.Terminal.SeedWords.fastUpper_eq]

def candidate (base : ℕ) : ℕ → Pair
  | 0 => if base≤terminalHigh then ⟨(fastSeed.pos base).toNat,(-fastSeed.neg base).toNat⟩ else ⟨0,0⟩
  | k+1 =>
    let a := candidate base k
    let b := candidate (base+2^k) k
    ⟨a.a+(b.a <<< (width*2^k)),a.b+(b.b <<< (width*2^k))⟩

def inspectSeed (base : ℕ) : ℕ → Pair → Bool
  | 0,w => if terminalHigh<base then true else
      decide (fastSeed.pos base=(digit w.a 0:ℤ) ∧ fastSeed.neg base= -(digit w.b 0:ℤ))
  | k+1,w => inspectSeed base k (w.map fun x => mix (2^k) x 0) &&
             inspectSeed (base+2^k) k (w.map fun x => drop x (2^k))

private theorem inspectSeed_sound {base k : ℕ} {w : Pair} (h : inspectSeed base k w=true)
    {i : ℕ} (hi : i<2^k) (hs : base+i≤terminalHigh) :
    fastSeed.pos (base+i)=(digit w.a i:ℤ) ∧ fastSeed.neg (base+i)= -(digit w.b i:ℤ) := by
  induction k generalizing base i w with
  | zero =>
    have zero : i=0 := by simpa using hi
    subst i
    simpa [inspectSeed,show ¬ terminalHigh<base by omega] using h
  | succ k ih =>
    rw [inspectSeed,Bool.and_eq_true] at h
    by_cases low : i<2^k
    · simpa only [Packed.Pair.map,mix_get,ite_eq_left low] using ih h.1 low hs
    · have index : 2^k+(i-2^k)=i := by omega
      have rest : i-2^k<2^k := by rw [pow_succ] at hi; omega
      have next := ih h.2 rest (by omega)
      simpa only [Packed.Pair.map,digit_drop,Nat.add_assoc,index] using next

theorem inspect_join {base k : ℕ} (w : Pair)
    (left : inspectSeed base k (w.map fun x => mix (2^k) x 0)=true)
    (right : inspectSeed (base+2^k) k (w.map fun x => drop x (2^k))=true) :
    inspectSeed base (k+1) w=true := by
  simp only [inspectSeed,Bool.and_eq_true]
  exact ⟨left,right⟩

open Lean Meta Elab Command in
private def pairExpr (w : Pair) : Expr :=
  mkApp2 (mkConst ``Pair.mk) (LegendreP2.ProofNumeral.encode w.a) (LegendreP2.ProofNumeral.encode w.b)

open Lean Meta Elab Command in
private partial def certifyChunk (base k : ℕ) (w : Pair) : TermElabM Expr := do
  let name := (←getCurrNamespace) ++ Name.mkSimple s!"wheelChunk{base}_{k}"
  let word := pairExpr w
  let claim ← mkEq (mkApp3 (mkConst ``inspectSeed) (mkNatLit base) (mkNatLit k) word) (mkConst ``Bool.true)
  let proof ← if k≤6 then mkEqRefl (mkConst ``Bool.true) else do
    let j := k-1
    let n := 2^j
    let l ← certifyChunk base j (w.map fun x => mix n x 0)
    let r ← certifyChunk (base+n) j (w.map fun x => drop x n)
    pure (mkAppN (mkConst ``inspect_join) #[mkNatLit base,mkNatLit j,word,l,r])
  addDecl (.thmDecl {name,type:=claim,value:=proof,levelParams:=[]})
  return mkConst name

open Lean Meta Elab Command in
elab "checkedTerminalWheel" : command => liftTermElabM do
  let input := candidate baseAddress 13
  let ns ← getCurrNamespace
  let packed := ns ++ `wheelTail
  let value := pairExpr input
  addDecl (.defnDecl {name:=packed,type:=mkConst ``Pair,value,levelParams:=[],hints:=.regular 1,safety:=.safe})
  let proof ← certifyChunk baseAddress 13 input
  let type ← mkEq (mkApp3 (mkConst ``inspectSeed) (mkNatLit baseAddress) (mkNatLit 13)
    (mkConst packed)) (mkConst ``Bool.true)
  addDecl (.thmDecl {name:=ns ++ `wheelTail_checked,type,value:=proof,levelParams:=[]})

checkedTerminalWheel

noncomputable def packedSeed : Pair := wheelTail.map (fun w => Greaves.SoftRows.extendWord w baseAddress)

private theorem tiny {s : ℤ} (h : s ≤ -5632) : Grid.upper s=1 := by
  simp only [Grid.upper,ite_eq_right (by omega : ¬0 ≤ s/128),ite_eq_left (by omega : 44 ≤ (-(s/128)).toNat)]

theorem packedSeed_agrees : Simd.Agrees Simd.words terminalHigh terminalWheel packedSeed := by
  intro s hs
  have index : baseAddress+(s-baseAddress)≤terminalHigh := by
    unfold baseAddress terminalHigh at *
    omega
  have room : s-baseAddress<2^13 := by unfold terminalHigh baseAddress at *; omega
  have values := inspectSeed_sound wheelTail_checked room index
  have shift : Grid.upper ((s:ℤ)-33536) =
      Grid.upper (((baseAddress+(s-baseAddress):ℕ):ℤ)-33536) := by
    by_cases h : baseAddress ≤ s
    · rw [Nat.add_sub_of_le h]
    · have atBase : baseAddress+(s-baseAddress)=baseAddress := by omega
      rw [atBase,tiny (by dsimp [baseAddress] at h; omega),tiny (by decide)]
  rw [fastSeed_eq] at values
  simpa only [packedSeed,Packed.Pair.map,Simd.wordTable,Simd.words,
    Joint.Terminal.SeedWords.digits_extend,terminalWheel,Greaves.Wheel.Full.seed,←shift] using values

#print axioms packedSeed_agrees

end OppermannP2.HalfTerminalQuadratic.HardReplay
