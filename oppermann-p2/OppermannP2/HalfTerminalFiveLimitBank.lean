import OppermannP2.HalfTerminalFiveLimitsRead

/-! A compact model of the two archived ceiling lanes. -/

namespace OppermannP2.HalfTerminalFive

open Lean Elab Term
open LegendreP2.FiniteSieve.SimdWords
open LegendreP2.Joint.Packed (bias view)

set_option Elab.async false
set_option maxRecDepth 20000

private abbrev fallback : ℕ := 2^71

inductive CeilingLane where
  | broad (count : ℕ)
  | data (count packed : ℕ)
  | join (left right : CeilingLane)

def CeilingLane.size : CeilingLane → ℕ
  | .broad count | .data count _ => count
  | .join left right => left.size+right.size

private def smallDigit (packed i : ℕ) : ℕ := (packed >>> (72*i)) % 2^72

def CeilingLane.get : CeilingLane → ℕ → ℕ
  | .broad _, _ => fallback
  | .data _ packed, i => smallDigit packed i
  | .join left right, i => if i<left.size then left.get i else right.get (i-left.size)

private def encodeRun (fee : ℕ → ℕ) (start : ℕ) : ℕ → ℕ
  | 0 => 0
  | n+1 => bias+fee start+radix*encodeRun fee (start+1) n

private theorem encodeRun_digit (fee : ℕ → ℕ) (small : ∀ j, bias+fee j<radix)
    (start count i : ℕ) (live : i<count) :
    digit (encodeRun fee start count) i=bias+fee (start+i) := by
  induction count generalizing start i with
  | zero => omega
  | succ n ih =>
    cases i with
    | zero =>
      rw [encodeRun,digit_zero,Nat.add_mul_mod_self_left,Nat.mod_eq_of_lt (small start),Nat.add_zero]
    | succ i =>
      rw [encodeRun,digit_succ,Nat.add_mul_div_left _ _ (by decide : 0<radix),Nat.div_eq_of_lt (small start),
        Nat.zero_add,ih (start+1) i (by omega)]
      congr 2
      omega

private def place (count first rest : ℕ) : ℕ := mix count first (radix^count*rest)

private theorem place_digit (count first rest i : ℕ) :
    digit (place count first rest) i=if i<count then digit first i else digit rest (i-count) := by
  unfold place
  rw [mix_get]
  split_ifs with inside
  · rfl
  · have atLane : i=count+(i-count) := by omega
    have power : 2^(width*count)=radix^count := by rw [radix,pow_mul]
    rw [atLane,←digit_drop,drop,Nat.shiftRight_eq_div_pow,power]
    rw [Nat.mul_div_cancel_left _ (pow_pos (by decide : 0<radix) _)]
    simp only [Nat.add_sub_cancel_left]

def CeilingLane.encode : CeilingLane → ℕ
  | .broad count => splat count (bias+fallback)
  | .data count packed => encodeRun (smallDigit packed) 0 count
  | .join left right => place left.size left.encode right.encode

theorem CeilingLane.encode_get (lane : CeilingLane) {i : ℕ} (inside : i<lane.size) :
    view lane.encode i=lane.get i := by
  have eq : digit lane.encode i=bias+lane.get i := by
    induction lane generalizing i with
    | broad count =>
      have live : i<count := inside
      rw [CeilingLane.encode,digit_splat _ _ _ (by decide),ite_eq_left live,CeilingLane.get]
    | data count packed =>
      have live : i<count := inside
      change digit (encodeRun (smallDigit packed) 0 count) i=bias+smallDigit packed i
      rw [encodeRun_digit _ _ _ _ _ live,Nat.zero_add]
      intro j
      have bound := Nat.mod_lt (packed >>> (72*j)) (by decide : 0<2^72)
      have room : bias+2^72<radix := by decide
      exact (Nat.add_lt_add_left bound _).trans room
    | join left right ihLeft ihRight =>
      rw [CeilingLane.encode,place_digit,CeilingLane.get]
      by_cases early : i<left.size
      · rw [ite_eq_left early,ite_eq_left early,ihLeft early]
      · rw [ite_eq_right early,ite_eq_right early,ihRight]
        change i<left.size+right.size at inside
        omega
  rw [view,eq,Nat.cast_add]
  omega

structure CeilingStage where
  narrow : CeilingLane
  wide : CeilingLane

def CeilingStage.toLimits (stage : CeilingStage) : Limits := ⟨stage.narrow.encode,stage.wide.encode⟩

def CeilingStage.lane (stage : CeilingStage) (span : ℕ) : CeilingLane :=
  if span=4 then stage.narrow else stage.wide

theorem CeilingStage.toLimits_read (stage : CeilingStage) {span address : ℕ}
    (inside : address<(stage.lane span).size) :
    stage.toLimits.read span address=(stage.lane span).get address := by
  unfold Limits.read CeilingStage.toLimits CeilingStage.lane at *
  split_ifs at inside ⊢ <;> exact CeilingLane.encode_get _ inside

inductive CeilingBank where
  | leaf (stage : CeilingStage)
  | join (length : ℕ) (left right : CeilingBank)

def CeilingBank.get : CeilingBank → ℕ → CeilingStage
  | .leaf stage, _ => stage
  | .join length left right, i => if i<length then left.get i else right.get (i-length)

open private little from OppermannP2.HalfTerminalFiveLimitsRead

private abbrev chunkSize : Nat := 128
private abbrev chunkCount : Nat := 267

private def broadChunk : Nat := fallback*((2^(72*chunkSize)-1)/(2^72-1))

private def setChunk (chunks : Array Nat) (address value : Nat) : Array Nat :=
  let block := address/chunkSize
  let slot := address%chunkSize
  let packed := chunks[block]!
  let offset := 72*slot
  chunks.set! block ((packed-(smallDigit packed slot <<< offset))+(value <<< offset))

private partial def laneExpr (chunks : Array Nat) (first count : Nat) : Expr :=
  if (List.range' first count).all (fun j => chunks[j]! == broadChunk) then
    mkApp (mkConst ``CeilingLane.broad) (mkNatLit (count*chunkSize))
  else if count=1 then
    mkApp2 (mkConst ``CeilingLane.data) (mkNatLit chunkSize) (mkRawNatLit chunks[first]!)
  else
    let left := count/2
    mkApp2 (mkConst ``CeilingLane.join) (laneExpr chunks first left)
      (laneExpr chunks (first+left) (count-left))

private def stageExpr (file : System.FilePath) : IO Expr := do
  let raw ← IO.FS.readBinFile file
  unless raw.size%11=0 do throw (IO.userError s!"incomplete ceiling stage {file}")
  let mut narrow := Array.replicate chunkCount broadChunk
  let mut wide := Array.replicate chunkCount broadChunk
  for i in [:raw.size/11] do
    let offset := 11*i
    let span := little raw offset 1
    let address := little raw (offset+1) 2
    let value := little raw (offset+3) 8
    unless address≤34047 && (span=4 || span=16) do
      throw (IO.userError s!"invalid ceiling address in {file}")
    if span=4 then narrow := setChunk narrow address value
    else wide := setChunk wide address value
  return mkApp2 (mkConst ``CeilingStage.mk) (laneExpr narrow 0 chunkCount) (laneExpr wide 0 chunkCount)

private partial def bankExpr (stages : Array Expr) (first count : Nat) : Expr :=
  if count=1 then mkApp (mkConst ``CeilingBank.leaf) stages[first]!
  else
    let left := count/2
    mkApp3 (mkConst ``CeilingBank.join) (mkNatLit left) (bankExpr stages first left)
      (bankExpr stages (first+left) (count-left))

elab "fiveLimitBank%" directory:str first:num count:num : term => do
  unless count.getNat>0 do throwError "a ceiling bank must contain a stage"
  let dir : System.FilePath := directory.getString
  let ns ← getCurrNamespace
  let mut stages : Array Expr := #[]
  for j in [:count.getNat] do
    let i := first.getNat+j
    let value ← stageExpr (dir / s!"{i}.bin")
    let name := Name.str ns s!"ceilingStage{i}"
    addDecl (.defnDecl {name, levelParams := [], type := mkConst ``CeilingStage, value, hints := .regular 1, safety := .safe})
    stages := stages.push (Lean.mkConst name)
  return bankExpr stages 0 stages.size

#print axioms CeilingLane.encode_get
#print axioms CeilingStage.toLimits_read

end OppermannP2.HalfTerminalFive
