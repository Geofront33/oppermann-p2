import OppermannP2.HalfTerminalQuadraticStock64TailSources
import OppermannP2.FiniteTerminalHard.OrdinaryFull

/-! Check all requested hard lanes at a stage with a single packed comparison. -/

namespace OppermannP2.HalfTerminalQuadratic.ExtendedCover.Stock64

open Lean Elab Term
open LegendreP2.FiniteSieve
open LegendreP2.FiniteSieve.Packed (Pair)
open SimdWords (digit digit_and digit_drop digit_lt drop radix)
open Rebate800Initial (HardAgrees ordinaryReplay ordinaryHard_step ordinary_active)

set_option Elab.async false
set_option maxRecDepth 70000
set_option maxHeartbeats 0
set_option exponentiation.threshold 10000000

structure HardWindow where
  origin : ℕ
  mask : ℕ
  expected : ℕ

private inductive HardWindows
  | leaf (entry : HardWindow)
  | branch (span : ℕ) (left right : HardWindows)

private def HardWindows.get : HardWindows → ℕ → HardWindow
  | .leaf entry, _ => entry
  | .branch span left right, i => if i<span then left.get i else right.get (i-span)

private partial def windowExpr (entries : Array (ℕ × ℕ × ℕ)) (start count : ℕ) : Expr :=
  if count≤1 then
    let (addrStart,mask,expected) := entries[start]!
    mkApp (mkConst ``HardWindows.leaf) (mkApp3 (mkConst ``HardWindow.mk)
      (mkRawNatLit addrStart) (mkRawNatLit mask) (mkRawNatLit expected))
  else
    let left := count/2
    mkApp3 (mkConst ``HardWindows.branch) (mkRawNatLit left)
      (windowExpr entries start left) (windowExpr entries (start+left) (count-left))

private def little (bytes : ByteArray) (offset length : ℕ) : ℕ :=
  (List.range length).foldl (fun word i => word+(bytes[offset+i]!.toNat <<< (8*i))) 0

elab "stockTailHardWindows%" : term => do
  let some source := (System.FilePath.mk (← getFileName)).parent
    | throwError "missing stock64 hard window directory"
  let path := source / ".." /
    "data/handoff-2026-12-03/quadratic/bridge-to-d9/rebate800-phase/ordinary-two/affine-path-scout/stock64/common-tail.bin"
  let bytes ← IO.FS.readBinFile path
  unless bytes.size=4+20*22238 && little bytes 0 2=10950 do throwError "invalid stock64 tail archive"
  let mut starts := Array.replicate 2337 34048
  let mut points := #[]
  for i in [:22238] do
    let offset := 4+20*i
    let stage := little bytes offset 2
    let address := 10950+i+little bytes (offset+2) 2
    let hard := little bytes (offset+4) 8
    unless stage ≤ 2336 && address ≤ 34047 && hard < 2^63 do
      throwError "invalid stock64 hard word at relative address {i}"
    if stage ≠ 0 then
      starts := starts.set! stage (min address starts[stage]!)
      points := points.push (stage, address, hard)
  let mut all := Array.replicate 2337 (0,0,0)
  for (stage,address,hard) in points do
    let origin := starts[stage]!
    let offset := 160*(address-origin)
    let (_,mask,expected) := all[stage]!
    all := all.set! stage (origin, mask ||| ((2^160-1) <<< offset), expected ||| (hard <<< offset))
  return windowExpr all 0 2337

private def windows : HardWindows := stockTailHardWindows%

def hardWindow (stage : ℕ) : HardWindow := windows.get stage

private def checkWindow (stage : ℕ) (packed : Pair) : Bool :=
  let w := hardWindow stage
  (drop packed.a w.origin &&& w.mask) == w.expected

private def evaluateNat : ℕ → (ℕ → Bool) → Bool
  | 0, use => use 0
  | n+1, use => use (n+1)

private theorem evaluateNat_eq (word : ℕ) (use : ℕ → Bool) : evaluateNat word use=use word := by
  cases word <;> rfl

def checkHardRange (stage : ℕ) : ℕ → Pair → Bool
  | 0, packed => checkWindow stage packed
  | count+1, packed =>
    checkWindow stage packed &&
      match Simd.stage HardReplay.ops terminalHigh (Rebate800Schedule.group stage) packed with
      | none => false
      | some next =>
        evaluateNat next.a (fun a => evaluateNat next.b (fun b => checkHardRange (stage+1) count ⟨a,b⟩))

private theorem checkHardRange_sound {stage count : ℕ} {packed : Pair}
    (known : HardAgrees stage packed) (accepted : checkHardRange stage count packed=true)
    {step : ℕ} (first : stage ≤ step) (last : step ≤ stage+count) :
    ∃ words, HardAgrees step words ∧ checkWindow step words=true := by
  induction count generalizing stage packed with
  | zero =>
    have here : step=stage := by omega
    subst step
    exact ⟨packed,known,accepted⟩
  | succ count ih =>
    obtain ⟨current, following⟩ := Bool.and_eq_true_iff.mp accepted
    by_cases here : step=stage
    · subst step
      exact ⟨packed,known,current⟩
    have later : stage+1 ≤ step := by omega
    have fits : step ≤ stage+1+count := by omega
    split at following
    · contradiction
    · rename_i next advance
      simp only [evaluateNat_eq] at following
      have agrees := ordinaryHard_step (ordinary_active stage) known advance
      exact ih agrees following later fits

/-- The query selects a hard field already checked by the stage-wide mask. -/
private def queryFits (i : ℕ) : Bool :=
  let q := 10950+i
  let stage := tailStage q
  let point := (tailLine q).address
  let w := hardWindow stage
  let lane := point-w.origin
  if stage=0 then true else decide (264 ≤ stage ∧ stage ≤ 2336 ∧ w.origin ≤ point ∧
    digit w.mask lane=radix-1 ∧ digit w.expected lane=tailSlope i)

private theorem queryBlock (i : ℕ) (live : i < 44) :
    ((List.range' (512*i) (min 512 (22238-512*i))).all queryFits) = true := by
  interval_cases i <;> decide +kernel

private theorem queryFits_checked {q : ℕ} (left : 10950 ≤ q) (right : q<33188) :
    queryFits (q-10950)=true := by
  let index := q-10950
  have number : index/512 < 44 := by dsimp [index]; omega
  have listed : index ∈ List.range' (512*(index/512)) (min 512 (22238-512*(index/512))) := by
    apply List.mem_range'_1.mpr
    have bound : index < 22238 := by dsimp [index]; omega
    have starts := Nat.div_mul_le_self index 512
    have total := Nat.mod_add_div index 512
    have remainder := Nat.mod_lt index (by decide : 0<512)
    omega
  exact List.all_eq_true.mp (queryBlock (index/512) number) index listed

def HardWindowCoverage : Prop :=
  ∀ stage, 264 ≤ stage → stage ≤ 2336 → ∃ packed, HardAgrees stage packed ∧ checkWindow stage packed=true

def HardStageRange (first past : ℕ) : Prop :=
  ∀ stage, first ≤ stage → stage < past → ∃ packed, HardAgrees stage packed ∧ checkWindow stage packed=true

theorem HardStageRange.of_check {first count : ℕ} {packed : Pair}
    (known : HardAgrees first packed) (checked : checkHardRange first count packed=true) :
    HardStageRange first (first+count+1) :=
  fun _ begins ends => checkHardRange_sound known checked begins (by omega)

theorem HardStageRange.append {first next past : ℕ}
    (earlier : HardStageRange first next) (later : HardStageRange next past) :
    HardStageRange first past := by
  intro stage low high
  by_cases inside : stage<next
  · exact earlier stage low inside
  · exact later stage (Nat.le_of_not_gt inside) high

theorem hardWindowCoverage_of_blocks
    (anchors : Fin 260 → Pair)
    (known : ∀ b, HardAgrees (264+8*b.val) (anchors b))
    (checked : ∀ b, checkHardRange (264+8*b.val) (min 7 (2336-(264+8*b.val))) (anchors b)=true) :
    HardWindowCoverage := by
  intro stage lower upper
  let b : Fin 260 := ⟨(stage-264)/8, by omega⟩
  have first : 264+8*b.val ≤ stage := by
    have bound := Nat.div_mul_le_self (stage-264) 8
    dsimp [b]; omega
  have last : stage ≤ 264+8*b.val+min 7 (2336-(264+8*b.val)) := by
    have bound := Nat.mod_lt (stage-264) (by decide : 0<8)
    have total := Nat.mod_add_div (stage-264) 8
    dsimp [b] at *
    omega
  exact checkHardRange_sound (known b) (checked b) first last

theorem tailHardReadouts_of_windows (windowsChecked : HardWindowCoverage) : TailHardReadouts := by
  intro q lower upper nonzero
  have taken := queryFits_checked lower upper
  have query : 10950+(q-10950)=q := by omega
  simp only [queryFits, query, ite_eq_right nonzero, decide_eq_true_eq] at taken
  obtain ⟨minStage, maxStage, first, mask, expected⟩ := taken
  obtain ⟨live, _⟩ := tail_source lower upper
  obtain ⟨packed, agrees, checked⟩ := windowsChecked (tailStage q) minStage maxStage
  have equality := beq_iff_eq.mp checked
  have lane := congrArg (fun word => digit word ((tailLine q).address-(hardWindow (tailStage q)).origin))
    equality
  rw [digit_and, mask, radix, Nat.and_two_pow_sub_one_eq_mod] at lane
  change digit _ _ % radix = _ at lane
  rw [Nat.mod_eq_of_lt (digit_lt _ _), expected, digit_drop, Nat.add_sub_of_le first] at lane
  rw [(agrees _ live).1]
  change (digit packed.a (tailLine q).address:ℤ) = (tailSlope (q-10950):ℤ)
  exact_mod_cast lane

#print axioms hardWindowCoverage_of_blocks
#print axioms tailHardReadouts_of_windows

end OppermannP2.HalfTerminalQuadratic.ExtendedCover.Stock64
