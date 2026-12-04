import OppermannP2.HalfTerminalQuadraticExtendedCover
import OppermannP2.HalfTerminalQuadraticSharedMomentVerified

/-! A common pair of affinely bounded physical columns supplies each middle fee. -/

namespace OppermannP2.HalfTerminalQuadratic.ExtendedCover.Stock64

open Lean Elab Term
open private treeExpr from OppermannP2.HalfTerminalQuadraticSharedMomentVerified

set_option Elab.async false

structure HeadChord where
  first : ℕ
  last : ℕ
  hard : ℤ
  mark : ℤ
  hardStep : ℤ
  markStep : ℤ

def HeadChord.denominator (c : HeadChord) : ℕ := max 1 (c.last-c.first)
def HeadChord.hardNumer (c : HeadChord) (address : ℕ) : ℤ := c.hard+((address:ℤ)-c.first)*c.hardStep
def HeadChord.markNumer (c : HeadChord) (address : ℕ) : ℤ := c.mark+((address:ℤ)-c.first)*c.markStep
def HeadChord.combinedStep (c : HeadChord) (span : ℕ) : ℤ := c.markStep+span*c.hardStep
def HeadChord.rawNumer (c : HeadChord) (address span : ℕ) : ℤ :=
  c.markNumer address+span*c.hardNumer address

def ceilDivInt (x : ℤ) (d : ℕ) : ℤ := -((-x)/(d:ℤ))

theorem le_ceilDivInt_mul (x : ℤ) {d : ℕ} (positive : 0 < d) :
    x ≤ ceilDivInt x d * (d:ℤ) := by
  have down := Int.ediv_mul_le (-x) (show (d:ℤ) ≠ 0 by exact_mod_cast positive.ne')
  simpa only [neg_neg,neg_mul,ceilDivInt] using neg_le_neg down

def HeadChord.feeStart (c : HeadChord) (address span height : ℕ) : ℤ :=
  ceilDivInt (c.rawNumer address span) (c.denominator*height)

def HeadChord.feeStep (c : HeadChord) (span height : ℕ) : ℤ :=
  ceilDivInt (c.combinedStep span) (c.denominator*height)

def HeadChord.fee (c : HeadChord) (start address span height : ℕ) : ℕ :=
  (c.feeStart start span height+(address-start:ℕ)*c.feeStep span height).toNat

theorem HeadChord.rawNumer_le_fee (c : HeadChord) {start address span height : ℕ}
    (right : start ≤ address) (room : 0 < height) :
    c.rawNumer address span ≤ ((c.denominator*height*c.fee start address span height:ℕ):ℤ) := by
  have positive : 0 < c.denominator*height := Nat.mul_pos (Nat.lt_of_lt_of_le Nat.zero_lt_one (le_max_left _ _)) room
  obtain ⟨i,rfl⟩ := Nat.exists_eq_add_of_le right
  have base := le_ceilDivInt_mul (c.rawNumer start span) positive
  have slope := mul_le_mul_of_nonneg_left (le_ceilDivInt_mul (c.combinedStep span) positive)
    (Int.natCast_nonneg i)
  have geometry : c.rawNumer (start+i) span = c.rawNumer start span+(i:ℤ)*c.combinedStep span := by
    unfold HeadChord.rawNumer HeadChord.markNumer HeadChord.hardNumer HeadChord.combinedStep
    push_cast
    ring
  have rounding : c.feeStart start span height+(i:ℤ)*c.feeStep span height ≤
      (c.fee start (start+i) span height:ℤ) := by
    unfold HeadChord.fee
    rw [Nat.add_sub_cancel_left]
    omega
  rw [geometry]
  calc
    _ ≤ (c.feeStart start span height+(i:ℤ)*c.feeStep span height)*((c.denominator*height:ℕ):ℤ) := by
      have sum := add_le_add base slope
      convert sum using 1
      unfold HeadChord.feeStart HeadChord.feeStep
      ring
    _ ≤ _ := by
      push_cast
      rw [mul_comm (c.denominator:ℤ)]
      simpa only [Nat.cast_mul,mul_comm,mul_left_comm,mul_assoc] using
        mul_le_mul_of_nonneg_right rounding (Int.natCast_nonneg (c.denominator*height))

def headSlot (k : ℕ) : ℕ :=
  if k < 6401 then 1312+(k-3201)/4 else 2112+(k-6401)/8

def headLevel (stage : ℕ) : ℕ :=
  if stage < 2112 then 3201+4*(stage-1312) else 6401+8*(stage-2112)

def headPanel (stage address : ℕ) : ℕ := (address-(headLevel stage+2245))/192

elab "stock64HeadChords%" : term => do
  let some source := (System.FilePath.mk (← getFileName)).parent
    | throwError "missing stock64 source directory"
  let file := source / ".." /
    "data/handoff-2026-12-03/quadratic/bridge-to-d9/rebate800-phase/ordinary-two/affine-path-scout/stock64/head-affine192/head-chords.tsv"
  let lines ← IO.FS.lines file
  unless lines.size = 4800 do throwError "unexpected stock64 chord count"
  let mut packed := ByteArray.empty
  for i in [:lines.size] do
    let some [stage,first,last,h,m,dsH,dsM] := (lines[i]!.splitOn "\t").mapM String.toInt?
      | throwError "invalid stock64 chord {i}"
    unless stage = 1920+i/10 && 0 ≤ first && first ≤ last && last < 2^16 do
      throwError "invalid stock64 chord geometry {i}"
    unless [h,m,dsH,dsM].all (fun x => decide (-(2^63:ℤ) ≤ x ∧ x < 2^63)) do
      throwError "stock64 signed chord word overflow"
    for word in [first.toNat+2^16*last.toNat,(h+2^63).toNat,(m+2^63).toNat,
        (dsH+2^63).toNat,(dsM+2^63).toNat] do
      unless word < 2^64 do throwError "stock64 chord word overflow"
      for j in [:8] do
        packed := packed.push (UInt8.ofNat (word >>> (8*j)))
    for _ in [:40] do packed := packed.push 0
  return treeExpr packed 0 4800

private def headChords : WordTree := stock64HeadChords%

def headChord (stage panel : ℕ) : HeadChord :=
  let record := headChords.lookup (10*(stage-1920)+panel)
  let word := fun j : ℕ => (record >>> (64*j)) % 2^64
  let signed := fun j : ℕ => (Int.ofNat (word j))-2^63
  ⟨word 0 % 2^16, word 0 / 2^16, signed 1,signed 2,signed 3,signed 4⟩

def middleChord (i : Fin 99) (k : ℕ) : HeadChord :=
  let stage := headSlot k
  headChord stage (headPanel stage (feeAddress (rowAt i).lo k 0))

def middleFirstAddress (i : Fin 99) (k : ℕ) : ℕ :=
  max (feeAddress (rowAt i).lo (headLevel (headSlot k)) 0) (middleChord i k).first

def middleFee (i : Fin 99) (k : ℕ) : ℕ :=
  let r := rowAt i
  (middleChord i k).fee (middleFirstAddress i k) (feeAddress r.lo k 0) (r.hi-r.lo) (r.hi-400)

theorem middleFee_majorizes (i : Fin 99) (k : ℕ)
    (right : middleFirstAddress i k ≤ feeAddress (rowAt i).lo k 0) :
    (middleChord i k).rawNumer (feeAddress (rowAt i).lo k 0) ((rowAt i).hi-(rowAt i).lo) ≤
      (((middleChord i k).denominator*((rowAt i).hi-400)*middleFee i k:ℕ):ℤ) := by
  apply HeadChord.rawNumer_le_fee (start:=middleFirstAddress i k) _ right
  have bounds := rowAt_bounds i
  omega

#print axioms HeadChord.rawNumer_le_fee
#print axioms middleFee_majorizes

end OppermannP2.HalfTerminalQuadratic.ExtendedCover.Stock64
