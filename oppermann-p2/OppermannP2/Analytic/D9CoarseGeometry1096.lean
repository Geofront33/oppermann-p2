import OppermannP2.Analytic.D9CoarseCheck
import OppermannP2.Analytic.D9CoarseLevels1096

/-! Kernel verification of every rectangle method used at binary height 1096. -/

namespace OppermannP2.D9Terminal.H1096

open Finset BrunBudget D9CoarseProfile

set_option maxRecDepth 50000
set_option maxHeartbeats 0
set_option Elab.async false

open Lean Elab Term in
elab "coarseMethodWords% " start:num count:num : term => do
  let first := start.getNat
  let size := count.getNat
  let raw ← IO.FS.readFile "data/d9-coarse-1096.methods.tsv"
  let mut groups : Array (Array (Array Nat)) := Array.replicate size #[]
  for line in raw.splitOn "\n" do
    if line.isEmpty then continue
    let some (i::words) := (line.splitOn " ").mapM String.toNat?
      | throwError m!"invalid rectangle word {line}"
    unless 110 ≤ i && i < 519 && words.length == 7 do
      throwError m!"invalid rectangle input at {i}"
    unless first ≤ i && i < first+size do continue
    let k := i-first
    groups := groups.modify k (·.push words.toArray)
  return toExpr groups

private def input0 : Array (Array (Array ℕ)) := coarseMethodWords% 110 8
private def input1 : Array (Array (Array ℕ)) := coarseMethodWords% 118 8
private def input2 : Array (Array (Array ℕ)) := coarseMethodWords% 126 8
private def input3 : Array (Array (Array ℕ)) := coarseMethodWords% 134 8
private def input4 : Array (Array (Array ℕ)) := coarseMethodWords% 142 8
private def input5 : Array (Array (Array ℕ)) := coarseMethodWords% 150 8
private def input6 : Array (Array (Array ℕ)) := coarseMethodWords% 158 8
private def input7 : Array (Array (Array ℕ)) := coarseMethodWords% 166 8
private def input8 : Array (Array (Array ℕ)) := coarseMethodWords% 174 8
private def input9 : Array (Array (Array ℕ)) := coarseMethodWords% 182 8
private def input10 : Array (Array (Array ℕ)) := coarseMethodWords% 190 8
private def input11 : Array (Array (Array ℕ)) := coarseMethodWords% 198 8
private def input12 : Array (Array (Array ℕ)) := coarseMethodWords% 206 8
private def input13 : Array (Array (Array ℕ)) := coarseMethodWords% 214 8
private def input14 : Array (Array (Array ℕ)) := coarseMethodWords% 222 8
private def input15 : Array (Array (Array ℕ)) := coarseMethodWords% 230 8
private def input16 : Array (Array (Array ℕ)) := coarseMethodWords% 238 8
private def input17 : Array (Array (Array ℕ)) := coarseMethodWords% 246 8
private def input18 : Array (Array (Array ℕ)) := coarseMethodWords% 254 8
private def input19 : Array (Array (Array ℕ)) := coarseMethodWords% 262 8
private def input20 : Array (Array (Array ℕ)) := coarseMethodWords% 270 8
private def input21 : Array (Array (Array ℕ)) := coarseMethodWords% 278 8
private def input22 : Array (Array (Array ℕ)) := coarseMethodWords% 286 8
private def input23 : Array (Array (Array ℕ)) := coarseMethodWords% 294 8
private def input24 : Array (Array (Array ℕ)) := coarseMethodWords% 302 8
private def input25 : Array (Array (Array ℕ)) := coarseMethodWords% 310 8
private def input26 : Array (Array (Array ℕ)) := coarseMethodWords% 318 8
private def input27 : Array (Array (Array ℕ)) := coarseMethodWords% 326 8
private def input28 : Array (Array (Array ℕ)) := coarseMethodWords% 334 8
private def input29 : Array (Array (Array ℕ)) := coarseMethodWords% 342 8
private def input30 : Array (Array (Array ℕ)) := coarseMethodWords% 350 8
private def input31 : Array (Array (Array ℕ)) := coarseMethodWords% 358 8
private def input32 : Array (Array (Array ℕ)) := coarseMethodWords% 366 8
private def input33 : Array (Array (Array ℕ)) := coarseMethodWords% 374 8
private def input34 : Array (Array (Array ℕ)) := coarseMethodWords% 382 8
private def input35 : Array (Array (Array ℕ)) := coarseMethodWords% 390 8
private def input36 : Array (Array (Array ℕ)) := coarseMethodWords% 398 8
private def input37 : Array (Array (Array ℕ)) := coarseMethodWords% 406 8
private def input38 : Array (Array (Array ℕ)) := coarseMethodWords% 414 8
private def input39 : Array (Array (Array ℕ)) := coarseMethodWords% 422 8
private def input40 : Array (Array (Array ℕ)) := coarseMethodWords% 430 8
private def input41 : Array (Array (Array ℕ)) := coarseMethodWords% 438 8
private def input42 : Array (Array (Array ℕ)) := coarseMethodWords% 446 8
private def input43 : Array (Array (Array ℕ)) := coarseMethodWords% 454 8
private def input44 : Array (Array (Array ℕ)) := coarseMethodWords% 462 8
private def input45 : Array (Array (Array ℕ)) := coarseMethodWords% 470 8
private def input46 : Array (Array (Array ℕ)) := coarseMethodWords% 478 8
private def input47 : Array (Array (Array ℕ)) := coarseMethodWords% 486 8
private def input48 : Array (Array (Array ℕ)) := coarseMethodWords% 494 8
private def input49 : Array (Array (Array ℕ)) := coarseMethodWords% 502 8
private def input50 : Array (Array (Array ℕ)) := coarseMethodWords% 510 8
private def input51 : Array (Array (Array ℕ)) := coarseMethodWords% 518 1
private def methodWords : Array (Array (Array (Array ℕ))) :=
  #[input0, input1, input2, input3, input4, input5, input6, input7, input8, input9, input10, input11, input12, input13, input14, input15, input16, input17, input18, input19, input20, input21, input22, input23, input24, input25, input26, input27, input28, input29, input30, input31, input32, input33, input34, input35, input36, input37, input38, input39, input40, input41, input42, input43, input44, input45, input46, input47, input48, input49, input50, input51]

def skip (i : ℕ) : ℕ := min (lastBit (level i)+1) ((1096-1)/2+1-(i+22))

def readMethod (words : Array ℕ) : Method :=
  let w (j : ℕ) := words[j]?.getD 0
  let powers : Powers := ⟨w 2, w 3, w 4, w 5⟩
  match w 0 with
  | 0 => .direct (w 1) (w 2)
  | 1 => .d6 false powers
  | 2 => .d6 true powers
  | 3 => .ordinary (w 1) powers
  | _ => .prime (w 1) powers (w 6)

def methodRow (i : ℕ) : Row :=
  let k := i-110
  let block := methodWords[k/8]?.getD #[]
  ⟨skip i, (block[k%8]?.getD #[]).map readMethod⟩

private def checkBlock (start count : ℕ) : Bool :=
  (List.range' start count).all fun i => decide ((methodRow i).check i (level i) 4384)

private theorem joinChecks {start left right : ℕ} (first : checkBlock start left = true)
    (second : checkBlock (start+left) right = true) : checkBlock start (left+right) = true := by
  unfold checkBlock at *
  rw [← List.range'_append_1, List.all_append, first, second]
  rfl

private theorem group0 : checkBlock 110 16 = true := by decide +kernel

private theorem through0 : checkBlock 110 16 = true := group0

private theorem group1 : checkBlock 126 16 = true := by decide +kernel

private theorem through1 : checkBlock 110 32 = true := joinChecks through0 group1

private theorem group2 : checkBlock 142 16 = true := by decide +kernel

private theorem through2 : checkBlock 110 48 = true := joinChecks through1 group2

private theorem group3 : checkBlock 158 16 = true := by decide +kernel

private theorem through3 : checkBlock 110 64 = true := joinChecks through2 group3

private theorem group4 : checkBlock 174 16 = true := by decide +kernel

private theorem through4 : checkBlock 110 80 = true := joinChecks through3 group4

private theorem group5 : checkBlock 190 16 = true := by decide +kernel

private theorem through5 : checkBlock 110 96 = true := joinChecks through4 group5

private theorem group6 : checkBlock 206 16 = true := by decide +kernel

private theorem through6 : checkBlock 110 112 = true := joinChecks through5 group6

private theorem group7 : checkBlock 222 16 = true := by decide +kernel

private theorem through7 : checkBlock 110 128 = true := joinChecks through6 group7

private theorem group8 : checkBlock 238 16 = true := by decide +kernel

private theorem through8 : checkBlock 110 144 = true := joinChecks through7 group8

private theorem group9 : checkBlock 254 16 = true := by decide +kernel

private theorem through9 : checkBlock 110 160 = true := joinChecks through8 group9

private theorem group10 : checkBlock 270 16 = true := by decide +kernel

private theorem through10 : checkBlock 110 176 = true := joinChecks through9 group10

private theorem group11 : checkBlock 286 16 = true := by decide +kernel

private theorem through11 : checkBlock 110 192 = true := joinChecks through10 group11

private theorem group12 : checkBlock 302 16 = true := by decide +kernel

private theorem through12 : checkBlock 110 208 = true := joinChecks through11 group12

private theorem group13 : checkBlock 318 16 = true := by decide +kernel

private theorem through13 : checkBlock 110 224 = true := joinChecks through12 group13

private theorem group14 : checkBlock 334 16 = true := by decide +kernel

private theorem through14 : checkBlock 110 240 = true := joinChecks through13 group14

private theorem group15 : checkBlock 350 16 = true := by decide +kernel

private theorem through15 : checkBlock 110 256 = true := joinChecks through14 group15

private theorem group16 : checkBlock 366 16 = true := by decide +kernel

private theorem through16 : checkBlock 110 272 = true := joinChecks through15 group16

private theorem group17 : checkBlock 382 16 = true := by decide +kernel

private theorem through17 : checkBlock 110 288 = true := joinChecks through16 group17

private theorem group18 : checkBlock 398 16 = true := by decide +kernel

private theorem through18 : checkBlock 110 304 = true := joinChecks through17 group18

private theorem group19 : checkBlock 414 16 = true := by decide +kernel

private theorem through19 : checkBlock 110 320 = true := joinChecks through18 group19

private theorem group20 : checkBlock 430 16 = true := by decide +kernel

private theorem through20 : checkBlock 110 336 = true := joinChecks through19 group20

private theorem group21 : checkBlock 446 16 = true := by decide +kernel

private theorem through21 : checkBlock 110 352 = true := joinChecks through20 group21

private theorem group22 : checkBlock 462 16 = true := by decide +kernel

private theorem through22 : checkBlock 110 368 = true := joinChecks through21 group22

private theorem group23 : checkBlock 478 16 = true := by decide +kernel

private theorem through23 : checkBlock 110 384 = true := joinChecks through22 group23

private theorem group24 : checkBlock 494 16 = true := by decide +kernel

private theorem through24 : checkBlock 110 400 = true := joinChecks through23 group24

private theorem group25 : checkBlock 510 9 = true := by decide +kernel

private theorem through25 : checkBlock 110 409 = true := joinChecks through24 group25

theorem method_checked {i : ℕ} (hi : i∈Ico 110 519) :
    9 ≤ level i ∧ ∀ r∈Icc 0 (lastBit (level i)), ((methodRow i).method r).valid i r 4384 := by
  have inside : i∈List.range' 110 409 := List.mem_range'_1.mpr (mem_Ico.mp hi)
  exact Row.checked (of_decide_eq_true (List.all_eq_true.mp through25 i inside))

#print axioms method_checked

end OppermannP2.D9Terminal.H1096
