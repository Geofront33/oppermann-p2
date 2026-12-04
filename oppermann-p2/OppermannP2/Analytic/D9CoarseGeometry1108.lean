import OppermannP2.Analytic.D9CoarseCheck
import OppermannP2.Analytic.D9CoarseLevels1108

/-! Kernel verification of every rectangle method used at binary height 1108. -/

namespace OppermannP2.D9Terminal.H1108

open Finset BrunBudget D9CoarseProfile

set_option maxRecDepth 50000
set_option maxHeartbeats 0
set_option Elab.async false

open Lean Elab Term in
elab "coarseMethodWords% " start:num count:num : term => do
  let first := start.getNat
  let size := count.getNat
  let raw ← IO.FS.readFile "data/d9-coarse-1108.methods.tsv"
  let mut groups : Array (Array (Array Nat)) := Array.replicate size #[]
  for line in raw.splitOn "\n" do
    if line.isEmpty then continue
    let some (i::words) := (line.splitOn " ").mapM String.toNat?
      | throwError m!"invalid rectangle word {line}"
    unless 111 ≤ i && i < 525 && words.length == 7 do
      throwError m!"invalid rectangle input at {i}"
    unless first ≤ i && i < first+size do continue
    let k := i-first
    groups := groups.modify k (·.push words.toArray)
  return toExpr groups

private def input0 : Array (Array (Array ℕ)) := coarseMethodWords% 111 8
private def input1 : Array (Array (Array ℕ)) := coarseMethodWords% 119 8
private def input2 : Array (Array (Array ℕ)) := coarseMethodWords% 127 8
private def input3 : Array (Array (Array ℕ)) := coarseMethodWords% 135 8
private def input4 : Array (Array (Array ℕ)) := coarseMethodWords% 143 8
private def input5 : Array (Array (Array ℕ)) := coarseMethodWords% 151 8
private def input6 : Array (Array (Array ℕ)) := coarseMethodWords% 159 8
private def input7 : Array (Array (Array ℕ)) := coarseMethodWords% 167 8
private def input8 : Array (Array (Array ℕ)) := coarseMethodWords% 175 8
private def input9 : Array (Array (Array ℕ)) := coarseMethodWords% 183 8
private def input10 : Array (Array (Array ℕ)) := coarseMethodWords% 191 8
private def input11 : Array (Array (Array ℕ)) := coarseMethodWords% 199 8
private def input12 : Array (Array (Array ℕ)) := coarseMethodWords% 207 8
private def input13 : Array (Array (Array ℕ)) := coarseMethodWords% 215 8
private def input14 : Array (Array (Array ℕ)) := coarseMethodWords% 223 8
private def input15 : Array (Array (Array ℕ)) := coarseMethodWords% 231 8
private def input16 : Array (Array (Array ℕ)) := coarseMethodWords% 239 8
private def input17 : Array (Array (Array ℕ)) := coarseMethodWords% 247 8
private def input18 : Array (Array (Array ℕ)) := coarseMethodWords% 255 8
private def input19 : Array (Array (Array ℕ)) := coarseMethodWords% 263 8
private def input20 : Array (Array (Array ℕ)) := coarseMethodWords% 271 8
private def input21 : Array (Array (Array ℕ)) := coarseMethodWords% 279 8
private def input22 : Array (Array (Array ℕ)) := coarseMethodWords% 287 8
private def input23 : Array (Array (Array ℕ)) := coarseMethodWords% 295 8
private def input24 : Array (Array (Array ℕ)) := coarseMethodWords% 303 8
private def input25 : Array (Array (Array ℕ)) := coarseMethodWords% 311 8
private def input26 : Array (Array (Array ℕ)) := coarseMethodWords% 319 8
private def input27 : Array (Array (Array ℕ)) := coarseMethodWords% 327 8
private def input28 : Array (Array (Array ℕ)) := coarseMethodWords% 335 8
private def input29 : Array (Array (Array ℕ)) := coarseMethodWords% 343 8
private def input30 : Array (Array (Array ℕ)) := coarseMethodWords% 351 8
private def input31 : Array (Array (Array ℕ)) := coarseMethodWords% 359 8
private def input32 : Array (Array (Array ℕ)) := coarseMethodWords% 367 8
private def input33 : Array (Array (Array ℕ)) := coarseMethodWords% 375 8
private def input34 : Array (Array (Array ℕ)) := coarseMethodWords% 383 8
private def input35 : Array (Array (Array ℕ)) := coarseMethodWords% 391 8
private def input36 : Array (Array (Array ℕ)) := coarseMethodWords% 399 8
private def input37 : Array (Array (Array ℕ)) := coarseMethodWords% 407 8
private def input38 : Array (Array (Array ℕ)) := coarseMethodWords% 415 8
private def input39 : Array (Array (Array ℕ)) := coarseMethodWords% 423 8
private def input40 : Array (Array (Array ℕ)) := coarseMethodWords% 431 8
private def input41 : Array (Array (Array ℕ)) := coarseMethodWords% 439 8
private def input42 : Array (Array (Array ℕ)) := coarseMethodWords% 447 8
private def input43 : Array (Array (Array ℕ)) := coarseMethodWords% 455 8
private def input44 : Array (Array (Array ℕ)) := coarseMethodWords% 463 8
private def input45 : Array (Array (Array ℕ)) := coarseMethodWords% 471 8
private def input46 : Array (Array (Array ℕ)) := coarseMethodWords% 479 8
private def input47 : Array (Array (Array ℕ)) := coarseMethodWords% 487 8
private def input48 : Array (Array (Array ℕ)) := coarseMethodWords% 495 8
private def input49 : Array (Array (Array ℕ)) := coarseMethodWords% 503 8
private def input50 : Array (Array (Array ℕ)) := coarseMethodWords% 511 8
private def input51 : Array (Array (Array ℕ)) := coarseMethodWords% 519 6
private def methodWords : Array (Array (Array (Array ℕ))) :=
  #[input0, input1, input2, input3, input4, input5, input6, input7, input8, input9, input10, input11, input12, input13, input14, input15, input16, input17, input18, input19, input20, input21, input22, input23, input24, input25, input26, input27, input28, input29, input30, input31, input32, input33, input34, input35, input36, input37, input38, input39, input40, input41, input42, input43, input44, input45, input46, input47, input48, input49, input50, input51]

def skip (i : ℕ) : ℕ := min (lastBit (level i)+1) ((1107-1)/2+1-(i+22))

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
  let k := i-111
  let block := methodWords[k/8]?.getD #[]
  ⟨skip i, (block[k%8]?.getD #[]).map readMethod⟩

private def checkBlock (start count : ℕ) : Bool :=
  (List.range' start count).all fun i => decide ((methodRow i).check i (level i) 4428)

private theorem joinChecks {start left right : ℕ} (first : checkBlock start left = true)
    (second : checkBlock (start+left) right = true) : checkBlock start (left+right) = true := by
  unfold checkBlock at *
  rw [← List.range'_append_1, List.all_append, first, second]
  rfl

private theorem group0 : checkBlock 111 16 = true := by decide +kernel

private theorem through0 : checkBlock 111 16 = true := group0

private theorem group1 : checkBlock 127 16 = true := by decide +kernel

private theorem through1 : checkBlock 111 32 = true := joinChecks through0 group1

private theorem group2 : checkBlock 143 16 = true := by decide +kernel

private theorem through2 : checkBlock 111 48 = true := joinChecks through1 group2

private theorem group3 : checkBlock 159 16 = true := by decide +kernel

private theorem through3 : checkBlock 111 64 = true := joinChecks through2 group3

private theorem group4 : checkBlock 175 16 = true := by decide +kernel

private theorem through4 : checkBlock 111 80 = true := joinChecks through3 group4

private theorem group5 : checkBlock 191 16 = true := by decide +kernel

private theorem through5 : checkBlock 111 96 = true := joinChecks through4 group5

private theorem group6 : checkBlock 207 16 = true := by decide +kernel

private theorem through6 : checkBlock 111 112 = true := joinChecks through5 group6

private theorem group7 : checkBlock 223 16 = true := by decide +kernel

private theorem through7 : checkBlock 111 128 = true := joinChecks through6 group7

private theorem group8 : checkBlock 239 16 = true := by decide +kernel

private theorem through8 : checkBlock 111 144 = true := joinChecks through7 group8

private theorem group9 : checkBlock 255 16 = true := by decide +kernel

private theorem through9 : checkBlock 111 160 = true := joinChecks through8 group9

private theorem group10 : checkBlock 271 16 = true := by decide +kernel

private theorem through10 : checkBlock 111 176 = true := joinChecks through9 group10

private theorem group11 : checkBlock 287 16 = true := by decide +kernel

private theorem through11 : checkBlock 111 192 = true := joinChecks through10 group11

private theorem group12 : checkBlock 303 16 = true := by decide +kernel

private theorem through12 : checkBlock 111 208 = true := joinChecks through11 group12

private theorem group13 : checkBlock 319 16 = true := by decide +kernel

private theorem through13 : checkBlock 111 224 = true := joinChecks through12 group13

private theorem group14 : checkBlock 335 16 = true := by decide +kernel

private theorem through14 : checkBlock 111 240 = true := joinChecks through13 group14

private theorem group15 : checkBlock 351 16 = true := by decide +kernel

private theorem through15 : checkBlock 111 256 = true := joinChecks through14 group15

private theorem group16 : checkBlock 367 16 = true := by decide +kernel

private theorem through16 : checkBlock 111 272 = true := joinChecks through15 group16

private theorem group17 : checkBlock 383 16 = true := by decide +kernel

private theorem through17 : checkBlock 111 288 = true := joinChecks through16 group17

private theorem group18 : checkBlock 399 16 = true := by decide +kernel

private theorem through18 : checkBlock 111 304 = true := joinChecks through17 group18

private theorem group19 : checkBlock 415 16 = true := by decide +kernel

private theorem through19 : checkBlock 111 320 = true := joinChecks through18 group19

private theorem group20 : checkBlock 431 16 = true := by decide +kernel

private theorem through20 : checkBlock 111 336 = true := joinChecks through19 group20

private theorem group21 : checkBlock 447 16 = true := by decide +kernel

private theorem through21 : checkBlock 111 352 = true := joinChecks through20 group21

private theorem group22 : checkBlock 463 16 = true := by decide +kernel

private theorem through22 : checkBlock 111 368 = true := joinChecks through21 group22

private theorem group23 : checkBlock 479 16 = true := by decide +kernel

private theorem through23 : checkBlock 111 384 = true := joinChecks through22 group23

private theorem group24 : checkBlock 495 16 = true := by decide +kernel

private theorem through24 : checkBlock 111 400 = true := joinChecks through23 group24

private theorem group25 : checkBlock 511 14 = true := by decide +kernel

private theorem through25 : checkBlock 111 414 = true := joinChecks through24 group25

theorem method_checked {i : ℕ} (hi : i∈Ico 111 525) :
    9 ≤ level i ∧ ∀ r∈Icc 0 (lastBit (level i)), ((methodRow i).method r).valid i r 4428 := by
  have inside : i∈List.range' 111 414 := List.mem_range'_1.mpr (mem_Ico.mp hi)
  exact Row.checked (of_decide_eq_true (List.all_eq_true.mp through25 i inside))

#print axioms method_checked

end OppermannP2.D9Terminal.H1108
