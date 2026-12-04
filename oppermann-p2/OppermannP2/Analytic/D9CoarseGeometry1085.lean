import OppermannP2.Analytic.D9CoarseCheck
import OppermannP2.Analytic.D9CoarseLevels1085

/-! Kernel verification of every rectangle method used at binary height 1085. -/

namespace OppermannP2.D9Terminal.H1085

open Finset BrunBudget D9CoarseProfile

set_option maxRecDepth 50000
set_option maxHeartbeats 0
set_option Elab.async false

open Lean Elab Term in
elab "coarseMethodWords% " start:num count:num : term => do
  let first := start.getNat
  let size := count.getNat
  let raw ← IO.FS.readFile "data/d9-coarse-1085.methods.tsv"
  let mut groups : Array (Array (Array Nat)) := Array.replicate size #[]
  for line in raw.splitOn "\n" do
    if line.isEmpty then continue
    let some (i::words) := (line.splitOn " ").mapM String.toNat?
      | throwError m!"invalid rectangle word {line}"
    unless 109 ≤ i && i < 514 && words.length == 7 do
      throwError m!"invalid rectangle input at {i}"
    unless first ≤ i && i < first+size do continue
    let k := i-first
    groups := groups.modify k (·.push words.toArray)
  return toExpr groups

private def input0 : Array (Array (Array ℕ)) := coarseMethodWords% 109 8
private def input1 : Array (Array (Array ℕ)) := coarseMethodWords% 117 8
private def input2 : Array (Array (Array ℕ)) := coarseMethodWords% 125 8
private def input3 : Array (Array (Array ℕ)) := coarseMethodWords% 133 8
private def input4 : Array (Array (Array ℕ)) := coarseMethodWords% 141 8
private def input5 : Array (Array (Array ℕ)) := coarseMethodWords% 149 8
private def input6 : Array (Array (Array ℕ)) := coarseMethodWords% 157 8
private def input7 : Array (Array (Array ℕ)) := coarseMethodWords% 165 8
private def input8 : Array (Array (Array ℕ)) := coarseMethodWords% 173 8
private def input9 : Array (Array (Array ℕ)) := coarseMethodWords% 181 8
private def input10 : Array (Array (Array ℕ)) := coarseMethodWords% 189 8
private def input11 : Array (Array (Array ℕ)) := coarseMethodWords% 197 8
private def input12 : Array (Array (Array ℕ)) := coarseMethodWords% 205 8
private def input13 : Array (Array (Array ℕ)) := coarseMethodWords% 213 8
private def input14 : Array (Array (Array ℕ)) := coarseMethodWords% 221 8
private def input15 : Array (Array (Array ℕ)) := coarseMethodWords% 229 8
private def input16 : Array (Array (Array ℕ)) := coarseMethodWords% 237 8
private def input17 : Array (Array (Array ℕ)) := coarseMethodWords% 245 8
private def input18 : Array (Array (Array ℕ)) := coarseMethodWords% 253 8
private def input19 : Array (Array (Array ℕ)) := coarseMethodWords% 261 8
private def input20 : Array (Array (Array ℕ)) := coarseMethodWords% 269 8
private def input21 : Array (Array (Array ℕ)) := coarseMethodWords% 277 8
private def input22 : Array (Array (Array ℕ)) := coarseMethodWords% 285 8
private def input23 : Array (Array (Array ℕ)) := coarseMethodWords% 293 8
private def input24 : Array (Array (Array ℕ)) := coarseMethodWords% 301 8
private def input25 : Array (Array (Array ℕ)) := coarseMethodWords% 309 8
private def input26 : Array (Array (Array ℕ)) := coarseMethodWords% 317 8
private def input27 : Array (Array (Array ℕ)) := coarseMethodWords% 325 8
private def input28 : Array (Array (Array ℕ)) := coarseMethodWords% 333 8
private def input29 : Array (Array (Array ℕ)) := coarseMethodWords% 341 8
private def input30 : Array (Array (Array ℕ)) := coarseMethodWords% 349 8
private def input31 : Array (Array (Array ℕ)) := coarseMethodWords% 357 8
private def input32 : Array (Array (Array ℕ)) := coarseMethodWords% 365 8
private def input33 : Array (Array (Array ℕ)) := coarseMethodWords% 373 8
private def input34 : Array (Array (Array ℕ)) := coarseMethodWords% 381 8
private def input35 : Array (Array (Array ℕ)) := coarseMethodWords% 389 8
private def input36 : Array (Array (Array ℕ)) := coarseMethodWords% 397 8
private def input37 : Array (Array (Array ℕ)) := coarseMethodWords% 405 8
private def input38 : Array (Array (Array ℕ)) := coarseMethodWords% 413 8
private def input39 : Array (Array (Array ℕ)) := coarseMethodWords% 421 8
private def input40 : Array (Array (Array ℕ)) := coarseMethodWords% 429 8
private def input41 : Array (Array (Array ℕ)) := coarseMethodWords% 437 8
private def input42 : Array (Array (Array ℕ)) := coarseMethodWords% 445 8
private def input43 : Array (Array (Array ℕ)) := coarseMethodWords% 453 8
private def input44 : Array (Array (Array ℕ)) := coarseMethodWords% 461 8
private def input45 : Array (Array (Array ℕ)) := coarseMethodWords% 469 8
private def input46 : Array (Array (Array ℕ)) := coarseMethodWords% 477 8
private def input47 : Array (Array (Array ℕ)) := coarseMethodWords% 485 8
private def input48 : Array (Array (Array ℕ)) := coarseMethodWords% 493 8
private def input49 : Array (Array (Array ℕ)) := coarseMethodWords% 501 8
private def input50 : Array (Array (Array ℕ)) := coarseMethodWords% 509 5
private def methodWords : Array (Array (Array (Array ℕ))) :=
  #[input0, input1, input2, input3, input4, input5, input6, input7, input8, input9, input10, input11, input12, input13, input14, input15, input16, input17, input18, input19, input20, input21, input22, input23, input24, input25, input26, input27, input28, input29, input30, input31, input32, input33, input34, input35, input36, input37, input38, input39, input40, input41, input42, input43, input44, input45, input46, input47, input48, input49, input50]

def skip (i : ℕ) : ℕ := min (lastBit (level i)+1) ((1085-1)/2+1-(i+22))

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
  let k := i-109
  let block := methodWords[k/8]?.getD #[]
  ⟨skip i, (block[k%8]?.getD #[]).map readMethod⟩

private def checkBlock (start count : ℕ) : Bool :=
  (List.range' start count).all fun i => decide ((methodRow i).check i (level i) 4340)

private theorem joinChecks {start left right : ℕ} (first : checkBlock start left = true)
    (second : checkBlock (start+left) right = true) : checkBlock start (left+right) = true := by
  unfold checkBlock at *
  rw [← List.range'_append_1, List.all_append, first, second]
  rfl

private theorem group0 : checkBlock 109 16 = true := by decide +kernel

private theorem through0 : checkBlock 109 16 = true := group0

private theorem group1 : checkBlock 125 16 = true := by decide +kernel

private theorem through1 : checkBlock 109 32 = true := joinChecks through0 group1

private theorem group2 : checkBlock 141 16 = true := by decide +kernel

private theorem through2 : checkBlock 109 48 = true := joinChecks through1 group2

private theorem group3 : checkBlock 157 16 = true := by decide +kernel

private theorem through3 : checkBlock 109 64 = true := joinChecks through2 group3

private theorem group4 : checkBlock 173 16 = true := by decide +kernel

private theorem through4 : checkBlock 109 80 = true := joinChecks through3 group4

private theorem group5 : checkBlock 189 16 = true := by decide +kernel

private theorem through5 : checkBlock 109 96 = true := joinChecks through4 group5

private theorem group6 : checkBlock 205 16 = true := by decide +kernel

private theorem through6 : checkBlock 109 112 = true := joinChecks through5 group6

private theorem group7 : checkBlock 221 16 = true := by decide +kernel

private theorem through7 : checkBlock 109 128 = true := joinChecks through6 group7

private theorem group8 : checkBlock 237 16 = true := by decide +kernel

private theorem through8 : checkBlock 109 144 = true := joinChecks through7 group8

private theorem group9 : checkBlock 253 16 = true := by decide +kernel

private theorem through9 : checkBlock 109 160 = true := joinChecks through8 group9

private theorem group10 : checkBlock 269 16 = true := by decide +kernel

private theorem through10 : checkBlock 109 176 = true := joinChecks through9 group10

private theorem group11 : checkBlock 285 16 = true := by decide +kernel

private theorem through11 : checkBlock 109 192 = true := joinChecks through10 group11

private theorem group12 : checkBlock 301 16 = true := by decide +kernel

private theorem through12 : checkBlock 109 208 = true := joinChecks through11 group12

private theorem group13 : checkBlock 317 16 = true := by decide +kernel

private theorem through13 : checkBlock 109 224 = true := joinChecks through12 group13

private theorem group14 : checkBlock 333 16 = true := by decide +kernel

private theorem through14 : checkBlock 109 240 = true := joinChecks through13 group14

private theorem group15 : checkBlock 349 16 = true := by decide +kernel

private theorem through15 : checkBlock 109 256 = true := joinChecks through14 group15

private theorem group16 : checkBlock 365 16 = true := by decide +kernel

private theorem through16 : checkBlock 109 272 = true := joinChecks through15 group16

private theorem group17 : checkBlock 381 16 = true := by decide +kernel

private theorem through17 : checkBlock 109 288 = true := joinChecks through16 group17

private theorem group18 : checkBlock 397 16 = true := by decide +kernel

private theorem through18 : checkBlock 109 304 = true := joinChecks through17 group18

private theorem group19 : checkBlock 413 16 = true := by decide +kernel

private theorem through19 : checkBlock 109 320 = true := joinChecks through18 group19

private theorem group20 : checkBlock 429 16 = true := by decide +kernel

private theorem through20 : checkBlock 109 336 = true := joinChecks through19 group20

private theorem group21 : checkBlock 445 16 = true := by decide +kernel

private theorem through21 : checkBlock 109 352 = true := joinChecks through20 group21

private theorem group22 : checkBlock 461 16 = true := by decide +kernel

private theorem through22 : checkBlock 109 368 = true := joinChecks through21 group22

private theorem group23 : checkBlock 477 16 = true := by decide +kernel

private theorem through23 : checkBlock 109 384 = true := joinChecks through22 group23

private theorem group24 : checkBlock 493 16 = true := by decide +kernel

private theorem through24 : checkBlock 109 400 = true := joinChecks through23 group24

private theorem group25 : checkBlock 509 5 = true := by decide +kernel

private theorem through25 : checkBlock 109 405 = true := joinChecks through24 group25

theorem method_checked {i : ℕ} (hi : i∈Ico 109 514) :
    9 ≤ level i ∧ ∀ r∈Icc 0 (lastBit (level i)), ((methodRow i).method r).valid i r 4340 := by
  have inside : i∈List.range' 109 405 := List.mem_range'_1.mpr (mem_Ico.mp hi)
  exact Row.checked (of_decide_eq_true (List.all_eq_true.mp through25 i inside))

#print axioms method_checked

end OppermannP2.D9Terminal.H1085
