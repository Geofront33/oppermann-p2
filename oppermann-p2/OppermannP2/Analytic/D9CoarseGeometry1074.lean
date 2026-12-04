import OppermannP2.Analytic.D9CoarseCheck
import OppermannP2.Analytic.D9CoarseLevels1074

/-! Kernel verification of every rectangle method used at binary height 1074. -/

namespace OppermannP2.D9Terminal.H1074

open Finset BrunBudget D9CoarseProfile

set_option maxRecDepth 50000
set_option maxHeartbeats 0
set_option Elab.async false

open Lean Elab Term in
elab "coarseMethodWords% " start:num count:num : term => do
  let first := start.getNat
  let size := count.getNat
  let raw ← IO.FS.readFile "data/d9-coarse-1074.methods.tsv"
  let mut groups : Array (Array (Array Nat)) := Array.replicate size #[]
  for line in raw.splitOn "\n" do
    if line.isEmpty then continue
    let some (i::words) := (line.splitOn " ").mapM String.toNat?
      | throwError m!"invalid rectangle word {line}"
    unless 108 ≤ i && i < 508 && words.length == 7 do
      throwError m!"invalid rectangle input at {i}"
    unless first ≤ i && i < first+size do continue
    let k := i-first
    groups := groups.modify k (·.push words.toArray)
  return toExpr groups

private def input0 : Array (Array (Array ℕ)) := coarseMethodWords% 108 8
private def input1 : Array (Array (Array ℕ)) := coarseMethodWords% 116 8
private def input2 : Array (Array (Array ℕ)) := coarseMethodWords% 124 8
private def input3 : Array (Array (Array ℕ)) := coarseMethodWords% 132 8
private def input4 : Array (Array (Array ℕ)) := coarseMethodWords% 140 8
private def input5 : Array (Array (Array ℕ)) := coarseMethodWords% 148 8
private def input6 : Array (Array (Array ℕ)) := coarseMethodWords% 156 8
private def input7 : Array (Array (Array ℕ)) := coarseMethodWords% 164 8
private def input8 : Array (Array (Array ℕ)) := coarseMethodWords% 172 8
private def input9 : Array (Array (Array ℕ)) := coarseMethodWords% 180 8
private def input10 : Array (Array (Array ℕ)) := coarseMethodWords% 188 8
private def input11 : Array (Array (Array ℕ)) := coarseMethodWords% 196 8
private def input12 : Array (Array (Array ℕ)) := coarseMethodWords% 204 8
private def input13 : Array (Array (Array ℕ)) := coarseMethodWords% 212 8
private def input14 : Array (Array (Array ℕ)) := coarseMethodWords% 220 8
private def input15 : Array (Array (Array ℕ)) := coarseMethodWords% 228 8
private def input16 : Array (Array (Array ℕ)) := coarseMethodWords% 236 8
private def input17 : Array (Array (Array ℕ)) := coarseMethodWords% 244 8
private def input18 : Array (Array (Array ℕ)) := coarseMethodWords% 252 8
private def input19 : Array (Array (Array ℕ)) := coarseMethodWords% 260 8
private def input20 : Array (Array (Array ℕ)) := coarseMethodWords% 268 8
private def input21 : Array (Array (Array ℕ)) := coarseMethodWords% 276 8
private def input22 : Array (Array (Array ℕ)) := coarseMethodWords% 284 8
private def input23 : Array (Array (Array ℕ)) := coarseMethodWords% 292 8
private def input24 : Array (Array (Array ℕ)) := coarseMethodWords% 300 8
private def input25 : Array (Array (Array ℕ)) := coarseMethodWords% 308 8
private def input26 : Array (Array (Array ℕ)) := coarseMethodWords% 316 8
private def input27 : Array (Array (Array ℕ)) := coarseMethodWords% 324 8
private def input28 : Array (Array (Array ℕ)) := coarseMethodWords% 332 8
private def input29 : Array (Array (Array ℕ)) := coarseMethodWords% 340 8
private def input30 : Array (Array (Array ℕ)) := coarseMethodWords% 348 8
private def input31 : Array (Array (Array ℕ)) := coarseMethodWords% 356 8
private def input32 : Array (Array (Array ℕ)) := coarseMethodWords% 364 8
private def input33 : Array (Array (Array ℕ)) := coarseMethodWords% 372 8
private def input34 : Array (Array (Array ℕ)) := coarseMethodWords% 380 8
private def input35 : Array (Array (Array ℕ)) := coarseMethodWords% 388 8
private def input36 : Array (Array (Array ℕ)) := coarseMethodWords% 396 8
private def input37 : Array (Array (Array ℕ)) := coarseMethodWords% 404 8
private def input38 : Array (Array (Array ℕ)) := coarseMethodWords% 412 8
private def input39 : Array (Array (Array ℕ)) := coarseMethodWords% 420 8
private def input40 : Array (Array (Array ℕ)) := coarseMethodWords% 428 8
private def input41 : Array (Array (Array ℕ)) := coarseMethodWords% 436 8
private def input42 : Array (Array (Array ℕ)) := coarseMethodWords% 444 8
private def input43 : Array (Array (Array ℕ)) := coarseMethodWords% 452 8
private def input44 : Array (Array (Array ℕ)) := coarseMethodWords% 460 8
private def input45 : Array (Array (Array ℕ)) := coarseMethodWords% 468 8
private def input46 : Array (Array (Array ℕ)) := coarseMethodWords% 476 8
private def input47 : Array (Array (Array ℕ)) := coarseMethodWords% 484 8
private def input48 : Array (Array (Array ℕ)) := coarseMethodWords% 492 8
private def input49 : Array (Array (Array ℕ)) := coarseMethodWords% 500 8
private def methodWords : Array (Array (Array (Array ℕ))) :=
  #[input0, input1, input2, input3, input4, input5, input6, input7, input8, input9, input10, input11, input12, input13, input14, input15, input16, input17, input18, input19, input20, input21, input22, input23, input24, input25, input26, input27, input28, input29, input30, input31, input32, input33, input34, input35, input36, input37, input38, input39, input40, input41, input42, input43, input44, input45, input46, input47, input48, input49]

def skip (i : ℕ) : ℕ := min (lastBit (level i)+1) ((1074-1)/2+1-(i+22))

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
  let k := i-108
  let block := methodWords[k/8]?.getD #[]
  ⟨skip i, (block[k%8]?.getD #[]).map readMethod⟩

private def checkBlock (start count : ℕ) : Bool :=
  (List.range' start count).all fun i => decide ((methodRow i).check i (level i) 4296)

private theorem joinChecks {start left right : ℕ} (first : checkBlock start left = true)
    (second : checkBlock (start+left) right = true) : checkBlock start (left+right) = true := by
  unfold checkBlock at *
  rw [← List.range'_append_1, List.all_append, first, second]
  rfl

private theorem group0 : checkBlock 108 16 = true := by decide +kernel

private theorem through0 : checkBlock 108 16 = true := group0

private theorem group1 : checkBlock 124 16 = true := by decide +kernel

private theorem through1 : checkBlock 108 32 = true := joinChecks through0 group1

private theorem group2 : checkBlock 140 16 = true := by decide +kernel

private theorem through2 : checkBlock 108 48 = true := joinChecks through1 group2

private theorem group3 : checkBlock 156 16 = true := by decide +kernel

private theorem through3 : checkBlock 108 64 = true := joinChecks through2 group3

private theorem group4 : checkBlock 172 16 = true := by decide +kernel

private theorem through4 : checkBlock 108 80 = true := joinChecks through3 group4

private theorem group5 : checkBlock 188 16 = true := by decide +kernel

private theorem through5 : checkBlock 108 96 = true := joinChecks through4 group5

private theorem group6 : checkBlock 204 16 = true := by decide +kernel

private theorem through6 : checkBlock 108 112 = true := joinChecks through5 group6

private theorem group7 : checkBlock 220 16 = true := by decide +kernel

private theorem through7 : checkBlock 108 128 = true := joinChecks through6 group7

private theorem group8 : checkBlock 236 16 = true := by decide +kernel

private theorem through8 : checkBlock 108 144 = true := joinChecks through7 group8

private theorem group9 : checkBlock 252 16 = true := by decide +kernel

private theorem through9 : checkBlock 108 160 = true := joinChecks through8 group9

private theorem group10 : checkBlock 268 16 = true := by decide +kernel

private theorem through10 : checkBlock 108 176 = true := joinChecks through9 group10

private theorem group11 : checkBlock 284 16 = true := by decide +kernel

private theorem through11 : checkBlock 108 192 = true := joinChecks through10 group11

private theorem group12 : checkBlock 300 16 = true := by decide +kernel

private theorem through12 : checkBlock 108 208 = true := joinChecks through11 group12

private theorem group13 : checkBlock 316 16 = true := by decide +kernel

private theorem through13 : checkBlock 108 224 = true := joinChecks through12 group13

private theorem group14 : checkBlock 332 16 = true := by decide +kernel

private theorem through14 : checkBlock 108 240 = true := joinChecks through13 group14

private theorem group15 : checkBlock 348 16 = true := by decide +kernel

private theorem through15 : checkBlock 108 256 = true := joinChecks through14 group15

private theorem group16 : checkBlock 364 16 = true := by decide +kernel

private theorem through16 : checkBlock 108 272 = true := joinChecks through15 group16

private theorem group17 : checkBlock 380 16 = true := by decide +kernel

private theorem through17 : checkBlock 108 288 = true := joinChecks through16 group17

private theorem group18 : checkBlock 396 16 = true := by decide +kernel

private theorem through18 : checkBlock 108 304 = true := joinChecks through17 group18

private theorem group19 : checkBlock 412 16 = true := by decide +kernel

private theorem through19 : checkBlock 108 320 = true := joinChecks through18 group19

private theorem group20 : checkBlock 428 16 = true := by decide +kernel

private theorem through20 : checkBlock 108 336 = true := joinChecks through19 group20

private theorem group21 : checkBlock 444 16 = true := by decide +kernel

private theorem through21 : checkBlock 108 352 = true := joinChecks through20 group21

private theorem group22 : checkBlock 460 16 = true := by decide +kernel

private theorem through22 : checkBlock 108 368 = true := joinChecks through21 group22

private theorem group23 : checkBlock 476 16 = true := by decide +kernel

private theorem through23 : checkBlock 108 384 = true := joinChecks through22 group23

private theorem group24 : checkBlock 492 16 = true := by decide +kernel

private theorem through24 : checkBlock 108 400 = true := joinChecks through23 group24

theorem method_checked {i : ℕ} (hi : i∈Ico 108 508) :
    9 ≤ level i ∧ ∀ r∈Icc 0 (lastBit (level i)), ((methodRow i).method r).valid i r 4296 := by
  have inside : i∈List.range' 108 400 := List.mem_range'_1.mpr (mem_Ico.mp hi)
  exact Row.checked (of_decide_eq_true (List.all_eq_true.mp through24 i inside))

#print axioms method_checked

end OppermannP2.D9Terminal.H1074
