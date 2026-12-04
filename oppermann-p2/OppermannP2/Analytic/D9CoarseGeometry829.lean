import OppermannP2.Analytic.D9CoarseCheck
import OppermannP2.Analytic.D9CoarseLevels829

/-! Kernel verification of every rectangle method used at binary height 829. -/

namespace OppermannP2.D9Terminal.H829

open Finset BrunBudget D9CoarseProfile

set_option maxRecDepth 50000
set_option maxHeartbeats 0
set_option Elab.async false

open Lean Elab Term in
elab "coarseMethodWords% " start:num count:num : term => do
  let first := start.getNat
  let size := count.getNat
  let raw ← IO.FS.readFile "data/d9-coarse-829.methods.tsv"
  let mut groups : Array (Array (Array Nat)) := Array.replicate size #[]
  for line in raw.splitOn "\n" do
    if line.isEmpty then continue
    let some (i::words) := (line.splitOn " ").mapM String.toNat?
      | throwError m!"invalid rectangle word {line}"
    unless 84 ≤ i && i < 386 && words.length == 7 do
      throwError m!"invalid rectangle input at {i}"
    unless first ≤ i && i < first+size do continue
    let k := i-first
    groups := groups.modify k (·.push words.toArray)
  return toExpr groups

private def input0 : Array (Array (Array ℕ)) := coarseMethodWords% 84 8
private def input1 : Array (Array (Array ℕ)) := coarseMethodWords% 92 8
private def input2 : Array (Array (Array ℕ)) := coarseMethodWords% 100 8
private def input3 : Array (Array (Array ℕ)) := coarseMethodWords% 108 8
private def input4 : Array (Array (Array ℕ)) := coarseMethodWords% 116 8
private def input5 : Array (Array (Array ℕ)) := coarseMethodWords% 124 8
private def input6 : Array (Array (Array ℕ)) := coarseMethodWords% 132 8
private def input7 : Array (Array (Array ℕ)) := coarseMethodWords% 140 8
private def input8 : Array (Array (Array ℕ)) := coarseMethodWords% 148 8
private def input9 : Array (Array (Array ℕ)) := coarseMethodWords% 156 8
private def input10 : Array (Array (Array ℕ)) := coarseMethodWords% 164 8
private def input11 : Array (Array (Array ℕ)) := coarseMethodWords% 172 8
private def input12 : Array (Array (Array ℕ)) := coarseMethodWords% 180 8
private def input13 : Array (Array (Array ℕ)) := coarseMethodWords% 188 8
private def input14 : Array (Array (Array ℕ)) := coarseMethodWords% 196 8
private def input15 : Array (Array (Array ℕ)) := coarseMethodWords% 204 8
private def input16 : Array (Array (Array ℕ)) := coarseMethodWords% 212 8
private def input17 : Array (Array (Array ℕ)) := coarseMethodWords% 220 8
private def input18 : Array (Array (Array ℕ)) := coarseMethodWords% 228 8
private def input19 : Array (Array (Array ℕ)) := coarseMethodWords% 236 8
private def input20 : Array (Array (Array ℕ)) := coarseMethodWords% 244 8
private def input21 : Array (Array (Array ℕ)) := coarseMethodWords% 252 8
private def input22 : Array (Array (Array ℕ)) := coarseMethodWords% 260 8
private def input23 : Array (Array (Array ℕ)) := coarseMethodWords% 268 8
private def input24 : Array (Array (Array ℕ)) := coarseMethodWords% 276 8
private def input25 : Array (Array (Array ℕ)) := coarseMethodWords% 284 8
private def input26 : Array (Array (Array ℕ)) := coarseMethodWords% 292 8
private def input27 : Array (Array (Array ℕ)) := coarseMethodWords% 300 8
private def input28 : Array (Array (Array ℕ)) := coarseMethodWords% 308 8
private def input29 : Array (Array (Array ℕ)) := coarseMethodWords% 316 8
private def input30 : Array (Array (Array ℕ)) := coarseMethodWords% 324 8
private def input31 : Array (Array (Array ℕ)) := coarseMethodWords% 332 8
private def input32 : Array (Array (Array ℕ)) := coarseMethodWords% 340 8
private def input33 : Array (Array (Array ℕ)) := coarseMethodWords% 348 8
private def input34 : Array (Array (Array ℕ)) := coarseMethodWords% 356 8
private def input35 : Array (Array (Array ℕ)) := coarseMethodWords% 364 8
private def input36 : Array (Array (Array ℕ)) := coarseMethodWords% 372 8
private def input37 : Array (Array (Array ℕ)) := coarseMethodWords% 380 6
private def methodWords : Array (Array (Array (Array ℕ))) :=
  #[input0, input1, input2, input3, input4, input5, input6, input7, input8, input9, input10, input11, input12, input13, input14, input15, input16, input17, input18, input19, input20, input21, input22, input23, input24, input25, input26, input27, input28, input29, input30, input31, input32, input33, input34, input35, input36, input37]

def skip (i : ℕ) : ℕ := min (lastBit (level i)+1) ((829-1)/2+1-(i+22))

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
  let k := i-84
  let block := methodWords[k/8]?.getD #[]
  ⟨skip i, (block[k%8]?.getD #[]).map readMethod⟩

private def checkBlock (start count : ℕ) : Bool :=
  (List.range' start count).all fun i => decide ((methodRow i).check i (level i) 3316)

private theorem joinChecks {start left right : ℕ} (first : checkBlock start left = true)
    (second : checkBlock (start+left) right = true) : checkBlock start (left+right) = true := by
  unfold checkBlock at *
  rw [← List.range'_append_1, List.all_append, first, second]
  rfl

private theorem group0 : checkBlock 84 16 = true := by decide +kernel

private theorem through0 : checkBlock 84 16 = true := group0

private theorem group1 : checkBlock 100 16 = true := by decide +kernel

private theorem through1 : checkBlock 84 32 = true := joinChecks through0 group1

private theorem group2 : checkBlock 116 16 = true := by decide +kernel

private theorem through2 : checkBlock 84 48 = true := joinChecks through1 group2

private theorem group3 : checkBlock 132 16 = true := by decide +kernel

private theorem through3 : checkBlock 84 64 = true := joinChecks through2 group3

private theorem group4 : checkBlock 148 16 = true := by decide +kernel

private theorem through4 : checkBlock 84 80 = true := joinChecks through3 group4

private theorem group5 : checkBlock 164 16 = true := by decide +kernel

private theorem through5 : checkBlock 84 96 = true := joinChecks through4 group5

private theorem group6 : checkBlock 180 16 = true := by decide +kernel

private theorem through6 : checkBlock 84 112 = true := joinChecks through5 group6

private theorem group7 : checkBlock 196 16 = true := by decide +kernel

private theorem through7 : checkBlock 84 128 = true := joinChecks through6 group7

private theorem group8 : checkBlock 212 16 = true := by decide +kernel

private theorem through8 : checkBlock 84 144 = true := joinChecks through7 group8

private theorem group9 : checkBlock 228 16 = true := by decide +kernel

private theorem through9 : checkBlock 84 160 = true := joinChecks through8 group9

private theorem group10 : checkBlock 244 16 = true := by decide +kernel

private theorem through10 : checkBlock 84 176 = true := joinChecks through9 group10

private theorem group11 : checkBlock 260 16 = true := by decide +kernel

private theorem through11 : checkBlock 84 192 = true := joinChecks through10 group11

private theorem group12 : checkBlock 276 16 = true := by decide +kernel

private theorem through12 : checkBlock 84 208 = true := joinChecks through11 group12

private theorem group13 : checkBlock 292 16 = true := by decide +kernel

private theorem through13 : checkBlock 84 224 = true := joinChecks through12 group13

private theorem group14 : checkBlock 308 16 = true := by decide +kernel

private theorem through14 : checkBlock 84 240 = true := joinChecks through13 group14

private theorem group15 : checkBlock 324 16 = true := by decide +kernel

private theorem through15 : checkBlock 84 256 = true := joinChecks through14 group15

private theorem group16 : checkBlock 340 16 = true := by decide +kernel

private theorem through16 : checkBlock 84 272 = true := joinChecks through15 group16

private theorem group17 : checkBlock 356 16 = true := by decide +kernel

private theorem through17 : checkBlock 84 288 = true := joinChecks through16 group17

private theorem group18 : checkBlock 372 14 = true := by decide +kernel

private theorem through18 : checkBlock 84 302 = true := joinChecks through17 group18

theorem method_checked {i : ℕ} (hi : i∈Ico 84 386) :
    9 ≤ level i ∧ ∀ r∈Icc 0 (lastBit (level i)), ((methodRow i).method r).valid i r 3316 := by
  have inside : i∈List.range' 84 302 := List.mem_range'_1.mpr (mem_Ico.mp hi)
  exact Row.checked (of_decide_eq_true (List.all_eq_true.mp through18 i inside))

#print axioms method_checked

end OppermannP2.D9Terminal.H829
