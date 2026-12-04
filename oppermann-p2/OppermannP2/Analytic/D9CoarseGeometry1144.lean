import OppermannP2.Analytic.D9CoarseEarlyPrefix
import OppermannP2.Analytic.BrunPowerRegistry1119Through1156
import OppermannP2.Analytic.D9CoarseLevels1144

/-! Kernel verification of every rectangle method used at binary height 1144. -/

namespace OppermannP2.D9Terminal.H1144

open Finset BrunBudget D9CoarseProfile

set_option maxRecDepth 50000
set_option maxHeartbeats 0
set_option Elab.async false



private def input0 : Array (Array (Array ℕ)) := coarseShapeWords% "data/d9-coarse-1144.methods.bin" 0 8
private def input1 : Array (Array (Array ℕ)) := coarseShapeWords% "data/d9-coarse-1144.methods.bin" 8 8
private def input2 : Array (Array (Array ℕ)) := coarseShapeWords% "data/d9-coarse-1144.methods.bin" 16 8
private def input3 : Array (Array (Array ℕ)) := coarseShapeWords% "data/d9-coarse-1144.methods.bin" 24 8
private def input4 : Array (Array (Array ℕ)) := coarseShapeWords% "data/d9-coarse-1144.methods.bin" 32 8
private def input5 : Array (Array (Array ℕ)) := coarseShapeWords% "data/d9-coarse-1144.methods.bin" 40 8
private def input6 : Array (Array (Array ℕ)) := coarseShapeWords% "data/d9-coarse-1144.methods.bin" 48 8
private def input7 : Array (Array (Array ℕ)) := coarseShapeWords% "data/d9-coarse-1144.methods.bin" 56 8
private def input8 : Array (Array (Array ℕ)) := coarseShapeWords% "data/d9-coarse-1144.methods.bin" 64 8
private def input9 : Array (Array (Array ℕ)) := coarseShapeWords% "data/d9-coarse-1144.methods.bin" 72 8
private def input10 : Array (Array (Array ℕ)) := coarseShapeWords% "data/d9-coarse-1144.methods.bin" 80 8
private def input11 : Array (Array (Array ℕ)) := coarseShapeWords% "data/d9-coarse-1144.methods.bin" 88 8
private def input12 : Array (Array (Array ℕ)) := coarseShapeWords% "data/d9-coarse-1144.methods.bin" 96 8
private def input13 : Array (Array (Array ℕ)) := coarseShapeWords% "data/d9-coarse-1144.methods.bin" 104 8
private def input14 : Array (Array (Array ℕ)) := coarseShapeWords% "data/d9-coarse-1144.methods.bin" 112 8
private def input15 : Array (Array (Array ℕ)) := coarseShapeWords% "data/d9-coarse-1144.methods.bin" 120 8
private def input16 : Array (Array (Array ℕ)) := coarseShapeWords% "data/d9-coarse-1144.methods.bin" 128 8
private def input17 : Array (Array (Array ℕ)) := coarseShapeWords% "data/d9-coarse-1144.methods.bin" 136 8
private def input18 : Array (Array (Array ℕ)) := coarseShapeWords% "data/d9-coarse-1144.methods.bin" 144 8
private def input19 : Array (Array (Array ℕ)) := coarseShapeWords% "data/d9-coarse-1144.methods.bin" 152 8
private def input20 : Array (Array (Array ℕ)) := coarseShapeWords% "data/d9-coarse-1144.methods.bin" 160 8
private def input21 : Array (Array (Array ℕ)) := coarseShapeWords% "data/d9-coarse-1144.methods.bin" 168 8
private def input22 : Array (Array (Array ℕ)) := coarseShapeWords% "data/d9-coarse-1144.methods.bin" 176 8
private def input23 : Array (Array (Array ℕ)) := coarseShapeWords% "data/d9-coarse-1144.methods.bin" 184 8
private def input24 : Array (Array (Array ℕ)) := coarseShapeWords% "data/d9-coarse-1144.methods.bin" 192 8
private def input25 : Array (Array (Array ℕ)) := coarseShapeWords% "data/d9-coarse-1144.methods.bin" 200 8
private def input26 : Array (Array (Array ℕ)) := coarseShapeWords% "data/d9-coarse-1144.methods.bin" 208 8
private def input27 : Array (Array (Array ℕ)) := coarseShapeWords% "data/d9-coarse-1144.methods.bin" 216 8
private def input28 : Array (Array (Array ℕ)) := coarseShapeWords% "data/d9-coarse-1144.methods.bin" 224 8
private def input29 : Array (Array (Array ℕ)) := coarseShapeWords% "data/d9-coarse-1144.methods.bin" 232 8
private def input30 : Array (Array (Array ℕ)) := coarseShapeWords% "data/d9-coarse-1144.methods.bin" 240 8
private def input31 : Array (Array (Array ℕ)) := coarseShapeWords% "data/d9-coarse-1144.methods.bin" 248 8
private def input32 : Array (Array (Array ℕ)) := coarseShapeWords% "data/d9-coarse-1144.methods.bin" 256 8
private def input33 : Array (Array (Array ℕ)) := coarseShapeWords% "data/d9-coarse-1144.methods.bin" 264 8
private def input34 : Array (Array (Array ℕ)) := coarseShapeWords% "data/d9-coarse-1144.methods.bin" 272 8
private def input35 : Array (Array (Array ℕ)) := coarseShapeWords% "data/d9-coarse-1144.methods.bin" 280 8
private def input36 : Array (Array (Array ℕ)) := coarseShapeWords% "data/d9-coarse-1144.methods.bin" 288 8
private def input37 : Array (Array (Array ℕ)) := coarseShapeWords% "data/d9-coarse-1144.methods.bin" 296 8
private def input38 : Array (Array (Array ℕ)) := coarseShapeWords% "data/d9-coarse-1144.methods.bin" 304 8
private def input39 : Array (Array (Array ℕ)) := coarseShapeWords% "data/d9-coarse-1144.methods.bin" 312 8
private def input40 : Array (Array (Array ℕ)) := coarseShapeWords% "data/d9-coarse-1144.methods.bin" 320 8
private def input41 : Array (Array (Array ℕ)) := coarseShapeWords% "data/d9-coarse-1144.methods.bin" 328 8
private def input42 : Array (Array (Array ℕ)) := coarseShapeWords% "data/d9-coarse-1144.methods.bin" 336 8
private def input43 : Array (Array (Array ℕ)) := coarseShapeWords% "data/d9-coarse-1144.methods.bin" 344 8
private def input44 : Array (Array (Array ℕ)) := coarseShapeWords% "data/d9-coarse-1144.methods.bin" 352 8
private def input45 : Array (Array (Array ℕ)) := coarseShapeWords% "data/d9-coarse-1144.methods.bin" 360 8
private def input46 : Array (Array (Array ℕ)) := coarseShapeWords% "data/d9-coarse-1144.methods.bin" 368 8
private def input47 : Array (Array (Array ℕ)) := coarseShapeWords% "data/d9-coarse-1144.methods.bin" 376 8
private def input48 : Array (Array (Array ℕ)) := coarseShapeWords% "data/d9-coarse-1144.methods.bin" 384 8
private def input49 : Array (Array (Array ℕ)) := coarseShapeWords% "data/d9-coarse-1144.methods.bin" 392 8
private def input50 : Array (Array (Array ℕ)) := coarseShapeWords% "data/d9-coarse-1144.methods.bin" 400 8
private def input51 : Array (Array (Array ℕ)) := coarseShapeWords% "data/d9-coarse-1144.methods.bin" 408 8
private def input52 : Array (Array (Array ℕ)) := coarseShapeWords% "data/d9-coarse-1144.methods.bin" 416 8
private def input53 : Array (Array (Array ℕ)) := coarseShapeWords% "data/d9-coarse-1144.methods.bin" 424 4
private def methodWords : ℕ → Array (Array (Array ℕ))
  | 0 => input0
  | 1 => input1
  | 2 => input2
  | 3 => input3
  | 4 => input4
  | 5 => input5
  | 6 => input6
  | 7 => input7
  | 8 => input8
  | 9 => input9
  | 10 => input10
  | 11 => input11
  | 12 => input12
  | 13 => input13
  | 14 => input14
  | 15 => input15
  | 16 => input16
  | 17 => input17
  | 18 => input18
  | 19 => input19
  | 20 => input20
  | 21 => input21
  | 22 => input22
  | 23 => input23
  | 24 => input24
  | 25 => input25
  | 26 => input26
  | 27 => input27
  | 28 => input28
  | 29 => input29
  | 30 => input30
  | 31 => input31
  | 32 => input32
  | 33 => input33
  | 34 => input34
  | 35 => input35
  | 36 => input36
  | 37 => input37
  | 38 => input38
  | 39 => input39
  | 40 => input40
  | 41 => input41
  | 42 => input42
  | 43 => input43
  | 44 => input44
  | 45 => input45
  | 46 => input46
  | 47 => input47
  | 48 => input48
  | 49 => input49
  | 50 => input50
  | 51 => input51
  | 52 => input52
  | 53 => input53
  | _ => #[]

def skip (i : ℕ) : ℕ := min (lastBit (level i)+1) ((1143-1)/2+1-(i+22))

def readMethod (words : Array ℕ) : Method :=
  let w (j : ℕ) := words[j]?.getD 0
  let powers : Powers := ⟨w 2, w 3, w 4, w 5⟩
  match w 0 with
  | 0 => .direct (w 1) (w 2)
  | 1 => .d6 false powers
  | 2 => .d6 true powers
  | 3 => .ordinary (w 1) powers
  | _ => .prime (w 1) powers (w 6)

private def rowWords (i : ℕ) : Array (Array ℕ) :=
  let k := i-115
  (methodWords (k/8))[k%8]?.getD #[]

def methodAt (i r : ℕ) : Method :=
  constructedMethod Registry1119Through1156.entries Registry1119Through1156.lookup readMethod (rowWords i) (skip i) i r 4572

theorem methodAt_early {i r : ℕ} (inside : r < skip i) : methodAt i r=.early :=
  constructedMethod_early inside (min_le_right _ _)

theorem skip_fits (i : ℕ) : skip i ≤ lastBit (level i)+1 := min_le_left _ _

private def checkBlock (start count : ℕ) : Bool :=
  (List.range' start count).all fun i => decide (9 ≤ level i)

private theorem joinChecks {start left right : ℕ} (first : checkBlock start left = true)
    (second : checkBlock (start+left) right = true) : checkBlock start (left+right) = true := by
  unfold checkBlock at *
  rw [← List.range'_append_1, List.all_append, first, second]
  rfl

private theorem group0 : checkBlock 115 64 = true := by decide +kernel

private theorem through0 : checkBlock 115 64 = true := group0

private theorem group1 : checkBlock 179 64 = true := by decide +kernel

private theorem through1 : checkBlock 115 128 = true := joinChecks through0 group1

private theorem group2 : checkBlock 243 64 = true := by decide +kernel

private theorem through2 : checkBlock 115 192 = true := joinChecks through1 group2

private theorem group3 : checkBlock 307 64 = true := by decide +kernel

private theorem through3 : checkBlock 115 256 = true := joinChecks through2 group3

private theorem group4 : checkBlock 371 64 = true := by decide +kernel

private theorem through4 : checkBlock 115 320 = true := joinChecks through3 group4

private theorem group5 : checkBlock 435 64 = true := by decide +kernel

private theorem through5 : checkBlock 115 384 = true := joinChecks through4 group5

private theorem group6 : checkBlock 499 44 = true := by decide +kernel

private theorem through6 : checkBlock 115 428 = true := joinChecks through5 group6

theorem method_checked {i : ℕ} (hi : i∈Ico 115 543) :
    9 ≤ level i ∧ ∀ r∈Icc 0 (lastBit (level i)), (methodAt i r).valid i r 4572 := by
  have inside : i∈List.range' 115 428 := List.mem_range'_1.mpr (mem_Ico.mp hi)
  exact ⟨of_decide_eq_true (List.all_eq_true.mp through6 i inside),
    fun r _ => constructedMethod_valid Registry1119Through1156.checked Registry1119Through1156.lookup _ _ _ i r _⟩

#print axioms method_checked

end OppermannP2.D9Terminal.H1144
