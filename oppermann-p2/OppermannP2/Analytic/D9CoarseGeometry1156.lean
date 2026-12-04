import OppermannP2.Analytic.D9CoarseCheck
import OppermannP2.Analytic.D9CoarseLevels1156

/-! Kernel verification of every rectangle method used at binary height 1156. -/

namespace OppermannP2.D9Terminal.H1156

open Finset BrunBudget D9CoarseProfile

set_option maxRecDepth 50000
set_option maxHeartbeats 0
set_option Elab.async false

open Lean Elab Term in
elab "coarseMethodWords% " start:num count:num : term => do
  let first := start.getNat
  let size := count.getNat
  let raw ← IO.FS.readFile "data/d9-coarse-1156.methods.tsv"
  let mut groups : Array (Array (Array Nat)) := Array.replicate size #[]
  for line in raw.splitOn "\n" do
    if line.isEmpty then continue
    let some (i::words) := (line.splitOn " ").mapM String.toNat?
      | throwError m!"invalid rectangle word {line}"
    unless 116 ≤ i && i < 549 && words.length == 7 do
      throwError m!"invalid rectangle input at {i}"
    unless first ≤ i && i < first+size do continue
    let k := i-first
    groups := groups.modify k (·.push words.toArray)
  return toExpr groups

private def input0 : Array (Array (Array ℕ)) := coarseMethodWords% 116 8
private def input1 : Array (Array (Array ℕ)) := coarseMethodWords% 124 8
private def input2 : Array (Array (Array ℕ)) := coarseMethodWords% 132 8
private def input3 : Array (Array (Array ℕ)) := coarseMethodWords% 140 8
private def input4 : Array (Array (Array ℕ)) := coarseMethodWords% 148 8
private def input5 : Array (Array (Array ℕ)) := coarseMethodWords% 156 8
private def input6 : Array (Array (Array ℕ)) := coarseMethodWords% 164 8
private def input7 : Array (Array (Array ℕ)) := coarseMethodWords% 172 8
private def input8 : Array (Array (Array ℕ)) := coarseMethodWords% 180 8
private def input9 : Array (Array (Array ℕ)) := coarseMethodWords% 188 8
private def input10 : Array (Array (Array ℕ)) := coarseMethodWords% 196 8
private def input11 : Array (Array (Array ℕ)) := coarseMethodWords% 204 8
private def input12 : Array (Array (Array ℕ)) := coarseMethodWords% 212 8
private def input13 : Array (Array (Array ℕ)) := coarseMethodWords% 220 8
private def input14 : Array (Array (Array ℕ)) := coarseMethodWords% 228 8
private def input15 : Array (Array (Array ℕ)) := coarseMethodWords% 236 8
private def input16 : Array (Array (Array ℕ)) := coarseMethodWords% 244 8
private def input17 : Array (Array (Array ℕ)) := coarseMethodWords% 252 8
private def input18 : Array (Array (Array ℕ)) := coarseMethodWords% 260 8
private def input19 : Array (Array (Array ℕ)) := coarseMethodWords% 268 8
private def input20 : Array (Array (Array ℕ)) := coarseMethodWords% 276 8
private def input21 : Array (Array (Array ℕ)) := coarseMethodWords% 284 8
private def input22 : Array (Array (Array ℕ)) := coarseMethodWords% 292 8
private def input23 : Array (Array (Array ℕ)) := coarseMethodWords% 300 8
private def input24 : Array (Array (Array ℕ)) := coarseMethodWords% 308 8
private def input25 : Array (Array (Array ℕ)) := coarseMethodWords% 316 8
private def input26 : Array (Array (Array ℕ)) := coarseMethodWords% 324 8
private def input27 : Array (Array (Array ℕ)) := coarseMethodWords% 332 8
private def input28 : Array (Array (Array ℕ)) := coarseMethodWords% 340 8
private def input29 : Array (Array (Array ℕ)) := coarseMethodWords% 348 8
private def input30 : Array (Array (Array ℕ)) := coarseMethodWords% 356 8
private def input31 : Array (Array (Array ℕ)) := coarseMethodWords% 364 8
private def input32 : Array (Array (Array ℕ)) := coarseMethodWords% 372 8
private def input33 : Array (Array (Array ℕ)) := coarseMethodWords% 380 8
private def input34 : Array (Array (Array ℕ)) := coarseMethodWords% 388 8
private def input35 : Array (Array (Array ℕ)) := coarseMethodWords% 396 8
private def input36 : Array (Array (Array ℕ)) := coarseMethodWords% 404 8
private def input37 : Array (Array (Array ℕ)) := coarseMethodWords% 412 8
private def input38 : Array (Array (Array ℕ)) := coarseMethodWords% 420 8
private def input39 : Array (Array (Array ℕ)) := coarseMethodWords% 428 8
private def input40 : Array (Array (Array ℕ)) := coarseMethodWords% 436 8
private def input41 : Array (Array (Array ℕ)) := coarseMethodWords% 444 8
private def input42 : Array (Array (Array ℕ)) := coarseMethodWords% 452 8
private def input43 : Array (Array (Array ℕ)) := coarseMethodWords% 460 8
private def input44 : Array (Array (Array ℕ)) := coarseMethodWords% 468 8
private def input45 : Array (Array (Array ℕ)) := coarseMethodWords% 476 8
private def input46 : Array (Array (Array ℕ)) := coarseMethodWords% 484 8
private def input47 : Array (Array (Array ℕ)) := coarseMethodWords% 492 8
private def input48 : Array (Array (Array ℕ)) := coarseMethodWords% 500 8
private def input49 : Array (Array (Array ℕ)) := coarseMethodWords% 508 8
private def input50 : Array (Array (Array ℕ)) := coarseMethodWords% 516 8
private def input51 : Array (Array (Array ℕ)) := coarseMethodWords% 524 8
private def input52 : Array (Array (Array ℕ)) := coarseMethodWords% 532 8
private def input53 : Array (Array (Array ℕ)) := coarseMethodWords% 540 8
private def input54 : Array (Array (Array ℕ)) := coarseMethodWords% 548 1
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
  | 54 => input54
  | _ => #[]

def skip (i : ℕ) : ℕ := min (lastBit (level i)+1) ((1156-1)/2+1-(i+22))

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
  let k := i-116
  let block := methodWords (k/8)
  ⟨skip i, (block[k%8]?.getD #[]).map readMethod⟩

private def checkBlock (start count : ℕ) : Bool :=
  (List.range' start count).all fun i => decide ((methodRow i).check i (level i) 4624)

private theorem joinChecks {start left right : ℕ} (first : checkBlock start left = true)
    (second : checkBlock (start+left) right = true) : checkBlock start (left+right) = true := by
  unfold checkBlock at *
  rw [← List.range'_append_1, List.all_append, first, second]
  rfl

private theorem group0 : checkBlock 116 4 = true := by decide +kernel

private theorem through0 : checkBlock 116 4 = true := group0

private theorem group1 : checkBlock 120 4 = true := by decide +kernel

private theorem through1 : checkBlock 116 8 = true := joinChecks through0 group1

private theorem group2 : checkBlock 124 4 = true := by decide +kernel

private theorem through2 : checkBlock 116 12 = true := joinChecks through1 group2

private theorem group3 : checkBlock 128 4 = true := by decide +kernel

private theorem through3 : checkBlock 116 16 = true := joinChecks through2 group3

private theorem group4 : checkBlock 132 4 = true := by decide +kernel

private theorem through4 : checkBlock 116 20 = true := joinChecks through3 group4

private theorem group5 : checkBlock 136 4 = true := by decide +kernel

private theorem through5 : checkBlock 116 24 = true := joinChecks through4 group5

private theorem group6 : checkBlock 140 4 = true := by decide +kernel

private theorem through6 : checkBlock 116 28 = true := joinChecks through5 group6

private theorem group7 : checkBlock 144 4 = true := by decide +kernel

private theorem through7 : checkBlock 116 32 = true := joinChecks through6 group7

private theorem group8 : checkBlock 148 4 = true := by decide +kernel

private theorem through8 : checkBlock 116 36 = true := joinChecks through7 group8

private theorem group9 : checkBlock 152 4 = true := by decide +kernel

private theorem through9 : checkBlock 116 40 = true := joinChecks through8 group9

private theorem group10 : checkBlock 156 4 = true := by decide +kernel

private theorem through10 : checkBlock 116 44 = true := joinChecks through9 group10

private theorem group11 : checkBlock 160 4 = true := by decide +kernel

private theorem through11 : checkBlock 116 48 = true := joinChecks through10 group11

private theorem group12 : checkBlock 164 4 = true := by decide +kernel

private theorem through12 : checkBlock 116 52 = true := joinChecks through11 group12

private theorem group13 : checkBlock 168 4 = true := by decide +kernel

private theorem through13 : checkBlock 116 56 = true := joinChecks through12 group13

private theorem group14 : checkBlock 172 4 = true := by decide +kernel

private theorem through14 : checkBlock 116 60 = true := joinChecks through13 group14

private theorem group15 : checkBlock 176 4 = true := by decide +kernel

private theorem through15 : checkBlock 116 64 = true := joinChecks through14 group15

private theorem group16 : checkBlock 180 4 = true := by decide +kernel

private theorem through16 : checkBlock 116 68 = true := joinChecks through15 group16

private theorem group17 : checkBlock 184 4 = true := by decide +kernel

private theorem through17 : checkBlock 116 72 = true := joinChecks through16 group17

private theorem group18 : checkBlock 188 4 = true := by decide +kernel

private theorem through18 : checkBlock 116 76 = true := joinChecks through17 group18

private theorem group19 : checkBlock 192 4 = true := by decide +kernel

private theorem through19 : checkBlock 116 80 = true := joinChecks through18 group19

private theorem group20 : checkBlock 196 4 = true := by decide +kernel

private theorem through20 : checkBlock 116 84 = true := joinChecks through19 group20

private theorem group21 : checkBlock 200 4 = true := by decide +kernel

private theorem through21 : checkBlock 116 88 = true := joinChecks through20 group21

private theorem group22 : checkBlock 204 4 = true := by decide +kernel

private theorem through22 : checkBlock 116 92 = true := joinChecks through21 group22

private theorem group23 : checkBlock 208 4 = true := by decide +kernel

private theorem through23 : checkBlock 116 96 = true := joinChecks through22 group23

private theorem group24 : checkBlock 212 4 = true := by decide +kernel

private theorem through24 : checkBlock 116 100 = true := joinChecks through23 group24

private theorem group25 : checkBlock 216 4 = true := by decide +kernel

private theorem through25 : checkBlock 116 104 = true := joinChecks through24 group25

private theorem group26 : checkBlock 220 4 = true := by decide +kernel

private theorem through26 : checkBlock 116 108 = true := joinChecks through25 group26

private theorem group27 : checkBlock 224 4 = true := by decide +kernel

private theorem through27 : checkBlock 116 112 = true := joinChecks through26 group27

private theorem group28 : checkBlock 228 4 = true := by decide +kernel

private theorem through28 : checkBlock 116 116 = true := joinChecks through27 group28

private theorem group29 : checkBlock 232 4 = true := by decide +kernel

private theorem through29 : checkBlock 116 120 = true := joinChecks through28 group29

private theorem group30 : checkBlock 236 4 = true := by decide +kernel

private theorem through30 : checkBlock 116 124 = true := joinChecks through29 group30

private theorem group31 : checkBlock 240 4 = true := by decide +kernel

private theorem through31 : checkBlock 116 128 = true := joinChecks through30 group31

private theorem group32 : checkBlock 244 4 = true := by decide +kernel

private theorem through32 : checkBlock 116 132 = true := joinChecks through31 group32

private theorem group33 : checkBlock 248 4 = true := by decide +kernel

private theorem through33 : checkBlock 116 136 = true := joinChecks through32 group33

private theorem group34 : checkBlock 252 4 = true := by decide +kernel

private theorem through34 : checkBlock 116 140 = true := joinChecks through33 group34

private theorem group35 : checkBlock 256 4 = true := by decide +kernel

private theorem through35 : checkBlock 116 144 = true := joinChecks through34 group35

private theorem group36 : checkBlock 260 4 = true := by decide +kernel

private theorem through36 : checkBlock 116 148 = true := joinChecks through35 group36

private theorem group37 : checkBlock 264 4 = true := by decide +kernel

private theorem through37 : checkBlock 116 152 = true := joinChecks through36 group37

private theorem group38 : checkBlock 268 4 = true := by decide +kernel

private theorem through38 : checkBlock 116 156 = true := joinChecks through37 group38

private theorem group39 : checkBlock 272 4 = true := by decide +kernel

private theorem through39 : checkBlock 116 160 = true := joinChecks through38 group39

private theorem group40 : checkBlock 276 4 = true := by decide +kernel

private theorem through40 : checkBlock 116 164 = true := joinChecks through39 group40

private theorem group41 : checkBlock 280 4 = true := by decide +kernel

private theorem through41 : checkBlock 116 168 = true := joinChecks through40 group41

private theorem group42 : checkBlock 284 4 = true := by decide +kernel

private theorem through42 : checkBlock 116 172 = true := joinChecks through41 group42

private theorem group43 : checkBlock 288 4 = true := by decide +kernel

private theorem through43 : checkBlock 116 176 = true := joinChecks through42 group43

private theorem group44 : checkBlock 292 4 = true := by decide +kernel

private theorem through44 : checkBlock 116 180 = true := joinChecks through43 group44

private theorem group45 : checkBlock 296 4 = true := by decide +kernel

private theorem through45 : checkBlock 116 184 = true := joinChecks through44 group45

private theorem group46 : checkBlock 300 4 = true := by decide +kernel

private theorem through46 : checkBlock 116 188 = true := joinChecks through45 group46

private theorem group47 : checkBlock 304 4 = true := by decide +kernel

private theorem through47 : checkBlock 116 192 = true := joinChecks through46 group47

private theorem group48 : checkBlock 308 4 = true := by decide +kernel

private theorem through48 : checkBlock 116 196 = true := joinChecks through47 group48

private theorem group49 : checkBlock 312 4 = true := by decide +kernel

private theorem through49 : checkBlock 116 200 = true := joinChecks through48 group49

private theorem group50 : checkBlock 316 4 = true := by decide +kernel

private theorem through50 : checkBlock 116 204 = true := joinChecks through49 group50

private theorem group51 : checkBlock 320 4 = true := by decide +kernel

private theorem through51 : checkBlock 116 208 = true := joinChecks through50 group51

private theorem group52 : checkBlock 324 4 = true := by decide +kernel

private theorem through52 : checkBlock 116 212 = true := joinChecks through51 group52

private theorem group53 : checkBlock 328 4 = true := by decide +kernel

private theorem through53 : checkBlock 116 216 = true := joinChecks through52 group53

private theorem group54 : checkBlock 332 4 = true := by decide +kernel

private theorem through54 : checkBlock 116 220 = true := joinChecks through53 group54

private theorem group55 : checkBlock 336 4 = true := by decide +kernel

private theorem through55 : checkBlock 116 224 = true := joinChecks through54 group55

private theorem group56 : checkBlock 340 4 = true := by decide +kernel

private theorem through56 : checkBlock 116 228 = true := joinChecks through55 group56

private theorem group57 : checkBlock 344 4 = true := by decide +kernel

private theorem through57 : checkBlock 116 232 = true := joinChecks through56 group57

private theorem group58 : checkBlock 348 4 = true := by decide +kernel

private theorem through58 : checkBlock 116 236 = true := joinChecks through57 group58

private theorem group59 : checkBlock 352 4 = true := by decide +kernel

private theorem through59 : checkBlock 116 240 = true := joinChecks through58 group59

private theorem group60 : checkBlock 356 4 = true := by decide +kernel

private theorem through60 : checkBlock 116 244 = true := joinChecks through59 group60

private theorem group61 : checkBlock 360 4 = true := by decide +kernel

private theorem through61 : checkBlock 116 248 = true := joinChecks through60 group61

private theorem group62 : checkBlock 364 4 = true := by decide +kernel

private theorem through62 : checkBlock 116 252 = true := joinChecks through61 group62

private theorem group63 : checkBlock 368 4 = true := by decide +kernel

private theorem through63 : checkBlock 116 256 = true := joinChecks through62 group63

private theorem group64 : checkBlock 372 4 = true := by decide +kernel

private theorem through64 : checkBlock 116 260 = true := joinChecks through63 group64

private theorem group65 : checkBlock 376 4 = true := by decide +kernel

private theorem through65 : checkBlock 116 264 = true := joinChecks through64 group65

private theorem group66 : checkBlock 380 4 = true := by decide +kernel

private theorem through66 : checkBlock 116 268 = true := joinChecks through65 group66

private theorem group67 : checkBlock 384 4 = true := by decide +kernel

private theorem through67 : checkBlock 116 272 = true := joinChecks through66 group67

private theorem group68 : checkBlock 388 4 = true := by decide +kernel

private theorem through68 : checkBlock 116 276 = true := joinChecks through67 group68

private theorem group69 : checkBlock 392 4 = true := by decide +kernel

private theorem through69 : checkBlock 116 280 = true := joinChecks through68 group69

private theorem group70 : checkBlock 396 4 = true := by decide +kernel

private theorem through70 : checkBlock 116 284 = true := joinChecks through69 group70

private theorem group71 : checkBlock 400 4 = true := by decide +kernel

private theorem through71 : checkBlock 116 288 = true := joinChecks through70 group71

private theorem group72 : checkBlock 404 4 = true := by decide +kernel

private theorem through72 : checkBlock 116 292 = true := joinChecks through71 group72

private theorem group73 : checkBlock 408 4 = true := by decide +kernel

private theorem through73 : checkBlock 116 296 = true := joinChecks through72 group73

private theorem group74 : checkBlock 412 4 = true := by decide +kernel

private theorem through74 : checkBlock 116 300 = true := joinChecks through73 group74

private theorem group75 : checkBlock 416 4 = true := by decide +kernel

private theorem through75 : checkBlock 116 304 = true := joinChecks through74 group75

private theorem group76 : checkBlock 420 4 = true := by decide +kernel

private theorem through76 : checkBlock 116 308 = true := joinChecks through75 group76

private theorem group77 : checkBlock 424 4 = true := by decide +kernel

private theorem through77 : checkBlock 116 312 = true := joinChecks through76 group77

private theorem group78 : checkBlock 428 4 = true := by decide +kernel

private theorem through78 : checkBlock 116 316 = true := joinChecks through77 group78

private theorem group79 : checkBlock 432 4 = true := by decide +kernel

private theorem through79 : checkBlock 116 320 = true := joinChecks through78 group79

private theorem group80 : checkBlock 436 4 = true := by decide +kernel

private theorem through80 : checkBlock 116 324 = true := joinChecks through79 group80

private theorem group81 : checkBlock 440 4 = true := by decide +kernel

private theorem through81 : checkBlock 116 328 = true := joinChecks through80 group81

private theorem group82 : checkBlock 444 4 = true := by decide +kernel

private theorem through82 : checkBlock 116 332 = true := joinChecks through81 group82

private theorem group83 : checkBlock 448 4 = true := by decide +kernel

private theorem through83 : checkBlock 116 336 = true := joinChecks through82 group83

private theorem group84 : checkBlock 452 4 = true := by decide +kernel

private theorem through84 : checkBlock 116 340 = true := joinChecks through83 group84

private theorem group85 : checkBlock 456 4 = true := by decide +kernel

private theorem through85 : checkBlock 116 344 = true := joinChecks through84 group85

private theorem group86 : checkBlock 460 4 = true := by decide +kernel

private theorem through86 : checkBlock 116 348 = true := joinChecks through85 group86

private theorem group87 : checkBlock 464 4 = true := by decide +kernel

private theorem through87 : checkBlock 116 352 = true := joinChecks through86 group87

private theorem group88 : checkBlock 468 4 = true := by decide +kernel

private theorem through88 : checkBlock 116 356 = true := joinChecks through87 group88

private theorem group89 : checkBlock 472 4 = true := by decide +kernel

private theorem through89 : checkBlock 116 360 = true := joinChecks through88 group89

private theorem group90 : checkBlock 476 4 = true := by decide +kernel

private theorem through90 : checkBlock 116 364 = true := joinChecks through89 group90

private theorem group91 : checkBlock 480 4 = true := by decide +kernel

private theorem through91 : checkBlock 116 368 = true := joinChecks through90 group91

private theorem group92 : checkBlock 484 4 = true := by decide +kernel

private theorem through92 : checkBlock 116 372 = true := joinChecks through91 group92

private theorem group93 : checkBlock 488 4 = true := by decide +kernel

private theorem through93 : checkBlock 116 376 = true := joinChecks through92 group93

private theorem group94 : checkBlock 492 4 = true := by decide +kernel

private theorem through94 : checkBlock 116 380 = true := joinChecks through93 group94

private theorem group95 : checkBlock 496 4 = true := by decide +kernel

private theorem through95 : checkBlock 116 384 = true := joinChecks through94 group95

private theorem group96 : checkBlock 500 4 = true := by decide +kernel

private theorem through96 : checkBlock 116 388 = true := joinChecks through95 group96

private theorem group97 : checkBlock 504 4 = true := by decide +kernel

private theorem through97 : checkBlock 116 392 = true := joinChecks through96 group97

private theorem group98 : checkBlock 508 4 = true := by decide +kernel

private theorem through98 : checkBlock 116 396 = true := joinChecks through97 group98

private theorem group99 : checkBlock 512 4 = true := by decide +kernel

private theorem through99 : checkBlock 116 400 = true := joinChecks through98 group99

private theorem group100 : checkBlock 516 4 = true := by decide +kernel

private theorem through100 : checkBlock 116 404 = true := joinChecks through99 group100

private theorem group101 : checkBlock 520 4 = true := by decide +kernel

private theorem through101 : checkBlock 116 408 = true := joinChecks through100 group101

private theorem group102 : checkBlock 524 4 = true := by decide +kernel

private theorem through102 : checkBlock 116 412 = true := joinChecks through101 group102

private theorem group103 : checkBlock 528 4 = true := by decide +kernel

private theorem through103 : checkBlock 116 416 = true := joinChecks through102 group103

private theorem group104 : checkBlock 532 4 = true := by decide +kernel

private theorem through104 : checkBlock 116 420 = true := joinChecks through103 group104

private theorem group105 : checkBlock 536 4 = true := by decide +kernel

private theorem through105 : checkBlock 116 424 = true := joinChecks through104 group105

private theorem group106 : checkBlock 540 4 = true := by decide +kernel

private theorem through106 : checkBlock 116 428 = true := joinChecks through105 group106

private theorem group107 : checkBlock 544 4 = true := by decide +kernel

private theorem through107 : checkBlock 116 432 = true := joinChecks through106 group107

private theorem group108 : checkBlock 548 1 = true := by decide +kernel

private theorem through108 : checkBlock 116 433 = true := joinChecks through107 group108

theorem method_checked {i : ℕ} (hi : i∈Ico 116 549) :
    9 ≤ level i ∧ ∀ r∈Icc 0 (lastBit (level i)), ((methodRow i).method r).valid i r 4624 := by
  have inside : i∈List.range' 116 433 := List.mem_range'_1.mpr (mem_Ico.mp hi)
  exact Row.checked (of_decide_eq_true (List.all_eq_true.mp through108 i inside))

#print axioms method_checked

end OppermannP2.D9Terminal.H1156
