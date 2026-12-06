import OppermannP2.Analytic.D9H1144TerminalGeometry
import OppermannP2.Analytic.D9TerminalMomentChecker

namespace OppermannP2.D9Terminal.H1144

open Finset Real BrunBudget D9CoarseProfile D9TerminalMomentChecker
open LegendreP2.DyadicPrimeMass (Theta4)
open D9TerminalFirst (primeDensityWord)
open private densityByGroup from OppermannP2.Analytic.D9H1144TerminalProfile

set_option Elab.async false
set_option maxHeartbeats 0
set_option maxRecDepth 50000
set_option exponentiation.threshold 18000

private def bankWords : Array (Array ℕ) := #[#[45233385339129,11486937333202,3876296288790,1735725482137,973441137155,639069179018,466894810194,367339028385,304760704047,151153512811],
  #[27008839233105,6656142852355,2200585465756,976116690571,545780250489,357964157650,261335090528,205426358797,170252101530,47911589539],
  #[13642106589707,3363424489515,1112348443816,493462054084,275890539708,180913599160,132039489789,103754994273,85955772040,12246529558],
  #[9206555270349,2270654993630,751196420981,333305361652,186355991652,122199586024,89183336805,70074926371,58049072746,5586939086],
  #[6939587854436,1711232542563,566029652753,251127397149,140408506087,92072684601,67198415064,52802420203,43742572266,3171513748],
  #[5541633235200,1366409320215,451951829439,200512661573,112111993324,73522339628,53665363088,42174137762,34942871728,2021853634],
  #[3651225003445,900458052810,297889576787,132181338489,73914122207,48475787277,35384630500,27807964081,23039583891,878423310],
  #[2069683415703,510394333963,168856188959,74940916632,41919753759,27503483044,20084416829,15790456057,13088008398,282158397]]

private def momentsAt (g : ℕ) : TerminalMoments :=
  let xs := bankWords[g]?.getD #[]
  ⟨densityByGroup[g]?.getD #[], xs.extract 0 9, xs[9]?.getD 0⟩

private theorem moments_checked (g : Fin 8) : (momentsAt g.val).checked 13 = true := by
  fin_cases g <;> decide +kernel

private theorem density_eq (i : ℕ) :
    terminalDensity i = value ∘ (momentsAt (terminalGroup i)).densityAt := rfl

private inductive Quote where
  | ordinaryD6 (r : D6Receipt)
  | primeD6 (r : D6Receipt)
  | ordinaryD7 (r : OrdinaryD7Receipt)
  | primeD7 (r : PrimeD7Receipt)

private def decodeQuote (words : Array ℕ) : Quote :=
  let w i := words[i]?.getD 0
  match w 0 with
  | 1 => .ordinaryD6 ⟨w 3,w 4,w 5,w 9⟩
  | 2 => .primeD6 ⟨w 3,w 4,w 5,w 9⟩
  | 3 => .ordinaryD7 ⟨w 1,w 2,w 3,w 4,w 5,w 7,w 8,w 9⟩
  | _ => .primeD7 ⟨w 1,w 2,w 3,w 4,w 5,w 6,w 7,w 8,w 9⟩

open Lean Elab Term in
elab "terminalMomentRows% " path:str first:num count:num : term => do
  let start := first.getNat
  let size := count.getNat
  let mut rows : Array (Array Nat) := Array.replicate size #[]
  for line in (← IO.FS.readFile path.getString).splitOn "\n" do
    if line.isEmpty then continue
    let fields ← (line.splitOn " ").mapM fun word =>
      match word.toNat? with
      | some n => pure n
      | none => throwError "invalid terminal moment word"
    let some bit := fields[0]? | throwError "missing terminal moment bit"
    if start ≤ bit && bit < start+size then
      let words := (fields.drop 1).toArray
      let index := bit-start
      unless words.size = 10 && rows[index]!.isEmpty do
        throwError "wrong terminal moment receipt for bit {bit}"
      rows := rows.set! index words
  unless rows.all (fun words => words.size = 10) do
    throwError "missing terminal moment receipts in the requested range"
  return toExpr rows

private def quoteWords0 : Array (Array ℕ) :=
  terminalMomentRows% "data/d9-coarse-1144.terminal-moments.tsv" 115 16
private def quoteWords1 : Array (Array ℕ) :=
  terminalMomentRows% "data/d9-coarse-1144.terminal-moments.tsv" 131 16
private def quoteWords2 : Array (Array ℕ) :=
  terminalMomentRows% "data/d9-coarse-1144.terminal-moments.tsv" 147 16
private def quoteWords3 : Array (Array ℕ) :=
  terminalMomentRows% "data/d9-coarse-1144.terminal-moments.tsv" 163 16
private def quoteWords4 : Array (Array ℕ) :=
  terminalMomentRows% "data/d9-coarse-1144.terminal-moments.tsv" 179 16
private def quoteWords5 : Array (Array ℕ) :=
  terminalMomentRows% "data/d9-coarse-1144.terminal-moments.tsv" 195 16
private def quoteWords6 : Array (Array ℕ) :=
  terminalMomentRows% "data/d9-coarse-1144.terminal-moments.tsv" 211 16
private def quoteWords7 : Array (Array ℕ) :=
  terminalMomentRows% "data/d9-coarse-1144.terminal-moments.tsv" 227 16
private def quoteWords8 : Array (Array ℕ) :=
  terminalMomentRows% "data/d9-coarse-1144.terminal-moments.tsv" 243 16
private def quoteWords9 : Array (Array ℕ) :=
  terminalMomentRows% "data/d9-coarse-1144.terminal-moments.tsv" 259 16
private def quoteWords10 : Array (Array ℕ) :=
  terminalMomentRows% "data/d9-coarse-1144.terminal-moments.tsv" 275 16
private def quoteWords11 : Array (Array ℕ) :=
  terminalMomentRows% "data/d9-coarse-1144.terminal-moments.tsv" 291 16
private def quoteWords12 : Array (Array ℕ) :=
  terminalMomentRows% "data/d9-coarse-1144.terminal-moments.tsv" 307 16
private def quoteWords13 : Array (Array ℕ) :=
  terminalMomentRows% "data/d9-coarse-1144.terminal-moments.tsv" 323 16
private def quoteWords14 : Array (Array ℕ) :=
  terminalMomentRows% "data/d9-coarse-1144.terminal-moments.tsv" 339 16
private def quoteWords15 : Array (Array ℕ) :=
  terminalMomentRows% "data/d9-coarse-1144.terminal-moments.tsv" 355 16
private def quoteWords16 : Array (Array ℕ) :=
  terminalMomentRows% "data/d9-coarse-1144.terminal-moments.tsv" 371 16
private def quoteWords17 : Array (Array ℕ) :=
  terminalMomentRows% "data/d9-coarse-1144.terminal-moments.tsv" 387 16
private def quoteWords18 : Array (Array ℕ) :=
  terminalMomentRows% "data/d9-coarse-1144.terminal-moments.tsv" 403 16
private def quoteWords19 : Array (Array ℕ) :=
  terminalMomentRows% "data/d9-coarse-1144.terminal-moments.tsv" 419 16
private def quoteWords20 : Array (Array ℕ) :=
  terminalMomentRows% "data/d9-coarse-1144.terminal-moments.tsv" 435 16
private def quoteWords21 : Array (Array ℕ) :=
  terminalMomentRows% "data/d9-coarse-1144.terminal-moments.tsv" 451 16
private def quoteWords22 : Array (Array ℕ) :=
  terminalMomentRows% "data/d9-coarse-1144.terminal-moments.tsv" 467 16
private def quoteWords23 : Array (Array ℕ) :=
  terminalMomentRows% "data/d9-coarse-1144.terminal-moments.tsv" 483 16
private def quoteWords24 : Array (Array ℕ) :=
  terminalMomentRows% "data/d9-coarse-1144.terminal-moments.tsv" 499 16
private def quoteWords25 : Array (Array ℕ) :=
  terminalMomentRows% "data/d9-coarse-1144.terminal-moments.tsv" 515 16
private def quoteWords26 : Array (Array ℕ) :=
  terminalMomentRows% "data/d9-coarse-1144.terminal-moments.tsv" 531 12

private def quoteBlock : ℕ → Array (Array ℕ)
  | 0 => quoteWords0
  | 1 => quoteWords1
  | 2 => quoteWords2
  | 3 => quoteWords3
  | 4 => quoteWords4
  | 5 => quoteWords5
  | 6 => quoteWords6
  | 7 => quoteWords7
  | 8 => quoteWords8
  | 9 => quoteWords9
  | 10 => quoteWords10
  | 11 => quoteWords11
  | 12 => quoteWords12
  | 13 => quoteWords13
  | 14 => quoteWords14
  | 15 => quoteWords15
  | 16 => quoteWords16
  | 17 => quoteWords17
  | 18 => quoteWords18
  | 19 => quoteWords19
  | 20 => quoteWords20
  | 21 => quoteWords21
  | 22 => quoteWords22
  | 23 => quoteWords23
  | 24 => quoteWords24
  | 25 => quoteWords25
  | 26 => quoteWords26
  | _ => #[]

private def quoteAt (i : ℕ) : Quote :=
  let d := i-115
  decodeQuote ((quoteBlock (d/16))[d%16]?.getD #[])

def terminalCost (i : ℕ) : ℕ :=
  match quoteAt i with
  | .ordinaryD6 r | .primeD6 r => r.quote
  | .ordinaryD7 r => r.quote
  | .primeD7 r => r.quote

private def checkQuote (i : ℕ) : Bool :=
  let last := lastBit (level i)
  let moments := momentsAt (terminalGroup i)
  let rho := primeDensityWord i
  match quoteAt i with
  | .ordinaryD6 r => r.checkOrdinary moments i last 4576 rho
  | .primeD6 r => r.checkPrime moments i last 4576 rho
  | .ordinaryD7 r => decide (r.shift ≤ last+1-13) && r.checked moments i last 4576 13 rho
  | .primeD7 r => decide (1 ≤ r.shift ∧ r.shift ≤ i) && r.checked moments i last 4576 rho

private def checkQuotes (start count : ℕ) : Bool := (List.range' start count).all checkQuote

private theorem appendQuotes {start left right : ℕ} (first : checkQuotes start left = true)
    (second : checkQuotes (start+left) right = true) : checkQuotes start (left+right) = true := by
  unfold checkQuotes at *
  rw [← List.range'_append_1,List.all_append,first,second]
  rfl

private theorem quoteChecked0 : checkQuotes 115 16 = true := by decide +kernel
private theorem quoteChecked1 : checkQuotes 131 16 = true := by decide +kernel
private theorem quotesThrough1 : checkQuotes 115 32 = true := @appendQuotes 115 16 16 quoteChecked0 quoteChecked1
private theorem quoteChecked2 : checkQuotes 147 16 = true := by decide +kernel
private theorem quotesThrough2 : checkQuotes 115 48 = true := @appendQuotes 115 32 16 quotesThrough1 quoteChecked2
private theorem quoteChecked3 : checkQuotes 163 16 = true := by decide +kernel
private theorem quotesThrough3 : checkQuotes 115 64 = true := @appendQuotes 115 48 16 quotesThrough2 quoteChecked3
private theorem quoteChecked4 : checkQuotes 179 16 = true := by decide +kernel
private theorem quotesThrough4 : checkQuotes 115 80 = true := @appendQuotes 115 64 16 quotesThrough3 quoteChecked4
private theorem quoteChecked5 : checkQuotes 195 16 = true := by decide +kernel
private theorem quotesThrough5 : checkQuotes 115 96 = true := @appendQuotes 115 80 16 quotesThrough4 quoteChecked5
private theorem quoteChecked6 : checkQuotes 211 16 = true := by decide +kernel
private theorem quotesThrough6 : checkQuotes 115 112 = true := @appendQuotes 115 96 16 quotesThrough5 quoteChecked6
private theorem quoteChecked7 : checkQuotes 227 16 = true := by decide +kernel
private theorem quotesThrough7 : checkQuotes 115 128 = true := @appendQuotes 115 112 16 quotesThrough6 quoteChecked7
private theorem quoteChecked8 : checkQuotes 243 16 = true := by decide +kernel
private theorem quotesThrough8 : checkQuotes 115 144 = true := @appendQuotes 115 128 16 quotesThrough7 quoteChecked8
private theorem quoteChecked9 : checkQuotes 259 16 = true := by decide +kernel
private theorem quotesThrough9 : checkQuotes 115 160 = true := @appendQuotes 115 144 16 quotesThrough8 quoteChecked9
private theorem quoteChecked10 : checkQuotes 275 16 = true := by decide +kernel
private theorem quotesThrough10 : checkQuotes 115 176 = true := @appendQuotes 115 160 16 quotesThrough9 quoteChecked10
private theorem quoteChecked11 : checkQuotes 291 16 = true := by decide +kernel
private theorem quotesThrough11 : checkQuotes 115 192 = true := @appendQuotes 115 176 16 quotesThrough10 quoteChecked11
private theorem quoteChecked12 : checkQuotes 307 16 = true := by decide +kernel
private theorem quotesThrough12 : checkQuotes 115 208 = true := @appendQuotes 115 192 16 quotesThrough11 quoteChecked12
private theorem quoteChecked13 : checkQuotes 323 16 = true := by decide +kernel
private theorem quotesThrough13 : checkQuotes 115 224 = true := @appendQuotes 115 208 16 quotesThrough12 quoteChecked13
private theorem quoteChecked14 : checkQuotes 339 16 = true := by decide +kernel
private theorem quotesThrough14 : checkQuotes 115 240 = true := @appendQuotes 115 224 16 quotesThrough13 quoteChecked14
private theorem quoteChecked15 : checkQuotes 355 16 = true := by decide +kernel
private theorem quotesThrough15 : checkQuotes 115 256 = true := @appendQuotes 115 240 16 quotesThrough14 quoteChecked15
private theorem quoteChecked16 : checkQuotes 371 16 = true := by decide +kernel
private theorem quotesThrough16 : checkQuotes 115 272 = true := @appendQuotes 115 256 16 quotesThrough15 quoteChecked16
private theorem quoteChecked17 : checkQuotes 387 16 = true := by decide +kernel
private theorem quotesThrough17 : checkQuotes 115 288 = true := @appendQuotes 115 272 16 quotesThrough16 quoteChecked17
private theorem quoteChecked18 : checkQuotes 403 16 = true := by decide +kernel
private theorem quotesThrough18 : checkQuotes 115 304 = true := @appendQuotes 115 288 16 quotesThrough17 quoteChecked18
private theorem quoteChecked19 : checkQuotes 419 16 = true := by decide +kernel
private theorem quotesThrough19 : checkQuotes 115 320 = true := @appendQuotes 115 304 16 quotesThrough18 quoteChecked19
private theorem quoteChecked20 : checkQuotes 435 16 = true := by decide +kernel
private theorem quotesThrough20 : checkQuotes 115 336 = true := @appendQuotes 115 320 16 quotesThrough19 quoteChecked20
private theorem quoteChecked21 : checkQuotes 451 16 = true := by decide +kernel
private theorem quotesThrough21 : checkQuotes 115 352 = true := @appendQuotes 115 336 16 quotesThrough20 quoteChecked21
private theorem quoteChecked22 : checkQuotes 467 16 = true := by decide +kernel
private theorem quotesThrough22 : checkQuotes 115 368 = true := @appendQuotes 115 352 16 quotesThrough21 quoteChecked22
private theorem quoteChecked23 : checkQuotes 483 16 = true := by decide +kernel
private theorem quotesThrough23 : checkQuotes 115 384 = true := @appendQuotes 115 368 16 quotesThrough22 quoteChecked23
private theorem quoteChecked24 : checkQuotes 499 16 = true := by decide +kernel
private theorem quotesThrough24 : checkQuotes 115 400 = true := @appendQuotes 115 384 16 quotesThrough23 quoteChecked24
private theorem quoteChecked25 : checkQuotes 515 16 = true := by decide +kernel
private theorem quotesThrough25 : checkQuotes 115 416 = true := @appendQuotes 115 400 16 quotesThrough24 quoteChecked25
private theorem quoteChecked26 : checkQuotes 531 12 = true := by decide +kernel
private theorem quotesThrough26 : checkQuotes 115 428 = true := @appendQuotes 115 416 12 quotesThrough25 quoteChecked26

theorem terminal_sound_at_1144 {n A i : ℕ} (theta : Theta4) (hn : 1999 ≤ n)
    (side : A = n^2 ∨ A = n*(n+1)) (height : (2:ℕ)^4576 ≤ (n^2+2*n)^4)
    (hi : i ∈ Ico 115 543) :
    terminalLoss n A i ≤ value (terminalCost i) := by
  have checked := List.all_eq_true.mp quotesThrough26 i (List.mem_range'_1.mpr (mem_Ico.mp hi))
  have bank := moments_checked ⟨terminalGroup i,terminal_group_lt hi⟩
  unfold terminalCost
  cases shape : quoteAt i with
  | ordinaryD6 r =>
    simp only [checkQuote,shape] at checked
    refine (terminalLoss_le_price (mode:=1) (shift:=0) (eta:=0) theta hn side height hi
      (by decide) (by decide) (fun h => nomatch h) (fun h => nomatch h)).trans ?_
    simpa only [terminalPrice,density_eq i,Function.comp_apply] using D6Receipt.ordinary_sound bank checked
  | primeD6 r =>
    simp only [checkQuote,shape] at checked
    refine (terminalLoss_le_price (mode:=2) (shift:=0) (eta:=0) theta hn side height hi
      (by decide) (by decide) (fun h => nomatch h) (fun h => nomatch h)).trans ?_
    simpa only [terminalPrice,density_eq i] using D6Receipt.prime_sound bank checked
  | ordinaryD7 r =>
    simp only [checkQuote,shape,Bool.and_eq_true,decide_eq_true_eq] at checked
    refine (terminalLoss_le_price (mode:=3) (shift:=r.shift) (eta:=r.eta) theta hn side height hi
      (by decide) (by decide) (fun _ => checked.1) (fun h => nomatch h)).trans ?_
    simpa only [terminalPrice,density_eq i] using OrdinaryD7Receipt.sound bank checked.2
  | primeD7 r =>
    simp only [checkQuote,shape,Bool.and_eq_true,decide_eq_true_eq] at checked
    refine (terminalLoss_le_price (mode:=4) (shift:=r.shift) (eta:=r.eta) theta hn side height hi
      (by decide) (by decide) (fun h => nomatch h) (fun _ => checked.1)).trans ?_
    simpa only [terminalPrice,density_eq i] using PrimeD7Receipt.sound bank checked.2

#print axioms terminal_sound_at_1144

end OppermannP2.D9Terminal.H1144
