import OppermannP2.HalfTerminalFiveReceiptArithmetic
import OppermannP2.HalfTerminalFiveTailFeeBound

/-! Directed integer moment receipts for the two shared five-column tails. -/

namespace OppermannP2.HalfTerminalFive

open Finset Lean Elab Term
open LegendreP2.Elementary (up)
open LegendreP2.FiniteTriangle (up_real)

set_option Elab.async false
set_option maxRecDepth 150000
set_option maxHeartbeats 0

abbrev momentScale : ℕ := 10^40

def momentTermAt (firstScore : ℕ) (ceiling : ℕ → ℕ) (r j : ℕ) : ℕ :=
  let d := (firstScore+j)^(r+1)
  if r%2=0 then up (ceiling j*momentScale) d else ceiling j*momentScale/d

def momentTerm := momentTermAt 7921

def receiptPart (start count : ℕ) (term : ℕ → ℕ) : ℕ :=
  ((List.range' start count).map term).sum

theorem receiptPart_join {start left right total a b : ℕ} {term : ℕ → ℕ}
    (length : left+right=total) (first : receiptPart start left term=a)
    (second : receiptPart (start+left) right term=b) : receiptPart start total term=a+b := by
  unfold receiptPart at *
  rw [←length,←List.range'_append_1,List.map_append,List.sum_append,first,second]

def momentWord (count : ℕ) (ceiling : ℕ → ℕ) (r : ℕ) : ℕ :=
  receiptPart 0 count (momentTerm ceiling r)

def momentWordAt (firstScore count : ℕ) (ceiling : ℕ → ℕ) (r : ℕ) : ℕ :=
  receiptPart 0 count (momentTermAt firstScore ceiling r)

def variationTerm (ceiling : ℕ → ℕ) (decrease : Bool) (j : ℕ) : ℕ :=
  if decrease then ceiling j-ceiling (j+1) else ceiling (j+1)-ceiling j

def variationWord (count : ℕ) (ceiling : ℕ → ℕ) (decrease : Bool) : ℕ :=
  receiptPart 0 count (variationTerm ceiling decrease)

def momentAndVariationWords (count : ℕ) (ceiling : ℕ → ℕ) : List ℕ :=
  ((List.range 9).map (momentWord count ceiling)) ++ [variationWord count ceiling true,
    variationWord count ceiling false]

private theorem sum_range_eq_word (count : ℕ) (word : ℕ → ℕ) :
    (∑ j∈range count,word j) = receiptPart 0 count word := by
  unfold receiptPart
  rw [←List.sum_toFinset _ List.nodup_range',List.toFinset_range'_1,Nat.zero_add,Nat.Ico_zero_eq_range]

theorem join_moment_words {n m0 m1 m2 m3 m4 m5 m6 m7 m8 down rising : ℕ} {ceiling : ℕ → ℕ}
    (a0 : momentWord n ceiling 0=m0) (a1 : momentWord n ceiling 1=m1)
    (a2 : momentWord n ceiling 2=m2) (a3 : momentWord n ceiling 3=m3)
    (a4 : momentWord n ceiling 4=m4) (a5 : momentWord n ceiling 5=m5)
    (a6 : momentWord n ceiling 6=m6) (a7 : momentWord n ceiling 7=m7)
    (a8 : momentWord n ceiling 8=m8) (a9 : variationWord n ceiling true=down)
    (a10 : variationWord n ceiling false=rising) :
    momentAndVariationWords n ceiling=[m0,m1,m2,m3,m4,m5,m6,m7,m8,down,rising] := by
  change [momentWord n ceiling 0,momentWord n ceiling 1,momentWord n ceiling 2,
    momentWord n ceiling 3,momentWord n ceiling 4,momentWord n ceiling 5,momentWord n ceiling 6,
    momentWord n ceiling 7,momentWord n ceiling 8,variationWord n ceiling true,
    variationWord n ceiling false]=_
  rw [a0,a1,a2,a3,a4,a5,a6,a7,a8,a9,a10]

private theorem moment_round_up (c d : ℕ) (positive : 0 < d) :
    (c:ℝ)/d ≤ (up (c*momentScale) d:ℝ)/momentScale := by
  have scale : (0:ℝ) < momentScale := by positivity
  apply (le_div_iff₀ scale).mpr
  have h := up_real (c*momentScale) d positive
  rw [Nat.cast_mul] at h
  exact (show (c:ℝ)/d*momentScale=(c:ℝ)*momentScale/d by ring).le.trans h

private theorem moment_round_down (c d : ℕ) (positive : 0 < d) :
    ((c*momentScale/d:ℕ):ℝ)/momentScale ≤ (c:ℝ)/d := by
  have scale : (0:ℝ) < momentScale := by positivity
  have realDenom : (0:ℝ) < d := by exact_mod_cast positive
  apply (div_le_iff₀ scale).mpr
  rw [div_mul_eq_mul_div]
  apply (le_div_iff₀ realDenom).mpr
  exact_mod_cast (Nat.div_mul_le_self (c*momentScale) d)

theorem momentAt_le_word {firstScore : ℕ} (positive : 0<firstScore) (count : ℕ) (ceiling : ℕ → ℕ) {r : ℕ} (even : r%2=0) :
    tailMoment (range count) (fun j => (firstScore+j:ℕ)) (fun j => ceiling j) r ≤
      (momentWordAt firstScore count ceiling r:ℝ)/momentScale := by
  rw [tailMoment,momentWordAt,←sum_range_eq_word,Nat.cast_sum,sum_div]
  apply sum_le_sum
  intro j _
  rw [momentTermAt,ite_eq_left even,←Nat.cast_pow]
  exact moment_round_up (ceiling j) ((firstScore+j)^(r+1)) (by positivity)

theorem word_le_momentAt {firstScore : ℕ} (positive : 0<firstScore) (count : ℕ) (ceiling : ℕ → ℕ) {r : ℕ} (odd : r%2=1) :
    (momentWordAt firstScore count ceiling r:ℝ)/momentScale ≤
      tailMoment (range count) (fun j => (firstScore+j:ℕ)) (fun j => ceiling j) r := by
  rw [tailMoment,momentWordAt,←sum_range_eq_word,Nat.cast_sum,sum_div]
  apply sum_le_sum
  intro j _
  rw [momentTermAt,ite_eq_right (by omega : ¬r%2=0),←Nat.cast_pow]
  exact moment_round_down (ceiling j) ((firstScore+j)^(r+1)) (by positivity)

theorem moment_le_word (count : ℕ) (ceiling : ℕ → ℕ) {r : ℕ} (even : r%2=0) :
    tailMoment (range count) (fun j => (7921+j:ℕ)) (fun j => ceiling j) r ≤
      (momentWord count ceiling r:ℝ)/momentScale :=
  momentAt_le_word (by decide : 0<7921) count ceiling even

theorem word_le_moment (count : ℕ) (ceiling : ℕ → ℕ) {r : ℕ} (odd : r%2=1) :
    (momentWord count ceiling r:ℝ)/momentScale ≤
      tailMoment (range count) (fun j => (7921+j:ℕ)) (fun j => ceiling j) r :=
  word_le_momentAt (by decide : 0<7921) count ceiling odd

private def loadTotals (file : String) : TermElabM Expr := do
  let lines := (← IO.FS.readFile file).trimAscii.toString.splitOn "\n"
  let some numbers := lines.mapM (fun line => line.trimAscii.toString.toNat?)
    | throwError "expected 9 directed moments and 2 total variations"
  unless numbers.length=11 do throwError "incorrect five-column moment receipt count"
  return toExpr numbers

elab "fiveMomentWords%" file:str : term => loadTotals file.getString

open Lean Meta in
private partial def replayPart (tag : Name) (count : ℕ) (term : Expr) (parts : Array ℕ)
    (first past : ℕ) : TermElabM (Expr × ℕ) := do
  let start := 256*first
  let finish := min count (256*past)
  let len := finish-start
  let (proof,total) ← if past=first+1 then
    let total := parts[first]!
    pure (←mkEqRefl (mkNatLit total),total)
  else
    let mid := (first+past)/2
    let left := 256*mid-start
    let right := finish-256*mid
    let (before,x) ← replayPart tag count term parts first mid
    let (following,y) ← replayPart tag count term parts mid past
    pure (mkAppN (mkConst ``receiptPart_join)
      #[mkNatLit start,mkNatLit left,mkNatLit right,mkNatLit len,mkNatLit x,mkNatLit y,
        term,←mkEqRefl (mkNatLit len),before,following],x+y)
  let name := Name.str tag s!"part{first}_{past}"
  let type ← mkEq (mkApp3 (mkConst ``receiptPart) (mkNatLit start) (mkNatLit len) term) (mkNatLit total)
  addDecl (.thmDecl {name,levelParams:=[],type,value:=proof})
  return (mkConst name,total)

open Lean Meta in
elab "fiveMomentReplay%" size:num "," fee:term "," chunks:str : term => do
  let count := size.getNat
  let lines := (← IO.FS.readFile chunks.getString).trimAscii.toString.splitOn "\n"
  let parts := lines.toArray.map fun line => (line.splitOn " ").toArray.mapM String.toNat?
  let some parts := parts.mapM id | throwError "expected decimal chunk sums"
  unless count>0 && parts.size=11 && parts.all (·.size == (count+255)/256) do
    throwError "incorrect shape of five-column moment chunks"
  let fee ← elabTermAndSynthesize fee (some (←mkArrow (mkConst ``Nat) (mkConst ``Nat)))
  let mut totals := #[]
  let mut proofs := #[]
  for i in [:11] do
    let term := if i<9 then mkApp2 (mkConst ``momentTerm) fee (mkNatLit i) else
      mkApp2 (mkConst ``variationTerm) fee (mkConst (if i=9 then ``Bool.true else ``Bool.false))
    let tag := Name.str (←getCurrNamespace) s!"moment{i}"
    let (proof,total) ← replayPart tag count term parts[i]! 0 parts[i]!.size
    totals := totals.push (mkNatLit total)
    proofs := proofs.push proof
  return mkAppN (mkConst ``join_moment_words) (#[mkNatLit count]++totals++#[fee]++proofs)

open Lean Meta in
elab "fiveMomentPart%" size:num "," weightedTerm:term "," file:str "," lineNo:num : term => do
  let count := size.getNat
  let lines := (← IO.FS.readFile file.getString).trimAscii.toString.splitOn "\n"
  let some line := lines[lineNo.getNat]? | throwError "invalid moment row"
  let some parts := (line.splitOn " ").toArray.mapM String.toNat?
    | throwError "expected decimal chunk sums"
  unless count>0 && parts.size=(count+255)/256 do throwError "incorrect moment chunk shape"
  let term ← elabTermAndSynthesize weightedTerm (some (←mkArrow (mkConst ``Nat) (mkConst ``Nat)))
  let tag ← mkFreshUserName `sharedMomentPart
  return (←replayPart tag count term parts 0 parts.size).1

#print axioms momentAt_le_word
#print axioms word_le_momentAt
#print axioms moment_le_word
#print axioms word_le_moment

end OppermannP2.HalfTerminalFive
