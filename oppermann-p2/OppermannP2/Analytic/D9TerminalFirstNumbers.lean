import OppermannP2.Analytic.D9TerminalFirstCreditReadout
import OppermannP2.Analytic.D9TerminalHarmonic742
import OppermannP2.D9Margin
import LegendreP2.ProofNumeral

/-! Integer headroom for all 23 heights, using one fixed physical refund. -/

namespace OppermannP2.D9TerminalFirst

open Finset LegendreP2 FineD9 SievePointwise
open HalfTable (scale)
open Rosser.Groups.VectorWords (Words)

set_option Elab.async false
set_option maxRecDepth 100000
set_option exponentiation.threshold 18000
set_option maxHeartbeats 2500000

open Lean Elab Term in
elab "terminal742Upper%" : term => do
  let declaration ← getConstInfo ``snapshot
  let some word := LegendreP2.ProofNumeral.read? declaration.value!.getAppArgs[1]!
    | throwError "expected the literal upper checkpoint lane"
  return mkRawNatLit word

private def upper742 : ℕ := terminal742Upper%

open Lean Elab Term in
elab "terminalQuote% " entry:term : term => do
  let word ← unsafe Term.evalTerm ℕ (mkConst ``Nat) entry
  return mkRawNatLit word

private def harmonicGroup (start count : ℕ) : ℕ :=
  ((List.range' start count).map (harmonicWordFrom ⟨0,upper742⟩)).sum

private theorem harmonicGroup_eq (start count : ℕ) :
    (∑ i∈Ico start (start+count),harmonicWordFrom snapshot i) = harmonicGroup start count := by
  have unpack : snapshot.side true = upper742 := rfl
  have matchWords (i : ℕ) : harmonicWordFrom snapshot i = harmonicWordFrom ⟨0,upper742⟩ i := by
    unfold harmonicWordFrom Words.cell
    rw [unpack]
    rfl
  simp only [matchWords, harmonicGroup, ←List.sum_toFinset _ List.nodup_range', List.toFinset_range'_1]

private theorem harmonic_append (start count : ℕ) {a b : ℕ}
    (left : (∑ i∈Ico 185 start,harmonicWordFrom snapshot i)=a) (lo : 185 ≤ start)
    (right : harmonicGroup start count=b) :
    (∑ i∈Ico 185 (start+count),harmonicWordFrom snapshot i)=a+b := by
  rw [←sum_Ico_consecutive (harmonicWordFrom snapshot) lo (Nat.le_add_right _ _),left,harmonicGroup_eq,right]

private theorem harmonicPrefix0 :
    (∑ i∈Ico 185 185,harmonicWordFrom snapshot i)=0 := by simp

private def harmonicQuote0 : ℕ := terminalQuote% harmonicGroup 185 32
private theorem harmonicCheck0 : harmonicGroup 185 32=harmonicQuote0 := by decide +kernel
private theorem harmonicPrefix1 :
    (∑ i∈Ico 185 217,harmonicWordFrom snapshot i)=harmonicQuote0 :=
  harmonic_append 185 32 harmonicPrefix0 (by decide) harmonicCheck0

private def harmonicQuote1 : ℕ := terminalQuote% harmonicGroup 217 32
private theorem harmonicCheck1 : harmonicGroup 217 32=harmonicQuote1 := by decide +kernel
private theorem harmonicPrefix2 :
    (∑ i∈Ico 185 249,harmonicWordFrom snapshot i)=harmonicQuote0+harmonicQuote1 :=
  harmonic_append 217 32 harmonicPrefix1 (by decide) harmonicCheck1

private def harmonicQuote2 : ℕ := terminalQuote% harmonicGroup 249 32
private theorem harmonicCheck2 : harmonicGroup 249 32=harmonicQuote2 := by decide +kernel
private theorem harmonicPrefix3 :
    (∑ i∈Ico 185 281,harmonicWordFrom snapshot i)=harmonicQuote0+harmonicQuote1+harmonicQuote2 :=
  harmonic_append 249 32 harmonicPrefix2 (by decide) harmonicCheck2

private def harmonicQuote3 : ℕ := terminalQuote% harmonicGroup 281 32
private theorem harmonicCheck3 : harmonicGroup 281 32=harmonicQuote3 := by decide +kernel
private theorem harmonicPrefix4 :
    (∑ i∈Ico 185 313,harmonicWordFrom snapshot i)=harmonicQuote0+harmonicQuote1+harmonicQuote2+harmonicQuote3 :=
  harmonic_append 281 32 harmonicPrefix3 (by decide) harmonicCheck3

private def harmonicQuote4 : ℕ := terminalQuote% harmonicGroup 313 32
private theorem harmonicCheck4 : harmonicGroup 313 32=harmonicQuote4 := by decide +kernel
private theorem harmonicPrefix5 :
    (∑ i∈Ico 185 345,harmonicWordFrom snapshot i)=harmonicQuote0+harmonicQuote1+harmonicQuote2+harmonicQuote3+harmonicQuote4 :=
  harmonic_append 313 32 harmonicPrefix4 (by decide) harmonicCheck4

private def harmonicQuote5 : ℕ := terminalQuote% harmonicGroup 345 32
private theorem harmonicCheck5 : harmonicGroup 345 32=harmonicQuote5 := by decide +kernel
private theorem harmonicPrefix6 :
    (∑ i∈Ico 185 377,harmonicWordFrom snapshot i)=harmonicQuote0+harmonicQuote1+harmonicQuote2+harmonicQuote3+harmonicQuote4+harmonicQuote5 :=
  harmonic_append 345 32 harmonicPrefix5 (by decide) harmonicCheck5

private def harmonicQuote6 : ℕ := terminalQuote% harmonicGroup 377 32
private theorem harmonicCheck6 : harmonicGroup 377 32=harmonicQuote6 := by decide +kernel
private theorem harmonicPrefix7 :
    (∑ i∈Ico 185 409,harmonicWordFrom snapshot i)=harmonicQuote0+harmonicQuote1+harmonicQuote2+harmonicQuote3+harmonicQuote4+harmonicQuote5+harmonicQuote6 :=
  harmonic_append 377 32 harmonicPrefix6 (by decide) harmonicCheck6

private def harmonicQuote7 : ℕ := terminalQuote% harmonicGroup 409 32
private theorem harmonicCheck7 : harmonicGroup 409 32=harmonicQuote7 := by decide +kernel
private theorem harmonicPrefix8 :
    (∑ i∈Ico 185 441,harmonicWordFrom snapshot i)=harmonicQuote0+harmonicQuote1+harmonicQuote2+harmonicQuote3+harmonicQuote4+harmonicQuote5+harmonicQuote6+harmonicQuote7 :=
  harmonic_append 409 32 harmonicPrefix7 (by decide) harmonicCheck7

private def harmonicQuote8 : ℕ := terminalQuote% harmonicGroup 441 32
private theorem harmonicCheck8 : harmonicGroup 441 32=harmonicQuote8 := by decide +kernel
private theorem harmonicPrefix9 :
    (∑ i∈Ico 185 473,harmonicWordFrom snapshot i)=harmonicQuote0+harmonicQuote1+harmonicQuote2+harmonicQuote3+harmonicQuote4+harmonicQuote5+harmonicQuote6+harmonicQuote7+harmonicQuote8 :=
  harmonic_append 441 32 harmonicPrefix8 (by decide) harmonicCheck8

private def harmonicQuote9 : ℕ := terminalQuote% harmonicGroup 473 32
private theorem harmonicCheck9 : harmonicGroup 473 32=harmonicQuote9 := by decide +kernel
private theorem harmonicPrefix10 :
    (∑ i∈Ico 185 505,harmonicWordFrom snapshot i)=harmonicQuote0+harmonicQuote1+harmonicQuote2+harmonicQuote3+harmonicQuote4+harmonicQuote5+harmonicQuote6+harmonicQuote7+harmonicQuote8+harmonicQuote9 :=
  harmonic_append 473 32 harmonicPrefix9 (by decide) harmonicCheck9

private def harmonicQuote10 : ℕ := terminalQuote% harmonicGroup 505 32
private theorem harmonicCheck10 : harmonicGroup 505 32=harmonicQuote10 := by decide +kernel
private theorem harmonicPrefix11 :
    (∑ i∈Ico 185 537,harmonicWordFrom snapshot i)=harmonicQuote0+harmonicQuote1+harmonicQuote2+harmonicQuote3+harmonicQuote4+harmonicQuote5+harmonicQuote6+harmonicQuote7+harmonicQuote8+harmonicQuote9+harmonicQuote10 :=
  harmonic_append 505 32 harmonicPrefix10 (by decide) harmonicCheck10

private def harmonicQuote11 : ℕ := terminalQuote% harmonicGroup 537 32
private theorem harmonicCheck11 : harmonicGroup 537 32=harmonicQuote11 := by decide +kernel
private theorem harmonicPrefix12 :
    (∑ i∈Ico 185 569,harmonicWordFrom snapshot i)=harmonicQuote0+harmonicQuote1+harmonicQuote2+harmonicQuote3+harmonicQuote4+harmonicQuote5+harmonicQuote6+harmonicQuote7+harmonicQuote8+harmonicQuote9+harmonicQuote10+harmonicQuote11 :=
  harmonic_append 537 32 harmonicPrefix11 (by decide) harmonicCheck11

private def harmonicQuote12 : ℕ := terminalQuote% harmonicGroup 569 32
private theorem harmonicCheck12 : harmonicGroup 569 32=harmonicQuote12 := by decide +kernel
private theorem harmonicPrefix13 :
    (∑ i∈Ico 185 601,harmonicWordFrom snapshot i)=harmonicQuote0+harmonicQuote1+harmonicQuote2+harmonicQuote3+harmonicQuote4+harmonicQuote5+harmonicQuote6+harmonicQuote7+harmonicQuote8+harmonicQuote9+harmonicQuote10+harmonicQuote11+harmonicQuote12 :=
  harmonic_append 569 32 harmonicPrefix12 (by decide) harmonicCheck12

private def harmonicQuote13 : ℕ := terminalQuote% harmonicGroup 601 32
private theorem harmonicCheck13 : harmonicGroup 601 32=harmonicQuote13 := by decide +kernel
private theorem harmonicPrefix14 :
    (∑ i∈Ico 185 633,harmonicWordFrom snapshot i)=harmonicQuote0+harmonicQuote1+harmonicQuote2+harmonicQuote3+harmonicQuote4+harmonicQuote5+harmonicQuote6+harmonicQuote7+harmonicQuote8+harmonicQuote9+harmonicQuote10+harmonicQuote11+harmonicQuote12+harmonicQuote13 :=
  harmonic_append 601 32 harmonicPrefix13 (by decide) harmonicCheck13

private def harmonicQuote14 : ℕ := terminalQuote% harmonicGroup 633 32
private theorem harmonicCheck14 : harmonicGroup 633 32=harmonicQuote14 := by decide +kernel
private theorem harmonicPrefix15 :
    (∑ i∈Ico 185 665,harmonicWordFrom snapshot i)=harmonicQuote0+harmonicQuote1+harmonicQuote2+harmonicQuote3+harmonicQuote4+harmonicQuote5+harmonicQuote6+harmonicQuote7+harmonicQuote8+harmonicQuote9+harmonicQuote10+harmonicQuote11+harmonicQuote12+harmonicQuote13+harmonicQuote14 :=
  harmonic_append 633 32 harmonicPrefix14 (by decide) harmonicCheck14

private def harmonicQuote15 : ℕ := terminalQuote% harmonicGroup 665 32
private theorem harmonicCheck15 : harmonicGroup 665 32=harmonicQuote15 := by decide +kernel
private theorem harmonicPrefix16 :
    (∑ i∈Ico 185 697,harmonicWordFrom snapshot i)=harmonicQuote0+harmonicQuote1+harmonicQuote2+harmonicQuote3+harmonicQuote4+harmonicQuote5+harmonicQuote6+harmonicQuote7+harmonicQuote8+harmonicQuote9+harmonicQuote10+harmonicQuote11+harmonicQuote12+harmonicQuote13+harmonicQuote14+harmonicQuote15 :=
  harmonic_append 665 32 harmonicPrefix15 (by decide) harmonicCheck15

private def harmonicQuote16 : ℕ := terminalQuote% harmonicGroup 697 32
private theorem harmonicCheck16 : harmonicGroup 697 32=harmonicQuote16 := by decide +kernel
private theorem harmonicPrefix17 :
    (∑ i∈Ico 185 729,harmonicWordFrom snapshot i)=harmonicQuote0+harmonicQuote1+harmonicQuote2+harmonicQuote3+harmonicQuote4+harmonicQuote5+harmonicQuote6+harmonicQuote7+harmonicQuote8+harmonicQuote9+harmonicQuote10+harmonicQuote11+harmonicQuote12+harmonicQuote13+harmonicQuote14+harmonicQuote15+harmonicQuote16 :=
  harmonic_append 697 32 harmonicPrefix16 (by decide) harmonicCheck16

private def harmonicQuote17 : ℕ := terminalQuote% harmonicGroup 729 32
private theorem harmonicCheck17 : harmonicGroup 729 32=harmonicQuote17 := by decide +kernel
private theorem harmonicPrefix18 :
    (∑ i∈Ico 185 761,harmonicWordFrom snapshot i)=harmonicQuote0+harmonicQuote1+harmonicQuote2+harmonicQuote3+harmonicQuote4+harmonicQuote5+harmonicQuote6+harmonicQuote7+harmonicQuote8+harmonicQuote9+harmonicQuote10+harmonicQuote11+harmonicQuote12+harmonicQuote13+harmonicQuote14+harmonicQuote15+harmonicQuote16+harmonicQuote17 :=
  harmonic_append 729 32 harmonicPrefix17 (by decide) harmonicCheck17

private def harmonicQuote18 : ℕ := terminalQuote% harmonicGroup 761 32
private theorem harmonicCheck18 : harmonicGroup 761 32=harmonicQuote18 := by decide +kernel
private theorem harmonicPrefix19 :
    (∑ i∈Ico 185 793,harmonicWordFrom snapshot i)=harmonicQuote0+harmonicQuote1+harmonicQuote2+harmonicQuote3+harmonicQuote4+harmonicQuote5+harmonicQuote6+harmonicQuote7+harmonicQuote8+harmonicQuote9+harmonicQuote10+harmonicQuote11+harmonicQuote12+harmonicQuote13+harmonicQuote14+harmonicQuote15+harmonicQuote16+harmonicQuote17+harmonicQuote18 :=
  harmonic_append 761 32 harmonicPrefix18 (by decide) harmonicCheck18

private def harmonicQuote19 : ℕ := terminalQuote% harmonicGroup 793 32
private theorem harmonicCheck19 : harmonicGroup 793 32=harmonicQuote19 := by decide +kernel
private theorem harmonicPrefix20 :
    (∑ i∈Ico 185 825,harmonicWordFrom snapshot i)=harmonicQuote0+harmonicQuote1+harmonicQuote2+harmonicQuote3+harmonicQuote4+harmonicQuote5+harmonicQuote6+harmonicQuote7+harmonicQuote8+harmonicQuote9+harmonicQuote10+harmonicQuote11+harmonicQuote12+harmonicQuote13+harmonicQuote14+harmonicQuote15+harmonicQuote16+harmonicQuote17+harmonicQuote18+harmonicQuote19 :=
  harmonic_append 793 32 harmonicPrefix19 (by decide) harmonicCheck19

private def harmonicQuote20 : ℕ := terminalQuote% harmonicGroup 825 32
private theorem harmonicCheck20 : harmonicGroup 825 32=harmonicQuote20 := by decide +kernel
private theorem harmonicPrefix21 :
    (∑ i∈Ico 185 857,harmonicWordFrom snapshot i)=harmonicQuote0+harmonicQuote1+harmonicQuote2+harmonicQuote3+harmonicQuote4+harmonicQuote5+harmonicQuote6+harmonicQuote7+harmonicQuote8+harmonicQuote9+harmonicQuote10+harmonicQuote11+harmonicQuote12+harmonicQuote13+harmonicQuote14+harmonicQuote15+harmonicQuote16+harmonicQuote17+harmonicQuote18+harmonicQuote19+harmonicQuote20 :=
  harmonic_append 825 32 harmonicPrefix20 (by decide) harmonicCheck20

private def harmonicQuote21 : ℕ := terminalQuote% harmonicGroup 857 29
private theorem harmonicCheck21 : harmonicGroup 857 29=harmonicQuote21 := by decide +kernel
private theorem harmonicPrefix22 :
    (∑ i∈Ico 185 886,harmonicWordFrom snapshot i)=harmonicQuote0+harmonicQuote1+harmonicQuote2+harmonicQuote3+harmonicQuote4+harmonicQuote5+harmonicQuote6+harmonicQuote7+harmonicQuote8+harmonicQuote9+harmonicQuote10+harmonicQuote11+harmonicQuote12+harmonicQuote13+harmonicQuote14+harmonicQuote15+harmonicQuote16+harmonicQuote17+harmonicQuote18+harmonicQuote19+harmonicQuote20+harmonicQuote21 :=
  harmonic_append 857 29 harmonicPrefix21 (by decide) harmonicCheck21

theorem harmonic_exact : (∑ i∈Ico 185 886,harmonicWordFrom snapshot i) = 8416194992152 :=
  harmonicPrefix22.trans (by decide +kernel)

#print axioms harmonic_exact

private def creditQuotes : Fin 24 → ℕ := ![
  terminalQuote% creditGroup 1837 0, terminalQuote% creditGroup 1837 1,
  terminalQuote% creditGroup 1837 2, terminalQuote% creditGroup 1837 3,
  terminalQuote% creditGroup 1837 4, terminalQuote% creditGroup 1837 5,
  terminalQuote% creditGroup 1837 6, terminalQuote% creditGroup 1837 7,
  terminalQuote% creditGroup 1837 8, terminalQuote% creditGroup 1837 9,
  terminalQuote% creditGroup 1837 10, terminalQuote% creditGroup 1837 11,
  terminalQuote% creditGroup 1837 12, terminalQuote% creditGroup 1837 13,
  terminalQuote% creditGroup 1837 14, terminalQuote% creditGroup 1837 15,
  terminalQuote% creditGroup 1837 16, terminalQuote% creditGroup 1837 17,
  terminalQuote% creditGroup 1837 18, terminalQuote% creditGroup 1837 19,
  terminalQuote% creditGroup 1837 20, terminalQuote% creditGroup 1837 21,
  terminalQuote% creditGroup 1837 22, terminalQuote% creditGroup 1837 23]
    
private theorem creditCheck (i : Fin 24) : creditGroup 1837 i.val=creditQuotes i := by
  fin_cases i <;> decide +kernel

theorem first_credit_exact : creditWord 1837=129819347511 := by
  rw [credit_by_groups, ←Fin.sum_univ_eq_sum_range]
  simp only [creditCheck]
  decide +kernel

def spatialLimit (h : ℕ) : ℕ := if h<1849 then 60000000000 else 3000000000

theorem positive_height {h : ℕ} (first : 1837 ≤ h) (last : h<1860) :
    (0:ℤ) < ((roughWord h*initialWord (4*(h+1)) 3626/scale:ℕ):ℤ) -
      ((8416194992152+spatialLimit h+topWord h:ℕ):ℤ) - dyadicSquareDebit (4*h) 742 scale+creditWord 1837 := by
  rw [first_credit_exact]
  interval_cases h <;> decide +kernel

#print axioms first_credit_exact
#print axioms positive_height

end OppermannP2.D9TerminalFirst
