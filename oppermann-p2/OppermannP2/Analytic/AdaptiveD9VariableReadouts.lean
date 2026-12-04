import OppermannP2.Analytic.AdaptiveD9VariableLedger
import OppermannP2.Analytic.WideD9PairBanks.Box

/-! Per-column debit and per-box credit can be evaluated in separate chunks.
The final margin uses the outward comparisons in their respective directions. -/

namespace OppermannP2.AdaptiveD9VariableReadouts

open Finset LegendreP2
open LegendreP2.DyadicPrimeMass (Theta4)
open ExplicitPrimeEstimates (ThetaRoot)
open AdaptiveD9SharpMass (StrongTheta)
open AdaptiveD9VariableLedger (analyticWord grossWordAt markedWord)
open AdaptiveD9VariablePhysical (boxWord refundWord)
open HalfTable (scale halfTableVolume)
open FineD9 (ledgerPairs primePairBit)
open SievePointwise (dyadicSquareDebit)
open AdaptivePairRepriced (Choice)
open WeightedFirstMarkedData (Column)
open private WeightedFirstMarked.enough48 from OppermannP2.Analytic.WeightedFirstMarkedChecks

noncomputable section

set_option Elab.async false
set_option maxRecDepth 12000
set_option exponentiation.threshold 10000

def markerRow (Z : ℕ) (rows : Array (Option Column)) (i : ℕ) : Option Column :=
  rows[i-Z/4]?.join

def pairBox (c : Choice) : ℕ×ℕ := (c.p,c.q)

def analyticPrice (Z J Y : ℕ) (choices : List Choice) (b : ℕ×ℕ) : ℕ :=
  match choices.find? fun c => pairBox c == b with
  | some c => WideD9PairBanks.price Z J Y c
  | none => 0

theorem price_sound (theta : Theta4) (root : ThetaRoot) (strong : StrongTheta) (bank : WideD9PairBanks.Banks)
    {n A a Z J Y : ℕ} (hn : 1999 ≤ n) (hA : A=n^2 ∨ A=n*(n+1)) (height : 2^a ≤ (n^2+2*n)^4)
    (zlo : 190 ≤ Z) (choices : List Choice) (checks : ∀ c ∈ choices, WideD9PairBanks.Checked bank a Z J Y c)
    (b : ℕ×ℕ) : (analyticPrice Z J Y choices b:ℝ)*Y*halfTableVolume n Z ≤ (scale:ℝ)*
      ∑ r ∈ ledgerPairs Z J Y with primePairBit r=b, SieveMass.pairRefundMass n A J Y r := by
  unfold analyticPrice
  split
  · rename_i c h
    have member := List.mem_of_find?_eq_some h
    have found := List.find?_some h
    have eq : pairBox c = b := beq_iff_eq.mp found
    rw [←eq]
    exact WideD9PairBanks.sound theta root strong bank hn hA height zlo c (checks c member)
  · simp only [Nat.cast_zero,zero_mul]
    apply mul_nonneg (Nat.cast_nonneg _)
    apply sum_nonneg
    intro r _
    exact mul_nonneg (le_max_left _ _) (SieveMass.cofactorMass_nonneg ..)

theorem marked_budget (bank : VariableD9MarkerBanks.Banks) (k Z Y : ℕ) (columns : ℕ → Option Column)
    (budget : ℕ → ℕ)
    (each : ∀ i ∈ Icc (Z/4) ((Y-1)/4), analyticWord bank k Z Y columns i ≤ budget i) :
    markedWord k Z Y (analyticWord bank k Z Y columns) ≤ ∑ i ∈ Icc (Z/4) ((Y-1)/4), budget i := by
  unfold markedWord
  exact sum_le_sum fun i hi => (min_le_left ..).trans (each i hi)

theorem pair_budget (k Z J Y : ℕ) (boxes : Finset (ℕ×ℕ)) (choices : List Choice) (budget : ℕ×ℕ → ℕ)
    (each : ∀ b ∈ boxes, budget b ≤ max (boxWord k Z J Y b) (analyticPrice Z J Y choices b)) :
    (∑ b ∈ boxes, budget b) ≤ refundWord k Z J Y boxes (analyticPrice Z J Y choices) :=
  sum_le_sum each

def ColumnChecked (bank : VariableD9MarkerBanks.Banks) (a Z i : ℕ) : Option Column → Prop
  | none => True
  | some col => VariableD9MarkerBanks.Checked bank a Z i col

instance (bank : VariableD9MarkerBanks.Banks) (a Z i : ℕ) (col : Option Column) :
    Decidable (ColumnChecked bank a Z i col) := by
  cases col <;> unfold ColumnChecked <;> infer_instance

theorem columnChecked_sound (bank : VariableD9MarkerBanks.Banks) {a Z i : ℕ} {o : Option Column}
    (h : ColumnChecked bank a Z i o) (col : Column) (eq : o = some col) :
    VariableD9MarkerBanks.Checked bank a Z i col := by
  subst o
  exact h

theorem at_index {P : ℕ → Prop} {first count i : ℕ} (chunk : ∀ t : Fin count, P (first+t.val))
    (lo : first ≤ i) (hi : i < first+count) : P i := by
  simpa only [Nat.add_sub_of_le lo] using chunk ⟨i-first, by omega⟩

def boxDatum (rows : List ((ℕ×ℕ)×(ℕ×Bool))) (b : ℕ×ℕ) : ℕ×Bool :=
  match rows.find? (fun c => c.1 == b) with
  | some c => c.2
  | none => (0,false)

def CreditChecked (k Z J Y : ℕ) (choices : List Choice)
    (rows : List ((ℕ×ℕ)×(ℕ×Bool))) (b : ℕ×ℕ) : Prop :=
  if (boxDatum rows b).2 then
    (boxDatum rows b).1 ≤ analyticPrice Z J Y choices b
  else (boxDatum rows b).1 ≤ boxWord k Z J Y b

instance (k Z J Y : ℕ) (choices : List Choice) (rows : List ((ℕ×ℕ)×(ℕ×Bool))) (b : ℕ×ℕ) :
    Decidable (CreditChecked k Z J Y choices rows b) := by
  unfold CreditChecked
  infer_instance

theorem creditChecked_sound (k Z J Y : ℕ) (choices : List Choice)
    (rows : List ((ℕ×ℕ)×(ℕ×Bool))) (b : ℕ×ℕ) (valid : CreditChecked k Z J Y choices rows b) :
    (boxDatum rows b).1 ≤ max (boxWord k Z J Y b) (analyticPrice Z J Y choices b) := by
  unfold CreditChecked at valid
  split at valid
  · exact valid.trans (le_max_right ..)
  · exact valid.trans (le_max_left ..)


theorem holdsAt_with_upper (theta : Theta4) (root : ThetaRoot) (strong : StrongTheta)
    (bank : VariableD9MarkerBanks.Banks) (pairBank : WideD9PairBanks.Banks)
    {n k Z J Y : ℕ} (width : 2*k ≤ 3945) (zlo : 191 ≤ Z) (zhi : Z ≤ 215) (zy : Z < Y)
    (ycap : Y ≤ 16384) (room : 4*Y < 2*k+3945)
    (low : 2*Y ≤ J) (high : J < 3*Y) (compat : J ≤ Z+2*Y)
    (lo : 2^(1956+k) ≤ (n^2+2*n)^4) (hi : (n^2+2*n)^4 ≤ 2^J)
    (columns : ℕ → Option Column)
    (checked : ∀ i ∈ Icc (Z/4) ((Y-1)/4), ∀ col, columns i = some col →
      VariableD9MarkerBanks.Checked bank (1956+k) Z i col)
    (boxes : Finset (ℕ×ℕ)) (choices : List Choice)
    (choiceChecks : ∀ c ∈ choices, WideD9PairBanks.Checked pairBank (1956+k) Z J Y c)
    (gross marks pairs : ℕ)
    (grossEq : grossWordAt k Z J Y = gross)
    (markReadout : markedWord k Z Y (analyticWord bank k Z Y columns) ≤ marks)
    (pairReadout : pairs ≤ refundWord k Z J Y boxes (analyticPrice Z J Y choices))
    (positive : (0:ℤ) < (gross:ℤ)-marks-dyadicSquareDebit (1956+k) Z scale+pairs) : HoldsAt n := by
  have height0 := (Nat.pow_le_pow_right (by decide : 0 < 2) (by omega : 1956 ≤ 1956+k)).trans lo
  have hn := WeightedFirstMarked.enough48 height0
  apply AdaptiveD9VariableLedger.holdsAt_with_upper theta root strong bank width zlo zhi zy ycap room low high compat lo hi
    columns checked boxes (analyticPrice Z J Y choices)
  · intro A hA b _
    simp only [mem_insert,mem_singleton] at hA
    exact price_sound theta root strong pairBank ((by decide : 1999 ≤ (2:ℕ)^48).trans hn) hA lo
      (by omega) choices choiceChecks b
  · have marker : (markedWord k Z Y (analyticWord bank k Z Y columns):ℤ) ≤ (marks:ℤ) := by exact_mod_cast markReadout
    have pair : (pairs:ℤ) ≤ (refundWord k Z J Y boxes (analyticPrice Z J Y choices):ℤ) := by
      exact_mod_cast pairReadout
    rw [grossEq]
    linarith

#print axioms holdsAt_with_upper

end

end OppermannP2.AdaptiveD9VariableReadouts
