import OppermannP2.Analytic.VariableD9MarkerBanks.Column
import OppermannP2.Analytic.AdaptiveD9VariablePhysical
import OppermannP2.Analytic.WeightedFirstMarkedChecks
import OppermannP2.D9Margin

/-! A variable-score D9 certificate uses the old D3 bank, checked marker
columns at the chosen cutoff, and boxwise maximum of valid pair words. -/

namespace OppermannP2.AdaptiveD9VariableLedger

open Finset LegendreP2
open LegendreP2.DyadicPrimeMass (Theta4)
open ExplicitPrimeEstimates (ThetaRoot)
open AdaptiveD9SharpMass (StrongTheta)
open HalfTable (scale halfTableVolume)
open HalfTable.Packed.FirstD9Pairs (lifted lifted_sound)
open VariableD9MarkerBanks (Banks Checked word marker)
open AdaptiveD9VariablePhysical (refundWord refund_sound)
open FineD9 (initialWord markedBitWords ledgerPairs primePairBit)
open SievePointwise (dyadicSquareDebit)
open private WeightedFirstMarked.enough48 from OppermannP2.Analytic.WeightedFirstMarkedChecks

noncomputable section

set_option Elab.async false
set_option exponentiation.threshold 10000

def grossWordAt (k Z J Y : ℕ) : ℕ :=
  (scale-lifted k Z false 0)*initialWord J Y/scale

def grossWord (k Z Y : ℕ) : ℕ := grossWordAt k Z (1956+k+1) Y

def markedWord (k Z Y : ℕ) (analytic : ℕ → ℕ) : ℕ :=
  ∑ i ∈ Icc (Z/4) ((Y-1)/4), min (analytic i) (markedBitWords (lifted k Z) 0 Z Y i)

def analyticWord (bank : Banks) (k Z Y : ℕ)
    (columns : ℕ → Option WeightedFirstMarkedData.Column) (i : ℕ) : ℕ :=
  match columns i with
  | some col => word bank Z Y i col
  | none => markedBitWords (lifted k Z) 0 Z Y i

theorem holdsAt_with_upper (theta : Theta4) (root : ThetaRoot) (strong : StrongTheta) (bank : Banks)
    {n k Z J Y : ℕ} (width : 2*k ≤ 3945) (zlo : 191 ≤ Z) (zhi : Z ≤ 215) (zy : Z < Y)
    (ycap : Y ≤ 16384) (room : 4*Y < 2*k+3945)
    (low : 2*Y ≤ J) (high : J < 3*Y) (compat : J ≤ Z+2*Y)
    (lo : 2^(1956+k) ≤ (n^2+2*n)^4) (hi : (n^2+2*n)^4 ≤ 2^J)
    (columns : ℕ → Option WeightedFirstMarkedData.Column)
    (checked : ∀ i ∈ Icc (Z/4) ((Y-1)/4), ∀ col, columns i = some col → Checked bank (1956+k) Z i col)
    (boxes : Finset (ℕ×ℕ)) (credit : ℕ×ℕ → ℕ)
    (price : ∀ A ∈ ({n^2,n*(n+1)} : Finset ℕ), ∀ b ∈ boxes,
      (credit b:ℝ)*Y*halfTableVolume n Z ≤ (scale:ℝ)*
        ∑ r ∈ ledgerPairs Z J Y with primePairBit r = b,
          SieveMass.pairRefundMass n A J Y r)
    (margin : (0:ℤ) < (grossWordAt k Z J Y:ℤ) - markedWord k Z Y (analyticWord bank k Z Y columns) -
      dyadicSquareDebit (1956+k) Z scale + refundWord k Z J Y boxes credit) : HoldsAt n := by
  have first := (Nat.pow_le_pow_right (by decide : 0 < 2) (by omega : 1956 ≤ 1956+k)).trans lo
  have hn := WeightedFirstMarked.enough48 first
  have area : (n+1)^2-1 = n^2+2*n := by
    rw [show (n+1)^2 = n^2+2*n+1 by ring,Nat.add_sub_cancel]
  have height : 2^(1956+k) ≤ ((n+1)^2-1)^4 := area.symm ▸ lo
  refine FineD9.holdsAt_of_margin_with_upper (t:=lifted k Z) (F:=refundWord k Z J Y boxes credit)
    theta ((by decide : 1999 ≤ (2:ℕ)^48).trans hn) (by omega) zy lo hi low high compat
    (by decide : 0 ≤ 0) (by omega : 0 < 2*k+3945) (by omega)
    (analyticWord bank k Z Y columns)
    (fun _ _ => lifted_sound theta root width hn height zlo (by omega)) ?_ ?_ margin
  · intro A ha i h_i
    have hA : A=n^2 ∨ A=n*(n+1) := by simpa only [mem_insert,mem_singleton] using ha
    have iCap : i ≤ 4096 := by have h := (mem_Icc.mp h_i).2; omega
    cases selected : columns i with
    | none =>
      simpa only [analyticWord,selected] using FineD9.markedBitWords_sound theta
        ((by decide : 2 ≤ (2:ℕ)^48).trans hn) (by omega) zy h_i (by omega)
        (lifted_sound (A:=A) theta root width hn height zlo (by omega))
    | some col =>
      simpa only [analyticWord,selected] using marker theta root strong bank
        ((by decide : 40001 ≤ (2:ℕ)^48).trans hn) hA lo
        (by omega) (by omega) zhi zy h_i iCap col (checked i h_i col selected)
  · intro A ha
    have positive : 1 ≤ A := by
      have np : 0 < n := (by decide : 0 < (2:ℕ)^48).trans_le hn
      simp only [mem_insert,mem_singleton] at ha
      have hr : 0 < A := by rcases ha with rfl | rfl <;> positivity
      omega
    exact refund_sound (Z:=Z) (J:=J) (Y:=Y) theta root strong width
      (by omega) (by omega) (by omega) positive hn height boxes credit (price A ha)


theorem holdsAt (theta : Theta4) (root : ThetaRoot) (strong : StrongTheta) (bank : Banks)
    {n k Z Y : ℕ} (width : 2*k ≤ 3945) (zlo : 191 ≤ Z) (zhi : Z ≤ 215) (zy : Z < Y)
    (ycap : Y ≤ 16384) (room : 4*Y < 2*k+3945)
    (low : 2*Y ≤ 1956+k+1) (high : 1956+k+1 < 3*Y) (compat : 1956+k+1 ≤ Z+2*Y)
    (lo : 2^(1956+k) ≤ (n^2+2*n)^4) (hi : (n^2+2*n)^4 < 2^(1956+k+1))
    (columns : ℕ → Option WeightedFirstMarkedData.Column)
    (checked : ∀ i ∈ Icc (Z/4) ((Y-1)/4), ∀ col, columns i = some col → Checked bank (1956+k) Z i col)
    (boxes : Finset (ℕ×ℕ)) (credit : ℕ×ℕ → ℕ)
    (price : ∀ A ∈ ({n^2,n*(n+1)} : Finset ℕ), ∀ b ∈ boxes,
      (credit b:ℝ)*Y*halfTableVolume n Z ≤ (scale:ℝ)*
        ∑ r ∈ ledgerPairs Z (1956+k+1) Y with primePairBit r = b,
          SieveMass.pairRefundMass n A (1956+k+1:ℕ) Y r)
    (margin : (0:ℤ) < (grossWord k Z Y:ℤ) - markedWord k Z Y (analyticWord bank k Z Y columns) -
      dyadicSquareDebit (1956+k) Z scale + refundWord k Z (1956+k+1) Y boxes credit) : HoldsAt n :=
  holdsAt_with_upper theta root strong bank width zlo zhi zy ycap room low high compat lo hi.le
    columns checked boxes credit price margin

#print axioms holdsAt_with_upper
#print axioms holdsAt

end
end OppermannP2.AdaptiveD9VariableLedger
