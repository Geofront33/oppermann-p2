import OppermannP2.Analytic.AdaptiveMarkedHarmonic
import OppermannP2.Analytic.AdaptivePackedWideError

/-! The archive proposes marked words. The kernel recomputes the harmonic
part from the certified adaptive state and the reciprocal-mass word. -/

namespace OppermannP2.AdaptivePackedMarkedHarmonics

open Finset Lean Elab Term
open HalfTable.Packed (read)
open HalfTable (quarterPrefix halfTableVolume)
open AdaptivePackedWidePlan (orders)
open AdaptiveMarkedHarmonic (harmonicWord)
open private lines parseNat from OppermannP2.Analytic.AdaptiveTrace

structure MarkWords where
  level : ℕ
  harmonic : ℕ
  spatial : ℕ
  physical : ℕ
  deriving Inhabited

elab "adaptiveMarkedWords% " path:str : term => do
  let raw ← lines path.getString
  let ty := Lean.mkConst ``MarkWords
  let mut words := #[]
  for row in raw do
    let [i, level, lo, hi, h, s, p, c] := row | throwError "invalid marked word row"
    let i ← parseNat i
    let lo ← parseNat lo
    let hi ← parseNat hi
    let level ← parseNat level
    let h ← parseNat h
    let s ← parseNat s
    let p ← parseNat p
    let c ← parseNat c
    if i != 47+words.size || lo != FineD9.markedBitLo 190 i ||
       hi != FineD9.markedBitHi 955 i || c != min (h+s) p then
      throwError "marked ledger addresses or minimum disagree at bit {i}"
    words := words.push (mkApp4 (Lean.mkConst ``MarkWords.mk)
      (mkRawNatLit level) (mkRawNatLit h) (mkRawNatLit s) (mkRawNatLit p))
  if words.size != 192 then throwError "marked ledger must contain 192 bits"
  return ← Meta.mkArrayLit ty words.toList

private def words : Array MarkWords := adaptiveMarkedWords% "data/first-d9-mark-words.tsv"

def archive (i : ℕ) : MarkWords := words[i-47]?.getD default
noncomputable def relative (i : ℕ) : ℕ :=
  HalfTable.Packed.read AdaptivePackedWideError.row190 true (archive i).level ⌈/⌉ 32

noncomputable def derived (i : ℕ) : ℕ :=
  harmonicWord (FineD9.markedBitLo 190 i) (FineD9.markedBitHi 955 i) (relative i)

set_option maxRecDepth 60000 in
set_option maxHeartbeats 0 in
private theorem all_harmonic :
    ∀ t : Fin 192, (archive (47+t.val)).level < 833 ∧
      derived (47+t.val) = (archive (47+t.val)).harmonic := by
  decide +kernel

theorem harmonic_at {i : ℕ} (hi : i ∈ Icc 47 238) :
    (archive i).level < 833 ∧ derived i = (archive i).harmonic := by
  obtain ⟨lo, hi⟩ := mem_Icc.mp hi
  have h := all_harmonic ⟨i-47, by omega⟩
  rwa [show 47+(i-47) = i by omega] at h

/-- An analytic rectangle bound suffices to recover the marked price
of any checked bin on either translated half. -/
theorem cofactor_of_spatial (theta : LegendreP2.DyadicPrimeMass.Theta4)
    (root : ExplicitPrimeEstimates.ThetaRoot) (n A : ℕ) {i spatial : ℕ}
    (hi : i ∈ Icc 47 238)
    (rectangle : |halfTentRectangle n A
        (FinePrimeMass.block (FineD9.markedBitLo 190 i) (FineD9.markedBitHi 955 i))
        (AdaptiveWindow.moduli (AdaptiveReplay.rows orders 190 true (archive i).level))
        AdaptiveFirstMark.weight AdaptiveWindow.sign| ≤
        AdaptiveWords.profileValue spatial * halfTableVolume n 190) :
    AdaptiveFirstLedger.MarkBlockBound n A (FineD9.markedBitLo 190 i) (FineD9.markedBitHi 955 i)
      ((archive i).harmonic + spatial) := by
  obtain ⟨width, checked⟩ := harmonic_at hi
  obtain ⟨lower, upper⟩ := mem_Icc.mp hi
  have ordered : FineD9.markedBitLo 190 i < FineD9.markedBitHi 955 i := by
    unfold FineD9.markedBitLo FineD9.markedBitHi
    omega
  have span : FineD9.markedBitHi 955 i ≤ FineD9.markedBitLo 190 i+16 := by
    unfold FineD9.markedBitLo FineD9.markedBitHi
    omega
  have logLower : 26 ≤ 69*FineD9.markedBitLo 190 i/1600 := by
    unfold FineD9.markedBitLo
    omega
  have cutoff : FineD9.markedBitHi 955 i ≤ 4*955 := min_le_left _ _
  have brackets := AdaptiveReplay.brackets root orders (by decide : 190 ≤ 248)
  rw [show AdaptiveReplay.primePrefix 190 = quarterPrefix 190 from
    AdaptiveReplay.prefix_eq_primesBelow (by decide)] at brackets
  have bound := AdaptivePackedWideError.harmonic_of_lane root true width
  rw [show AdaptiveBracket.direction true = 1 by rfl, one_mul] at bound
  have mark := AdaptiveMarkedHarmonic.cofactor_word theta n A ordered span logLower cutoff
    brackets bound rectangle
  change AdaptiveFirstLedger.MarkBlockBound n A _ _ (derived i + spatial) at mark
  rwa [checked] at mark

end OppermannP2.AdaptivePackedMarkedHarmonics
