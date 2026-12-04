import OppermannP2.Analytic.ButhePsiPowerMask

/-! Kernel replay of the first 1,281 prime-power jumps, through `10,000`. -/

namespace OppermannP2.ButheTransfer

open Real Chebyshev LegendreP2.CompletePrimes
open OppermannP2.ExplicitChebyshevButhe

set_option Elab.async false
set_option compiler.relaxedMetaCheck true
set_option maxRecDepth 16384
set_option maxHeartbeats 0

private abbrev lastSite : ℕ := 10007
private abbrev basisWidth : ℕ := (lastSite.sqrt + 1)

open Lean Elab Term in
elab "pilotPrimeMask%" : term =>
  pure (LegendreP2.ProofNumeral.encode (bits % 2 ^ (lastSite + 1)) 1024)

open Lean Elab Term in
elab "pilotBasisMask%" : term =>
  pure (toExpr (bits % 2 ^ basisWidth))

private def primeMask : ℕ := pilotPrimeMask%
private def basisMask : ℕ := pilotBasisMask%

private theorem primeMask_checked : bits % 2 ^ (lastSite + 1) = primeMask := by decide +kernel
private theorem basisMask_checked : bits % 2 ^ basisWidth = basisMask := by decide +kernel

open Lean Elab Term in
elab "pilotPowerMask%" : term =>
  pure (LegendreP2.ProofNumeral.encode (powerMask 0 lastSite primeMask basisMask) 1024)

private def powerMaskValue : ℕ := pilotPowerMask%

private theorem powerMask_checked :
    powerMask 0 lastSite primeMask basisMask = powerMaskValue := by decide +kernel

private theorem powerMask_correct : CorrectPowerMask 0 lastSite powerMaskValue := by
  rw [← powerMask_checked]
  apply correctPowerMask_of_primeViews
  · intro i hi
    have lim : i < limit := hi.trans_lt (by decide)
    rw [← primeMask_checked]
    simpa only [Nat.testBit_mod_two_pow, Nat.lt_succ_of_le hi, decide_true, Bool.true_and,
      Nat.zero_add] using bits_spec lim
  · intro i hi
    have h : i < basisWidth := Nat.lt_succ_of_le hi
    have lim : i < limit := h.trans (by decide +kernel)
    rw [← basisMask_checked]
    simpa only [Nat.testBit_mod_two_pow, h, decide_true, Bool.true_and] using bits_spec lim

open Lean Elab Term in
elab "pilotRows%" first:num last:num : term => do
  let mut rows : Array (ℕ × ℕ) := #[]
  for n in [first.getNat + 1:last.getNat + 1] do
    if powerMaskValue.testBit n then
      let p := n.minFac
      rows := rows.push (n, proposeGridBin (normalized p p.log2))
  return toExpr rows.toList

private def decodeRows (rows : List (ℕ × ℕ)) : List GapPsiRow :=
  rows.map fun (site, bin) => ⟨site, bin⟩

private abbrev start : GapPsiState := ⟨1, 0, 0⟩

private theorem start_verified : VerifiedGapPsi start := by
  refine ⟨by norm_num [GapPsiBounds], ?_⟩
  intro x low high
  simp only [Nat.cast_one] at high
  linarith only [low, high]

private abbrev state01 : GapPsiState := ⟨419, 17033981052323652, 17034674211791872⟩
private theorem through01 : VerifiedGapPsi state01 := by
  apply extendVerifiedGapPsi (data := decodeRows (pilotRows% 1 419))
    powerMask_correct (by decide) start_verified
  decide +kernel

private abbrev state02 : GapPsiState := ⟨1033, 42554537332537566, 42555923657595776⟩
private theorem through02 : VerifiedGapPsi state02 := by
  apply extendVerifiedGapPsi (data := decodeRows (pilotRows% 419 1033))
    powerMask_correct (by decide) through01
  decide +kernel

private abbrev state03 : GapPsiState := ⟨1741, 71659898336883414, 71661977830117504⟩
private theorem through03 : VerifiedGapPsi state03 := by
  apply extendVerifiedGapPsi (data := decodeRows (pilotRows% 1033 1741))
    powerMask_correct (by decide) through02
  decide +kernel

private abbrev state04 : GapPsiState := ⟨2467, 101691699068002833, 101694471730081088⟩
private theorem through04 : VerifiedGapPsi state04 := by
  apply extendVerifiedGapPsi (data := decodeRows (pilotRows% 1741 2467))
    powerMask_correct (by decide) through03
  decide +kernel

private abbrev state05 : GapPsiState := ⟨3299, 133874238458987910, 133877704291461760⟩
private theorem through05 : VerifiedGapPsi state05 := by
  apply extendVerifiedGapPsi (data := decodeRows (pilotRows% 2467 3299))
    powerMask_correct (by decide) through04
  decide +kernel

private abbrev state06 : GapPsiState := ⟨4073, 167155416130748487, 167159575134410432⟩
private theorem through06 : VerifiedGapPsi state06 := by
  apply extendVerifiedGapPsi (data := decodeRows (pilotRows% 3299 4073))
    powerMask_correct (by decide) through05
  decide +kernel

private abbrev state07 : GapPsiState := ⟨4931, 200879750520762066, 200884602695931776⟩
private theorem through07 : VerifiedGapPsi state07 := by
  apply extendVerifiedGapPsi (data := decodeRows (pilotRows% 4073 4931))
    powerMask_correct (by decide) through06
  decide +kernel

private abbrev state08 : GapPsiState := ⟨5743, 235675281494683068, 235680826842133248⟩
private theorem through08 : VerifiedGapPsi state08 := by
  apply extendVerifiedGapPsi (data := decodeRows (pilotRows% 4931 5743))
    powerMask_correct (by decide) through07
  decide +kernel

private abbrev state09 : GapPsiState := ⟨6607, 270933668429721198, 270939906949785728⟩
private theorem through09 : VerifiedGapPsi state09 := by
  apply extendVerifiedGapPsi (data := decodeRows (pilotRows% 5743 6607))
    powerMask_correct (by decide) through08
  decide +kernel

private abbrev state10 : GapPsiState := ⟨7517, 306801560474812527, 306808492167931072⟩
private theorem through10 : VerifiedGapPsi state10 := by
  apply extendVerifiedGapPsi (data := decodeRows (pilotRows% 6607 7517))
    powerMask_correct (by decide) through09
  decide +kernel

private abbrev state11 : GapPsiState := ⟨8387, 343055556293746365, 343063181160197440⟩
private theorem through11 : VerifiedGapPsi state11 := by
  apply extendVerifiedGapPsi (data := decodeRows (pilotRows% 7517 8387))
    powerMask_correct (by decide) through10
  decide +kernel

private abbrev state12 : GapPsiState := ⟨9283, 380276111198249538, 380284429238730368⟩
private theorem through12 : VerifiedGapPsi state12 := by
  apply extendVerifiedGapPsi (data := decodeRows (pilotRows% 8387 9283))
    powerMask_correct (by decide) through11
  decide +kernel

/-- Carry point and two exact logarithmic bounds for the next prime-power block. -/
abbrev psiGapPilotState : GapPsiState := ⟨10007, 410521713177132492, 410530592688647360⟩
theorem psiGapPilotVerified : VerifiedGapPsi psiGapPilotState := by
  apply extendVerifiedGapPsi (data := decodeRows (pilotRows% 9283 10007))
    powerMask_correct (by decide) through12
  decide +kernel

/-- The direct ψ band through 10,000. The last checked gap ends at 10,007. -/
theorem psiBand_direct_10000 : PsiBand 10000 0.81 := by
  intro x hx hi
  exact psiGapPilotVerified.2 x hx (hi.trans_lt (by norm_num [psiGapPilotState]))

end OppermannP2.ButheTransfer
