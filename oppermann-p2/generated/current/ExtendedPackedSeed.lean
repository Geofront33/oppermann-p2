import ExtendedPackedRun

/-! Initialize the widened marked recurrence from certified ordinary words. -/

namespace OppermannP2.CoupledLattice.Packed.Extended

open LegendreP2 FiniteSieve SimdWords Simd.Cache
open HalfTerminalQuadratic
open CoupledSingleton (Frame anchor)
open private linear_projection from ExtendedMarkReadback

def seedState (reference last trim : ℕ) (ordinary : FiniteSieve.Packed.Pair) : Option State := do
  let length := FiniteFeeChord.latticeLength last
  let masks ← formControls last (reference+2-trim) 0 0 1
  let hard := projectHard last 0 ⟨ordinary.a,ordinary.b⟩
  let up ← linear (make length) hard masks.nextUp
  let neg ← linear (make length) hard masks.nextNeg
  return ⟨ordinary,⟨up,neg⟩,0⟩

theorem seedState_refines {reference last trim : ℕ} {ordinary : FiniteSieve.Packed.Pair} {seed : State}
    (capacity : last+1 ≤ 2^11) (top : FiniteFeeChord.latticeTop last=reference+511)
    (trimFits : trim ≤ reference+2) (checked : seedState reference last trim ordinary=some seed) :
    Rebased.Refines reference
      (Frame.seed (Simd.wordTable Simd.words ordinary) (Rebased.center reference trim)) (seed.frame last) := by
  simp only [seedState,bind,Option.bind_eq_some_iff,pure,Option.some.injEq] at checked
  obtain ⟨masks, formed, up, upper, neg, lower, rfl⟩ := checked
  have center_eq : ((reference+2-trim:ℕ):ℤ) = Rebased.center reference trim := by
    rw [Nat.cast_sub trimFits,Int.natCast_add]
    rfl
  refine ⟨fun _ _ => ⟨le_rfl,le_rfl⟩, ?_, ?_⟩
  · intro s _
    simp [Frame.seed, State.frame, frameOf, digit]
  · intro s live kept sign
    have physical : s≤FiniteFeeChord.latticeTop last := top ▸ live
    have present : s%32=0 ∨ s=FiniteFeeChord.latticeTop last := by simpa only [top, Rebased.kept32] using kept
    let i := FiniteFeeChord.latticeIndex last s
    have hi := FiniteFeeChord.latticeIndex_lt last s
    have address : FiniteFeeChord.latticeAddress last i=s := FiniteFeeChord.lattice_reaches physical present
    have coeffs := formControls_at capacity hi (by decide : 0<1) formed
    have pos : CoefficientAt i masks.nextUp (anchor (Rebased.center reference trim) (FiniteFeeChord.latticeAddress last i)) := by
      simpa only [stageResiduals, Nat.cast_zero, sub_zero, center_eq, CoefficientAt, PlaneAt] using coeffs.nextUp
    have neg : CoefficientAt i masks.nextNeg (-anchor (Rebased.center reference trim) (FiniteFeeChord.latticeAddress last i)) := by
      simpa only [stageResiduals, center_eq, CoefficientAt, PlaneAt] using coeffs.nextNeg
    have upEq := linear_projection (hard:=⟨ordinary.a,ordinary.b⟩) (offset:=0) capacity hi pos up upper
    have negEq := linear_projection (hard:=⟨ordinary.a,ordinary.b⟩) (offset:=0) capacity hi neg _ lower
    rw [Nat.add_zero, address] at upEq negEq
    cases sign
    · exact negEq.ge
    · exact upEq.ge

#print axioms seedState_refines

end OppermannP2.CoupledLattice.Packed.Extended
