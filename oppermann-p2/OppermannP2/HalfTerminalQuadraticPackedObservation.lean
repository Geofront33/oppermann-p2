import OppermannP2.HalfTerminalQuadraticPackedRun
import OppermannP2.HalfTerminalQuadraticPackedBatch

/-! Compare one entire address column against the shared caps for its span. -/

namespace OppermannP2.HalfTerminalQuadratic

open LegendreP2 LegendreP2.FiniteSieve SimdWords
open LegendreP2.Joint (linear)
open LegendreP2.Joint.Packed (Expr view minimum_get)
open LegendreP2.Joint.Terminal.Machine (fastShared fastShared_get unitValue)

set_option Elab.async false

private def offerExpr (span : ℕ) : Expr := .add (.get 4 0) (.hard (.num span) 2 3 0)

private def observationRegisters (coordinate : ℕ) (stage : PackedStage) : ℕ → ℕ :=
  PackedStage.registers coordinate ⟨0,0⟩ stage stage.hard 0 0 0 0 0

def PackedStage.checkSpan (count coordinate : ℕ) (stage : PackedStage) (span caps : ℕ) : Option Bool := do
  let prices ← fastShared count (observationRegisters coordinate stage) (offerExpr span)
  let limited ← guardedMin count prices caps
  return prices == limited

theorem PackedStage.checkSpan_sound {stage : PackedStage} {count coordinate span caps i : ℕ}
    (size : count≤34176) (live : i < count) (coord : view coordinate i=i)
    (checked : stage.checkSpan count coordinate span caps=some true) :
    rawOffer stage.read (2*i) span ≤ view caps i := by
  simp only [PackedStage.checkSpan,bind,pure,Option.bind_eq_some_iff,Option.some.injEq,beq_iff_eq] at checked
  obtain ⟨prices,priced,limited,compared,rfl⟩ := checked
  have values := fastShared_get (observationRegisters coordinate stage) (offerExpr span) size live coord priced
  have minimum := minimum_get compared live
  have inequality : view prices i ≤ view caps i := by omega
  rw [values] at inequality
  simpa only [offerExpr,unitValue,Nat.add_zero,ite_eq_left live,observationRegisters,PackedStage.registers,
    linear,ite_eq_left (Int.natCast_nonneg _),rawOffer,PackedStage.read,PackedStage.word,PackedStage.channel,
    view,ite_true,show 2*i/2=i by omega] using inequality

def packedCap (caps : ℕ → ℕ → ℕ) (key : ReadKey) : ℤ := view (caps key.stage key.span) (key.address/2)

theorem packedCap_faithful {count coordinate : ℕ} {trace : ℕ → PackedStage} {caps : ℕ → ℕ → ℕ}
    {key : ReadKey} (size : count≤34176) (even : 2 ∣ key.address) (fit : key.address/2 < count)
    (coord : view coordinate (key.address/2)=key.address/2)
    (checked : (trace key.stage).checkSpan count coordinate key.span (caps key.stage key.span)=some true) :
    ReadKey.raw (fun k => (trace k).read) key ≤ packedCap caps key := by
  unfold ReadKey.raw packedCap
  have address : 2*(key.address/2)=key.address := by omega
  have actual := PackedStage.checkSpan_sound size fit coord checked
  rwa [address] at actual

/-- The same checked cap column serves every address at a fixed stage and span. -/
theorem checkCoveredPackedBatch_sound {count coordinate : ℕ} {trace : ℕ → PackedStage}
    {caps : ℕ → ℕ → ℕ} {batch : Array ReadBlock} {required : List ReadDemand}
    {routes : List ReadRoute} (size : count≤34176)
    (coordinates : ∀ i < count, view coordinate i=i)
    (addresses : ∀ block∈batch.toList, 2∣block.key.address ∧ block.key.address/2 < count)
    (columns : ∀ block∈batch.toList,
      (trace block.key.stage).checkSpan count coordinate block.key.span
        (caps block.key.stage block.key.span)=some true)
    (checked : checkCoveredReadBatch (packedCap caps) batch required routes=true) :
    (batch.toList.map ReadBlock.key).Nodup ∧ ∀ demand∈required,
      roundedOffer (trace demand.stage).read demand.query.lo demand.query.hi demand.query.score
        demand.query.offset ≤ demand.query.fee := by
  refine checkCoveredReadBatch_sound (words:=fun stage => (trace stage).read) checked ?_
  intro block included
  obtain ⟨even,fit⟩ := addresses block included
  exact packedCap_faithful size even fit (coordinates _ fit) (columns block included)

#print axioms PackedStage.checkSpan_sound
#print axioms packedCap_faithful
#print axioms checkCoveredPackedBatch_sound

end OppermannP2.HalfTerminalQuadratic
