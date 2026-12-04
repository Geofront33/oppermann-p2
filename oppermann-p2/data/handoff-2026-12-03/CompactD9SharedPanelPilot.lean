import OppermannP2.Analytic.AdaptiveD9CompactD3.Shared2182.Readout
import OppermannP2.Analytic.AdaptiveD9CompactD3.Shared2183.Readout
import OppermannP2.Analytic.AdaptiveD9CompactPhysical

namespace OppermannP2.AdaptiveD9SharedPanelPilot

open Finset HalfTable
open HalfTable.Packed.AdaptiveD9CompactD3
open AdaptiveD9CompactPhysical (boxWord)

set_option Elab.async false
set_option maxHeartbeats 0
set_option maxRecDepth 60000
set_option exponentiation.threshold 10000000

private noncomputable def pilotTables (a v : ℕ) : Table :=
  if a%2=0 then fun b s => Shared2182.Through252.tables v b (Shared2182.Readout.shift a+s)
  else fun b s => Shared2183.Through252.tables v b (Shared2183.Readout.shift a+s)

private def pilotWidth (a : ℕ) : ℕ :=
  if a%2=0 then 4397-Shared2182.Readout.shift a else 4397-Shared2183.Readout.shift a

theorem translated_sound {n A a v : ℕ} (hn : 2^48 ≤ n) (before : a ≤ 2183)
    (height : 2^a ≤ ((n+1)^2-1)^4) (fit : v∈Icc 193 252) :
    Bounds 0 n A (pilotWidth a) (quarterPrefix v) (pilotTables a v) := by
  by_cases even : a%2=0
  · simpa only [pilotWidth,pilotTables,ite_eq_left even] using
      Shared2182.Readout.translated (n:=n) (A:=A) hn (by omega : a≤2182) height v fit
  · simpa only [pilotWidth,pilotTables,ite_eq_right even] using
      Shared2183.Readout.translated (n:=n) (A:=A) hn before height v fit

private structure Endpoint where
  height : ℕ
  trim : ℕ
  gross : ℕ
  column : ℕ
  marked : ℕ
  left : ℕ
  right : ℕ
  paired : ℕ

private def endpoints (k : Fin 4) : Endpoint :=
  (#[⟨2110,1032,8387322090243,237,16872537118,51,52,898218724⟩,⟨2111,1032,8378861060434,237,16807529235,51,52,900173345⟩,⟨2122,1038,8390262223945,237,17204058712,51,52,908151222⟩,⟨2123,1038,8381845843480,237,17140565808,51,52,910083245⟩] : Array Endpoint)[k.val]

theorem gross_readouts (k : Fin 4) :
    let r := endpoints k
    (scale-pilotTables r.height 206 false 0)*FineD9.initialWord (r.height+1) r.trim/scale = r.gross := by
  fin_cases k <;> decide +kernel

theorem mark_readouts (k : Fin 4) :
    let r := endpoints k
    FineD9.markedBitWords (pilotTables r.height 206) 0 206 r.trim r.column = r.marked := by
  fin_cases k <;> decide +kernel

theorem pair_readouts (k : Fin 4) :
    let r := endpoints k
    boxWord (pilotTables r.height) (pilotWidth r.height) 206 (r.height+1) r.trim (r.left,r.right)=r.paired := by
  fin_cases k <;> decide +kernel

#print axioms translated_sound
#print axioms gross_readouts
#print axioms mark_readouts
#print axioms pair_readouts

end OppermannP2.AdaptiveD9SharedPanelPilot
