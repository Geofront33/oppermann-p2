module

public import LegendreP2.GreavesFullSeedWords
public import LegendreP2.GreavesSoftRowsTrace
public meta import LegendreP2.GreavesFullSeedWords

@[expose] public section

set_option compiler.relaxedMetaCheck true

namespace LegendreP2.Greaves.JointWheel
open FiniteSieve
open FiniteSieve.Packed (Pair)
open Lean Elab Term

elab "jointWheelInitial%" : term => do
  let w:=Wheel.Full.PackedSeed.extended 2464
  return mkApp2 (mkConst ``Pair.mk) (mkNatLit w.a) (mkNatLit w.b)

noncomputable def initial : Pair := jointWheelInitial%

set_option exponentiation.threshold 100000 in
theorem initial_eq : initial=Wheel.Full.PackedSeed.extended 2464 := rfl

end LegendreP2.Greaves.JointWheel
