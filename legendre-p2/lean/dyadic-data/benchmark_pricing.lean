module

public import LegendreP2.DyadicCompactPacked
public import LegendreP2.DyadicSnapshot385

@[expose] public section

namespace LegendreP2.DyadicBlockMachine.Trace.PricingBenchmark
open Compact Rosser.Groups.ModelBank.Full
set_option maxRecDepth 200000
set_option maxHeartbeats 0
set_option Elab.async false

/-- Sixteen actual marked prime bins, covering the beginning, middle and end
of height 954. The compact records contain 906 charged modulus rectangles. -/
def sample : Rows := compactHeight% 954
def ordinary := Compact.indexOK 3816 sample (Snapshot.err Cut385.data) (Snapshot.profile Cut385.data)

#time certifyHeight% ordinary,0,4 as ordinaryA
#time certifyHeight% ordinary,110,4 as ordinaryB
#time certifyHeight% ordinary,250,4 as ordinaryC
#time certifyHeight% ordinary,347,4 as ordinaryD

#time certifyLiteralHeight% 3816,sample,(Snapshot.err Cut385.data),(Snapshot.profile Cut385.data),0,4 as literalA
#time certifyLiteralHeight% 3816,sample,(Snapshot.err Cut385.data),(Snapshot.profile Cut385.data),110,4 as literalB
#time certifyLiteralHeight% 3816,sample,(Snapshot.err Cut385.data),(Snapshot.profile Cut385.data),250,4 as literalC
#time certifyLiteralHeight% 3816,sample,(Snapshot.err Cut385.data),(Snapshot.profile Cut385.data),347,4 as literalD

#time certifyPackedPrices% 3816,sample,(Snapshot.err Cut385.data),(Snapshot.profile Cut385.data),0,4 as packedA
#time certifyPackedPrices% 3816,sample,(Snapshot.err Cut385.data),(Snapshot.profile Cut385.data),110,4 as packedB
#time certifyPackedPrices% 3816,sample,(Snapshot.err Cut385.data),(Snapshot.profile Cut385.data),250,4 as packedC
#time certifyPackedPrices% 3816,sample,(Snapshot.err Cut385.data),(Snapshot.profile Cut385.data),347,4 as packedD

#print axioms packedD
end LegendreP2.DyadicBlockMachine.Trace.PricingBenchmark
