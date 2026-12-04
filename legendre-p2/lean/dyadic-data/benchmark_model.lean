module

public import LegendreP2.DyadicCompactPacked
public import LegendreP2.DyadicDirectSnapshot
public import LegendreP2.DyadicFrontBatch

@[expose] public section

namespace LegendreP2.DyadicBlockMachine.Trace.ModelBenchmark
set_option maxRecDepth 200000
set_option maxHeartbeats 0
set_option Elab.async false

def bins954 : Rows := compactHeight% 954

namespace Fieldwise
open FrontReplay
#time prepareFrontModel 385
#time certifyPackedPrices% 3816,bins954,(Snapshot.err modelData),(Snapshot.profile modelData),0,4 as partA
#time certifyPackedPrices% 3816,bins954,(Snapshot.err modelData),(Snapshot.profile modelData),110,4 as partB
#time certifyPackedPrices% 3816,bins954,(Snapshot.err modelData),(Snapshot.profile modelData),250,4 as partC
#time certifyPackedPrices% 3816,bins954,(Snapshot.err modelData),(Snapshot.profile modelData),347,4 as partD
end Fieldwise

namespace WholeColumns
open DirectSnapshot
#time prepareDirectModel 385
#time certifyPackedPrices% 3816,bins954,(DirectSnapshot.err modelData),(DirectSnapshot.profile modelData),0,4 as partA
#time certifyPackedPrices% 3816,bins954,(DirectSnapshot.err modelData),(DirectSnapshot.profile modelData),110,4 as partB
#time certifyPackedPrices% 3816,bins954,(DirectSnapshot.err modelData),(DirectSnapshot.profile modelData),250,4 as partC
#time certifyPackedPrices% 3816,bins954,(DirectSnapshot.err modelData),(DirectSnapshot.profile modelData),347,4 as partD
#print axioms tableAt
#print axioms partD
end WholeColumns
end LegendreP2.DyadicBlockMachine.Trace.ModelBenchmark
