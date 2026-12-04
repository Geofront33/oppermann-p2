module

public import LegendreP2.DyadicSmoothData

@[expose] public section
namespace LegendreP2.DyadicSmooth.Mesh
set_option maxHeartbeats 0 in
set_option maxRecDepth 10000 in
theorem checked100 : row100.all Entry.passes = true := by decide +kernel
end LegendreP2.DyadicSmooth.Mesh
