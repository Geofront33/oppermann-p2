module

public import LegendreP2.JointRefinedAnchor03
public import LegendreP2.JointRefinedAnchor04

@[expose] public section

namespace LegendreP2.Joint.Packed.Refined
set_option Elab.async false
set_option maxRecDepth 100000
set_option maxHeartbeats 0
set_option exponentiation.threshold 100000

namespace S48
jointRefinedBlock% 48 from anchor48
end S48

namespace S49
jointRefinedBlock% 49 from S48.output
end S49

namespace S50
jointRefinedBlock% 50 from S49.output
end S50

namespace S51
jointRefinedBlock% 51 from S50.output
end S51

namespace S52
jointRefinedBlock% 52 from S51.output
end S52

namespace S53
jointRefinedBlock% 53 from S52.output
end S53

namespace S54
jointRefinedBlock% 54 from S53.output
end S54

namespace S55
jointRefinedBlock% 55 from S54.output
end S55

namespace S56
jointRefinedBlock% 56 from S55.output
end S56

namespace S57
jointRefinedBlock% 57 from S56.output
end S57

namespace S58
jointRefinedBlock% 58 from S57.output
end S58

namespace S59
jointRefinedBlock% 59 from S58.output
end S59

namespace S60
jointRefinedBlock% 60 from S59.output
end S60

namespace S61
jointRefinedBlock% 61 from S60.output
end S61

namespace S62
jointRefinedBlock% 62 from S61.output
end S62

namespace S63
jointRefinedBlock% 63 from S62.output
end S63

theorem end64 : S63.output=anchor64 := rfl

end LegendreP2.Joint.Packed.Refined
