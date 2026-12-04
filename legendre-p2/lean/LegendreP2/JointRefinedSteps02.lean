module

public import LegendreP2.JointRefinedAnchor02
public import LegendreP2.JointRefinedAnchor03

@[expose] public section

namespace LegendreP2.Joint.Packed.Refined
set_option Elab.async false
set_option maxRecDepth 100000
set_option maxHeartbeats 0
set_option exponentiation.threshold 100000

namespace S32
jointRefinedBlock% 32 from anchor32
end S32

namespace S33
jointRefinedBlock% 33 from S32.output
end S33

namespace S34
jointRefinedBlock% 34 from S33.output
end S34

namespace S35
jointRefinedBlock% 35 from S34.output
end S35

namespace S36
jointRefinedBlock% 36 from S35.output
end S36

namespace S37
jointRefinedBlock% 37 from S36.output
end S37

namespace S38
jointRefinedBlock% 38 from S37.output
end S38

namespace S39
jointRefinedBlock% 39 from S38.output
end S39

namespace S40
jointRefinedBlock% 40 from S39.output
end S40

namespace S41
jointRefinedBlock% 41 from S40.output
end S41

namespace S42
jointRefinedBlock% 42 from S41.output
end S42

namespace S43
jointRefinedBlock% 43 from S42.output
end S43

namespace S44
jointRefinedBlock% 44 from S43.output
end S44

namespace S45
jointRefinedBlock% 45 from S44.output
end S45

namespace S46
jointRefinedBlock% 46 from S45.output
end S46

namespace S47
jointRefinedBlock% 47 from S46.output
end S47

theorem end48 : S47.output=anchor48 := rfl

end LegendreP2.Joint.Packed.Refined
