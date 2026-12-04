module

public import LegendreP2.JointRefinedAnchor01
public import LegendreP2.JointRefinedAnchor02

@[expose] public section

namespace LegendreP2.Joint.Packed.Refined
set_option Elab.async false
set_option maxRecDepth 100000
set_option maxHeartbeats 0
set_option exponentiation.threshold 100000

namespace S16
jointRefinedBlock% 16 from anchor16
end S16

namespace S17
jointRefinedBlock% 17 from S16.output
end S17

namespace S18
jointRefinedBlock% 18 from S17.output
end S18

namespace S19
jointRefinedBlock% 19 from S18.output
end S19

namespace S20
jointRefinedBlock% 20 from S19.output
end S20

namespace S21
jointRefinedBlock% 21 from S20.output
end S21

namespace S22
jointRefinedBlock% 22 from S21.output
end S22

namespace S23
jointRefinedBlock% 23 from S22.output
end S23

namespace S24
jointRefinedBlock% 24 from S23.output
end S24

namespace S25
jointRefinedBlock% 25 from S24.output
end S25

namespace S26
jointRefinedBlock% 26 from S25.output
end S26

namespace S27
jointRefinedBlock% 27 from S26.output
end S27

namespace S28
jointRefinedBlock% 28 from S27.output
end S28

namespace S29
jointRefinedBlock% 29 from S28.output
end S29

namespace S30
jointRefinedBlock% 30 from S29.output
end S30

namespace S31
jointRefinedBlock% 31 from S30.output
end S31

theorem end32 : S31.output=anchor32 := rfl

end LegendreP2.Joint.Packed.Refined
