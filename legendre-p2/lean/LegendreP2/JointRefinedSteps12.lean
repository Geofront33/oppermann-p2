module

public import LegendreP2.JointRefinedAnchor12
public import LegendreP2.JointRefinedAnchor13

@[expose] public section

namespace LegendreP2.Joint.Packed.Refined
set_option Elab.async false
set_option maxRecDepth 100000
set_option maxHeartbeats 0
set_option exponentiation.threshold 100000

namespace S192
jointRefinedBlock% 192 from anchor192
end S192

namespace S193
jointRefinedBlock% 193 from S192.output
end S193

namespace S194
jointRefinedBlock% 194 from S193.output
end S194

namespace S195
jointRefinedBlock% 195 from S194.output
end S195

namespace S196
jointRefinedBlock% 196 from S195.output
end S196

namespace S197
jointRefinedBlock% 197 from S196.output
end S197

namespace S198
jointRefinedBlock% 198 from S197.output
end S198

namespace S199
jointRefinedBlock% 199 from S198.output
end S199

namespace S200
jointRefinedBlock% 200 from S199.output
end S200

namespace S201
jointRefinedBlock% 201 from S200.output
end S201

namespace S202
jointRefinedBlock% 202 from S201.output
end S202

namespace S203
jointRefinedBlock% 203 from S202.output
end S203

namespace S204
jointRefinedBlock% 204 from S203.output
end S204

namespace S205
jointRefinedBlock% 205 from S204.output
end S205

namespace S206
jointRefinedBlock% 206 from S205.output
end S206

namespace S207
jointRefinedBlock% 207 from S206.output
end S207

theorem end208 : S207.output=anchor208 := rfl

end LegendreP2.Joint.Packed.Refined
