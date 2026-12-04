module

public import LegendreP2.JointRefinedAnchor13
public import LegendreP2.JointRefinedAnchor14

@[expose] public section

namespace LegendreP2.Joint.Packed.Refined
set_option Elab.async false
set_option maxRecDepth 100000
set_option maxHeartbeats 0
set_option exponentiation.threshold 100000

namespace S208
jointRefinedBlock% 208 from anchor208
end S208

namespace S209
jointRefinedBlock% 209 from S208.output
end S209

namespace S210
jointRefinedBlock% 210 from S209.output
end S210

namespace S211
jointRefinedBlock% 211 from S210.output
end S211

namespace S212
jointRefinedBlock% 212 from S211.output
end S212

namespace S213
jointRefinedBlock% 213 from S212.output
end S213

namespace S214
jointRefinedBlock% 214 from S213.output
end S214

namespace S215
jointRefinedBlock% 215 from S214.output
end S215

namespace S216
jointRefinedBlock% 216 from S215.output
end S216

namespace S217
jointRefinedBlock% 217 from S216.output
end S217

namespace S218
jointRefinedBlock% 218 from S217.output
end S218

namespace S219
jointRefinedBlock% 219 from S218.output
end S219

namespace S220
jointRefinedBlock% 220 from S219.output
end S220

namespace S221
jointRefinedBlock% 221 from S220.output
end S221

namespace S222
jointRefinedBlock% 222 from S221.output
end S222

namespace S223
jointRefinedBlock% 223 from S222.output
end S223

theorem end224 : S223.output=anchor224 := rfl

end LegendreP2.Joint.Packed.Refined
