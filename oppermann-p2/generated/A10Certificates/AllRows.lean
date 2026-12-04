import LegendreP2.ScoredModel.Prefix6369
import A10Certificates.Batch000_002
import A10Certificates.Batch003_005
import A10Certificates.Batch006_008
import A10Certificates.Batch009_011
import A10Certificates.Batch012_014
import A10Certificates.Batch015_017
import A10Certificates.Batch018_020
import A10Certificates.Batch021_023
import A10Certificates.Batch024_026
import A10Certificates.Batch027_029
import A10Certificates.Batch030_032
import A10Certificates.Batch033_035
import A10Certificates.Batch036_038
import A10Certificates.Batch039_041
import A10Certificates.Batch042_044
import A10Certificates.Batch045_045
import A10Certificates.Batch046_048
import A10Certificates.Batch049_051
import A10Certificates.Batch052_054
import A10Certificates.Batch055_057
import A10Certificates.Batch058_060
import A10Certificates.Batch061_063
import A10Certificates.Batch064_064
import A10Certificates.Batch065_067
import A10Certificates.Batch068_070
import A10Certificates.Batch071_073
import A10Certificates.Batch074_076
import A10Certificates.Batch077_079
import A10Certificates.Batch080_082
import A10Certificates.Batch083_085
import A10Certificates.Batch086_088
import A10Certificates.Batch089_091
import A10Certificates.Batch092_094
import A10Certificates.Batch095_097
import A10Certificates.Batch098_098
import A10Certificates.Batch099_101
import A10Certificates.Batch102_104
import A10Certificates.Batch105_107
import A10Certificates.Batch108_110
import A10Certificates.Batch111_113
import A10Certificates.Batch114_114
import A10Certificates.Batch115_117
import A10Certificates.Batch118_120
import A10Certificates.Batch121_123
import A10Certificates.Batch124_126
import A10Certificates.Batch127_128
import A10Certificates.Batch129_131
import A10Certificates.Batch132_134
import A10Certificates.Batch135_137
import A10Certificates.Batch138_140
import A10Certificates.Batch141_141
import A10Certificates.Batch142_144
import A10Certificates.Batch145_147
import A10Certificates.Batch148_150
import A10Certificates.Batch151_153
import A10Certificates.Batch154_156
import A10Certificates.Batch157_159
import A10Certificates.Batch160_162
import A10Certificates.Batch163_165
import A10Certificates.Batch166_168
import A10Certificates.Batch169_171
import A10Certificates.Batch172_174
import A10Certificates.Batch175_176
import A10Certificates.Batch177_179
import A10Certificates.Batch180_182
import A10Certificates.Batch183_185
import A10Certificates.Batch186_186
import A10Certificates.Batch187_189
import A10Certificates.Batch190_192
import A10Certificates.Batch193_195
import A10Certificates.Batch196_196
import A10Certificates.Batch197_199
import A10Certificates.Batch200_202
import A10Certificates.Batch203_205
import A10Certificates.Batch206_208
import A10Certificates.Batch209_211
import A10Certificates.Batch212_214
import A10Certificates.Batch215_217
import A10Certificates.Batch218_220
import A10Certificates.Batch221_223
import A10Certificates.Batch224_226
import A10Certificates.Batch227_229
import A10Certificates.Batch230_231
import A10Certificates.Batch232_234
import A10Certificates.Batch235_237
import A10Certificates.Batch238_239

namespace A10Certificates
open Lean Elab Tactic
open LegendreP2.ScoredSieve.Design OppermannP2.TailA10Upstream

elab "useA10Rows" : tactic => do
  let goals ← getGoals
  unless goals.length == 240 do throwError "expected 240 indexed slab goals"
  for (goal, index) in goals.zipIdx do
    let name := Name.str (Name.mkSimple "A10Certificates") s!"row{index}"
    let some (_, lhs, _) := (← getConstInfo name).type.bindingDomain!.eq?
      | throwError "missing entry equality for slab {index}"
    let some entry := lhs.appArg!.rawNatLit? | throwError "invalid entry for slab {index}"
    let model := (``LegendreP2.ScoredSieve.Model.at0).getPrefix
    goal.assign (mkApp (mkConst name) (mkConst (Name.str model s!"at{entry}")))
  setGoals []

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem all_rows : ∀ i < 240, Certified (Slabs.lo i) (Slabs.hi i) := by
  have rows : ∀ i : Fin 240, Certified (Slabs.lo i.val) (Slabs.hi i.val) := by
    intro i
    fin_cases i
    useA10Rows
  exact fun i hi => rows ⟨i, hi⟩

end A10Certificates
