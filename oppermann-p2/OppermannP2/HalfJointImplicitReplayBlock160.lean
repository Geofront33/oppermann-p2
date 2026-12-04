import OppermannP2.HalfJointImplicitTrace
import OppermannP2.HalfJointImplicitDenseReplay

namespace OppermannP2.HalfJoint.ImplicitJoint.ReplayBlock160

open LegendreP2.Joint.Packed (State)

set_option Elab.async false
set_option maxRecDepth 100000
set_option maxHeartbeats 0

attribute [local irreducible] roughWord

implicitDenseStages% "joint-implicit15-dense-160.bin", 160, 32

noncomputable def values : ℕ → State
  | 0 => state160
  | 1 => state161
  | 2 => state162
  | 3 => state163
  | 4 => state164
  | 5 => state165
  | 6 => state166
  | 7 => state167
  | 8 => state168
  | 9 => state169
  | 10 => state170
  | 11 => state171
  | 12 => state172
  | 13 => state173
  | 14 => state174
  | 15 => state175
  | 16 => state176
  | 17 => state177
  | 18 => state178
  | 19 => state179
  | 20 => state180
  | 21 => state181
  | 22 => state182
  | 23 => state183
  | 24 => state184
  | 25 => state185
  | 26 => state186
  | 27 => state187
  | 28 => state188
  | 29 => state189
  | 30 => state190
  | 31 => state191
  | _ => state192

noncomputable def trace : StageTrace 160 32 where
  state := values
  step := by
    intro i hi
    interval_cases i
    · exact step160
    · exact step161
    · exact step162
    · exact step163
    · exact step164
    · exact step165
    · exact step166
    · exact step167
    · exact step168
    · exact step169
    · exact step170
    · exact step171
    · exact step172
    · exact step173
    · exact step174
    · exact step175
    · exact step176
    · exact step177
    · exact step178
    · exact step179
    · exact step180
    · exact step181
    · exact step182
    · exact step183
    · exact step184
    · exact step185
    · exact step186
    · exact step187
    · exact step188
    · exact step189
    · exact step190
    · exact step191

#print axioms trace

end OppermannP2.HalfJoint.ImplicitJoint.ReplayBlock160
