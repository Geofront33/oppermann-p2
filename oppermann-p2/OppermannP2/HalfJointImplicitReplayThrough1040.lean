import OppermannP2.HalfJointImplicitReplayBlock0
import OppermannP2.HalfJointImplicitReplayBlock16
import OppermannP2.HalfJointImplicitReplayBlock32
import OppermannP2.HalfJointImplicitReplayBlock64
import OppermannP2.HalfJointImplicitReplayBlock96
import OppermannP2.HalfJointImplicitReplayBlock128
import OppermannP2.HalfJointImplicitReplayBlock160
import OppermannP2.HalfJointImplicitReplayBlock192
import OppermannP2.HalfJointImplicitReplayBlock224
import OppermannP2.HalfJointImplicitReplayBlock256
import OppermannP2.HalfJointImplicitReplayBlock288
import OppermannP2.HalfJointImplicitReplayBlock320
import OppermannP2.HalfJointImplicitReplayBlock352
import OppermannP2.HalfJointImplicitReplayBlock384
import OppermannP2.HalfJointImplicitReplayBlock416
import OppermannP2.HalfJointImplicitReplayBlock448
import OppermannP2.HalfJointImplicitReplayBlock480
import OppermannP2.HalfJointImplicitReplayBlock512
import OppermannP2.HalfJointImplicitReplayBlock544
import OppermannP2.HalfJointImplicitReplayBlock576
import OppermannP2.HalfJointImplicitReplayBlock608
import OppermannP2.HalfJointImplicitReplayBlock640
import OppermannP2.HalfJointImplicitReplayBlock672
import OppermannP2.HalfJointImplicitReplayBlock704
import OppermannP2.HalfJointImplicitReplayBlock736
import OppermannP2.HalfJointImplicitReplayBlock768
import OppermannP2.HalfJointImplicitReplayBlock800
import OppermannP2.HalfJointImplicitReplayBlock832
import OppermannP2.HalfJointImplicitReplayBlock864
import OppermannP2.HalfJointImplicitReplayBlock896
import OppermannP2.HalfJointImplicitReplayBlock928
import OppermannP2.HalfJointImplicitReplayBlock960
import OppermannP2.HalfJointImplicitReplayBlock992
import OppermannP2.HalfJointImplicitReplayBlock1024

namespace OppermannP2.HalfJoint.ImplicitJoint.Prefix1040

open LegendreP2.Joint.Packed

set_option Elab.async false
set_option maxRecDepth 100000
set_option maxHeartbeats 0

attribute [local irreducible] roughWord

noncomputable def traceThrough16 : StageTrace 0 16 := ReplayBlock0.trace

private theorem seam16 : traceThrough16.state 16 = ReplayBlock16.trace.state 0 := by rfl

noncomputable def traceThrough32 : StageTrace 0 32 := traceThrough16.append ReplayBlock16.trace seam16

private theorem seam32 : traceThrough32.state 32 = ReplayBlock32.trace.state 0 := by rfl

noncomputable def traceThrough64 : StageTrace 0 64 := traceThrough32.append ReplayBlock32.trace seam32

private theorem seam64 : traceThrough64.state 64 = ReplayBlock64.trace.state 0 := by rfl

noncomputable def traceThrough96 : StageTrace 0 96 := traceThrough64.append ReplayBlock64.trace seam64

private theorem seam96 : traceThrough96.state 96 = ReplayBlock96.trace.state 0 := by rfl

noncomputable def traceThrough128 : StageTrace 0 128 := traceThrough96.append ReplayBlock96.trace seam96

private theorem seam128 : traceThrough128.state 128 = ReplayBlock128.trace.state 0 := by rfl

noncomputable def traceThrough160 : StageTrace 0 160 := traceThrough128.append ReplayBlock128.trace seam128

private theorem seam160 : traceThrough160.state 160 = ReplayBlock160.trace.state 0 := by rfl

noncomputable def traceThrough192 : StageTrace 0 192 := traceThrough160.append ReplayBlock160.trace seam160

private theorem seam192 : traceThrough192.state 192 = ReplayBlock192.trace.state 0 := by rfl

noncomputable def traceThrough224 : StageTrace 0 224 := traceThrough192.append ReplayBlock192.trace seam192

private theorem seam224 : traceThrough224.state 224 = ReplayBlock224.trace.state 0 := by rfl

noncomputable def traceThrough256 : StageTrace 0 256 := traceThrough224.append ReplayBlock224.trace seam224

private theorem seam256 : traceThrough256.state 256 = ReplayBlock256.trace.state 0 := by rfl

noncomputable def traceThrough288 : StageTrace 0 288 := traceThrough256.append ReplayBlock256.trace seam256

private theorem seam288 : traceThrough288.state 288 = ReplayBlock288.trace.state 0 := by rfl

noncomputable def traceThrough320 : StageTrace 0 320 := traceThrough288.append ReplayBlock288.trace seam288

private theorem seam320 : traceThrough320.state 320 = ReplayBlock320.trace.state 0 := by rfl

noncomputable def traceThrough352 : StageTrace 0 352 := traceThrough320.append ReplayBlock320.trace seam320

private theorem seam352 : traceThrough352.state 352 = ReplayBlock352.trace.state 0 := by rfl

noncomputable def traceThrough384 : StageTrace 0 384 := traceThrough352.append ReplayBlock352.trace seam352

private theorem seam384 : traceThrough384.state 384 = ReplayBlock384.trace.state 0 := by rfl

noncomputable def traceThrough416 : StageTrace 0 416 := traceThrough384.append ReplayBlock384.trace seam384

private theorem seam416 : traceThrough416.state 416 = ReplayBlock416.trace.state 0 := by rfl

noncomputable def traceThrough448 : StageTrace 0 448 := traceThrough416.append ReplayBlock416.trace seam416

private theorem seam448 : traceThrough448.state 448 = ReplayBlock448.trace.state 0 := by rfl

noncomputable def traceThrough480 : StageTrace 0 480 := traceThrough448.append ReplayBlock448.trace seam448

private theorem seam480 : traceThrough480.state 480 = ReplayBlock480.trace.state 0 := by rfl

noncomputable def traceThrough512 : StageTrace 0 512 := traceThrough480.append ReplayBlock480.trace seam480

private theorem seam512 : traceThrough512.state 512 = ReplayBlock512.trace.state 0 := by rfl

noncomputable def traceThrough544 : StageTrace 0 544 := traceThrough512.append ReplayBlock512.trace seam512

private theorem seam544 : traceThrough544.state 544 = ReplayBlock544.trace.state 0 := by rfl

noncomputable def traceThrough576 : StageTrace 0 576 := traceThrough544.append ReplayBlock544.trace seam544

private theorem seam576 : traceThrough576.state 576 = ReplayBlock576.trace.state 0 := by rfl

noncomputable def traceThrough608 : StageTrace 0 608 := traceThrough576.append ReplayBlock576.trace seam576

private theorem seam608 : traceThrough608.state 608 = ReplayBlock608.trace.state 0 := by rfl

noncomputable def traceThrough640 : StageTrace 0 640 := traceThrough608.append ReplayBlock608.trace seam608

private theorem seam640 : traceThrough640.state 640 = ReplayBlock640.trace.state 0 := by rfl

noncomputable def traceThrough672 : StageTrace 0 672 := traceThrough640.append ReplayBlock640.trace seam640

private theorem seam672 : traceThrough672.state 672 = ReplayBlock672.trace.state 0 := by rfl

noncomputable def traceThrough704 : StageTrace 0 704 := traceThrough672.append ReplayBlock672.trace seam672

private theorem seam704 : traceThrough704.state 704 = ReplayBlock704.trace.state 0 := by rfl

noncomputable def traceThrough736 : StageTrace 0 736 := traceThrough704.append ReplayBlock704.trace seam704

private theorem seam736 : traceThrough736.state 736 = ReplayBlock736.trace.state 0 := by rfl

noncomputable def traceThrough768 : StageTrace 0 768 := traceThrough736.append ReplayBlock736.trace seam736

private theorem seam768 : traceThrough768.state 768 = ReplayBlock768.trace.state 0 := by rfl

noncomputable def traceThrough800 : StageTrace 0 800 := traceThrough768.append ReplayBlock768.trace seam768

private theorem seam800 : traceThrough800.state 800 = ReplayBlock800.trace.state 0 := by rfl

noncomputable def traceThrough832 : StageTrace 0 832 := traceThrough800.append ReplayBlock800.trace seam800

private theorem seam832 : traceThrough832.state 832 = ReplayBlock832.trace.state 0 := by rfl

noncomputable def traceThrough864 : StageTrace 0 864 := traceThrough832.append ReplayBlock832.trace seam832

private theorem seam864 : traceThrough864.state 864 = ReplayBlock864.trace.state 0 := by rfl

noncomputable def traceThrough896 : StageTrace 0 896 := traceThrough864.append ReplayBlock864.trace seam864

private theorem seam896 : traceThrough896.state 896 = ReplayBlock896.trace.state 0 := by rfl

noncomputable def traceThrough928 : StageTrace 0 928 := traceThrough896.append ReplayBlock896.trace seam896

private theorem seam928 : traceThrough928.state 928 = ReplayBlock928.trace.state 0 := by rfl

noncomputable def traceThrough960 : StageTrace 0 960 := traceThrough928.append ReplayBlock928.trace seam928

private theorem seam960 : traceThrough960.state 960 = ReplayBlock960.trace.state 0 := by rfl

noncomputable def traceThrough992 : StageTrace 0 992 := traceThrough960.append ReplayBlock960.trace seam960

private theorem seam992 : traceThrough992.state 992 = ReplayBlock992.trace.state 0 := by rfl

noncomputable def traceThrough1024 : StageTrace 0 1024 := traceThrough992.append ReplayBlock992.trace seam992

private theorem seam1024 : traceThrough1024.state 1024 = ReplayBlock1024.trace.state 0 := by rfl

noncomputable def traceThrough1040 : StageTrace 0 1040 := traceThrough1024.append ReplayBlock1024.trace seam1024

theorem trace_started : Family.start roughWord = some ((traceThrough1040).state 0) := by
  change Family.start roughWord = some Stages00.state0
  exact Stages00.started

#print axioms traceThrough1040
#print axioms trace_started

end OppermannP2.HalfJoint.ImplicitJoint.Prefix1040
