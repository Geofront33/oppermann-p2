import OppermannP2.HalfGreavesMixedRow43High4

namespace OppermannP2.HalfGreaves.MixedFamily.MixedRow43

set_option Elab.async false
set_option maxRecDepth 50000
set_option maxHeartbeats 0
set_option exponentiation.threshold 100000

open Reduced (lowPart joinLow highAcc joinHigh)

set_option maxHeartbeats 0 in
private theorem high1792 : highAcc rowCost 1792 128 (250409026281, 207651995933) = (251179871400, 214524707102) := 
  MixedPhysical.highAccWidth8_readout (r:=row) (bounds:=bounds) (a:=224) (n:=16)
    (state:=(250409026281, 207651995933)) (result:=(251179871400, 214524707102)) (by decide) (by decide +kernel)

theorem throughHigh1792 : highAcc rowCost 1792 7808 (0,0) = (251179871400, 214524707102) :=
  @joinHigh rowCost 1792 128 7680 (0,0) (250409026281, 207651995933) (251179871400, 214524707102) throughHigh1920 high1792

set_option maxHeartbeats 0 in
private theorem high1664 : highAcc rowCost 1664 128 (251179871400, 214524707102) = (251945980040, 221612449059) := 
  MixedPhysical.highAccWidth8_readout (r:=row) (bounds:=bounds) (a:=208) (n:=16)
    (state:=(251179871400, 214524707102)) (result:=(251945980040, 221612449059)) (by decide) (by decide +kernel)

theorem throughHigh1664 : highAcc rowCost 1664 7936 (0,0) = (251945980040, 221612449059) :=
  @joinHigh rowCost 1664 128 7808 (0,0) (251179871400, 214524707102) (251945980040, 221612449059) throughHigh1792 high1664

set_option maxHeartbeats 0 in
private theorem high1536 : highAcc rowCost 1536 128 (251945980040, 221612449059) = (252699484920, 228927174612) := 
  MixedPhysical.highAccWidth8_readout (r:=row) (bounds:=bounds) (a:=192) (n:=16)
    (state:=(251945980040, 221612449059)) (result:=(252699484920, 228927174612)) (by decide) (by decide +kernel)

theorem throughHigh1536 : highAcc rowCost 1536 8064 (0,0) = (252699484920, 228927174612) :=
  @joinHigh rowCost 1536 128 7936 (0,0) (251945980040, 221612449059) (252699484920, 228927174612) throughHigh1664 high1536

set_option maxHeartbeats 0 in
private theorem high1408 : highAcc rowCost 1408 128 (252699484920, 228927174612) = (253402945959, 236482134432) := 
  MixedPhysical.highAccWidth8_readout (r:=row) (bounds:=bounds) (a:=176) (n:=16)
    (state:=(252699484920, 228927174612)) (result:=(253402945959, 236482134432)) (by decide) (by decide +kernel)

theorem throughHigh1408 : highAcc rowCost 1408 8192 (0,0) = (253402945959, 236482134432) :=
  @joinHigh rowCost 1408 128 8064 (0,0) (252699484920, 228927174612) (253402945959, 236482134432) throughHigh1536 high1408

set_option maxHeartbeats 0 in
private theorem high1280 : highAcc rowCost 1280 128 (253402945959, 236482134432) = (254242426698, 244293339914) := 
  MixedPhysical.highAccWidth8_readout (r:=row) (bounds:=bounds) (a:=160) (n:=16)
    (state:=(253402945959, 236482134432)) (result:=(254242426698, 244293339914)) (by decide) (by decide +kernel)

theorem throughHigh1280 : highAcc rowCost 1280 8320 (0,0) = (254242426698, 244293339914) :=
  @joinHigh rowCost 1280 128 8192 (0,0) (253402945959, 236482134432) (254242426698, 244293339914) throughHigh1408 high1280

set_option maxHeartbeats 0 in
private theorem high1152 : highAcc rowCost 1152 128 (254242426698, 244293339914) = (255214893393, 252381464280) := 
  MixedPhysical.highAccWidth8_readout (r:=row) (bounds:=bounds) (a:=144) (n:=16)
    (state:=(254242426698, 244293339914)) (result:=(255214893393, 252381464280)) (by decide) (by decide +kernel)

theorem throughHigh1152 : highAcc rowCost 1152 8448 (0,0) = (255214893393, 252381464280) :=
  @joinHigh rowCost 1152 128 8320 (0,0) (254242426698, 244293339914) (255214893393, 252381464280) throughHigh1280 high1152

set_option maxHeartbeats 0 in
private theorem high1024 : highAcc rowCost 1024 128 (255214893393, 252381464280) = (256310687010, 260768879664) := 
  MixedPhysical.highAccWidth8_readout (r:=row) (bounds:=bounds) (a:=128) (n:=16)
    (state:=(255214893393, 252381464280)) (result:=(256310687010, 260768879664)) (by decide) (by decide +kernel)

theorem throughHigh1024 : highAcc rowCost 1024 8576 (0,0) = (256310687010, 260768879664) :=
  @joinHigh rowCost 1024 128 8448 (0,0) (255214893393, 252381464280) (256310687010, 260768879664) throughHigh1152 high1024

set_option maxHeartbeats 0 in
private theorem high896 : highAcc rowCost 896 128 (256310687010, 260768879664) = (257521101742, 269479914865) := 
  MixedPhysical.highAccWidth8_readout (r:=row) (bounds:=bounds) (a:=112) (n:=16)
    (state:=(256310687010, 260768879664)) (result:=(257521101742, 269479914865)) (by decide) (by decide +kernel)

theorem throughHigh896 : highAcc rowCost 896 8704 (0,0) = (257521101742, 269479914865) :=
  @joinHigh rowCost 896 128 8576 (0,0) (256310687010, 260768879664) (257521101742, 269479914865) throughHigh1024 high896

set_option maxHeartbeats 0 in
private theorem high768 : highAcc rowCost 768 128 (257521101742, 269479914865) = (258838072907, 278541166550) := 
  MixedPhysical.highAccWidth8_readout (r:=row) (bounds:=bounds) (a:=96) (n:=16)
    (state:=(257521101742, 269479914865)) (result:=(258838072907, 278541166550)) (by decide) (by decide +kernel)

theorem throughHigh768 : highAcc rowCost 768 8832 (0,0) = (258838072907, 278541166550) :=
  @joinHigh rowCost 768 128 8704 (0,0) (257521101742, 269479914865) (258838072907, 278541166550) throughHigh896 high768

set_option maxHeartbeats 0 in
private theorem high640 : highAcc rowCost 640 128 (258838072907, 278541166550) = (260254158524, 287981853077) := 
  MixedPhysical.highAccWidth8_readout (r:=row) (bounds:=bounds) (a:=80) (n:=16)
    (state:=(258838072907, 278541166550)) (result:=(260254158524, 287981853077)) (by decide) (by decide +kernel)

theorem throughHigh640 : highAcc rowCost 640 8960 (0,0) = (260254158524, 287981853077) :=
  @joinHigh rowCost 640 128 8832 (0,0) (258838072907, 278541166550) (260254158524, 287981853077) throughHigh768 high640

set_option maxHeartbeats 0 in
private theorem high512 : highAcc rowCost 512 128 (260254158524, 287981853077) = (261762466505, 297834231270) := 
  MixedPhysical.highAccWidth8_readout (r:=row) (bounds:=bounds) (a:=64) (n:=16)
    (state:=(260254158524, 287981853077)) (result:=(261762466505, 297834231270)) (by decide) (by decide +kernel)

theorem throughHigh512 : highAcc rowCost 512 9088 (0,0) = (261762466505, 297834231270) :=
  @joinHigh rowCost 512 128 8960 (0,0) (260254158524, 287981853077) (261762466505, 297834231270) throughHigh640 high512

set_option maxHeartbeats 0 in
private theorem high384 : highAcc rowCost 384 128 (261762466505, 297834231270) = (264918299400, 308164372399) := 
  MixedPhysical.highAccWidth8_readout (r:=row) (bounds:=bounds) (a:=48) (n:=16)
    (state:=(261762466505, 297834231270)) (result:=(264918299400, 308164372399)) (by decide) (by decide +kernel)

theorem throughHigh384 : highAcc rowCost 384 9216 (0,0) = (264918299400, 308164372399) :=
  @joinHigh rowCost 384 128 9088 (0,0) (261762466505, 297834231270) (264918299400, 308164372399) throughHigh512 high384

end OppermannP2.HalfGreaves.MixedFamily.MixedRow43
