import OppermannP2.HalfTerminalQuadraticRebate800WideStages
import OppermannP2.HalfTerminalQuadraticRebate800OrdinaryScanBatch70To102
import OppermannP2.HalfTerminalQuadraticRebate800OrdinaryScanBatch102To134
import OppermannP2.HalfTerminalQuadraticRebate800OrdinaryScanBatch134To166
import OppermannP2.HalfTerminalQuadraticRebate800OrdinaryScanBatch166To198

namespace OppermannP2.HalfTerminalQuadratic.Rebate800WideRows.Batch70To198
open Rebate800StageReads (routing_checked)
set_option Elab.async false
set_option maxRecDepth 55000
set_option maxHeartbeats 3000000

private theorem replay70 : WideCertifiedBlock 25000 70 74
    Rebate800OrdinaryScanBatch38To70.packed Rebate800OrdinaryScanReads70To74.packed := by
  apply reuse_scan Rebate800OrdinaryScanReads70To74.checked
  · exact headSliceFor_of_check (by decide +kernel) (by decide +kernel) (by decide +kernel)
  · exact routing_checked

private theorem replay74 : WideCertifiedBlock 25000 74 78
    Rebate800OrdinaryScanReads70To74.packed Rebate800OrdinaryScanReads74To78.packed := by
  apply reuse_scan Rebate800OrdinaryScanReads74To78.checked
  · exact headSliceFor_of_check (by decide +kernel) (by decide +kernel) (by decide +kernel)
  · exact routing_checked

private theorem replay78 : WideCertifiedBlock 25000 78 82
    Rebate800OrdinaryScanReads74To78.packed Rebate800OrdinaryScanReads78To82.packed := by
  apply reuse_scan Rebate800OrdinaryScanReads78To82.checked
  · exact headSliceFor_of_check (by decide +kernel) (by decide +kernel) (by decide +kernel)
  · exact routing_checked

private theorem replay82 : WideCertifiedBlock 25000 82 86
    Rebate800OrdinaryScanReads78To82.packed Rebate800OrdinaryScanReads82To86.packed := by
  apply reuse_scan Rebate800OrdinaryScanReads82To86.checked
  · exact headSliceFor_of_check (by decide +kernel) (by decide +kernel) (by decide +kernel)
  · exact routing_checked

private theorem replay86 : WideCertifiedBlock 25000 86 90
    Rebate800OrdinaryScanReads82To86.packed Rebate800OrdinaryScanReads86To90.packed := by
  apply reuse_scan Rebate800OrdinaryScanReads86To90.checked
  · exact headSliceFor_of_check (by decide +kernel) (by decide +kernel) (by decide +kernel)
  · exact routing_checked

private theorem replay90 : WideCertifiedBlock 25000 90 94
    Rebate800OrdinaryScanReads86To90.packed Rebate800OrdinaryScanReads90To94.packed := by
  apply reuse_scan Rebate800OrdinaryScanReads90To94.checked
  · exact headSliceFor_of_check (by decide +kernel) (by decide +kernel) (by decide +kernel)
  · exact routing_checked

private theorem replay94 : WideCertifiedBlock 25000 94 98
    Rebate800OrdinaryScanReads90To94.packed Rebate800OrdinaryScanReads94To98.packed := by
  apply reuse_scan Rebate800OrdinaryScanReads94To98.checked
  · exact headSliceFor_of_check (by decide +kernel) (by decide +kernel) (by decide +kernel)
  · exact routing_checked

private theorem replay98 : WideCertifiedBlock 25000 98 102
    Rebate800OrdinaryScanReads94To98.packed Rebate800OrdinaryScanReads98To102.packed := by
  apply reuse_scan Rebate800OrdinaryScanReads98To102.checked
  · exact headSliceFor_of_check (by decide +kernel) (by decide +kernel) (by decide +kernel)
  · exact routing_checked

private theorem replay102 : WideCertifiedBlock 25000 102 104
    Rebate800OrdinaryScanBatch70To102.packed Rebate800OrdinaryScanReads102To104.packed := by
  apply reuse_scan Rebate800OrdinaryScanReads102To104.checked
  · exact headSliceFor_of_check (by decide +kernel) (by decide +kernel) (by decide +kernel)
  · exact routing_checked

private theorem replay104 : WideCertifiedBlock 25000 104 106
    Rebate800OrdinaryScanReads102To104.packed Rebate800OrdinaryScanReads104To106.packed := by
  apply reuse_scan Rebate800OrdinaryScanReads104To106.checked
  · exact headSliceFor_of_check (by decide +kernel) (by decide +kernel) (by decide +kernel)
  · exact routing_checked

private theorem replay106 : WideCertifiedBlock 25000 106 108
    Rebate800OrdinaryScanReads104To106.packed Rebate800OrdinaryScanReads106To108.packed := by
  apply reuse_scan Rebate800OrdinaryScanReads106To108.checked
  · exact headSliceFor_of_check (by decide +kernel) (by decide +kernel) (by decide +kernel)
  · exact routing_checked

private theorem replay108 : WideCertifiedBlock 25000 108 110
    Rebate800OrdinaryScanReads106To108.packed Rebate800OrdinaryScanReads108To110.packed := by
  apply reuse_scan Rebate800OrdinaryScanReads108To110.checked
  · exact headSliceFor_of_check (by decide +kernel) (by decide +kernel) (by decide +kernel)
  · exact routing_checked

private theorem replay110 : WideCertifiedBlock 25000 110 112
    Rebate800OrdinaryScanReads108To110.packed Rebate800OrdinaryScanReads110To112.packed := by
  apply reuse_scan Rebate800OrdinaryScanReads110To112.checked
  · exact headSliceFor_of_check (by decide +kernel) (by decide +kernel) (by decide +kernel)
  · exact routing_checked

private theorem replay112 : WideCertifiedBlock 25000 112 114
    Rebate800OrdinaryScanReads110To112.packed Rebate800OrdinaryScanReads112To114.packed := by
  apply reuse_scan Rebate800OrdinaryScanReads112To114.checked
  · exact headSliceFor_of_check (by decide +kernel) (by decide +kernel) (by decide +kernel)
  · exact routing_checked

private theorem replay114 : WideCertifiedBlock 25000 114 116
    Rebate800OrdinaryScanReads112To114.packed Rebate800OrdinaryScanReads114To116.packed := by
  apply reuse_scan Rebate800OrdinaryScanReads114To116.checked
  · exact headSliceFor_of_check (by decide +kernel) (by decide +kernel) (by decide +kernel)
  · exact routing_checked

private theorem replay116 : WideCertifiedBlock 25000 116 118
    Rebate800OrdinaryScanReads114To116.packed Rebate800OrdinaryScanReads116To118.packed := by
  apply reuse_scan Rebate800OrdinaryScanReads116To118.checked
  · exact headSliceFor_of_check (by decide +kernel) (by decide +kernel) (by decide +kernel)
  · exact routing_checked

private theorem replay118 : WideCertifiedBlock 25000 118 120
    Rebate800OrdinaryScanReads116To118.packed Rebate800OrdinaryScanReads118To120.packed := by
  apply reuse_scan Rebate800OrdinaryScanReads118To120.checked
  · exact headSliceFor_of_check (by decide +kernel) (by decide +kernel) (by decide +kernel)
  · exact routing_checked

private theorem replay120 : WideCertifiedBlock 25000 120 122
    Rebate800OrdinaryScanReads118To120.packed Rebate800OrdinaryScanReads120To122.packed := by
  apply reuse_scan Rebate800OrdinaryScanReads120To122.checked
  · exact headSliceFor_of_check (by decide +kernel) (by decide +kernel) (by decide +kernel)
  · exact routing_checked

private theorem replay122 : WideCertifiedBlock 25000 122 124
    Rebate800OrdinaryScanReads120To122.packed Rebate800OrdinaryScanReads122To124.packed := by
  apply reuse_scan Rebate800OrdinaryScanReads122To124.checked
  · exact headSliceFor_of_check (by decide +kernel) (by decide +kernel) (by decide +kernel)
  · exact routing_checked

private theorem replay124 : WideCertifiedBlock 25000 124 126
    Rebate800OrdinaryScanReads122To124.packed Rebate800OrdinaryScanReads124To126.packed := by
  apply reuse_scan Rebate800OrdinaryScanReads124To126.checked
  · exact headSliceFor_of_check (by decide +kernel) (by decide +kernel) (by decide +kernel)
  · exact routing_checked

private theorem replay126 : WideCertifiedBlock 25000 126 128
    Rebate800OrdinaryScanReads124To126.packed Rebate800OrdinaryScanReads126To128.packed := by
  apply reuse_scan Rebate800OrdinaryScanReads126To128.checked
  · exact headSliceFor_of_check (by decide +kernel) (by decide +kernel) (by decide +kernel)
  · exact routing_checked

private theorem replay128 : WideCertifiedBlock 25000 128 130
    Rebate800OrdinaryScanReads126To128.packed Rebate800OrdinaryScanReads128To130.packed := by
  apply reuse_scan Rebate800OrdinaryScanReads128To130.checked
  · exact headSliceFor_of_check (by decide +kernel) (by decide +kernel) (by decide +kernel)
  · exact routing_checked

private theorem replay130 : WideCertifiedBlock 25000 130 132
    Rebate800OrdinaryScanReads128To130.packed Rebate800OrdinaryScanReads130To132.packed := by
  apply reuse_scan Rebate800OrdinaryScanReads130To132.checked
  · exact headSliceFor_of_check (by decide +kernel) (by decide +kernel) (by decide +kernel)
  · exact routing_checked

private theorem replay132 : WideCertifiedBlock 25000 132 134
    Rebate800OrdinaryScanReads130To132.packed Rebate800OrdinaryScanReads132To134.packed := by
  apply reuse_scan Rebate800OrdinaryScanReads132To134.checked
  · exact headSliceFor_of_check (by decide +kernel) (by decide +kernel) (by decide +kernel)
  · exact routing_checked

private theorem replay134 : WideCertifiedBlock 25000 134 136
    Rebate800OrdinaryBoundary134.packed Rebate800OrdinaryScanReads134To136.packed := by
  apply reuse_scan Rebate800OrdinaryScanReads134To136.checked
  · exact headSliceFor_of_check (by decide +kernel) (by decide +kernel) (by decide +kernel)
  · exact routing_checked

private theorem replay136 : WideCertifiedBlock 25000 136 138
    Rebate800OrdinaryScanReads134To136.packed Rebate800OrdinaryScanReads136To138.packed := by
  apply reuse_scan Rebate800OrdinaryScanReads136To138.checked
  · exact headSliceFor_of_check (by decide +kernel) (by decide +kernel) (by decide +kernel)
  · exact routing_checked

private theorem replay138 : WideCertifiedBlock 25000 138 140
    Rebate800OrdinaryScanReads136To138.packed Rebate800OrdinaryScanReads138To140.packed := by
  apply reuse_scan Rebate800OrdinaryScanReads138To140.checked
  · exact headSliceFor_of_check (by decide +kernel) (by decide +kernel) (by decide +kernel)
  · exact routing_checked

private theorem replay140 : WideCertifiedBlock 25000 140 142
    Rebate800OrdinaryScanReads138To140.packed Rebate800OrdinaryScanReads140To142.packed := by
  apply reuse_scan Rebate800OrdinaryScanReads140To142.checked
  · exact headSliceFor_of_check (by decide +kernel) (by decide +kernel) (by decide +kernel)
  · exact routing_checked

private theorem replay142 : WideCertifiedBlock 25000 142 144
    Rebate800OrdinaryScanReads140To142.packed Rebate800OrdinaryScanReads142To144.packed := by
  apply reuse_scan Rebate800OrdinaryScanReads142To144.checked
  · exact headSliceFor_of_check (by decide +kernel) (by decide +kernel) (by decide +kernel)
  · exact routing_checked

private theorem replay144 : WideCertifiedBlock 25000 144 146
    Rebate800OrdinaryScanReads142To144.packed Rebate800OrdinaryScanReads144To146.packed := by
  apply reuse_scan Rebate800OrdinaryScanReads144To146.checked
  · exact headSliceFor_of_check (by decide +kernel) (by decide +kernel) (by decide +kernel)
  · exact routing_checked

private theorem replay146 : WideCertifiedBlock 25000 146 148
    Rebate800OrdinaryScanReads144To146.packed Rebate800OrdinaryScanReads146To148.packed := by
  apply reuse_scan Rebate800OrdinaryScanReads146To148.checked
  · exact headSliceFor_of_check (by decide +kernel) (by decide +kernel) (by decide +kernel)
  · exact routing_checked

private theorem replay148 : WideCertifiedBlock 25000 148 150
    Rebate800OrdinaryScanReads146To148.packed Rebate800OrdinaryScanReads148To150.packed := by
  apply reuse_scan Rebate800OrdinaryScanReads148To150.checked
  · exact headSliceFor_of_check (by decide +kernel) (by decide +kernel) (by decide +kernel)
  · exact routing_checked

private theorem replay150 : WideCertifiedBlock 25000 150 152
    Rebate800OrdinaryScanReads148To150.packed Rebate800OrdinaryScanReads150To152.packed := by
  apply reuse_scan Rebate800OrdinaryScanReads150To152.checked
  · exact headSliceFor_of_check (by decide +kernel) (by decide +kernel) (by decide +kernel)
  · exact routing_checked

private theorem replay152 : WideCertifiedBlock 25000 152 154
    Rebate800OrdinaryScanReads150To152.packed Rebate800OrdinaryScanReads152To154.packed := by
  apply reuse_scan Rebate800OrdinaryScanReads152To154.checked
  · exact headSliceFor_of_check (by decide +kernel) (by decide +kernel) (by decide +kernel)
  · exact routing_checked

private theorem replay154 : WideCertifiedBlock 25000 154 156
    Rebate800OrdinaryScanReads152To154.packed Rebate800OrdinaryScanReads154To156.packed := by
  apply reuse_scan Rebate800OrdinaryScanReads154To156.checked
  · exact headSliceFor_of_check (by decide +kernel) (by decide +kernel) (by decide +kernel)
  · exact routing_checked

private theorem replay156 : WideCertifiedBlock 25000 156 158
    Rebate800OrdinaryScanReads154To156.packed Rebate800OrdinaryScanReads156To158.packed := by
  apply reuse_scan Rebate800OrdinaryScanReads156To158.checked
  · exact headSliceFor_of_check (by decide +kernel) (by decide +kernel) (by decide +kernel)
  · exact routing_checked

private theorem replay158 : WideCertifiedBlock 25000 158 160
    Rebate800OrdinaryScanReads156To158.packed Rebate800OrdinaryScanReads158To160.packed := by
  apply reuse_scan Rebate800OrdinaryScanReads158To160.checked
  · exact headSliceFor_of_check (by decide +kernel) (by decide +kernel) (by decide +kernel)
  · exact routing_checked

private theorem replay160 : WideCertifiedBlock 25000 160 162
    Rebate800OrdinaryScanReads158To160.packed Rebate800OrdinaryScanReads160To162.packed := by
  apply reuse_scan Rebate800OrdinaryScanReads160To162.checked
  · exact headSliceFor_of_check (by decide +kernel) (by decide +kernel) (by decide +kernel)
  · exact routing_checked

private theorem replay162 : WideCertifiedBlock 25000 162 164
    Rebate800OrdinaryScanReads160To162.packed Rebate800OrdinaryScanReads162To164.packed := by
  apply reuse_scan Rebate800OrdinaryScanReads162To164.checked
  · exact headSliceFor_of_check (by decide +kernel) (by decide +kernel) (by decide +kernel)
  · exact routing_checked

private theorem replay164 : WideCertifiedBlock 25000 164 166
    Rebate800OrdinaryScanReads162To164.packed Rebate800OrdinaryScanReads164To166.packed := by
  apply reuse_scan Rebate800OrdinaryScanReads164To166.checked
  · exact headSliceFor_of_check (by decide +kernel) (by decide +kernel) (by decide +kernel)
  · exact routing_checked

private theorem replay166 : WideCertifiedBlock 25000 166 170
    Rebate800OrdinaryBoundary166.packed Rebate800OrdinaryScanReads166To170.packed := by
  apply reuse_scan Rebate800OrdinaryScanReads166To170.checked
  · exact headSliceFor_of_check (by decide +kernel) (by decide +kernel) (by decide +kernel)
  · exact routing_checked

private theorem replay170 : WideCertifiedBlock 25000 170 174
    Rebate800OrdinaryScanReads166To170.packed Rebate800OrdinaryScanReads170To174.packed := by
  apply reuse_scan Rebate800OrdinaryScanReads170To174.checked
  · exact headSliceFor_of_check (by decide +kernel) (by decide +kernel) (by decide +kernel)
  · exact routing_checked

private theorem replay174 : WideCertifiedBlock 25000 174 178
    Rebate800OrdinaryScanReads170To174.packed Rebate800OrdinaryScanReads174To178.packed := by
  apply reuse_scan Rebate800OrdinaryScanReads174To178.checked
  · exact headSliceFor_of_check (by decide +kernel) (by decide +kernel) (by decide +kernel)
  · exact routing_checked

private theorem replay178 : WideCertifiedBlock 25000 178 182
    Rebate800OrdinaryScanReads174To178.packed Rebate800OrdinaryScanReads178To182.packed := by
  apply reuse_scan Rebate800OrdinaryScanReads178To182.checked
  · exact headSliceFor_of_check (by decide +kernel) (by decide +kernel) (by decide +kernel)
  · exact routing_checked

private theorem replay182 : WideCertifiedBlock 25000 182 186
    Rebate800OrdinaryScanReads178To182.packed Rebate800OrdinaryScanReads182To186.packed := by
  apply reuse_scan Rebate800OrdinaryScanReads182To186.checked
  · exact headSliceFor_of_check (by decide +kernel) (by decide +kernel) (by decide +kernel)
  · exact routing_checked

private theorem replay186 : WideCertifiedBlock 25000 186 190
    Rebate800OrdinaryScanReads182To186.packed Rebate800OrdinaryScanReads186To190.packed := by
  apply reuse_scan Rebate800OrdinaryScanReads186To190.checked
  · exact headSliceFor_of_check (by decide +kernel) (by decide +kernel) (by decide +kernel)
  · exact routing_checked

private theorem replay190 : WideCertifiedBlock 25000 190 194
    Rebate800OrdinaryScanReads186To190.packed Rebate800OrdinaryScanReads190To194.packed := by
  apply reuse_scan Rebate800OrdinaryScanReads190To194.checked
  · exact headSliceFor_of_check (by decide +kernel) (by decide +kernel) (by decide +kernel)
  · exact routing_checked

private theorem replay194 : WideCertifiedBlock 25000 194 198
    Rebate800OrdinaryScanReads190To194.packed Rebate800OrdinaryScanReads194To198.packed := by
  apply reuse_scan Rebate800OrdinaryScanReads194To198.checked
  · exact headSliceFor_of_check (by decide +kernel) (by decide +kernel) (by decide +kernel)
  · exact routing_checked

theorem replay : WideCertifiedBlock 25000 70 198
    Rebate800OrdinaryScanBatch38To70.packed Rebate800OrdinaryScanReads194To198.packed :=
  replay70 |>.append replay74 |>.append replay78 |>.append replay82 |>.append replay86 |>.append replay90 |>.append replay94 |>.append replay98 |>.append replay102 |>.append replay104 |>.append replay106 |>.append replay108 |>.append replay110 |>.append replay112 |>.append replay114 |>.append replay116 |>.append replay118 |>.append replay120 |>.append replay122 |>.append replay124 |>.append replay126 |>.append replay128 |>.append replay130 |>.append replay132 |>.append replay134 |>.append replay136 |>.append replay138 |>.append replay140 |>.append replay142 |>.append replay144 |>.append replay146 |>.append replay148 |>.append replay150 |>.append replay152 |>.append replay154 |>.append replay156 |>.append replay158 |>.append replay160 |>.append replay162 |>.append replay164 |>.append replay166 |>.append replay170 |>.append replay174 |>.append replay178 |>.append replay182 |>.append replay186 |>.append replay190 |>.append replay194

end OppermannP2.HalfTerminalQuadratic.Rebate800WideRows.Batch70To198
