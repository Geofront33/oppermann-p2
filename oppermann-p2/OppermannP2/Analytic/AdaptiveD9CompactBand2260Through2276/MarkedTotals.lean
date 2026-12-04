import OppermannP2.Analytic.AdaptiveD9CompactBand2260Through2276.MarkedEndpoint0
import OppermannP2.Analytic.AdaptiveD9CompactBand2260Through2276.MarkedEndpoint7
import OppermannP2.Analytic.AdaptiveD9CompactBand2260Through2276.MarkedEndpoint14
import OppermannP2.Analytic.AdaptiveD9CompactBand2260Through2276.MarkedEndpoint21
import OppermannP2.Analytic.AdaptiveD9CompactBand2260Through2276.MarkedEndpoint28
import OppermannP2.Analytic.AdaptiveD9CompactBand2260Through2276.MarkedEndpoint35
import OppermannP2.Analytic.AdaptiveD9CompactBand2260Through2276.MarkedEndpoint42
import OppermannP2.Analytic.AdaptiveD9CompactBand2260Through2276.MarkedEndpoint49
import OppermannP2.Analytic.AdaptiveD9CompactBand2260Through2276.MarkedEndpoint56
import OppermannP2.Analytic.AdaptiveD9CompactBand2260Through2276.MarkedEndpoint63
import OppermannP2.Analytic.AdaptiveD9CompactBand2260Through2276.MarkedEndpoint70
import OppermannP2.Analytic.AdaptiveD9CompactBand2260Through2276.MarkedEndpoint77
import OppermannP2.Analytic.AdaptiveD9CompactBand2260Through2276.MarkedEndpoint85
import OppermannP2.Analytic.AdaptiveD9CompactBand2260Through2276.MarkedEndpoint93
import OppermannP2.Analytic.AdaptiveD9CompactBand2260Through2276.MarkedEndpoint101
import OppermannP2.Analytic.AdaptiveD9CompactBand2260Through2276.MarkedEndpoint109
import OppermannP2.Analytic.AdaptiveD9CompactBand2260Through2276.MarkedEndpoint116
import OppermannP2.Analytic.AdaptiveD9CompactBand2260Through2276.MarkedEndpoint123
import OppermannP2.Analytic.AdaptiveD9CompactBand2260Through2276.MarkedEndpoint130
import OppermannP2.Analytic.AdaptiveD9CompactBand2260Through2276.MarkedEndpoint137
import OppermannP2.Analytic.AdaptiveD9CompactBand2260Through2276.MarkedEndpoint144
import OppermannP2.Analytic.AdaptiveD9CompactBand2260Through2276.MarkedEndpoint151
import OppermannP2.Analytic.AdaptiveD9CompactBand2260Through2276.MarkedEndpoint158
import OppermannP2.Analytic.AdaptiveD9CompactBand2260Through2276.MarkedEndpoint164
import OppermannP2.Analytic.AdaptiveD9CompactBand2260Through2276.MarkedEndpoint170
import OppermannP2.Analytic.AdaptiveD9CompactBand2260Through2276.MarkedEndpoint177
import OppermannP2.Analytic.AdaptiveD9CompactBand2260Through2276.MarkedEndpoint185
import OppermannP2.Analytic.AdaptiveD9CompactBand2260Through2276.MarkedEndpoint193

namespace OppermannP2.AdaptiveD9CompactBand2260Through2276

set_option Elab.async false
set_option maxRecDepth 60000
set_option maxHeartbeats 0

noncomputable section

attribute [local irreducible] markedEndpointPart analyticMarkedFor

private theorem certifiedMarkedConcat (k : Fin 16)
    (start count tail firstAmount nextAmount total : ℕ)
    (first : markedEndpointPart k start count = firstAmount)
    (next : markedEndpointPart k (start+count) tail = nextAmount)
    (sum : firstAmount+nextAmount=total) :
    markedEndpointPart k start (count+tail)=total := by
  calc
    _ = markedEndpointPart k start count + markedEndpointPart k (start+count) tail :=
      markedEndpoint_split k start count tail
    _ = firstAmount+nextAmount := congrArg₂ (fun x y : ℕ => x+y) first next
    _ = total := sum

theorem endpoint0 : analyticMarkedFor packedPower ⟨0,by decide⟩=8316046435206 := by
  have total193 : markedEndpointPart ⟨0,by decide⟩ 251 5 = 82352900752 :=
    mark0_193
  have total185 : markedEndpointPart ⟨0,by decide⟩ 243 13 = 213399851199 :=
    certifiedMarkedConcat ⟨0,by decide⟩ 243 8 5 131046950447 82352900752 213399851199 mark0_185 total193 (by decide)
  have total177 : markedEndpointPart ⟨0,by decide⟩ 235 21 = 344782259515 :=
    certifiedMarkedConcat ⟨0,by decide⟩ 235 8 13 131382408316 213399851199 344782259515 mark0_177 total185 (by decide)
  have total170 : markedEndpointPart ⟨0,by decide⟩ 228 28 = 461143575251 :=
    certifiedMarkedConcat ⟨0,by decide⟩ 228 7 21 116361315736 344782259515 461143575251 mark0_170 total177 (by decide)
  have total164 : markedEndpointPart ⟨0,by decide⟩ 222 34 = 562399538334 :=
    certifiedMarkedConcat ⟨0,by decide⟩ 222 6 28 101255963083 461143575251 562399538334 mark0_164 total170 (by decide)
  have total158 : markedEndpointPart ⟨0,by decide⟩ 216 40 = 671177259919 :=
    certifiedMarkedConcat ⟨0,by decide⟩ 216 6 34 108777721585 562399538334 671177259919 mark0_158 total164 (by decide)
  have total151 : markedEndpointPart ⟨0,by decide⟩ 209 47 = 810816584849 :=
    certifiedMarkedConcat ⟨0,by decide⟩ 209 7 40 139639324930 671177259919 810816584849 mark0_151 total158 (by decide)
  have total144 : markedEndpointPart ⟨0,by decide⟩ 202 54 = 963281994737 :=
    certifiedMarkedConcat ⟨0,by decide⟩ 202 7 47 152465409888 810816584849 963281994737 mark0_144 total151 (by decide)
  have total137 : markedEndpointPart ⟨0,by decide⟩ 195 61 = 1128162732597 :=
    certifiedMarkedConcat ⟨0,by decide⟩ 195 7 54 164880737860 963281994737 1128162732597 mark0_137 total144 (by decide)
  have total130 : markedEndpointPart ⟨0,by decide⟩ 188 68 = 1305635842086 :=
    certifiedMarkedConcat ⟨0,by decide⟩ 188 7 61 177473109489 1128162732597 1305635842086 mark0_130 total137 (by decide)
  have total123 : markedEndpointPart ⟨0,by decide⟩ 181 75 = 1495942373253 :=
    certifiedMarkedConcat ⟨0,by decide⟩ 181 7 68 190306531167 1305635842086 1495942373253 mark0_123 total130 (by decide)
  have total116 : markedEndpointPart ⟨0,by decide⟩ 174 82 = 1699422630673 :=
    certifiedMarkedConcat ⟨0,by decide⟩ 174 7 75 203480257420 1495942373253 1699422630673 mark0_116 total123 (by decide)
  have total109 : markedEndpointPart ⟨0,by decide⟩ 167 89 = 1916755375457 :=
    certifiedMarkedConcat ⟨0,by decide⟩ 167 7 82 217332744784 1699422630673 1916755375457 mark0_109 total116 (by decide)
  have total101 : markedEndpointPart ⟨0,by decide⟩ 159 97 = 2183202624668 :=
    certifiedMarkedConcat ⟨0,by decide⟩ 159 8 89 266447249211 1916755375457 2183202624668 mark0_101 total109 (by decide)
  have total93 : markedEndpointPart ⟨0,by decide⟩ 151 105 = 2469991414208 :=
    certifiedMarkedConcat ⟨0,by decide⟩ 151 8 97 286788789540 2183202624668 2469991414208 mark0_93 total101 (by decide)
  have total85 : markedEndpointPart ⟨0,by decide⟩ 143 113 = 2776170585814 :=
    certifiedMarkedConcat ⟨0,by decide⟩ 143 8 105 306179171606 2469991414208 2776170585814 mark0_85 total93 (by decide)
  have total77 : markedEndpointPart ⟨0,by decide⟩ 135 121 = 3099317333690 :=
    certifiedMarkedConcat ⟨0,by decide⟩ 135 8 113 323146747876 2776170585814 3099317333690 mark0_77 total85 (by decide)
  have total70 : markedEndpointPart ⟨0,by decide⟩ 128 128 = 3397383073810 :=
    certifiedMarkedConcat ⟨0,by decide⟩ 128 7 121 298065740120 3099317333690 3397383073810 mark0_70 total77 (by decide)
  have total63 : markedEndpointPart ⟨0,by decide⟩ 121 135 = 3712259243555 :=
    certifiedMarkedConcat ⟨0,by decide⟩ 121 7 128 314876169745 3397383073810 3712259243555 mark0_63 total70 (by decide)
  have total56 : markedEndpointPart ⟨0,by decide⟩ 114 142 = 4048587332240 :=
    certifiedMarkedConcat ⟨0,by decide⟩ 114 7 135 336328088685 3712259243555 4048587332240 mark0_56 total63 (by decide)
  have total49 : markedEndpointPart ⟨0,by decide⟩ 107 149 = 4411741894174 :=
    certifiedMarkedConcat ⟨0,by decide⟩ 107 7 142 363154561934 4048587332240 4411741894174 mark0_49 total56 (by decide)
  have total42 : markedEndpointPart ⟨0,by decide⟩ 100 156 = 4807349193906 :=
    certifiedMarkedConcat ⟨0,by decide⟩ 100 7 149 395607299732 4411741894174 4807349193906 mark0_42 total49 (by decide)
  have total35 : markedEndpointPart ⟨0,by decide⟩ 93 163 = 5241776546244 :=
    certifiedMarkedConcat ⟨0,by decide⟩ 93 7 156 434427352338 4807349193906 5241776546244 mark0_35 total42 (by decide)
  have total28 : markedEndpointPart ⟨0,by decide⟩ 86 170 = 5722664399043 :=
    certifiedMarkedConcat ⟨0,by decide⟩ 86 7 163 480887852799 5241776546244 5722664399043 mark0_28 total35 (by decide)
  have total21 : markedEndpointPart ⟨0,by decide⟩ 79 177 = 6259662310987 :=
    certifiedMarkedConcat ⟨0,by decide⟩ 79 7 170 536997911944 5722664399043 6259662310987 mark0_21 total28 (by decide)
  have total14 : markedEndpointPart ⟨0,by decide⟩ 72 184 = 6865407171037 :=
    certifiedMarkedConcat ⟨0,by decide⟩ 72 7 177 605744860050 6259662310987 6865407171037 mark0_14 total21 (by decide)
  have total7 : markedEndpointPart ⟨0,by decide⟩ 65 191 = 7554560802561 :=
    certifiedMarkedConcat ⟨0,by decide⟩ 65 7 184 689153631524 6865407171037 7554560802561 mark0_7 total14 (by decide)
  have total0 : markedEndpointPart ⟨0,by decide⟩ 58 198 = 8316046435206 :=
    certifiedMarkedConcat ⟨0,by decide⟩ 58 7 191 761485632645 7554560802561 8316046435206 mark0_0 total7 (by decide)
  exact (markedEndpoint_whole ⟨0,by decide⟩).symm.trans total0

theorem endpoint1 : analyticMarkedFor packedPower ⟨1,by decide⟩=8305593826473 := by
  have total193 : markedEndpointPart ⟨1,by decide⟩ 251 5 = 81486153532 :=
    mark1_193
  have total185 : markedEndpointPart ⟨1,by decide⟩ 243 13 = 211434563028 :=
    certifiedMarkedConcat ⟨1,by decide⟩ 243 8 5 129948409496 81486153532 211434563028 mark1_185 total193 (by decide)
  have total177 : markedEndpointPart ⟨1,by decide⟩ 235 21 = 341929527581 :=
    certifiedMarkedConcat ⟨1,by decide⟩ 235 8 13 130494964553 211434563028 341929527581 mark1_177 total185 (by decide)
  have total170 : markedEndpointPart ⟨1,by decide⟩ 228 28 = 457597434691 :=
    certifiedMarkedConcat ⟨1,by decide⟩ 228 7 21 115667907110 341929527581 457597434691 mark1_170 total177 (by decide)
  have total164 : markedEndpointPart ⟨1,by decide⟩ 222 34 = 558506138613 :=
    certifiedMarkedConcat ⟨1,by decide⟩ 222 6 28 100908703922 457597434691 558506138613 mark1_164 total170 (by decide)
  have total158 : markedEndpointPart ⟨1,by decide⟩ 216 40 = 667071525134 :=
    certifiedMarkedConcat ⟨1,by decide⟩ 216 6 34 108565386521 558506138613 667071525134 mark1_158 total164 (by decide)
  have total151 : markedEndpointPart ⟨1,by decide⟩ 209 47 = 806449731669 :=
    certifiedMarkedConcat ⟨1,by decide⟩ 209 7 40 139378206535 667071525134 806449731669 mark1_151 total158 (by decide)
  have total144 : markedEndpointPart ⟨1,by decide⟩ 202 54 = 958622822511 :=
    certifiedMarkedConcat ⟨1,by decide⟩ 202 7 47 152173090842 806449731669 958622822511 mark1_144 total151 (by decide)
  have total137 : markedEndpointPart ⟨1,by decide⟩ 195 61 = 1123192094048 :=
    certifiedMarkedConcat ⟨1,by decide⟩ 195 7 54 164569271537 958622822511 1123192094048 mark1_137 total144 (by decide)
  have total130 : markedEndpointPart ⟨1,by decide⟩ 188 68 = 1300338334512 :=
    certifiedMarkedConcat ⟨1,by decide⟩ 188 7 61 177146240464 1123192094048 1300338334512 mark1_130 total137 (by decide)
  have total123 : markedEndpointPart ⟨1,by decide⟩ 181 75 = 1490308959892 :=
    certifiedMarkedConcat ⟨1,by decide⟩ 181 7 68 189970625380 1300338334512 1490308959892 mark1_123 total130 (by decide)
  have total116 : markedEndpointPart ⟨1,by decide⟩ 174 82 = 1693467041724 :=
    certifiedMarkedConcat ⟨1,by decide⟩ 174 7 75 203158081832 1490308959892 1693467041724 mark1_116 total123 (by decide)
  have total109 : markedEndpointPart ⟨1,by decide⟩ 167 89 = 1910469611091 :=
    certifiedMarkedConcat ⟨1,by decide⟩ 167 7 82 217002569367 1693467041724 1910469611091 mark1_109 total116 (by decide)
  have total101 : markedEndpointPart ⟨1,by decide⟩ 159 97 = 2176506578649 :=
    certifiedMarkedConcat ⟨1,by decide⟩ 159 8 89 266036967558 1910469611091 2176506578649 mark1_101 total109 (by decide)
  have total93 : markedEndpointPart ⟨1,by decide⟩ 151 105 = 2462873532260 :=
    certifiedMarkedConcat ⟨1,by decide⟩ 151 8 97 286366953611 2176506578649 2462873532260 mark1_93 total101 (by decide)
  have total85 : markedEndpointPart ⟨1,by decide⟩ 143 113 = 2768574164980 :=
    certifiedMarkedConcat ⟨1,by decide⟩ 143 8 105 305700632720 2462873532260 2768574164980 mark1_85 total93 (by decide)
  have total77 : markedEndpointPart ⟨1,by decide⟩ 135 121 = 3091211687235 :=
    certifiedMarkedConcat ⟨1,by decide⟩ 135 8 113 322637522255 2768574164980 3091211687235 mark1_77 total85 (by decide)
  have total70 : markedEndpointPart ⟨1,by decide⟩ 128 128 = 3388827054970 :=
    certifiedMarkedConcat ⟨1,by decide⟩ 128 7 121 297615367735 3091211687235 3388827054970 mark1_70 total77 (by decide)
  have total63 : markedEndpointPart ⟨1,by decide⟩ 121 135 = 3703319230616 :=
    certifiedMarkedConcat ⟨1,by decide⟩ 121 7 128 314492175646 3388827054970 3703319230616 mark1_63 total70 (by decide)
  have total56 : markedEndpointPart ⟨1,by decide⟩ 114 142 = 4039344716964 :=
    certifiedMarkedConcat ⟨1,by decide⟩ 114 7 135 336025486348 3703319230616 4039344716964 mark1_56 total63 (by decide)
  have total49 : markedEndpointPart ⟨1,by decide⟩ 107 149 = 4402242145720 :=
    certifiedMarkedConcat ⟨1,by decide⟩ 107 7 142 362897428756 4039344716964 4402242145720 mark1_49 total56 (by decide)
  have total42 : markedEndpointPart ⟨1,by decide⟩ 100 156 = 4797631915811 :=
    certifiedMarkedConcat ⟨1,by decide⟩ 100 7 149 395389770091 4402242145720 4797631915811 mark1_42 total49 (by decide)
  have total35 : markedEndpointPart ⟨1,by decide⟩ 93 163 = 5231884638374 :=
    certifiedMarkedConcat ⟨1,by decide⟩ 93 7 156 434252722563 4797631915811 5231884638374 mark1_35 total42 (by decide)
  have total28 : markedEndpointPart ⟨1,by decide⟩ 86 170 = 5712620394713 :=
    certifiedMarkedConcat ⟨1,by decide⟩ 86 7 163 480735756339 5231884638374 5712620394713 mark1_28 total35 (by decide)
  have total21 : markedEndpointPart ⟨1,by decide⟩ 79 177 = 6249499116171 :=
    certifiedMarkedConcat ⟨1,by decide⟩ 79 7 170 536878721458 5712620394713 6249499116171 mark1_21 total28 (by decide)
  have total14 : markedEndpointPart ⟨1,by decide⟩ 72 184 = 6855143046270 :=
    certifiedMarkedConcat ⟨1,by decide⟩ 72 7 177 605643930099 6249499116171 6855143046270 mark1_14 total21 (by decide)
  have total7 : markedEndpointPart ⟨1,by decide⟩ 65 191 = 7544201276862 :=
    certifiedMarkedConcat ⟨1,by decide⟩ 65 7 184 689058230592 6855143046270 7544201276862 mark1_7 total14 (by decide)
  have total0 : markedEndpointPart ⟨1,by decide⟩ 58 198 = 8305593826473 :=
    certifiedMarkedConcat ⟨1,by decide⟩ 58 7 191 761392549611 7544201276862 8305593826473 mark1_0 total7 (by decide)
  exact (markedEndpoint_whole ⟨1,by decide⟩).symm.trans total0

theorem endpoint14 : analyticMarkedFor packedPower ⟨14,by decide⟩=8292609302309 := by
  have total193 : markedEndpointPart ⟨14,by decide⟩ 251 5 = 80432684130 :=
    mark14_193
  have total185 : markedEndpointPart ⟨14,by decide⟩ 243 13 = 208761252789 :=
    certifiedMarkedConcat ⟨14,by decide⟩ 243 8 5 128328568659 80432684130 208761252789 mark14_185 total193 (by decide)
  have total177 : markedEndpointPart ⟨14,by decide⟩ 235 21 = 337689423853 :=
    certifiedMarkedConcat ⟨14,by decide⟩ 235 8 13 128928171064 208761252789 337689423853 mark14_177 total185 (by decide)
  have total170 : markedEndpointPart ⟨14,by decide⟩ 228 28 = 451806263619 :=
    certifiedMarkedConcat ⟨14,by decide⟩ 228 7 21 114116839766 337689423853 451806263619 mark14_170 total177 (by decide)
  have total164 : markedEndpointPart ⟨14,by decide⟩ 222 34 = 552795089406 :=
    certifiedMarkedConcat ⟨14,by decide⟩ 222 6 28 100988825787 451806263619 552795089406 mark14_164 total170 (by decide)
  have total158 : markedEndpointPart ⟨14,by decide⟩ 216 40 = 662185339531 :=
    certifiedMarkedConcat ⟨14,by decide⟩ 216 6 34 109390250125 552795089406 662185339531 mark14_158 total164 (by decide)
  have total151 : markedEndpointPart ⟨14,by decide⟩ 209 47 = 802320369137 :=
    certifiedMarkedConcat ⟨14,by decide⟩ 209 7 40 140135029606 662185339531 802320369137 mark14_151 total158 (by decide)
  have total144 : markedEndpointPart ⟨14,by decide⟩ 202 54 = 954878150674 :=
    certifiedMarkedConcat ⟨14,by decide⟩ 202 7 47 152557781537 802320369137 954878150674 mark14_144 total151 (by decide)
  have total137 : markedEndpointPart ⟨14,by decide⟩ 195 61 = 1119546569033 :=
    certifiedMarkedConcat ⟨14,by decide⟩ 195 7 54 164668418359 954878150674 1119546569033 mark14_137 total144 (by decide)
  have total130 : markedEndpointPart ⟨14,by decide⟩ 188 68 = 1296543832844 :=
    certifiedMarkedConcat ⟨14,by decide⟩ 188 7 61 176997263811 1119546569033 1296543832844 mark14_130 total137 (by decide)
  have total123 : markedEndpointPart ⟨14,by decide⟩ 181 75 = 1486180037511 :=
    certifiedMarkedConcat ⟨14,by decide⟩ 181 7 68 189636204667 1296543832844 1486180037511 mark14_123 total130 (by decide)
  have total116 : markedEndpointPart ⟨14,by decide⟩ 174 82 = 1689012571535 :=
    certifiedMarkedConcat ⟨14,by decide⟩ 174 7 75 202832534024 1486180037511 1689012571535 mark14_116 total123 (by decide)
  have total109 : markedEndpointPart ⟨14,by decide⟩ 167 89 = 1905530177037 :=
    certifiedMarkedConcat ⟨14,by decide⟩ 167 7 82 216517605502 1689012571535 1905530177037 mark14_109 total116 (by decide)
  have total101 : markedEndpointPart ⟨14,by decide⟩ 159 97 = 2170640627007 :=
    certifiedMarkedConcat ⟨14,by decide⟩ 159 8 89 265110449970 1905530177037 2170640627007 mark14_101 total109 (by decide)
  have total93 : markedEndpointPart ⟨14,by decide⟩ 151 105 = 2455883003715 :=
    certifiedMarkedConcat ⟨14,by decide⟩ 151 8 97 285242376708 2170640627007 2455883003715 mark14_93 total101 (by decide)
  have total85 : markedEndpointPart ⟨14,by decide⟩ 143 113 = 2759898510270 :=
    certifiedMarkedConcat ⟨14,by decide⟩ 143 8 105 304015506555 2455883003715 2759898510270 mark14_85 total93 (by decide)
  have total77 : markedEndpointPart ⟨14,by decide⟩ 135 121 = 3080481254407 :=
    certifiedMarkedConcat ⟨14,by decide⟩ 135 8 113 320582744137 2759898510270 3080481254407 mark14_77 total85 (by decide)
  have total70 : markedEndpointPart ⟨14,by decide⟩ 128 128 = 3376149991930 :=
    certifiedMarkedConcat ⟨14,by decide⟩ 128 7 121 295668737523 3080481254407 3376149991930 mark14_70 total77 (by decide)
  have total63 : markedEndpointPart ⟨14,by decide⟩ 121 135 = 3689151931002 :=
    certifiedMarkedConcat ⟨14,by decide⟩ 121 7 128 313001939072 3376149991930 3689151931002 mark14_63 total70 (by decide)
  have total56 : markedEndpointPart ⟨14,by decide⟩ 114 142 = 4024292677545 :=
    certifiedMarkedConcat ⟨14,by decide⟩ 114 7 135 335140746543 3689151931002 4024292677545 mark14_56 total63 (by decide)
  have total49 : markedEndpointPart ⟨14,by decide⟩ 107 149 = 4386634679262 :=
    certifiedMarkedConcat ⟨14,by decide⟩ 107 7 142 362342001717 4024292677545 4386634679262 mark14_49 total56 (by decide)
  have total42 : markedEndpointPart ⟨14,by decide⟩ 100 156 = 4781760706360 :=
    certifiedMarkedConcat ⟨14,by decide⟩ 100 7 149 395126027098 4386634679262 4781760706360 mark14_42 total49 (by decide)
  have total35 : markedEndpointPart ⟨14,by decide⟩ 93 163 = 5216074796234 :=
    certifiedMarkedConcat ⟨14,by decide⟩ 93 7 156 434314089874 4781760706360 5216074796234 mark14_35 total42 (by decide)
  have total28 : markedEndpointPart ⟨14,by decide⟩ 86 170 = 5697039436714 :=
    certifiedMarkedConcat ⟨14,by decide⟩ 86 7 163 480964640480 5216074796234 5697039436714 mark14_28 total35 (by decide)
  have total21 : markedEndpointPart ⟨14,by decide⟩ 79 177 = 6234437042044 :=
    certifiedMarkedConcat ⟨14,by decide⟩ 79 7 170 537397605330 5697039436714 6234437042044 mark14_21 total28 (by decide)
  have total14 : markedEndpointPart ⟨14,by decide⟩ 72 184 = 6840759790619 :=
    certifiedMarkedConcat ⟨14,by decide⟩ 72 7 177 606322748575 6234437042044 6840759790619 mark14_14 total21 (by decide)
  have total7 : markedEndpointPart ⟨14,by decide⟩ 65 191 = 7530535748449 :=
    certifiedMarkedConcat ⟨14,by decide⟩ 65 7 184 689775957830 6840759790619 7530535748449 mark14_7 total14 (by decide)
  have total0 : markedEndpointPart ⟨14,by decide⟩ 58 198 = 8292609302309 :=
    certifiedMarkedConcat ⟨14,by decide⟩ 58 7 191 762073553860 7530535748449 8292609302309 mark14_0 total7 (by decide)
  exact (markedEndpoint_whole ⟨14,by decide⟩).symm.trans total0

theorem endpoint15 : analyticMarkedFor packedPower ⟨15,by decide⟩=8289025527167 := by
  have total193 : markedEndpointPart ⟨15,by decide⟩ 251 5 = 80162880200 :=
    mark15_193
  have total185 : markedEndpointPart ⟨15,by decide⟩ 243 13 = 208148177361 :=
    certifiedMarkedConcat ⟨15,by decide⟩ 243 8 5 127985297161 80162880200 208148177361 mark15_185 total193 (by decide)
  have total177 : markedEndpointPart ⟨15,by decide⟩ 235 21 = 336801810554 :=
    certifiedMarkedConcat ⟨15,by decide⟩ 235 8 13 128653633193 208148177361 336801810554 mark15_177 total185 (by decide)
  have total170 : markedEndpointPart ⟨15,by decide⟩ 228 28 = 450705633915 :=
    certifiedMarkedConcat ⟨15,by decide⟩ 228 7 21 113903823361 336801810554 450705633915 mark15_170 total177 (by decide)
  have total164 : markedEndpointPart ⟨15,by decide⟩ 222 34 = 551582085573 :=
    certifiedMarkedConcat ⟨15,by decide⟩ 222 6 28 100876451658 450705633915 551582085573 mark15_164 total170 (by decide)
  have total158 : markedEndpointPart ⟨15,by decide⟩ 216 40 = 660889289023 :=
    certifiedMarkedConcat ⟨15,by decide⟩ 216 6 34 109307203450 551582085573 660889289023 mark15_158 total164 (by decide)
  have total151 : markedEndpointPart ⟨15,by decide⟩ 209 47 = 800925160910 :=
    certifiedMarkedConcat ⟨15,by decide⟩ 209 7 40 140035871887 660889289023 800925160910 mark15_151 total158 (by decide)
  have total144 : markedEndpointPart ⟨15,by decide⟩ 202 54 = 953374790426 :=
    certifiedMarkedConcat ⟨15,by decide⟩ 202 7 47 152449629516 800925160910 953374790426 mark15_144 total151 (by decide)
  have total137 : markedEndpointPart ⟨15,by decide⟩ 195 61 = 1117928794153 :=
    certifiedMarkedConcat ⟨15,by decide⟩ 195 7 54 164554003727 953374790426 1117928794153 mark15_137 total144 (by decide)
  have total130 : markedEndpointPart ⟨15,by decide⟩ 188 68 = 1294806183917 :=
    certifiedMarkedConcat ⟨15,by decide⟩ 188 7 61 176877389764 1117928794153 1294806183917 mark15_130 total137 (by decide)
  have total123 : markedEndpointPart ⟨15,by decide⟩ 181 75 = 1484319427429 :=
    certifiedMarkedConcat ⟨15,by decide⟩ 181 7 68 189513243512 1294806183917 1484319427429 mark15_123 total130 (by decide)
  have total116 : markedEndpointPart ⟨15,by decide⟩ 174 82 = 1687034176906 :=
    certifiedMarkedConcat ⟨15,by decide⟩ 174 7 75 202714749477 1484319427429 1687034176906 mark15_116 total123 (by decide)
  have total109 : markedEndpointPart ⟨15,by decide⟩ 167 89 = 1903431198779 :=
    certifiedMarkedConcat ⟨15,by decide⟩ 167 7 82 216397021873 1687034176906 1903431198779 mark15_109 total116 (by decide)
  have total101 : markedEndpointPart ⟨15,by decide⟩ 159 97 = 2168392010265 :=
    certifiedMarkedConcat ⟨15,by decide⟩ 159 8 89 264960811486 1903431198779 2168392010265 mark15_101 total109 (by decide)
  have total93 : markedEndpointPart ⟨15,by decide⟩ 151 105 = 2453480620653 :=
    certifiedMarkedConcat ⟨15,by decide⟩ 151 8 97 285088610388 2168392010265 2453480620653 mark15_93 total101 (by decide)
  have total85 : markedEndpointPart ⟨15,by decide⟩ 143 113 = 2757323245053 :=
    certifiedMarkedConcat ⟨15,by decide⟩ 143 8 105 303842624400 2453480620653 2757323245053 mark15_85 total93 (by decide)
  have total77 : markedEndpointPart ⟨15,by decide⟩ 135 121 = 3077723012381 :=
    certifiedMarkedConcat ⟨15,by decide⟩ 135 8 113 320399767328 2757323245053 3077723012381 mark15_77 total85 (by decide)
  have total70 : markedEndpointPart ⟨15,by decide⟩ 128 128 = 3373228618365 :=
    certifiedMarkedConcat ⟨15,by decide⟩ 128 7 121 295505605984 3077723012381 3373228618365 mark15_70 total77 (by decide)
  have total63 : markedEndpointPart ⟨15,by decide⟩ 121 135 = 3686090994031 :=
    certifiedMarkedConcat ⟨15,by decide⟩ 121 7 128 312862375666 3373228618365 3686090994031 mark15_63 total70 (by decide)
  have total56 : markedEndpointPart ⟨15,by decide⟩ 114 142 = 4021122041978 :=
    certifiedMarkedConcat ⟨15,by decide⟩ 114 7 135 335031047947 3686090994031 4021122041978 mark15_56 total63 (by decide)
  have total49 : markedEndpointPart ⟨15,by decide⟩ 107 149 = 4383371139774 :=
    certifiedMarkedConcat ⟨15,by decide⟩ 107 7 142 362249097796 4021122041978 4383371139774 mark15_49 total56 (by decide)
  have total42 : markedEndpointPart ⟨15,by decide⟩ 100 156 = 4778418847068 :=
    certifiedMarkedConcat ⟨15,by decide⟩ 100 7 149 395047707294 4383371139774 4778418847068 mark15_42 total49 (by decide)
  have total35 : markedEndpointPart ⟨15,by decide⟩ 93 163 = 5212670274443 :=
    certifiedMarkedConcat ⟨15,by decide⟩ 93 7 156 434251427375 4778418847068 5212670274443 mark15_35 total42 (by decide)
  have total28 : markedEndpointPart ⟨15,by decide⟩ 86 170 = 5693580644207 :=
    certifiedMarkedConcat ⟨15,by decide⟩ 86 7 163 480910369764 5212670274443 5693580644207 mark15_28 total35 (by decide)
  have total21 : markedEndpointPart ⟨15,by decide⟩ 79 177 = 6230939629558 :=
    certifiedMarkedConcat ⟨15,by decide⟩ 79 7 170 537358985351 5693580644207 6230939629558 mark15_21 total28 (by decide)
  have total14 : markedEndpointPart ⟨15,by decide⟩ 72 184 = 6837232164203 :=
    certifiedMarkedConcat ⟨15,by decide⟩ 72 7 177 606292534645 6230939629558 6837232164203 mark15_14 total21 (by decide)
  have total7 : markedEndpointPart ⟨15,by decide⟩ 65 191 = 7526979694618 :=
    certifiedMarkedConcat ⟨15,by decide⟩ 65 7 184 689747530415 6837232164203 7526979694618 mark15_7 total14 (by decide)
  have total0 : markedEndpointPart ⟨15,by decide⟩ 58 198 = 8289025527167 :=
    certifiedMarkedConcat ⟨15,by decide⟩ 58 7 191 762045832549 7526979694618 8289025527167 mark15_0 total7 (by decide)
  exact (markedEndpoint_whole ⟨15,by decide⟩).symm.trans total0

end
end OppermannP2.AdaptiveD9CompactBand2260Through2276
