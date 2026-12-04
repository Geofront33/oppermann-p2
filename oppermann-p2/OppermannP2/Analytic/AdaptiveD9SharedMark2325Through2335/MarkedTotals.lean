import OppermannP2.Analytic.AdaptiveD9SharedMark2325Through2335.MarkedEndpoint0
import OppermannP2.Analytic.AdaptiveD9SharedMark2325Through2335.MarkedEndpoint7
import OppermannP2.Analytic.AdaptiveD9SharedMark2325Through2335.MarkedEndpoint13
import OppermannP2.Analytic.AdaptiveD9SharedMark2325Through2335.MarkedEndpoint19
import OppermannP2.Analytic.AdaptiveD9SharedMark2325Through2335.MarkedEndpoint25
import OppermannP2.Analytic.AdaptiveD9SharedMark2325Through2335.MarkedEndpoint31
import OppermannP2.Analytic.AdaptiveD9SharedMark2325Through2335.MarkedEndpoint37
import OppermannP2.Analytic.AdaptiveD9SharedMark2325Through2335.MarkedEndpoint43
import OppermannP2.Analytic.AdaptiveD9SharedMark2325Through2335.MarkedEndpoint49
import OppermannP2.Analytic.AdaptiveD9SharedMark2325Through2335.MarkedEndpoint55
import OppermannP2.Analytic.AdaptiveD9SharedMark2325Through2335.MarkedEndpoint61
import OppermannP2.Analytic.AdaptiveD9SharedMark2325Through2335.MarkedEndpoint67
import OppermannP2.Analytic.AdaptiveD9SharedMark2325Through2335.MarkedEndpoint73
import OppermannP2.Analytic.AdaptiveD9SharedMark2325Through2335.MarkedEndpoint80
import OppermannP2.Analytic.AdaptiveD9SharedMark2325Through2335.MarkedEndpoint87
import OppermannP2.Analytic.AdaptiveD9SharedMark2325Through2335.MarkedEndpoint94
import OppermannP2.Analytic.AdaptiveD9SharedMark2325Through2335.MarkedEndpoint101
import OppermannP2.Analytic.AdaptiveD9SharedMark2325Through2335.MarkedEndpoint108
import OppermannP2.Analytic.AdaptiveD9SharedMark2325Through2335.MarkedEndpoint115
import OppermannP2.Analytic.AdaptiveD9SharedMark2325Through2335.MarkedEndpoint122
import OppermannP2.Analytic.AdaptiveD9SharedMark2325Through2335.MarkedEndpoint128
import OppermannP2.Analytic.AdaptiveD9SharedMark2325Through2335.MarkedEndpoint134
import OppermannP2.Analytic.AdaptiveD9SharedMark2325Through2335.MarkedEndpoint140
import OppermannP2.Analytic.AdaptiveD9SharedMark2325Through2335.MarkedEndpoint146
import OppermannP2.Analytic.AdaptiveD9SharedMark2325Through2335.MarkedEndpoint152
import OppermannP2.Analytic.AdaptiveD9SharedMark2325Through2335.MarkedEndpoint158
import OppermannP2.Analytic.AdaptiveD9SharedMark2325Through2335.MarkedEndpoint164
import OppermannP2.Analytic.AdaptiveD9SharedMark2325Through2335.MarkedEndpoint170
import OppermannP2.Analytic.AdaptiveD9SharedMark2325Through2335.MarkedEndpoint176
import OppermannP2.Analytic.AdaptiveD9SharedMark2325Through2335.MarkedEndpoint183
import OppermannP2.Analytic.AdaptiveD9SharedMark2325Through2335.MarkedEndpoint192

namespace OppermannP2.AdaptiveD9SharedMark2325Through2335

set_option Elab.async false
set_option maxRecDepth 60000
set_option maxHeartbeats 0

noncomputable section

private theorem certifiedMarkedConcat (k : Fin 10)
    (start count tail firstAmount nextAmount total : ℕ)
    (first : markedEndpointPart k start count=firstAmount)
    (next : markedEndpointPart k (start+count) tail=nextAmount)
    (sum : firstAmount+nextAmount=total) : markedEndpointPart k start (count+tail)=total := by
  calc
    _ = markedEndpointPart k start count+markedEndpointPart k (start+count) tail :=
      markedEndpoint_split k start count tail
    _ = firstAmount+nextAmount := congrArg₂ (fun x y : ℕ => x+y) first next
    _ = total := sum

theorem endpoint0 : analyticMarkedFor packedPower ⟨0,by decide⟩=8275016871032 := by
  have totalAt192 : markedEndpointPart ⟨0,by decide⟩ 251 12=184645869330 :=
    mark0_192
  have totalAt183 : markedEndpointPart ⟨0,by decide⟩ 242 21=324300472646 :=
    certifiedMarkedConcat ⟨0,by decide⟩ 242 9 12 139654603316 184645869330 324300472646 mark0_183 totalAt192 (by decide)
  have totalAt176 : markedEndpointPart ⟨0,by decide⟩ 235 28=434229951012 :=
    certifiedMarkedConcat ⟨0,by decide⟩ 235 7 21 109929478366 324300472646 434229951012 mark0_176 totalAt183 (by decide)
  have totalAt170 : markedEndpointPart ⟨0,by decide⟩ 229 34=530706142443 :=
    certifiedMarkedConcat ⟨0,by decide⟩ 229 6 28 96476191431 434229951012 530706142443 mark0_170 totalAt176 (by decide)
  have totalAt164 : markedEndpointPart ⟨0,by decide⟩ 223 40=633848382061 :=
    certifiedMarkedConcat ⟨0,by decide⟩ 223 6 34 103142239618 530706142443 633848382061 mark0_164 totalAt170 (by decide)
  have totalAt158 : markedEndpointPart ⟨0,by decide⟩ 217 46=746619291766 :=
    certifiedMarkedConcat ⟨0,by decide⟩ 217 6 40 112770909705 633848382061 746619291766 mark0_158 totalAt164 (by decide)
  have totalAt152 : markedEndpointPart ⟨0,by decide⟩ 211 52=868398035678 :=
    certifiedMarkedConcat ⟨0,by decide⟩ 211 6 46 121778743912 746619291766 868398035678 mark0_152 totalAt158 (by decide)
  have totalAt146 : markedEndpointPart ⟨0,by decide⟩ 205 58=998870104354 :=
    certifiedMarkedConcat ⟨0,by decide⟩ 205 6 52 130472068676 868398035678 998870104354 mark0_146 totalAt152 (by decide)
  have totalAt140 : markedEndpointPart ⟨0,by decide⟩ 199 64=1137775511841 :=
    certifiedMarkedConcat ⟨0,by decide⟩ 199 6 58 138905407487 998870104354 1137775511841 mark0_140 totalAt146 (by decide)
  have totalAt134 : markedEndpointPart ⟨0,by decide⟩ 193 70=1285426167710 :=
    certifiedMarkedConcat ⟨0,by decide⟩ 193 6 64 147650655869 1137775511841 1285426167710 mark0_134 totalAt140 (by decide)
  have totalAt128 : markedEndpointPart ⟨0,by decide⟩ 187 76=1442030314804 :=
    certifiedMarkedConcat ⟨0,by decide⟩ 187 6 70 156604147094 1285426167710 1442030314804 mark0_128 totalAt134 (by decide)
  have totalAt122 : markedEndpointPart ⟨0,by decide⟩ 181 82=1607850645977 :=
    certifiedMarkedConcat ⟨0,by decide⟩ 181 6 76 165820331173 1442030314804 1607850645977 mark0_122 totalAt128 (by decide)
  have totalAt115 : markedEndpointPart ⟨0,by decide⟩ 174 89=1813229080691 :=
    certifiedMarkedConcat ⟨0,by decide⟩ 174 7 82 205378434714 1607850645977 1813229080691 mark0_115 totalAt122 (by decide)
  have totalAt108 : markedEndpointPart ⟨0,by decide⟩ 167 96=2032227683827 :=
    certifiedMarkedConcat ⟨0,by decide⟩ 167 7 89 218998603136 1813229080691 2032227683827 mark0_108 totalAt115 (by decide)
  have totalAt101 : markedEndpointPart ⟨0,by decide⟩ 160 103=2265315088325 :=
    certifiedMarkedConcat ⟨0,by decide⟩ 160 7 96 233087404498 2032227683827 2265315088325 mark0_101 totalAt108 (by decide)
  have totalAt94 : markedEndpointPart ⟨0,by decide⟩ 153 110=2513585956587 :=
    certifiedMarkedConcat ⟨0,by decide⟩ 153 7 103 248270868262 2265315088325 2513585956587 mark0_94 totalAt101 (by decide)
  have totalAt87 : markedEndpointPart ⟨0,by decide⟩ 146 117=2774792697664 :=
    certifiedMarkedConcat ⟨0,by decide⟩ 146 7 110 261206741077 2513585956587 2774792697664 mark0_87 totalAt94 (by decide)
  have totalAt80 : markedEndpointPart ⟨0,by decide⟩ 139 124=3048309268257 :=
    certifiedMarkedConcat ⟨0,by decide⟩ 139 7 117 273516570593 2774792697664 3048309268257 mark0_80 totalAt87 (by decide)
  have totalAt73 : markedEndpointPart ⟨0,by decide⟩ 132 131=3335288065508 :=
    certifiedMarkedConcat ⟨0,by decide⟩ 132 7 124 286978797251 3048309268257 3335288065508 mark0_73 totalAt80 (by decide)
  have totalAt67 : markedEndpointPart ⟨0,by decide⟩ 126 137=3593714659262 :=
    certifiedMarkedConcat ⟨0,by decide⟩ 126 6 131 258426593754 3335288065508 3593714659262 mark0_67 totalAt73 (by decide)
  have totalAt61 : markedEndpointPart ⟨0,by decide⟩ 120 143=3866527153639 :=
    certifiedMarkedConcat ⟨0,by decide⟩ 120 6 137 272812494377 3593714659262 3866527153639 mark0_61 totalAt67 (by decide)
  have totalAt55 : markedEndpointPart ⟨0,by decide⟩ 114 149=4156781277022 :=
    certifiedMarkedConcat ⟨0,by decide⟩ 114 6 143 290254123383 3866527153639 4156781277022 mark0_55 totalAt61 (by decide)
  have totalAt49 : markedEndpointPart ⟨0,by decide⟩ 108 155=4467492866469 :=
    certifiedMarkedConcat ⟨0,by decide⟩ 108 6 149 310711589447 4156781277022 4467492866469 mark0_49 totalAt55 (by decide)
  have totalAt43 : markedEndpointPart ⟨0,by decide⟩ 102 161=4802019873514 :=
    certifiedMarkedConcat ⟨0,by decide⟩ 102 6 155 334527007045 4467492866469 4802019873514 mark0_43 totalAt49 (by decide)
  have totalAt37 : markedEndpointPart ⟨0,by decide⟩ 96 167=5164217907109 :=
    certifiedMarkedConcat ⟨0,by decide⟩ 96 6 161 362198033595 4802019873514 5164217907109 mark0_37 totalAt43 (by decide)
  have totalAt31 : markedEndpointPart ⟨0,by decide⟩ 90 173=5558450044958 :=
    certifiedMarkedConcat ⟨0,by decide⟩ 90 6 167 394232137849 5164217907109 5558450044958 mark0_31 totalAt37 (by decide)
  have totalAt25 : markedEndpointPart ⟨0,by decide⟩ 84 179=5990048775568 :=
    certifiedMarkedConcat ⟨0,by decide⟩ 84 6 173 431598730610 5558450044958 5990048775568 mark0_25 totalAt31 (by decide)
  have totalAt19 : markedEndpointPart ⟨0,by decide⟩ 78 185=6466002971309 :=
    certifiedMarkedConcat ⟨0,by decide⟩ 78 6 179 475954195741 5990048775568 6466002971309 mark0_19 totalAt25 (by decide)
  have totalAt13 : markedEndpointPart ⟨0,by decide⟩ 72 191=6994023412287 :=
    certifiedMarkedConcat ⟨0,by decide⟩ 72 6 185 528020440978 6466002971309 6994023412287 mark0_13 totalAt19 (by decide)
  have totalAt7 : markedEndpointPart ⟨0,by decide⟩ 66 197=7583302326731 :=
    certifiedMarkedConcat ⟨0,by decide⟩ 66 6 191 589278914444 6994023412287 7583302326731 mark0_7 totalAt13 (by decide)
  have totalAt0 : markedEndpointPart ⟨0,by decide⟩ 59 204=8275016871032 :=
    certifiedMarkedConcat ⟨0,by decide⟩ 59 7 197 691714544301 7583302326731 8275016871032 mark0_0 totalAt7 (by decide)
  exact (markedEndpoint_whole ⟨0,by decide⟩).symm.trans totalAt0

theorem endpoint1 : analyticMarkedFor packedPower ⟨1,by decide⟩=8266872919869 := by
  have totalAt192 : markedEndpointPart ⟨1,by decide⟩ 251 12=183256900686 :=
    mark1_192
  have totalAt183 : markedEndpointPart ⟨1,by decide⟩ 242 21=322136782371 :=
    certifiedMarkedConcat ⟨1,by decide⟩ 242 9 12 138879881685 183256900686 322136782371 mark1_183 totalAt192 (by decide)
  have totalAt176 : markedEndpointPart ⟨1,by decide⟩ 235 28=431623727450 :=
    certifiedMarkedConcat ⟨1,by decide⟩ 235 7 21 109486945079 322136782371 431623727450 mark1_176 totalAt183 (by decide)
  have totalAt170 : markedEndpointPart ⟨1,by decide⟩ 229 34=527789602865 :=
    certifiedMarkedConcat ⟨1,by decide⟩ 229 6 28 96165875415 431623727450 527789602865 mark1_170 totalAt176 (by decide)
  have totalAt164 : markedEndpointPart ⟨1,by decide⟩ 223 40=630788294079 :=
    certifiedMarkedConcat ⟨1,by decide⟩ 223 6 34 102998691214 527789602865 630788294079 mark1_164 totalAt170 (by decide)
  have totalAt158 : markedEndpointPart ⟨1,by decide⟩ 217 46=743397855672 :=
    certifiedMarkedConcat ⟨1,by decide⟩ 217 6 40 112609561593 630788294079 743397855672 mark1_158 totalAt164 (by decide)
  have totalAt152 : markedEndpointPart ⟨1,by decide⟩ 211 52=864987732446 :=
    certifiedMarkedConcat ⟨1,by decide⟩ 211 6 46 121589876774 743397855672 864987732446 mark1_152 totalAt158 (by decide)
  have totalAt146 : markedEndpointPart ⟨1,by decide⟩ 205 58=995244566091 :=
    certifiedMarkedConcat ⟨1,by decide⟩ 205 6 52 130256833645 864987732446 995244566091 mark1_146 totalAt152 (by decide)
  have totalAt140 : markedEndpointPart ⟨1,by decide⟩ 199 64=1133959921668 :=
    certifiedMarkedConcat ⟨1,by decide⟩ 199 6 58 138715355577 995244566091 1133959921668 mark1_140 totalAt146 (by decide)
  have totalAt134 : markedEndpointPart ⟨1,by decide⟩ 193 70=1281407971497 :=
    certifiedMarkedConcat ⟨1,by decide⟩ 193 6 64 147448049829 1133959921668 1281407971497 mark1_134 totalAt140 (by decide)
  have totalAt128 : markedEndpointPart ⟨1,by decide⟩ 187 76=1437796006165 :=
    certifiedMarkedConcat ⟨1,by decide⟩ 187 6 70 156388034668 1281407971497 1437796006165 mark1_128 totalAt134 (by decide)
  have totalAt122 : markedEndpointPart ⟨1,by decide⟩ 181 82=1603386222071 :=
    certifiedMarkedConcat ⟨1,by decide⟩ 181 6 76 165590215906 1437796006165 1603386222071 mark1_122 totalAt128 (by decide)
  have totalAt115 : markedEndpointPart ⟨1,by decide⟩ 174 89=1808507841382 :=
    certifiedMarkedConcat ⟨1,by decide⟩ 174 7 82 205121619311 1603386222071 1808507841382 mark1_115 totalAt122 (by decide)
  have totalAt108 : markedEndpointPart ⟨1,by decide⟩ 167 96=2027221035039 :=
    certifiedMarkedConcat ⟨1,by decide⟩ 167 7 89 218713193657 1808507841382 2027221035039 mark1_108 totalAt115 (by decide)
  have totalAt101 : markedEndpointPart ⟨1,by decide⟩ 160 103=2260058134710 :=
    certifiedMarkedConcat ⟨1,by decide⟩ 160 7 96 232837099671 2027221035039 2260058134710 mark1_101 totalAt108 (by decide)
  have totalAt94 : markedEndpointPart ⟨1,by decide⟩ 153 110=2508022441511 :=
    certifiedMarkedConcat ⟨1,by decide⟩ 153 7 103 247964306801 2260058134710 2508022441511 mark1_94 totalAt101 (by decide)
  have totalAt87 : markedEndpointPart ⟨1,by decide⟩ 146 117=2768885536309 :=
    certifiedMarkedConcat ⟨1,by decide⟩ 146 7 110 260863094798 2508022441511 2768885536309 mark1_87 totalAt94 (by decide)
  have totalAt80 : markedEndpointPart ⟨1,by decide⟩ 139 124=3042034101821 :=
    certifiedMarkedConcat ⟨1,by decide⟩ 139 7 117 273148565512 2768885536309 3042034101821 mark1_80 totalAt87 (by decide)
  have totalAt73 : markedEndpointPart ⟨1,by decide⟩ 132 131=3328654627317 :=
    certifiedMarkedConcat ⟨1,by decide⟩ 132 7 124 286620525496 3042034101821 3328654627317 mark1_73 totalAt80 (by decide)
  have totalAt67 : markedEndpointPart ⟨1,by decide⟩ 126 137=3586829970298 :=
    certifiedMarkedConcat ⟨1,by decide⟩ 126 6 131 258175342981 3328654627317 3586829970298 mark1_67 totalAt73 (by decide)
  have totalAt61 : markedEndpointPart ⟨1,by decide⟩ 120 143=3859441756950 :=
    certifiedMarkedConcat ⟨1,by decide⟩ 120 6 137 272611786652 3586829970298 3859441756950 mark1_61 totalAt67 (by decide)
  have totalAt55 : markedEndpointPart ⟨1,by decide⟩ 114 149=4149508750424 :=
    certifiedMarkedConcat ⟨1,by decide⟩ 114 6 143 290066993474 3859441756950 4149508750424 mark1_55 totalAt61 (by decide)
  have totalAt49 : markedEndpointPart ⟨1,by decide⟩ 108 155=4460059675489 :=
    certifiedMarkedConcat ⟨1,by decide⟩ 108 6 149 310550925065 4149508750424 4460059675489 mark1_49 totalAt55 (by decide)
  have totalAt43 : markedEndpointPart ⟨1,by decide⟩ 102 161=4794457127823 :=
    certifiedMarkedConcat ⟨1,by decide⟩ 102 6 155 334397452334 4460059675489 4794457127823 mark1_43 totalAt49 (by decide)
  have totalAt37 : markedEndpointPart ⟨1,by decide⟩ 96 167=5156542454097 :=
    certifiedMarkedConcat ⟨1,by decide⟩ 96 6 161 362085326274 4794457127823 5156542454097 mark1_37 totalAt43 (by decide)
  have totalAt31 : markedEndpointPart ⟨1,by decide⟩ 90 173=5550675996078 :=
    certifiedMarkedConcat ⟨1,by decide⟩ 90 6 167 394133541981 5156542454097 5550675996078 mark1_31 totalAt37 (by decide)
  have totalAt25 : markedEndpointPart ⟨1,by decide⟩ 84 179=5982194115466 :=
    certifiedMarkedConcat ⟨1,by decide⟩ 84 6 173 431518119388 5550675996078 5982194115466 mark1_25 totalAt31 (by decide)
  have totalAt19 : markedEndpointPart ⟨1,by decide⟩ 78 185=6458075421256 :=
    certifiedMarkedConcat ⟨1,by decide⟩ 78 6 179 475881305790 5982194115466 6458075421256 mark1_19 totalAt25 (by decide)
  have totalAt13 : markedEndpointPart ⟨1,by decide⟩ 72 191=6986025525978 :=
    certifiedMarkedConcat ⟨1,by decide⟩ 72 6 185 527950104722 6458075421256 6986025525978 mark1_13 totalAt19 (by decide)
  have totalAt7 : markedEndpointPart ⟨1,by decide⟩ 66 197=7575233062050 :=
    certifiedMarkedConcat ⟨1,by decide⟩ 66 6 191 589207536072 6986025525978 7575233062050 mark1_7 totalAt13 (by decide)
  have totalAt0 : markedEndpointPart ⟨1,by decide⟩ 59 204=8266872919869 :=
    certifiedMarkedConcat ⟨1,by decide⟩ 59 7 197 691639857819 7575233062050 8266872919869 mark1_0 totalAt7 (by decide)
  exact (markedEndpoint_whole ⟨1,by decide⟩).symm.trans totalAt0

theorem endpoint8 : analyticMarkedFor packedPower ⟨8,by decide⟩=8263113132341 := by
  have totalAt192 : markedEndpointPart ⟨8,by decide⟩ 251 12=182407766833 :=
    mark8_192
  have totalAt183 : markedEndpointPart ⟨8,by decide⟩ 242 21=320571004204 :=
    certifiedMarkedConcat ⟨8,by decide⟩ 242 9 12 138163237371 182407766833 320571004204 mark8_183 totalAt192 (by decide)
  have totalAt176 : markedEndpointPart ⟨8,by decide⟩ 235 28=429835976922 :=
    certifiedMarkedConcat ⟨8,by decide⟩ 235 7 21 109264972718 320571004204 429835976922 mark8_176 totalAt183 (by decide)
  have totalAt170 : markedEndpointPart ⟨8,by decide⟩ 229 34=525922926434 :=
    certifiedMarkedConcat ⟨8,by decide⟩ 229 6 28 96086949512 429835976922 525922926434 mark8_170 totalAt176 (by decide)
  have totalAt164 : markedEndpointPart ⟨8,by decide⟩ 223 40=629566675622 :=
    certifiedMarkedConcat ⟨8,by decide⟩ 223 6 34 103643749188 525922926434 629566675622 mark8_164 totalAt170 (by decide)
  have totalAt158 : markedEndpointPart ⟨8,by decide⟩ 217 46=742675995052 :=
    certifiedMarkedConcat ⟨8,by decide⟩ 217 6 40 113109319430 629566675622 742675995052 mark8_158 totalAt164 (by decide)
  have totalAt152 : markedEndpointPart ⟨8,by decide⟩ 211 52=864571905712 :=
    certifiedMarkedConcat ⟨8,by decide⟩ 211 6 46 121895910660 742675995052 864571905712 mark8_152 totalAt158 (by decide)
  have totalAt146 : markedEndpointPart ⟨8,by decide⟩ 205 58=994943836269 :=
    certifiedMarkedConcat ⟨8,by decide⟩ 205 6 52 130371930557 864571905712 994943836269 mark8_146 totalAt152 (by decide)
  have totalAt140 : markedEndpointPart ⟨8,by decide⟩ 199 64=1133856667636 :=
    certifiedMarkedConcat ⟨8,by decide⟩ 199 6 58 138912831367 994943836269 1133856667636 mark8_140 totalAt146 (by decide)
  have totalAt134 : markedEndpointPart ⟨8,by decide⟩ 193 70=1281388631994 :=
    certifiedMarkedConcat ⟨8,by decide⟩ 193 6 64 147531964358 1133856667636 1281388631994 mark8_134 totalAt140 (by decide)
  have totalAt128 : markedEndpointPart ⟨8,by decide⟩ 187 76=1437745740757 :=
    certifiedMarkedConcat ⟨8,by decide⟩ 187 6 70 156357108763 1281388631994 1437745740757 mark8_128 totalAt134 (by decide)
  have totalAt122 : markedEndpointPart ⟨8,by decide⟩ 181 82=1603190823575 :=
    certifiedMarkedConcat ⟨8,by decide⟩ 181 6 76 165445082818 1437745740757 1603190823575 mark8_122 totalAt128 (by decide)
  have totalAt115 : markedEndpointPart ⟨8,by decide⟩ 174 89=1808157348942 :=
    certifiedMarkedConcat ⟨8,by decide⟩ 174 7 82 204966525367 1603190823575 1808157348942 mark8_115 totalAt122 (by decide)
  have totalAt108 : markedEndpointPart ⟨8,by decide⟩ 167 96=2026517102221 :=
    certifiedMarkedConcat ⟨8,by decide⟩ 167 7 89 218359753279 1808157348942 2026517102221 mark8_108 totalAt115 (by decide)
  have totalAt101 : markedEndpointPart ⟨8,by decide⟩ 160 103=2259142582443 :=
    certifiedMarkedConcat ⟨8,by decide⟩ 160 7 96 232625480222 2026517102221 2259142582443 mark8_101 totalAt108 (by decide)
  have totalAt94 : markedEndpointPart ⟨8,by decide⟩ 153 110=2506558740456 :=
    certifiedMarkedConcat ⟨8,by decide⟩ 153 7 103 247416158013 2259142582443 2506558740456 mark8_94 totalAt101 (by decide)
  have totalAt87 : markedEndpointPart ⟨8,by decide⟩ 146 117=2766631275247 :=
    certifiedMarkedConcat ⟨8,by decide⟩ 146 7 110 260072534791 2506558740456 2766631275247 mark8_87 totalAt94 (by decide)
  have totalAt80 : markedEndpointPart ⟨8,by decide⟩ 139 124=3038811096526 :=
    certifiedMarkedConcat ⟨8,by decide⟩ 139 7 117 272179821279 2766631275247 3038811096526 mark8_80 totalAt87 (by decide)
  have totalAt73 : markedEndpointPart ⟨8,by decide⟩ 132 131=3324463407440 :=
    certifiedMarkedConcat ⟨8,by decide⟩ 132 7 124 285652310914 3038811096526 3324463407440 mark8_73 totalAt80 (by decide)
  have totalAt67 : markedEndpointPart ⟨8,by decide⟩ 126 137=3582068696395 :=
    certifiedMarkedConcat ⟨8,by decide⟩ 126 6 131 257605288955 3324463407440 3582068696395 mark8_67 totalAt73 (by decide)
  have totalAt61 : markedEndpointPart ⟨8,by decide⟩ 120 143=3854354355466 :=
    certifiedMarkedConcat ⟨8,by decide⟩ 120 6 137 272285659071 3582068696395 3854354355466 mark8_61 totalAt67 (by decide)
  have totalAt55 : markedEndpointPart ⟨8,by decide⟩ 114 149=4144149674489 :=
    certifiedMarkedConcat ⟨8,by decide⟩ 114 6 143 289795319023 3854354355466 4144149674489 mark8_55 totalAt61 (by decide)
  have totalAt49 : markedEndpointPart ⟨8,by decide⟩ 108 155=4454555369161 :=
    certifiedMarkedConcat ⟨8,by decide⟩ 108 6 149 310405694672 4144149674489 4454555369161 mark8_49 totalAt55 (by decide)
  have totalAt43 : markedEndpointPart ⟨8,by decide⟩ 102 161=4788961261422 :=
    certifiedMarkedConcat ⟨8,by decide⟩ 102 6 155 334405892261 4454555369161 4788961261422 mark8_43 totalAt49 (by decide)
  have totalAt37 : markedEndpointPart ⟨8,by decide⟩ 96 167=5151135842714 :=
    certifiedMarkedConcat ⟨8,by decide⟩ 96 6 161 362174581292 4788961261422 5151135842714 mark8_37 totalAt43 (by decide)
  have totalAt31 : markedEndpointPart ⟨8,by decide⟩ 90 173=5545426709626 :=
    certifiedMarkedConcat ⟨8,by decide⟩ 90 6 167 394290866912 5151135842714 5545426709626 mark8_31 totalAt37 (by decide)
  have totalAt25 : markedEndpointPart ⟨8,by decide⟩ 84 179=5977197681164 :=
    certifiedMarkedConcat ⟨8,by decide⟩ 84 6 173 431770971538 5545426709626 5977197681164 mark8_25 totalAt31 (by decide)
  have totalAt19 : markedEndpointPart ⟨8,by decide⟩ 78 185=6453379427306 :=
    certifiedMarkedConcat ⟨8,by decide⟩ 78 6 179 476181746142 5977197681164 6453379427306 mark8_19 totalAt25 (by decide)
  have totalAt13 : markedEndpointPart ⟨8,by decide⟩ 72 191=6981642654839 :=
    certifiedMarkedConcat ⟨8,by decide⟩ 72 6 185 528263227533 6453379427306 6981642654839 mark8_13 totalAt19 (by decide)
  have totalAt7 : markedEndpointPart ⟨8,by decide⟩ 66 197=7571156811334 :=
    certifiedMarkedConcat ⟨8,by decide⟩ 66 6 191 589514156495 6981642654839 7571156811334 mark8_7 totalAt13 (by decide)
  have totalAt0 : markedEndpointPart ⟨8,by decide⟩ 59 204=8263113132341 :=
    certifiedMarkedConcat ⟨8,by decide⟩ 59 7 197 691956321007 7571156811334 8263113132341 mark8_0 totalAt7 (by decide)
  exact (markedEndpoint_whole ⟨8,by decide⟩).symm.trans totalAt0

theorem endpoint9 : analyticMarkedFor packedPower ⟨9,by decide⟩=8258707176905 := by
  have totalAt192 : markedEndpointPart ⟨9,by decide⟩ 251 12=181692427827 :=
    mark9_192
  have totalAt183 : markedEndpointPart ⟨9,by decide⟩ 242 21=319459349726 :=
    certifiedMarkedConcat ⟨9,by decide⟩ 242 9 12 137766921899 181692427827 319459349726 mark9_183 totalAt192 (by decide)
  have totalAt176 : markedEndpointPart ⟨9,by decide⟩ 235 28=428498926880 :=
    certifiedMarkedConcat ⟨9,by decide⟩ 235 7 21 109039577154 319459349726 428498926880 mark9_176 totalAt183 (by decide)
  have totalAt170 : markedEndpointPart ⟨9,by decide⟩ 229 34=524424075874 :=
    certifiedMarkedConcat ⟨9,by decide⟩ 229 6 28 95925148994 428498926880 524424075874 mark9_170 totalAt176 (by decide)
  have totalAt164 : markedEndpointPart ⟨9,by decide⟩ 223 40=627984530801 :=
    certifiedMarkedConcat ⟨9,by decide⟩ 223 6 34 103560454927 524424075874 627984530801 mark9_164 totalAt170 (by decide)
  have totalAt158 : markedEndpointPart ⟨9,by decide⟩ 217 46=741000609067 :=
    certifiedMarkedConcat ⟨9,by decide⟩ 217 6 40 113016078266 627984530801 741000609067 mark9_158 totalAt164 (by decide)
  have totalAt152 : markedEndpointPart ⟨9,by decide⟩ 211 52=862789482651 :=
    certifiedMarkedConcat ⟨9,by decide⟩ 211 6 46 121788873584 741000609067 862789482651 mark9_152 totalAt158 (by decide)
  have totalAt146 : markedEndpointPart ⟨9,by decide⟩ 205 58=993040319800 :=
    certifiedMarkedConcat ⟨9,by decide⟩ 205 6 52 130250837149 862789482651 993040319800 mark9_146 totalAt152 (by decide)
  have totalAt140 : markedEndpointPart ⟨9,by decide⟩ 199 64=1131846365097 :=
    certifiedMarkedConcat ⟨9,by decide⟩ 199 6 58 138806045297 993040319800 1131846365097 mark9_140 totalAt146 (by decide)
  have totalAt134 : markedEndpointPart ⟨9,by decide⟩ 193 70=1279264558846 :=
    certifiedMarkedConcat ⟨9,by decide⟩ 193 6 64 147418193749 1131846365097 1279264558846 mark9_134 totalAt140 (by decide)
  have totalAt128 : markedEndpointPart ⟨9,by decide⟩ 187 76=1435500409161 :=
    certifiedMarkedConcat ⟨9,by decide⟩ 187 6 70 156235850315 1279264558846 1435500409161 mark9_128 totalAt134 (by decide)
  have totalAt122 : markedEndpointPart ⟨9,by decide⟩ 181 82=1600816480686 :=
    certifiedMarkedConcat ⟨9,by decide⟩ 181 6 76 165316071525 1435500409161 1600816480686 mark9_122 totalAt128 (by decide)
  have totalAt115 : markedEndpointPart ⟨9,by decide⟩ 174 89=1805639103130 :=
    certifiedMarkedConcat ⟨9,by decide⟩ 174 7 82 204822622444 1600816480686 1805639103130 mark9_115 totalAt122 (by decide)
  have totalAt108 : markedEndpointPart ⟨9,by decide⟩ 167 96=2023838990239 :=
    certifiedMarkedConcat ⟨9,by decide⟩ 167 7 89 218199887109 1805639103130 2023838990239 mark9_108 totalAt115 (by decide)
  have totalAt101 : markedEndpointPart ⟨9,by decide⟩ 160 103=2256324312718 :=
    certifiedMarkedConcat ⟨9,by decide⟩ 160 7 96 232485322479 2023838990239 2256324312718 mark9_101 totalAt108 (by decide)
  have totalAt94 : markedEndpointPart ⟨9,by decide⟩ 153 110=2503569324768 :=
    certifiedMarkedConcat ⟨9,by decide⟩ 153 7 103 247245012050 2256324312718 2503569324768 mark9_94 totalAt101 (by decide)
  have totalAt87 : markedEndpointPart ⟨9,by decide⟩ 146 117=2763450987519 :=
    certifiedMarkedConcat ⟨9,by decide⟩ 146 7 110 259881662751 2503569324768 2763450987519 mark9_87 totalAt94 (by decide)
  have totalAt80 : markedEndpointPart ⟨9,by decide⟩ 139 124=3035427008639 :=
    certifiedMarkedConcat ⟨9,by decide⟩ 139 7 117 271976021120 2763450987519 3035427008639 mark9_80 totalAt87 (by decide)
  have totalAt73 : markedEndpointPart ⟨9,by decide⟩ 132 131=3320880214401 :=
    certifiedMarkedConcat ⟨9,by decide⟩ 132 7 124 285453205762 3035427008639 3320880214401 mark9_73 totalAt80 (by decide)
  have totalAt67 : markedEndpointPart ⟨9,by decide⟩ 126 137=3578345411754 :=
    certifiedMarkedConcat ⟨9,by decide⟩ 126 6 131 257465197353 3320880214401 3578345411754 mark9_67 totalAt73 (by decide)
  have totalAt61 : markedEndpointPart ⟨9,by decide⟩ 120 143=3850519184547 :=
    certifiedMarkedConcat ⟨9,by decide⟩ 120 6 137 272173772793 3578345411754 3850519184547 mark9_61 totalAt67 (by decide)
  have totalAt55 : markedEndpointPart ⟨9,by decide⟩ 114 149=4140210303516 :=
    certifiedMarkedConcat ⟨9,by decide⟩ 114 6 143 289691118969 3850519184547 4140210303516 mark9_55 totalAt61 (by decide)
  have totalAt49 : markedEndpointPart ⟨9,by decide⟩ 108 155=4450526695544 :=
    certifiedMarkedConcat ⟨9,by decide⟩ 108 6 149 310316392028 4140210303516 4450526695544 mark9_49 totalAt55 (by decide)
  have totalAt43 : markedEndpointPart ⟨9,by decide⟩ 102 161=4784860698377 :=
    certifiedMarkedConcat ⟨9,by decide⟩ 102 6 155 334334002833 4450526695544 4784860698377 mark9_43 totalAt49 (by decide)
  have totalAt37 : markedEndpointPart ⟨9,by decide⟩ 96 167=5146972847942 :=
    certifiedMarkedConcat ⟨9,by decide⟩ 96 6 161 362112149565 4784860698377 5146972847942 mark9_37 totalAt43 (by decide)
  have totalAt31 : markedEndpointPart ⟨9,by decide⟩ 90 173=5541209182947 :=
    certifiedMarkedConcat ⟨9,by decide⟩ 90 6 167 394236335005 5146972847942 5541209182947 mark9_31 totalAt37 (by decide)
  have totalAt25 : markedEndpointPart ⟨9,by decide⟩ 84 179=5972936896958 :=
    certifiedMarkedConcat ⟨9,by decide⟩ 84 6 173 431727714011 5541209182947 5972936896958 mark9_25 totalAt31 (by decide)
  have totalAt19 : markedEndpointPart ⟨9,by decide⟩ 78 185=6449081812952 :=
    certifiedMarkedConcat ⟨9,by decide⟩ 78 6 179 476144915994 5972936896958 6449081812952 mark9_19 totalAt25 (by decide)
  have totalAt13 : markedEndpointPart ⟨9,by decide⟩ 72 191=6977309810293 :=
    certifiedMarkedConcat ⟨9,by decide⟩ 72 6 185 528227997341 6449081812952 6977309810293 mark9_13 totalAt19 (by decide)
  have totalAt7 : markedEndpointPart ⟨9,by decide⟩ 66 197=7566788236795 :=
    certifiedMarkedConcat ⟨9,by decide⟩ 66 6 191 589478426502 6977309810293 7566788236795 mark9_7 totalAt13 (by decide)
  have totalAt0 : markedEndpointPart ⟨9,by decide⟩ 59 204=8258707176905 :=
    certifiedMarkedConcat ⟨9,by decide⟩ 59 7 197 691918940110 7566788236795 8258707176905 mark9_0 totalAt7 (by decide)
  exact (markedEndpoint_whole ⟨9,by decide⟩).symm.trans totalAt0

end
end OppermannP2.AdaptiveD9SharedMark2325Through2335
