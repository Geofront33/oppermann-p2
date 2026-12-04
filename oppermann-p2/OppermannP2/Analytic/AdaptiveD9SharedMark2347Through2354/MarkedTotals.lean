import OppermannP2.Analytic.AdaptiveD9SharedMark2347Through2354.MarkedEndpoint0
import OppermannP2.Analytic.AdaptiveD9SharedMark2347Through2354.MarkedEndpoint7
import OppermannP2.Analytic.AdaptiveD9SharedMark2347Through2354.MarkedEndpoint13
import OppermannP2.Analytic.AdaptiveD9SharedMark2347Through2354.MarkedEndpoint19
import OppermannP2.Analytic.AdaptiveD9SharedMark2347Through2354.MarkedEndpoint25
import OppermannP2.Analytic.AdaptiveD9SharedMark2347Through2354.MarkedEndpoint31
import OppermannP2.Analytic.AdaptiveD9SharedMark2347Through2354.MarkedEndpoint37
import OppermannP2.Analytic.AdaptiveD9SharedMark2347Through2354.MarkedEndpoint43
import OppermannP2.Analytic.AdaptiveD9SharedMark2347Through2354.MarkedEndpoint49
import OppermannP2.Analytic.AdaptiveD9SharedMark2347Through2354.MarkedEndpoint55
import OppermannP2.Analytic.AdaptiveD9SharedMark2347Through2354.MarkedEndpoint61
import OppermannP2.Analytic.AdaptiveD9SharedMark2347Through2354.MarkedEndpoint67
import OppermannP2.Analytic.AdaptiveD9SharedMark2347Through2354.MarkedEndpoint73
import OppermannP2.Analytic.AdaptiveD9SharedMark2347Through2354.MarkedEndpoint79
import OppermannP2.Analytic.AdaptiveD9SharedMark2347Through2354.MarkedEndpoint85
import OppermannP2.Analytic.AdaptiveD9SharedMark2347Through2354.MarkedEndpoint92
import OppermannP2.Analytic.AdaptiveD9SharedMark2347Through2354.MarkedEndpoint99
import OppermannP2.Analytic.AdaptiveD9SharedMark2347Through2354.MarkedEndpoint106
import OppermannP2.Analytic.AdaptiveD9SharedMark2347Through2354.MarkedEndpoint113
import OppermannP2.Analytic.AdaptiveD9SharedMark2347Through2354.MarkedEndpoint119
import OppermannP2.Analytic.AdaptiveD9SharedMark2347Through2354.MarkedEndpoint125
import OppermannP2.Analytic.AdaptiveD9SharedMark2347Through2354.MarkedEndpoint131
import OppermannP2.Analytic.AdaptiveD9SharedMark2347Through2354.MarkedEndpoint137
import OppermannP2.Analytic.AdaptiveD9SharedMark2347Through2354.MarkedEndpoint143
import OppermannP2.Analytic.AdaptiveD9SharedMark2347Through2354.MarkedEndpoint149
import OppermannP2.Analytic.AdaptiveD9SharedMark2347Through2354.MarkedEndpoint155
import OppermannP2.Analytic.AdaptiveD9SharedMark2347Through2354.MarkedEndpoint161
import OppermannP2.Analytic.AdaptiveD9SharedMark2347Through2354.MarkedEndpoint167
import OppermannP2.Analytic.AdaptiveD9SharedMark2347Through2354.MarkedEndpoint173
import OppermannP2.Analytic.AdaptiveD9SharedMark2347Through2354.MarkedEndpoint179
import OppermannP2.Analytic.AdaptiveD9SharedMark2347Through2354.MarkedEndpoint186
import OppermannP2.Analytic.AdaptiveD9SharedMark2347Through2354.MarkedEndpoint195

namespace OppermannP2.AdaptiveD9SharedMark2347Through2354

set_option Elab.async false
set_option maxRecDepth 60000
set_option maxHeartbeats 0

noncomputable section

private theorem certifiedMarkedConcat (k : Fin 7)
    (start count tail firstAmount nextAmount total : ℕ)
    (first : markedEndpointPart k start count=firstAmount)
    (next : markedEndpointPart k (start+count) tail=nextAmount)
    (sum : firstAmount+nextAmount=total) : markedEndpointPart k start (count+tail)=total := by
  calc
    _ = markedEndpointPart k start count+markedEndpointPart k (start+count) tail :=
      markedEndpoint_split k start count tail
    _ = firstAmount+nextAmount := congrArg₂ (fun x y : ℕ => x+y) first next
    _ = total := sum

theorem endpoint0 : analyticMarkedFor packedPower ⟨0,by decide⟩=8253657976777 := by
  have totalAt195 : markedEndpointPart ⟨0,by decide⟩ 254 9=135462939511 :=
    mark0_195
  have totalAt186 : markedEndpointPart ⟨0,by decide⟩ 245 18=271752401605 :=
    certifiedMarkedConcat ⟨0,by decide⟩ 245 9 9 136289462094 135462939511 271752401605 mark0_186 totalAt195 (by decide)
  have totalAt179 : markedEndpointPart ⟨0,by decide⟩ 238 25=379349767132 :=
    certifiedMarkedConcat ⟨0,by decide⟩ 238 7 18 107597365527 271752401605 379349767132 mark0_179 totalAt186 (by decide)
  have totalAt173 : markedEndpointPart ⟨0,by decide⟩ 232 31=473393254377 :=
    certifiedMarkedConcat ⟨0,by decide⟩ 232 6 25 94043487245 379349767132 473393254377 mark0_173 totalAt179 (by decide)
  have totalAt167 : markedEndpointPart ⟨0,by decide⟩ 226 37=573317724362 :=
    certifiedMarkedConcat ⟨0,by decide⟩ 226 6 31 99924469985 473393254377 573317724362 mark0_167 totalAt173 (by decide)
  have totalAt161 : markedEndpointPart ⟨0,by decide⟩ 220 43=682560448675 :=
    certifiedMarkedConcat ⟨0,by decide⟩ 220 6 37 109242724313 573317724362 682560448675 mark0_161 totalAt167 (by decide)
  have totalAt155 : markedEndpointPart ⟨0,by decide⟩ 214 49=800583907030 :=
    certifiedMarkedConcat ⟨0,by decide⟩ 214 6 43 118023458355 682560448675 800583907030 mark0_155 totalAt161 (by decide)
  have totalAt149 : markedEndpointPart ⟨0,by decide⟩ 208 55=927056583509 :=
    certifiedMarkedConcat ⟨0,by decide⟩ 208 6 49 126472676479 800583907030 927056583509 mark0_149 totalAt155 (by decide)
  have totalAt143 : markedEndpointPart ⟨0,by decide⟩ 202 61=1061763989633 :=
    certifiedMarkedConcat ⟨0,by decide⟩ 202 6 55 134707406124 927056583509 1061763989633 mark0_143 totalAt149 (by decide)
  have totalAt137 : markedEndpointPart ⟨0,by decide⟩ 196 67=1204916469058 :=
    certifiedMarkedConcat ⟨0,by decide⟩ 196 6 61 143152479425 1061763989633 1204916469058 mark0_137 totalAt143 (by decide)
  have totalAt131 : markedEndpointPart ⟨0,by decide⟩ 190 73=1356705089821 :=
    certifiedMarkedConcat ⟨0,by decide⟩ 190 6 67 151788620763 1204916469058 1356705089821 mark0_131 totalAt137 (by decide)
  have totalAt125 : markedEndpointPart ⟨0,by decide⟩ 184 79=1517375835690 :=
    certifiedMarkedConcat ⟨0,by decide⟩ 184 6 73 160670745869 1356705089821 1517375835690 mark0_125 totalAt131 (by decide)
  have totalAt119 : markedEndpointPart ⟨0,by decide⟩ 178 85=1687227681604 :=
    certifiedMarkedConcat ⟨0,by decide⟩ 178 6 79 169851845914 1517375835690 1687227681604 mark0_119 totalAt125 (by decide)
  have totalAt113 : markedEndpointPart ⟨0,by decide⟩ 172 91=1866447110988 :=
    certifiedMarkedConcat ⟨0,by decide⟩ 172 6 85 179219429384 1687227681604 1866447110988 mark0_113 totalAt119 (by decide)
  have totalAt106 : markedEndpointPart ⟨0,by decide⟩ 165 98=2088129152003 :=
    certifiedMarkedConcat ⟨0,by decide⟩ 165 7 91 221682041015 1866447110988 2088129152003 mark0_106 totalAt113 (by decide)
  have totalAt99 : markedEndpointPart ⟨0,by decide⟩ 158 105=2324111199473 :=
    certifiedMarkedConcat ⟨0,by decide⟩ 158 7 98 235982047470 2088129152003 2324111199473 mark0_99 totalAt106 (by decide)
  have totalAt92 : markedEndpointPart ⟨0,by decide⟩ 151 112=2574103786552 :=
    certifiedMarkedConcat ⟨0,by decide⟩ 151 7 105 249992587079 2324111199473 2574103786552 mark0_92 totalAt99 (by decide)
  have totalAt85 : markedEndpointPart ⟨0,by decide⟩ 144 119=2835921973224 :=
    certifiedMarkedConcat ⟨0,by decide⟩ 144 7 112 261818186672 2574103786552 2835921973224 mark0_85 totalAt92 (by decide)
  have totalAt79 : markedEndpointPart ⟨0,by decide⟩ 138 125=3070153719567 :=
    certifiedMarkedConcat ⟨0,by decide⟩ 138 6 119 234231746343 2835921973224 3070153719567 mark0_79 totalAt85 (by decide)
  have totalAt73 : markedEndpointPart ⟨0,by decide⟩ 132 131=3314465551336 :=
    certifiedMarkedConcat ⟨0,by decide⟩ 132 6 125 244311831769 3070153719567 3314465551336 mark0_73 totalAt79 (by decide)
  have totalAt67 : markedEndpointPart ⟨0,by decide⟩ 126 137=3570983438595 :=
    certifiedMarkedConcat ⟨0,by decide⟩ 126 6 131 256517887259 3314465551336 3570983438595 mark0_67 totalAt73 (by decide)
  have totalAt61 : markedEndpointPart ⟨0,by decide⟩ 120 143=3842511310266 :=
    certifiedMarkedConcat ⟨0,by decide⟩ 120 6 137 271527871671 3570983438595 3842511310266 mark0_61 totalAt67 (by decide)
  have totalAt55 : markedEndpointPart ⟨0,by decide⟩ 114 149=4131859467988 :=
    certifiedMarkedConcat ⟨0,by decide⟩ 114 6 143 289348157722 3842511310266 4131859467988 mark0_55 totalAt61 (by decide)
  have totalAt49 : markedEndpointPart ⟨0,by decide⟩ 108 155=4442026211054 :=
    certifiedMarkedConcat ⟨0,by decide⟩ 108 6 149 310166743066 4131859467988 4442026211054 mark0_49 totalAt55 (by decide)
  have totalAt43 : markedEndpointPart ⟨0,by decide⟩ 102 161=4776390643370 :=
    certifiedMarkedConcat ⟨0,by decide⟩ 102 6 155 334364432316 4442026211054 4776390643370 mark0_43 totalAt49 (by decide)
  have totalAt37 : markedEndpointPart ⟨0,by decide⟩ 96 167=5138722096842 :=
    certifiedMarkedConcat ⟨0,by decide⟩ 96 6 161 362331453472 4776390643370 5138722096842 mark0_37 totalAt43 (by decide)
  have totalAt31 : markedEndpointPart ⟨0,by decide⟩ 90 173=5533305750107 :=
    certifiedMarkedConcat ⟨0,by decide⟩ 90 6 167 394583653265 5138722096842 5533305750107 mark0_31 totalAt37 (by decide)
  have totalAt25 : markedEndpointPart ⟨0,by decide⟩ 84 179=5965533416633 :=
    certifiedMarkedConcat ⟨0,by decide⟩ 84 6 173 432227666526 5533305750107 5965533416633 mark0_25 totalAt31 (by decide)
  have totalAt19 : markedEndpointPart ⟨0,by decide⟩ 78 185=6442258806848 :=
    certifiedMarkedConcat ⟨0,by decide⟩ 78 6 179 476725390215 5965533416633 6442258806848 mark0_19 totalAt25 (by decide)
  have totalAt13 : markedEndpointPart ⟨0,by decide⟩ 72 191=6971070379967 :=
    certifiedMarkedConcat ⟨0,by decide⟩ 72 6 185 528811573119 6442258806848 6971070379967 mark0_13 totalAt19 (by decide)
  have totalAt7 : markedEndpointPart ⟨0,by decide⟩ 66 197=7561131629260 :=
    certifiedMarkedConcat ⟨0,by decide⟩ 66 6 191 590061249293 6971070379967 7561131629260 mark0_7 totalAt13 (by decide)
  have totalAt0 : markedEndpointPart ⟨0,by decide⟩ 59 204=8253657976777 :=
    certifiedMarkedConcat ⟨0,by decide⟩ 59 7 197 692526347517 7561131629260 8253657976777 mark0_0 totalAt7 (by decide)
  exact (markedEndpoint_whole ⟨0,by decide⟩).symm.trans totalAt0

theorem endpoint1 : analyticMarkedFor packedPower ⟨1,by decide⟩=8246717795656 := by
  have totalAt195 : markedEndpointPart ⟨1,by decide⟩ 254 9=134560216356 :=
    mark1_195
  have totalAt186 : markedEndpointPart ⟨1,by decide⟩ 245 18=270205945156 :=
    certifiedMarkedConcat ⟨1,by decide⟩ 245 9 9 135645728800 134560216356 270205945156 mark1_186 totalAt195 (by decide)
  have totalAt179 : markedEndpointPart ⟨1,by decide⟩ 238 25=377373412358 :=
    certifiedMarkedConcat ⟨1,by decide⟩ 238 7 18 107167467202 270205945156 377373412358 mark1_179 totalAt186 (by decide)
  have totalAt173 : markedEndpointPart ⟨1,by decide⟩ 232 31=471123353693 :=
    certifiedMarkedConcat ⟨1,by decide⟩ 232 6 25 93749941335 377373412358 471123353693 mark1_173 totalAt179 (by decide)
  have totalAt167 : markedEndpointPart ⟨1,by decide⟩ 226 37=570914220365 :=
    certifiedMarkedConcat ⟨1,by decide⟩ 226 6 31 99790866672 471123353693 570914220365 mark1_167 totalAt173 (by decide)
  have totalAt161 : markedEndpointPart ⟨1,by decide⟩ 220 43=680011445529 :=
    certifiedMarkedConcat ⟨1,by decide⟩ 220 6 37 109097225164 570914220365 680011445529 mark1_161 totalAt167 (by decide)
  have totalAt155 : markedEndpointPart ⟨1,by decide⟩ 214 49=797871612536 :=
    certifiedMarkedConcat ⟨1,by decide⟩ 214 6 43 117860167007 680011445529 797871612536 mark1_155 totalAt161 (by decide)
  have totalAt149 : markedEndpointPart ⟨1,by decide⟩ 208 55=924154960498 :=
    certifiedMarkedConcat ⟨1,by decide⟩ 208 6 49 126283347962 797871612536 924154960498 mark1_149 totalAt155 (by decide)
  have totalAt143 : markedEndpointPart ⟨1,by decide⟩ 202 61=1058693464474 :=
    certifiedMarkedConcat ⟨1,by decide⟩ 202 6 55 134538503976 924154960498 1058693464474 mark1_143 totalAt149 (by decide)
  have totalAt137 : markedEndpointPart ⟨1,by decide⟩ 196 67=1201666704872 :=
    certifiedMarkedConcat ⟨1,by decide⟩ 196 6 61 142973240398 1058693464474 1201666704872 mark1_137 totalAt143 (by decide)
  have totalAt131 : markedEndpointPart ⟨1,by decide⟩ 190 73=1353264690036 :=
    certifiedMarkedConcat ⟨1,by decide⟩ 190 6 67 151597985164 1201666704872 1353264690036 mark1_131 totalAt137 (by decide)
  have totalAt125 : markedEndpointPart ⟨1,by decide⟩ 184 79=1513732499835 :=
    certifiedMarkedConcat ⟨1,by decide⟩ 184 6 73 160467809799 1353264690036 1513732499835 mark1_125 totalAt131 (by decide)
  have totalAt119 : markedEndpointPart ⟨1,by decide⟩ 178 85=1683368694402 :=
    certifiedMarkedConcat ⟨1,by decide⟩ 178 6 79 169636194567 1513732499835 1683368694402 mark1_119 totalAt125 (by decide)
  have totalAt113 : markedEndpointPart ⟨1,by decide⟩ 172 91=1862399738824 :=
    certifiedMarkedConcat ⟨1,by decide⟩ 172 6 85 179031044422 1683368694402 1862399738824 mark1_113 totalAt119 (by decide)
  have totalAt106 : markedEndpointPart ⟨1,by decide⟩ 165 98=2083844907838 :=
    certifiedMarkedConcat ⟨1,by decide⟩ 165 7 91 221445169014 1862399738824 2083844907838 mark1_106 totalAt113 (by decide)
  have totalAt99 : markedEndpointPart ⟨1,by decide⟩ 158 105=2319582482580 :=
    certifiedMarkedConcat ⟨1,by decide⟩ 158 7 98 235737574742 2083844907838 2319582482580 mark1_99 totalAt106 (by decide)
  have totalAt92 : markedEndpointPart ⟨1,by decide⟩ 151 112=2569298115580 :=
    certifiedMarkedConcat ⟨1,by decide⟩ 151 7 105 249715633000 2319582482580 2569298115580 mark1_92 totalAt99 (by decide)
  have totalAt85 : markedEndpointPart ⟨1,by decide⟩ 144 119=2830788074852 :=
    certifiedMarkedConcat ⟨1,by decide⟩ 144 7 112 261489959272 2569298115580 2830788074852 mark1_85 totalAt92 (by decide)
  have totalAt79 : markedEndpointPart ⟨1,by decide⟩ 138 125=3064743937915 :=
    certifiedMarkedConcat ⟨1,by decide⟩ 138 6 119 233955863063 2830788074852 3064743937915 mark1_79 totalAt85 (by decide)
  have totalAt73 : markedEndpointPart ⟨1,by decide⟩ 132 131=3308791293177 :=
    certifiedMarkedConcat ⟨1,by decide⟩ 132 6 125 244047355262 3064743937915 3308791293177 mark1_73 totalAt79 (by decide)
  have totalAt67 : markedEndpointPart ⟨1,by decide⟩ 126 137=3565097857036 :=
    certifiedMarkedConcat ⟨1,by decide⟩ 126 6 131 256306563859 3308791293177 3565097857036 mark1_67 totalAt73 (by decide)
  have totalAt61 : markedEndpointPart ⟨1,by decide⟩ 120 143=3836443377590 :=
    certifiedMarkedConcat ⟨1,by decide⟩ 120 6 137 271345520554 3565097857036 3836443377590 mark1_61 totalAt67 (by decide)
  have totalAt55 : markedEndpointPart ⟨1,by decide⟩ 114 149=4125634428887 :=
    certifiedMarkedConcat ⟨1,by decide⟩ 114 6 143 289191051297 3836443377590 4125634428887 mark1_55 totalAt61 (by decide)
  have totalAt49 : markedEndpointPart ⟨1,by decide⟩ 108 155=4435675117301 :=
    certifiedMarkedConcat ⟨1,by decide⟩ 108 6 149 310040688414 4125634428887 4435675117301 mark1_49 totalAt55 (by decide)
  have totalAt43 : markedEndpointPart ⟨1,by decide⟩ 102 161=4769929471184 :=
    certifiedMarkedConcat ⟨1,by decide⟩ 102 6 155 334254353883 4435675117301 4769929471184 mark1_43 totalAt49 (by decide)
  have totalAt37 : markedEndpointPart ⟨1,by decide⟩ 96 167=5132159025937 :=
    certifiedMarkedConcat ⟨1,by decide⟩ 96 6 161 362229554753 4769929471184 5132159025937 mark1_37 totalAt43 (by decide)
  have totalAt31 : markedEndpointPart ⟨1,by decide⟩ 90 173=5526659048278 :=
    certifiedMarkedConcat ⟨1,by decide⟩ 90 6 167 394500022341 5132159025937 5526659048278 mark1_31 totalAt37 (by decide)
  have totalAt25 : markedEndpointPart ⟨1,by decide⟩ 84 179=5958818832371 :=
    certifiedMarkedConcat ⟨1,by decide⟩ 84 6 173 432159784093 5526659048278 5958818832371 mark1_25 totalAt31 (by decide)
  have totalAt19 : markedEndpointPart ⟨1,by decide⟩ 78 185=6435486335533 :=
    certifiedMarkedConcat ⟨1,by decide⟩ 78 6 179 476667503162 5958818832371 6435486335533 mark1_19 totalAt25 (by decide)
  have totalAt13 : markedEndpointPart ⟨1,by decide⟩ 72 191=6964241151833 :=
    certifiedMarkedConcat ⟨1,by decide⟩ 72 6 185 528754816300 6435486335533 6964241151833 mark1_13 totalAt19 (by decide)
  have totalAt7 : markedEndpointPart ⟨1,by decide⟩ 66 197=7554244792983 :=
    certifiedMarkedConcat ⟨1,by decide⟩ 66 6 191 590003641150 6964241151833 7554244792983 mark1_7 totalAt13 (by decide)
  have totalAt0 : markedEndpointPart ⟨1,by decide⟩ 59 204=8246717795656 :=
    certifiedMarkedConcat ⟨1,by decide⟩ 59 7 197 692473002673 7554244792983 8246717795656 mark1_0 totalAt7 (by decide)
  exact (markedEndpoint_whole ⟨1,by decide⟩).symm.trans totalAt0

theorem endpoint5 : analyticMarkedFor packedPower ⟨5,by decide⟩=8242042099403 := by
  have totalAt195 : markedEndpointPart ⟨5,by decide⟩ 254 9=133797033187 :=
    mark5_195
  have totalAt186 : markedEndpointPart ⟨5,by decide⟩ 245 18=268948224599 :=
    certifiedMarkedConcat ⟨5,by decide⟩ 245 9 9 135151191412 133797033187 268948224599 mark5_186 totalAt195 (by decide)
  have totalAt179 : markedEndpointPart ⟨5,by decide⟩ 238 25=375721470525 :=
    certifiedMarkedConcat ⟨5,by decide⟩ 238 7 18 106773245926 268948224599 375721470525 mark5_179 totalAt186 (by decide)
  have totalAt173 : markedEndpointPart ⟨5,by decide⟩ 232 31=469258402580 :=
    certifiedMarkedConcat ⟨5,by decide⟩ 232 6 25 93536932055 375721470525 469258402580 mark5_173 totalAt179 (by decide)
  have totalAt167 : markedEndpointPart ⟨5,by decide⟩ 226 37=569293442575 :=
    certifiedMarkedConcat ⟨5,by decide⟩ 226 6 31 100035039995 469258402580 569293442575 mark5_167 totalAt173 (by decide)
  have totalAt161 : markedEndpointPart ⟨5,by decide⟩ 220 43=678568414153 :=
    certifiedMarkedConcat ⟨5,by decide⟩ 220 6 37 109274971578 569293442575 678568414153 mark5_161 totalAt167 (by decide)
  have totalAt155 : markedEndpointPart ⟨5,by decide⟩ 214 49=796523947568 :=
    certifiedMarkedConcat ⟨5,by decide⟩ 214 6 43 117955533415 678568414153 796523947568 mark5_155 totalAt161 (by decide)
  have totalAt149 : markedEndpointPart ⟨5,by decide⟩ 208 55=922790233655 :=
    certifiedMarkedConcat ⟨5,by decide⟩ 208 6 49 126266286087 796523947568 922790233655 mark5_149 totalAt155 (by decide)
  have totalAt143 : markedEndpointPart ⟨5,by decide⟩ 202 61=1057354922081 :=
    certifiedMarkedConcat ⟨5,by decide⟩ 202 6 55 134564688426 922790233655 1057354922081 mark5_143 totalAt149 (by decide)
  have totalAt137 : markedEndpointPart ⟨5,by decide⟩ 196 67=1200296638347 :=
    certifiedMarkedConcat ⟨5,by decide⟩ 196 6 61 142941716266 1057354922081 1200296638347 mark5_137 totalAt143 (by decide)
  have totalAt131 : markedEndpointPart ⟨5,by decide⟩ 190 73=1351803685801 :=
    certifiedMarkedConcat ⟨5,by decide⟩ 190 6 67 151507047454 1200296638347 1351803685801 mark5_131 totalAt137 (by decide)
  have totalAt125 : markedEndpointPart ⟨5,by decide⟩ 184 79=1512119719541 :=
    certifiedMarkedConcat ⟨5,by decide⟩ 184 6 73 160316033740 1351803685801 1512119719541 mark5_125 totalAt131 (by decide)
  have totalAt119 : markedEndpointPart ⟨5,by decide⟩ 178 85=1681543230924 :=
    certifiedMarkedConcat ⟨5,by decide⟩ 178 6 79 169423511383 1512119719541 1681543230924 mark5_119 totalAt125 (by decide)
  have totalAt113 : markedEndpointPart ⟨5,by decide⟩ 172 91=1860435409510 :=
    certifiedMarkedConcat ⟨5,by decide⟩ 172 6 85 178892178586 1681543230924 1860435409510 mark5_113 totalAt119 (by decide)
  have totalAt106 : markedEndpointPart ⟨5,by decide⟩ 165 98=2081641201156 :=
    certifiedMarkedConcat ⟨5,by decide⟩ 165 7 91 221205791646 1860435409510 2081641201156 mark5_106 totalAt113 (by decide)
  have totalAt99 : markedEndpointPart ⟨5,by decide⟩ 158 105=2317093823376 :=
    certifiedMarkedConcat ⟨5,by decide⟩ 158 7 98 235452622220 2081641201156 2317093823376 mark5_99 totalAt106 (by decide)
  have totalAt92 : markedEndpointPart ⟨5,by decide⟩ 151 112=2566395874299 :=
    certifiedMarkedConcat ⟨5,by decide⟩ 151 7 105 249302050923 2317093823376 2566395874299 mark5_92 totalAt99 (by decide)
  have totalAt85 : markedEndpointPart ⟨5,by decide⟩ 144 119=2827273961954 :=
    certifiedMarkedConcat ⟨5,by decide⟩ 144 7 112 260878087655 2566395874299 2827273961954 mark5_85 totalAt92 (by decide)
  have totalAt79 : markedEndpointPart ⟨5,by decide⟩ 138 125=3060703660492 :=
    certifiedMarkedConcat ⟨5,by decide⟩ 138 6 119 233429698538 2827273961954 3060703660492 mark5_79 totalAt85 (by decide)
  have totalAt73 : markedEndpointPart ⟨5,by decide⟩ 132 131=3304247165607 :=
    certifiedMarkedConcat ⟨5,by decide⟩ 132 6 125 243543505115 3060703660492 3304247165607 mark5_73 totalAt79 (by decide)
  have totalAt67 : markedEndpointPart ⟨5,by decide⟩ 126 137=3560214637280 :=
    certifiedMarkedConcat ⟨5,by decide⟩ 126 6 131 255967471673 3304247165607 3560214637280 mark5_67 totalAt73 (by decide)
  have totalAt61 : markedEndpointPart ⟨5,by decide⟩ 120 143=3831308083606 :=
    certifiedMarkedConcat ⟨5,by decide⟩ 120 6 137 271093446326 3560214637280 3831308083606 mark5_61 totalAt67 (by decide)
  have totalAt55 : markedEndpointPart ⟨5,by decide⟩ 114 149=4120323687132 :=
    certifiedMarkedConcat ⟨5,by decide⟩ 114 6 143 289015603526 3831308083606 4120323687132 mark5_55 totalAt61 (by decide)
  have totalAt49 : markedEndpointPart ⟨5,by decide⟩ 108 155=4430286545524 :=
    certifiedMarkedConcat ⟨5,by decide⟩ 108 6 149 309962858392 4120323687132 4430286545524 mark5_49 totalAt55 (by decide)
  have totalAt43 : markedEndpointPart ⟨5,by decide⟩ 102 161=4764511737695 :=
    certifiedMarkedConcat ⟨5,by decide⟩ 102 6 155 334225192171 4430286545524 4764511737695 mark5_43 totalAt49 (by decide)
  have totalAt37 : markedEndpointPart ⟨5,by decide⟩ 96 167=5126735517799 :=
    certifiedMarkedConcat ⟨5,by decide⟩ 96 6 161 362223780104 4764511737695 5126735517799 mark5_37 totalAt43 (by decide)
  have totalAt31 : markedEndpointPart ⟨5,by decide⟩ 90 173=5521287991990 :=
    certifiedMarkedConcat ⟨5,by decide⟩ 90 6 167 394552474191 5126735517799 5521287991990 mark5_31 totalAt37 (by decide)
  have totalAt25 : markedEndpointPart ⟨5,by decide⟩ 84 179=5953553083331 :=
    certifiedMarkedConcat ⟨5,by decide⟩ 84 6 173 432265091341 5521287991990 5953553083331 mark5_25 totalAt31 (by decide)
  have totalAt19 : markedEndpointPart ⟨5,by decide⟩ 78 185=6430360599058 :=
    certifiedMarkedConcat ⟨5,by decide⟩ 78 6 179 476807515727 5953553083331 6430360599058 mark5_19 totalAt25 (by decide)
  have totalAt13 : markedEndpointPart ⟨5,by decide⟩ 72 191=6959258707200 :=
    certifiedMarkedConcat ⟨5,by decide⟩ 72 6 185 528898108142 6430360599058 6959258707200 mark5_13 totalAt19 (by decide)
  have totalAt7 : markedEndpointPart ⟨5,by decide⟩ 66 197=7549402296885 :=
    certifiedMarkedConcat ⟨5,by decide⟩ 66 6 191 590143589685 6959258707200 7549402296885 mark5_7 totalAt13 (by decide)
  have totalAt0 : markedEndpointPart ⟨5,by decide⟩ 59 204=8242042099403 :=
    certifiedMarkedConcat ⟨5,by decide⟩ 59 7 197 692639802518 7549402296885 8242042099403 mark5_0 totalAt7 (by decide)
  exact (markedEndpoint_whole ⟨5,by decide⟩).symm.trans totalAt0

theorem endpoint6 : analyticMarkedFor packedPower ⟨6,by decide⟩=8246399533699 := by
  have totalAt195 : markedEndpointPart ⟨6,by decide⟩ 254 9=134273533476 :=
    mark6_195
  have totalAt186 : markedEndpointPart ⟨6,by decide⟩ 245 18=269792236256 :=
    certifiedMarkedConcat ⟨6,by decide⟩ 245 9 9 135518702780 134273533476 269792236256 mark6_186 totalAt195 (by decide)
  have totalAt179 : markedEndpointPart ⟨6,by decide⟩ 238 25=376779998349 :=
    certifiedMarkedConcat ⟨6,by decide⟩ 238 7 18 106987762093 269792236256 376779998349 mark6_179 totalAt186 (by decide)
  have totalAt173 : markedEndpointPart ⟨6,by decide⟩ 232 31=470492186325 :=
    certifiedMarkedConcat ⟨6,by decide⟩ 232 6 25 93712187976 376779998349 470492186325 mark6_173 totalAt179 (by decide)
  have totalAt167 : markedEndpointPart ⟨6,by decide⟩ 226 37=570778148869 :=
    certifiedMarkedConcat ⟨6,by decide⟩ 226 6 31 100285962544 470492186325 570778148869 mark6_167 totalAt173 (by decide)
  have totalAt161 : markedEndpointPart ⟨6,by decide⟩ 220 43=680282594987 :=
    certifiedMarkedConcat ⟨6,by decide⟩ 220 6 37 109504446118 570778148869 680282594987 mark6_161 totalAt167 (by decide)
  have totalAt155 : markedEndpointPart ⟨6,by decide⟩ 214 49=798443554856 :=
    certifiedMarkedConcat ⟨6,by decide⟩ 214 6 43 118160959869 680282594987 798443554856 mark6_155 totalAt161 (by decide)
  have totalAt149 : markedEndpointPart ⟨6,by decide⟩ 208 55=924884392808 :=
    certifiedMarkedConcat ⟨6,by decide⟩ 208 6 49 126440837952 798443554856 924884392808 mark6_149 totalAt155 (by decide)
  have totalAt143 : markedEndpointPart ⟨6,by decide⟩ 202 61=1059625533847 :=
    certifiedMarkedConcat ⟨6,by decide⟩ 202 6 55 134741141039 924884392808 1059625533847 mark6_143 totalAt149 (by decide)
  have totalAt137 : markedEndpointPart ⟨6,by decide⟩ 196 67=1202725000777 :=
    certifiedMarkedConcat ⟨6,by decide⟩ 196 6 61 143099466930 1059625533847 1202725000777 mark6_137 totalAt143 (by decide)
  have totalAt131 : markedEndpointPart ⟨6,by decide⟩ 190 73=1354371269834 :=
    certifiedMarkedConcat ⟨6,by decide⟩ 190 6 67 151646269057 1202725000777 1354371269834 mark6_131 totalAt137 (by decide)
  have totalAt125 : markedEndpointPart ⟨6,by decide⟩ 184 79=1514808160152 :=
    certifiedMarkedConcat ⟨6,by decide⟩ 184 6 73 160436890318 1354371269834 1514808160152 mark6_125 totalAt131 (by decide)
  have totalAt119 : markedEndpointPart ⟨6,by decide⟩ 178 85=1684334538368 :=
    certifiedMarkedConcat ⟨6,by decide⟩ 178 6 79 169526378216 1514808160152 1684334538368 mark6_119 totalAt125 (by decide)
  have totalAt113 : markedEndpointPart ⟨6,by decide⟩ 172 91=1863340021263 :=
    certifiedMarkedConcat ⟨6,by decide⟩ 172 6 85 179005482895 1684334538368 1863340021263 mark6_113 totalAt119 (by decide)
  have totalAt106 : markedEndpointPart ⟨6,by decide⟩ 165 98=2084656045398 :=
    certifiedMarkedConcat ⟨6,by decide⟩ 165 7 91 221316024135 1863340021263 2084656045398 mark6_106 totalAt113 (by decide)
  have totalAt99 : markedEndpointPart ⟨6,by decide⟩ 158 105=2320203595221 :=
    certifiedMarkedConcat ⟨6,by decide⟩ 158 7 98 235547549823 2084656045398 2320203595221 mark6_99 totalAt106 (by decide)
  have totalAt92 : markedEndpointPart ⟨6,by decide⟩ 151 112=2569567898032 :=
    certifiedMarkedConcat ⟨6,by decide⟩ 151 7 105 249364302811 2320203595221 2569567898032 mark6_92 totalAt99 (by decide)
  have totalAt85 : markedEndpointPart ⟨6,by decide⟩ 144 119=2830459228349 :=
    certifiedMarkedConcat ⟨6,by decide⟩ 144 7 112 260891330317 2569567898032 2830459228349 mark6_85 totalAt92 (by decide)
  have totalAt79 : markedEndpointPart ⟨6,by decide⟩ 138 125=3063894225387 :=
    certifiedMarkedConcat ⟨6,by decide⟩ 138 6 119 233434997038 2830459228349 3063894225387 mark6_79 totalAt85 (by decide)
  have totalAt73 : markedEndpointPart ⟨6,by decide⟩ 132 131=3307443107224 :=
    certifiedMarkedConcat ⟨6,by decide⟩ 132 6 125 243548881837 3063894225387 3307443107224 mark6_73 totalAt79 (by decide)
  have totalAt67 : markedEndpointPart ⟨6,by decide⟩ 126 137=3563446546195 :=
    certifiedMarkedConcat ⟨6,by decide⟩ 126 6 131 256003438971 3307443107224 3563446546195 mark6_67 totalAt73 (by decide)
  have totalAt61 : markedEndpointPart ⟨6,by decide⟩ 120 143=3834591238438 :=
    certifiedMarkedConcat ⟨6,by decide⟩ 120 6 137 271144692243 3563446546195 3834591238438 mark6_61 totalAt67 (by decide)
  have totalAt55 : markedEndpointPart ⟨6,by decide⟩ 114 149=4123671802584 :=
    certifiedMarkedConcat ⟨6,by decide⟩ 114 6 143 289080564146 3834591238438 4123671802584 mark6_55 totalAt61 (by decide)
  have totalAt49 : markedEndpointPart ⟨6,by decide⟩ 108 155=4433718170596 :=
    certifiedMarkedConcat ⟨6,by decide⟩ 108 6 149 310046368012 4123671802584 4433718170596 mark6_49 totalAt55 (by decide)
  have totalAt43 : markedEndpointPart ⟨6,by decide⟩ 102 161=4768035635324 :=
    certifiedMarkedConcat ⟨6,by decide⟩ 102 6 155 334317464728 4433718170596 4768035635324 mark6_43 totalAt49 (by decide)
  have totalAt37 : markedEndpointPart ⟨6,by decide⟩ 96 167=5130355434843 :=
    certifiedMarkedConcat ⟨6,by decide⟩ 96 6 161 362319799519 4768035635324 5130355434843 mark6_37 totalAt43 (by decide)
  have totalAt31 : markedEndpointPart ⟨6,by decide⟩ 90 173=5525015227818 :=
    certifiedMarkedConcat ⟨6,by decide⟩ 90 6 167 394659792975 5130355434843 5525015227818 mark6_31 totalAt37 (by decide)
  have totalAt25 : markedEndpointPart ⟨6,by decide⟩ 84 179=5957398571605 :=
    certifiedMarkedConcat ⟨6,by decide⟩ 84 6 173 432383343787 5525015227818 5957398571605 mark6_25 totalAt31 (by decide)
  have totalAt19 : markedEndpointPart ⟨6,by decide⟩ 78 185=6434331779400 :=
    certifiedMarkedConcat ⟨6,by decide⟩ 78 6 179 476933207795 5957398571605 6434331779400 mark6_19 totalAt25 (by decide)
  have totalAt13 : markedEndpointPart ⟨6,by decide⟩ 72 191=6963356108326 :=
    certifiedMarkedConcat ⟨6,by decide⟩ 72 6 185 529024328926 6434331779400 6963356108326 mark6_13 totalAt19 (by decide)
  have totalAt7 : markedEndpointPart ⟨6,by decide⟩ 66 197=7553625074634 :=
    certifiedMarkedConcat ⟨6,by decide⟩ 66 6 191 590268966308 6963356108326 7553625074634 mark6_7 totalAt13 (by decide)
  have totalAt0 : markedEndpointPart ⟨6,by decide⟩ 59 204=8246399533699 :=
    certifiedMarkedConcat ⟨6,by decide⟩ 59 7 197 692774459065 7553625074634 8246399533699 mark6_0 totalAt7 (by decide)
  exact (markedEndpoint_whole ⟨6,by decide⟩).symm.trans totalAt0

end
end OppermannP2.AdaptiveD9SharedMark2347Through2354
