import OppermannP2.Analytic.AdaptiveD9CompactBand2276Through2293.MarkedEndpoint0
import OppermannP2.Analytic.AdaptiveD9CompactBand2276Through2293.MarkedEndpoint7
import OppermannP2.Analytic.AdaptiveD9CompactBand2276Through2293.MarkedEndpoint14
import OppermannP2.Analytic.AdaptiveD9CompactBand2276Through2293.MarkedEndpoint21
import OppermannP2.Analytic.AdaptiveD9CompactBand2276Through2293.MarkedEndpoint27
import OppermannP2.Analytic.AdaptiveD9CompactBand2276Through2293.MarkedEndpoint33
import OppermannP2.Analytic.AdaptiveD9CompactBand2276Through2293.MarkedEndpoint39
import OppermannP2.Analytic.AdaptiveD9CompactBand2276Through2293.MarkedEndpoint46
import OppermannP2.Analytic.AdaptiveD9CompactBand2276Through2293.MarkedEndpoint53
import OppermannP2.Analytic.AdaptiveD9CompactBand2276Through2293.MarkedEndpoint60
import OppermannP2.Analytic.AdaptiveD9CompactBand2276Through2293.MarkedEndpoint67
import OppermannP2.Analytic.AdaptiveD9CompactBand2276Through2293.MarkedEndpoint74
import OppermannP2.Analytic.AdaptiveD9CompactBand2276Through2293.MarkedEndpoint81
import OppermannP2.Analytic.AdaptiveD9CompactBand2276Through2293.MarkedEndpoint88
import OppermannP2.Analytic.AdaptiveD9CompactBand2276Through2293.MarkedEndpoint96
import OppermannP2.Analytic.AdaptiveD9CompactBand2276Through2293.MarkedEndpoint103
import OppermannP2.Analytic.AdaptiveD9CompactBand2276Through2293.MarkedEndpoint110
import OppermannP2.Analytic.AdaptiveD9CompactBand2276Through2293.MarkedEndpoint117
import OppermannP2.Analytic.AdaptiveD9CompactBand2276Through2293.MarkedEndpoint124
import OppermannP2.Analytic.AdaptiveD9CompactBand2276Through2293.MarkedEndpoint131
import OppermannP2.Analytic.AdaptiveD9CompactBand2276Through2293.MarkedEndpoint138
import OppermannP2.Analytic.AdaptiveD9CompactBand2276Through2293.MarkedEndpoint145
import OppermannP2.Analytic.AdaptiveD9CompactBand2276Through2293.MarkedEndpoint152
import OppermannP2.Analytic.AdaptiveD9CompactBand2276Through2293.MarkedEndpoint158
import OppermannP2.Analytic.AdaptiveD9CompactBand2276Through2293.MarkedEndpoint164
import OppermannP2.Analytic.AdaptiveD9CompactBand2276Through2293.MarkedEndpoint170
import OppermannP2.Analytic.AdaptiveD9CompactBand2276Through2293.MarkedEndpoint177
import OppermannP2.Analytic.AdaptiveD9CompactBand2276Through2293.MarkedEndpoint185
import OppermannP2.Analytic.AdaptiveD9CompactBand2276Through2293.MarkedEndpoint193

namespace OppermannP2.AdaptiveD9CompactBand2276Through2293

set_option Elab.async false
set_option maxRecDepth 60000
set_option maxHeartbeats 0

noncomputable section

attribute [local irreducible] markedEndpointPart analyticMarkedFor

private theorem certifiedMarkedConcat (k : Fin 17)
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

theorem endpoint0 : analyticMarkedFor packedPower ⟨0,by decide⟩=8299662146578 := by
  have total193 : markedEndpointPart ⟨0,by decide⟩ 251 5 = 80894925222 :=
    mark0_193
  have total185 : markedEndpointPart ⟨0,by decide⟩ 243 13 = 209838678603 :=
    certifiedMarkedConcat ⟨0,by decide⟩ 243 8 5 128943753381 80894925222 209838678603 mark0_185 total193 (by decide)
  have total177 : markedEndpointPart ⟨0,by decide⟩ 235 21 = 339082138406 :=
    certifiedMarkedConcat ⟨0,by decide⟩ 235 8 13 129243459803 209838678603 339082138406 mark0_177 total185 (by decide)
  have total170 : markedEndpointPart ⟨0,by decide⟩ 228 28 = 453646728584 :=
    certifiedMarkedConcat ⟨0,by decide⟩ 228 7 21 114564590178 339082138406 453646728584 mark0_170 total177 (by decide)
  have total164 : markedEndpointPart ⟨0,by decide⟩ 222 34 = 554875729761 :=
    certifiedMarkedConcat ⟨0,by decide⟩ 222 6 28 101229001177 453646728584 554875729761 mark0_164 total170 (by decide)
  have total158 : markedEndpointPart ⟨0,by decide⟩ 216 40 = 664504175099 :=
    certifiedMarkedConcat ⟨0,by decide⟩ 216 6 34 109628445338 554875729761 664504175099 mark0_158 total164 (by decide)
  have total152 : markedEndpointPart ⟨0,by decide⟩ 210 46 = 784050928623 :=
    certifiedMarkedConcat ⟨0,by decide⟩ 210 6 40 119546753524 664504175099 784050928623 mark0_152 total158 (by decide)
  have total145 : markedEndpointPart ⟨0,by decide⟩ 203 53 = 935271886218 :=
    certifiedMarkedConcat ⟨0,by decide⟩ 203 7 46 151220957595 784050928623 935271886218 mark0_145 total152 (by decide)
  have total138 : markedEndpointPart ⟨0,by decide⟩ 196 60 = 1098467262271 :=
    certifiedMarkedConcat ⟨0,by decide⟩ 196 7 53 163195376053 935271886218 1098467262271 mark0_138 total145 (by decide)
  have total131 : markedEndpointPart ⟨0,by decide⟩ 189 67 = 1274144888728 :=
    certifiedMarkedConcat ⟨0,by decide⟩ 189 7 60 175677626457 1098467262271 1274144888728 mark0_131 total138 (by decide)
  have total124 : markedEndpointPart ⟨0,by decide⟩ 182 74 = 1462259636427 :=
    certifiedMarkedConcat ⟨0,by decide⟩ 182 7 67 188114747699 1274144888728 1462259636427 mark0_124 total131 (by decide)
  have total117 : markedEndpointPart ⟨0,by decide⟩ 175 81 = 1663598113974 :=
    certifiedMarkedConcat ⟨0,by decide⟩ 175 7 74 201338477547 1462259636427 1663598113974 mark0_117 total124 (by decide)
  have total110 : markedEndpointPart ⟨0,by decide⟩ 168 88 = 1878203446321 :=
    certifiedMarkedConcat ⟨0,by decide⟩ 168 7 81 214605332347 1663598113974 1878203446321 mark0_110 total117 (by decide)
  have total103 : markedEndpointPart ⟨0,by decide⟩ 161 95 = 2107265925172 :=
    certifiedMarkedConcat ⟨0,by decide⟩ 161 7 88 229062478851 1878203446321 2107265925172 mark0_103 total110 (by decide)
  have total96 : markedEndpointPart ⟨0,by decide⟩ 154 102 = 2351512541630 :=
    certifiedMarkedConcat ⟨0,by decide⟩ 154 7 95 244246616458 2107265925172 2351512541630 mark0_96 total103 (by decide)
  have total88 : markedEndpointPart ⟨0,by decide⟩ 146 110 = 2649011889760 :=
    certifiedMarkedConcat ⟨0,by decide⟩ 146 8 102 297499348130 2351512541630 2649011889760 mark0_88 total96 (by decide)
  have total81 : markedEndpointPart ⟨0,by decide⟩ 139 117 = 2923051302271 :=
    certifiedMarkedConcat ⟨0,by decide⟩ 139 7 110 274039412511 2649011889760 2923051302271 mark0_81 total88 (by decide)
  have total74 : markedEndpointPart ⟨0,by decide⟩ 132 124 = 3210422402546 :=
    certifiedMarkedConcat ⟨0,by decide⟩ 132 7 117 287371100275 2923051302271 3210422402546 mark0_74 total81 (by decide)
  have total67 : markedEndpointPart ⟨0,by decide⟩ 125 131 = 3513076859332 :=
    certifiedMarkedConcat ⟨0,by decide⟩ 125 7 124 302654456786 3210422402546 3513076859332 mark0_67 total74 (by decide)
  have total60 : markedEndpointPart ⟨0,by decide⟩ 118 138 = 3835024016075 :=
    certifiedMarkedConcat ⟨0,by decide⟩ 118 7 131 321947156743 3513076859332 3835024016075 mark0_60 total67 (by decide)
  have total53 : markedEndpointPart ⟨0,by decide⟩ 111 145 = 4181287055383 :=
    certifiedMarkedConcat ⟨0,by decide⟩ 111 7 138 346263039308 3835024016075 4181287055383 mark0_53 total60 (by decide)
  have total46 : markedEndpointPart ⟨0,by decide⟩ 104 152 = 4557148342264 :=
    certifiedMarkedConcat ⟨0,by decide⟩ 104 7 145 375861286881 4181287055383 4557148342264 mark0_46 total53 (by decide)
  have total39 : markedEndpointPart ⟨0,by decide⟩ 97 159 = 4968379054794 :=
    certifiedMarkedConcat ⟨0,by decide⟩ 97 7 152 411230712530 4557148342264 4968379054794 mark0_39 total46 (by decide)
  have total33 : markedEndpointPart ⟨0,by decide⟩ 91 165 = 5354195257600 :=
    certifiedMarkedConcat ⟨0,by decide⟩ 91 6 159 385816202806 4968379054794 5354195257600 mark0_33 total39 (by decide)
  have total27 : markedEndpointPart ⟨0,by decide⟩ 85 171 = 5776049604843 :=
    certifiedMarkedConcat ⟨0,by decide⟩ 85 6 165 421854347243 5354195257600 5776049604843 mark0_27 total33 (by decide)
  have total21 : markedEndpointPart ⟨0,by decide⟩ 79 177 = 6240619983515 :=
    certifiedMarkedConcat ⟨0,by decide⟩ 79 6 171 464570378672 5776049604843 6240619983515 mark0_21 total27 (by decide)
  have total14 : markedEndpointPart ⟨0,by decide⟩ 72 184 = 6847261762349 :=
    certifiedMarkedConcat ⟨0,by decide⟩ 72 7 177 606641778834 6240619983515 6847261762349 mark0_14 total21 (by decide)
  have total7 : markedEndpointPart ⟨0,by decide⟩ 65 191 = 7537314205384 :=
    certifiedMarkedConcat ⟨0,by decide⟩ 65 7 184 690052443035 6847261762349 7537314205384 mark0_7 total14 (by decide)
  have total0 : markedEndpointPart ⟨0,by decide⟩ 58 198 = 8299662146578 :=
    certifiedMarkedConcat ⟨0,by decide⟩ 58 7 191 762347941194 7537314205384 8299662146578 mark0_0 total7 (by decide)
  exact (markedEndpoint_whole ⟨0,by decide⟩).symm.trans total0

theorem endpoint1 : analyticMarkedFor packedPower ⟨1,by decide⟩=8289753335537 := by
  have total193 : markedEndpointPart ⟨1,by decide⟩ 251 5 = 80120649244 :=
    mark1_193
  have total185 : markedEndpointPart ⟨1,by decide⟩ 243 13 = 208057725142 :=
    certifiedMarkedConcat ⟨1,by decide⟩ 243 8 5 127937075898 80120649244 208057725142 mark1_185 total193 (by decide)
  have total177 : markedEndpointPart ⟨1,by decide⟩ 235 21 = 336531184678 :=
    certifiedMarkedConcat ⟨1,by decide⟩ 235 8 13 128473459536 208057725142 336531184678 mark1_177 total185 (by decide)
  have total170 : markedEndpointPart ⟨1,by decide⟩ 228 28 = 450516864670 :=
    certifiedMarkedConcat ⟨1,by decide⟩ 228 7 21 113985679992 336531184678 450516864670 mark1_170 total177 (by decide)
  have total164 : markedEndpointPart ⟨1,by decide⟩ 222 34 = 551439407562 :=
    certifiedMarkedConcat ⟨1,by decide⟩ 222 6 28 100922542892 450516864670 551439407562 mark1_164 total170 (by decide)
  have total158 : markedEndpointPart ⟨1,by decide⟩ 216 40 = 660898305245 :=
    certifiedMarkedConcat ⟨1,by decide⟩ 216 6 34 109458897683 551439407562 660898305245 mark1_158 total164 (by decide)
  have total152 : markedEndpointPart ⟨1,by decide⟩ 210 46 = 780229882318 :=
    certifiedMarkedConcat ⟨1,by decide⟩ 210 6 40 119331577073 660898305245 780229882318 mark1_152 total158 (by decide)
  have total145 : markedEndpointPart ⟨1,by decide⟩ 203 53 = 931143874205 :=
    certifiedMarkedConcat ⟨1,by decide⟩ 203 7 46 150913991887 780229882318 931143874205 mark1_145 total152 (by decide)
  have total138 : markedEndpointPart ⟨1,by decide⟩ 196 60 = 1094039582996 :=
    certifiedMarkedConcat ⟨1,by decide⟩ 196 7 53 162895708791 931143874205 1094039582996 mark1_138 total145 (by decide)
  have total131 : markedEndpointPart ⟨1,by decide⟩ 189 67 = 1269378739590 :=
    certifiedMarkedConcat ⟨1,by decide⟩ 189 7 60 175339156594 1094039582996 1269378739590 mark1_131 total138 (by decide)
  have total124 : markedEndpointPart ⟨1,by decide⟩ 182 74 = 1457169881418 :=
    certifiedMarkedConcat ⟨1,by decide⟩ 182 7 67 187791141828 1269378739590 1457169881418 mark1_124 total131 (by decide)
  have total117 : markedEndpointPart ⟨1,by decide⟩ 175 81 = 1658147310334 :=
    certifiedMarkedConcat ⟨1,by decide⟩ 175 7 74 200977428916 1457169881418 1658147310334 mark1_117 total124 (by decide)
  have total110 : markedEndpointPart ⟨1,by decide⟩ 168 88 = 1872434799736 :=
    certifiedMarkedConcat ⟨1,by decide⟩ 168 7 81 214287489402 1658147310334 1872434799736 mark1_110 total117 (by decide)
  have total103 : markedEndpointPart ⟨1,by decide⟩ 161 95 = 2101143804083 :=
    certifiedMarkedConcat ⟨1,by decide⟩ 161 7 88 228709004347 1872434799736 2101143804083 mark1_103 total110 (by decide)
  have total96 : markedEndpointPart ⟨1,by decide⟩ 154 102 = 2345024801890 :=
    certifiedMarkedConcat ⟨1,by decide⟩ 154 7 95 243880997807 2101143804083 2345024801890 mark1_96 total103 (by decide)
  have total88 : markedEndpointPart ⟨1,by decide⟩ 146 110 = 2642075535266 :=
    certifiedMarkedConcat ⟨1,by decide⟩ 146 8 102 297050733376 2345024801890 2642075535266 mark1_88 total96 (by decide)
  have total81 : markedEndpointPart ⟨1,by decide⟩ 139 117 = 2915672157806 :=
    certifiedMarkedConcat ⟨1,by decide⟩ 139 7 110 273596622540 2642075535266 2915672157806 mark1_81 total88 (by decide)
  have total74 : markedEndpointPart ⟨1,by decide⟩ 132 124 = 3202608601651 :=
    certifiedMarkedConcat ⟨1,by decide⟩ 132 7 117 286936443845 2915672157806 3202608601651 mark1_74 total81 (by decide)
  have total67 : markedEndpointPart ⟨1,by decide⟩ 125 131 = 3504863300895 :=
    certifiedMarkedConcat ⟨1,by decide⟩ 125 7 124 302254699244 3202608601651 3504863300895 mark1_67 total74 (by decide)
  have total60 : markedEndpointPart ⟨1,by decide⟩ 118 138 = 3826493670227 :=
    certifiedMarkedConcat ⟨1,by decide⟩ 118 7 131 321630369332 3504863300895 3826493670227 mark1_60 total67 (by decide)
  have total53 : markedEndpointPart ⟨1,by decide⟩ 111 145 = 4172490121077 :=
    certifiedMarkedConcat ⟨1,by decide⟩ 111 7 138 345996450850 3826493670227 4172490121077 mark1_53 total60 (by decide)
  have total46 : markedEndpointPart ⟨1,by decide⟩ 104 152 = 4548125192799 :=
    certifiedMarkedConcat ⟨1,by decide⟩ 104 7 145 375635071722 4172490121077 4548125192799 mark1_46 total53 (by decide)
  have total39 : markedEndpointPart ⟨1,by decide⟩ 97 159 = 4959175368559 :=
    certifiedMarkedConcat ⟨1,by decide⟩ 97 7 152 411050175760 4548125192799 4959175368559 mark1_39 total46 (by decide)
  have total33 : markedEndpointPart ⟨1,by decide⟩ 91 165 = 5344859563428 :=
    certifiedMarkedConcat ⟨1,by decide⟩ 91 6 159 385684194869 4959175368559 5344859563428 mark1_33 total39 (by decide)
  have total27 : markedEndpointPart ⟨1,by decide⟩ 85 171 = 5766606513733 :=
    certifiedMarkedConcat ⟨1,by decide⟩ 85 6 165 421746950305 5344859563428 5766606513733 mark1_27 total33 (by decide)
  have total21 : markedEndpointPart ⟨1,by decide⟩ 79 177 = 6231075437248 :=
    certifiedMarkedConcat ⟨1,by decide⟩ 79 6 171 464468923515 5766606513733 6231075437248 mark1_21 total27 (by decide)
  have total14 : markedEndpointPart ⟨1,by decide⟩ 72 184 = 6837589403777 :=
    certifiedMarkedConcat ⟨1,by decide⟩ 72 7 177 606513966529 6231075437248 6837589403777 mark1_14 total21 (by decide)
  have total7 : markedEndpointPart ⟨1,by decide⟩ 65 191 = 7527518671558 :=
    certifiedMarkedConcat ⟨1,by decide⟩ 65 7 184 689929267781 6837589403777 7527518671558 mark1_7 total14 (by decide)
  have total0 : markedEndpointPart ⟨1,by decide⟩ 58 198 = 8289753335537 :=
    certifiedMarkedConcat ⟨1,by decide⟩ 58 7 191 762234663979 7527518671558 8289753335537 mark1_0 total7 (by decide)
  exact (markedEndpoint_whole ⟨1,by decide⟩).symm.trans total0

theorem endpoint15 : analyticMarkedFor packedPower ⟨15,by decide⟩=8274526941861 := by
  have total193 : markedEndpointPart ⟨15,by decide⟩ 251 5 = 78951906397 :=
    mark15_193
  have total185 : markedEndpointPart ⟨15,by decide⟩ 243 13 = 205095963489 :=
    certifiedMarkedConcat ⟨15,by decide⟩ 243 8 5 126144057092 78951906397 205095963489 mark15_185 total193 (by decide)
  have total177 : markedEndpointPart ⟨15,by decide⟩ 235 21 = 332303225843 :=
    certifiedMarkedConcat ⟨15,by decide⟩ 235 8 13 127207262354 205095963489 332303225843 mark15_177 total185 (by decide)
  have total170 : markedEndpointPart ⟨15,by decide⟩ 228 28 = 445204047819 :=
    certifiedMarkedConcat ⟨15,by decide⟩ 228 7 21 112900821976 332303225843 445204047819 mark15_170 total177 (by decide)
  have total164 : markedEndpointPart ⟨15,by decide⟩ 222 34 = 546247428963 :=
    certifiedMarkedConcat ⟨15,by decide⟩ 222 6 28 101043381144 445204047819 546247428963 mark15_164 total170 (by decide)
  have total158 : markedEndpointPart ⟨15,by decide⟩ 216 40 = 656733969141 :=
    certifiedMarkedConcat ⟨15,by decide⟩ 216 6 34 110486540178 546247428963 656733969141 mark15_158 total164 (by decide)
  have total152 : markedEndpointPart ⟨15,by decide⟩ 210 46 = 776635153572 :=
    certifiedMarkedConcat ⟨15,by decide⟩ 210 6 40 119901184431 656733969141 776635153572 mark15_152 total158 (by decide)
  have total145 : markedEndpointPart ⟨15,by decide⟩ 203 53 = 927631980865 :=
    certifiedMarkedConcat ⟨15,by decide⟩ 203 7 46 150996827293 776635153572 927631980865 mark15_145 total152 (by decide)
  have total138 : markedEndpointPart ⟨15,by decide⟩ 196 60 = 1090548321808 :=
    certifiedMarkedConcat ⟨15,by decide⟩ 196 7 53 162916340943 927631980865 1090548321808 mark15_138 total145 (by decide)
  have total131 : markedEndpointPart ⟨15,by decide⟩ 189 67 = 1265459887081 :=
    certifiedMarkedConcat ⟨15,by decide⟩ 189 7 60 174911565273 1090548321808 1265459887081 mark15_131 total138 (by decide)
  have total124 : markedEndpointPart ⟨15,by decide⟩ 182 74 = 1452841158955 :=
    certifiedMarkedConcat ⟨15,by decide⟩ 182 7 67 187381271874 1265459887081 1452841158955 mark15_124 total131 (by decide)
  have total117 : markedEndpointPart ⟨15,by decide⟩ 175 81 = 1652992496796 :=
    certifiedMarkedConcat ⟨15,by decide⟩ 175 7 74 200151337841 1452841158955 1652992496796 mark15_117 total124 (by decide)
  have total110 : markedEndpointPart ⟨15,by decide⟩ 168 88 = 1866729090685 :=
    certifiedMarkedConcat ⟨15,by decide⟩ 168 7 81 213736593889 1652992496796 1866729090685 mark15_110 total117 (by decide)
  have total103 : markedEndpointPart ⟨15,by decide⟩ 161 95 = 2094501582943 :=
    certifiedMarkedConcat ⟨15,by decide⟩ 161 7 88 227772492258 1866729090685 2094501582943 mark15_103 total110 (by decide)
  have total96 : markedEndpointPart ⟨15,by decide⟩ 154 102 = 2337265525662 :=
    certifiedMarkedConcat ⟨15,by decide⟩ 154 7 95 242763942719 2094501582943 2337265525662 mark15_96 total103 (by decide)
  have total88 : markedEndpointPart ⟨15,by decide⟩ 146 110 = 2632693219489 :=
    certifiedMarkedConcat ⟨15,by decide⟩ 146 8 102 295427693827 2337265525662 2632693219489 mark15_88 total96 (by decide)
  have total81 : markedEndpointPart ⟨15,by decide⟩ 139 117 = 2904350030880 :=
    certifiedMarkedConcat ⟨15,by decide⟩ 139 7 110 271656811391 2632693219489 2904350030880 mark15_81 total88 (by decide)
  have total74 : markedEndpointPart ⟨15,by decide⟩ 132 124 = 3189314411316 :=
    certifiedMarkedConcat ⟨15,by decide⟩ 132 7 117 284964380436 2904350030880 3189314411316 mark15_74 total81 (by decide)
  have total67 : markedEndpointPart ⟨15,by decide⟩ 125 131 = 3489802146830 :=
    certifiedMarkedConcat ⟨15,by decide⟩ 125 7 124 300487735514 3189314411316 3489802146830 mark15_67 total74 (by decide)
  have total60 : markedEndpointPart ⟨15,by decide⟩ 118 138 = 3810308988872 :=
    certifiedMarkedConcat ⟨15,by decide⟩ 118 7 131 320506842042 3489802146830 3810308988872 mark15_60 total67 (by decide)
  have total53 : markedEndpointPart ⟨15,by decide⟩ 111 145 = 4155564897747 :=
    certifiedMarkedConcat ⟨15,by decide⟩ 111 7 138 345255908875 3810308988872 4155564897747 mark15_53 total60 (by decide)
  have total46 : markedEndpointPart ⟨15,by decide⟩ 104 152 = 4530770421086 :=
    certifiedMarkedConcat ⟨15,by decide⟩ 104 7 145 375205523339 4155564897747 4530770421086 mark15_46 total53 (by decide)
  have total39 : markedEndpointPart ⟨15,by decide⟩ 97 159 = 4941753756923 :=
    certifiedMarkedConcat ⟨15,by decide⟩ 97 7 152 410983335837 4530770421086 4941753756923 mark15_39 total46 (by decide)
  have total33 : markedEndpointPart ⟨15,by decide⟩ 91 165 = 5327559055141 :=
    certifiedMarkedConcat ⟨15,by decide⟩ 91 6 159 385805298218 4941753756923 5327559055141 mark15_33 total39 (by decide)
  have total27 : markedEndpointPart ⟨15,by decide⟩ 85 171 = 5749628182129 :=
    certifiedMarkedConcat ⟨15,by decide⟩ 85 6 165 422069126988 5327559055141 5749628182129 mark15_27 total33 (by decide)
  have total21 : markedEndpointPart ⟨15,by decide⟩ 79 177 = 6214505205742 :=
    certifiedMarkedConcat ⟨15,by decide⟩ 79 6 171 464877023613 5749628182129 6214505205742 mark15_21 total27 (by decide)
  have total14 : markedEndpointPart ⟨15,by decide⟩ 72 184 = 6821436508677 :=
    certifiedMarkedConcat ⟨15,by decide⟩ 72 7 177 606931302935 6214505205742 6821436508677 mark15_14 total21 (by decide)
  have total7 : markedEndpointPart ⟨15,by decide⟩ 65 191 = 7511817028285 :=
    certifiedMarkedConcat ⟨15,by decide⟩ 65 7 184 690380519608 6821436508677 7511817028285 mark15_7 total14 (by decide)
  have total0 : markedEndpointPart ⟨15,by decide⟩ 58 198 = 8274526941861 :=
    certifiedMarkedConcat ⟨15,by decide⟩ 58 7 191 762709913576 7511817028285 8274526941861 mark15_0 total7 (by decide)
  exact (markedEndpoint_whole ⟨15,by decide⟩).symm.trans total0

theorem endpoint16 : analyticMarkedFor packedPower ⟨16,by decide⟩=8280702145577 := by
  have total193 : markedEndpointPart ⟨16,by decide⟩ 251 5 = 79410061675 :=
    mark16_193
  have total185 : markedEndpointPart ⟨16,by decide⟩ 243 13 = 206118183217 :=
    certifiedMarkedConcat ⟨16,by decide⟩ 243 8 5 126708121542 79410061675 206118183217 mark16_185 total193 (by decide)
  have total177 : markedEndpointPart ⟨16,by decide⟩ 235 21 = 333774771259 :=
    certifiedMarkedConcat ⟨16,by decide⟩ 235 8 13 127656588042 206118183217 333774771259 mark16_177 total185 (by decide)
  have total170 : markedEndpointPart ⟨16,by decide⟩ 228 28 = 446996056236 :=
    certifiedMarkedConcat ⟨16,by decide⟩ 228 7 21 113221284977 333774771259 446996056236 mark16_170 total177 (by decide)
  have total164 : markedEndpointPart ⟨16,by decide⟩ 222 34 = 548313309079 :=
    certifiedMarkedConcat ⟨16,by decide⟩ 222 6 28 101317252843 446996056236 548313309079 mark16_164 total170 (by decide)
  have total158 : markedEndpointPart ⟨16,by decide⟩ 216 40 = 659092503204 :=
    certifiedMarkedConcat ⟨16,by decide⟩ 216 6 34 110779194125 548313309079 659092503204 mark16_158 total164 (by decide)
  have total152 : markedEndpointPart ⟨16,by decide⟩ 210 46 = 779259099842 :=
    certifiedMarkedConcat ⟨16,by decide⟩ 210 6 40 120166596638 659092503204 779259099842 mark16_152 total158 (by decide)
  have total145 : markedEndpointPart ⟨16,by decide⟩ 203 53 = 930529972796 :=
    certifiedMarkedConcat ⟨16,by decide⟩ 203 7 46 151270872954 779259099842 930529972796 mark16_145 total152 (by decide)
  have total138 : markedEndpointPart ⟨16,by decide⟩ 196 60 = 1093705234552 :=
    certifiedMarkedConcat ⟨16,by decide⟩ 196 7 53 163175261756 930529972796 1093705234552 mark16_138 total145 (by decide)
  have total131 : markedEndpointPart ⟨16,by decide⟩ 189 67 = 1268845551250 :=
    certifiedMarkedConcat ⟨16,by decide⟩ 189 7 60 175140316698 1093705234552 1268845551250 mark16_131 total138 (by decide)
  have total124 : markedEndpointPart ⟨16,by decide⟩ 182 74 = 1456445566880 :=
    certifiedMarkedConcat ⟨16,by decide⟩ 182 7 67 187600015630 1268845551250 1456445566880 mark16_124 total131 (by decide)
  have total117 : markedEndpointPart ⟨16,by decide⟩ 175 81 = 1656788816746 :=
    certifiedMarkedConcat ⟨16,by decide⟩ 175 7 74 200343249866 1456445566880 1656788816746 mark16_117 total124 (by decide)
  have total110 : markedEndpointPart ⟨16,by decide⟩ 168 88 = 1870719499278 :=
    certifiedMarkedConcat ⟨16,by decide⟩ 168 7 81 213930682532 1656788816746 1870719499278 mark16_110 total117 (by decide)
  have total103 : markedEndpointPart ⟨16,by decide⟩ 161 95 = 2098662026170 :=
    certifiedMarkedConcat ⟨16,by decide⟩ 161 7 88 227942526892 1870719499278 2098662026170 mark16_103 total110 (by decide)
  have total96 : markedEndpointPart ⟨16,by decide⟩ 154 102 = 2341580942621 :=
    certifiedMarkedConcat ⟨16,by decide⟩ 154 7 95 242918916451 2098662026170 2341580942621 mark16_96 total103 (by decide)
  have total88 : markedEndpointPart ⟨16,by decide⟩ 146 110 = 2637162474713 :=
    certifiedMarkedConcat ⟨16,by decide⟩ 146 8 102 295581532092 2341580942621 2637162474713 mark16_88 total96 (by decide)
  have total81 : markedEndpointPart ⟨16,by decide⟩ 139 117 = 2908922893424 :=
    certifiedMarkedConcat ⟨16,by decide⟩ 139 7 110 271760418711 2637162474713 2908922893424 mark16_81 total88 (by decide)
  have total74 : markedEndpointPart ⟨16,by decide⟩ 132 124 = 3193979956070 :=
    certifiedMarkedConcat ⟨16,by decide⟩ 132 7 117 285057062646 2908922893424 3193979956070 mark16_74 total81 (by decide)
  have total67 : markedEndpointPart ⟨16,by decide⟩ 125 131 = 3494560174004 :=
    certifiedMarkedConcat ⟨16,by decide⟩ 125 7 124 300580217934 3193979956070 3494560174004 mark16_67 total74 (by decide)
  have total60 : markedEndpointPart ⟨16,by decide⟩ 118 138 = 3815179544465 :=
    certifiedMarkedConcat ⟨16,by decide⟩ 118 7 131 320619370461 3494560174004 3815179544465 mark16_60 total67 (by decide)
  have total53 : markedEndpointPart ⟨16,by decide⟩ 111 145 = 4160559123315 :=
    certifiedMarkedConcat ⟨16,by decide⟩ 111 7 138 345379578850 3815179544465 4160559123315 mark16_53 total60 (by decide)
  have total46 : markedEndpointPart ⟨16,by decide⟩ 104 152 = 4535897687447 :=
    certifiedMarkedConcat ⟨16,by decide⟩ 104 7 145 375338564132 4160559123315 4535897687447 mark16_46 total53 (by decide)
  have total39 : markedEndpointPart ⟨16,by decide⟩ 97 159 = 4947026263506 :=
    certifiedMarkedConcat ⟨16,by decide⟩ 97 7 152 411128576059 4535897687447 4947026263506 mark16_39 total46 (by decide)
  have total33 : markedEndpointPart ⟨16,by decide⟩ 91 165 = 5332961808467 :=
    certifiedMarkedConcat ⟨16,by decide⟩ 91 6 159 385935544961 4947026263506 5332961808467 mark16_33 total39 (by decide)
  have total27 : markedEndpointPart ⟨16,by decide⟩ 85 171 = 5755168443846 :=
    certifiedMarkedConcat ⟨16,by decide⟩ 85 6 165 422206635379 5332961808467 5755168443846 mark16_27 total33 (by decide)
  have total21 : markedEndpointPart ⟨16,by decide⟩ 79 177 = 6220188152645 :=
    certifiedMarkedConcat ⟨16,by decide⟩ 79 6 171 465019708799 5755168443846 6220188152645 mark16_21 total27 (by decide)
  have total14 : markedEndpointPart ⟨16,by decide⟩ 72 184 = 6827284522259 :=
    certifiedMarkedConcat ⟨16,by decide⟩ 72 7 177 607096369614 6220188152645 6827284522259 mark16_14 total21 (by decide)
  have total7 : markedEndpointPart ⟨16,by decide⟩ 65 191 = 7517831029490 :=
    certifiedMarkedConcat ⟨16,by decide⟩ 65 7 184 690546507231 6827284522259 7517831029490 mark16_7 total14 (by decide)
  have total0 : markedEndpointPart ⟨16,by decide⟩ 58 198 = 8280702145577 :=
    certifiedMarkedConcat ⟨16,by decide⟩ 58 7 191 762871116087 7517831029490 8280702145577 mark16_0 total7 (by decide)
  exact (markedEndpoint_whole ⟨16,by decide⟩).symm.trans total0

end
end OppermannP2.AdaptiveD9CompactBand2276Through2293
