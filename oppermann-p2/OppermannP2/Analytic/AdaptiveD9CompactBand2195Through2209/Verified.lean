import OppermannP2.Analytic.AdaptiveD9CompactBand2195Through2209.EndpointChunks.Mark53
import OppermannP2.Analytic.AdaptiveD9CompactBand2195Through2209.EndpointChunks.Mark61
import OppermannP2.Analytic.AdaptiveD9CompactBand2195Through2209.EndpointChunks.Mark69
import OppermannP2.Analytic.AdaptiveD9CompactBand2195Through2209.EndpointChunks.Mark77
import OppermannP2.Analytic.AdaptiveD9CompactBand2195Through2209.EndpointChunks.Mark85
import OppermannP2.Analytic.AdaptiveD9CompactBand2195Through2209.EndpointChunks.Mark93
import OppermannP2.Analytic.AdaptiveD9CompactBand2195Through2209.EndpointChunks.Mark101
import OppermannP2.Analytic.AdaptiveD9CompactBand2195Through2209.EndpointChunks.Mark109
import OppermannP2.Analytic.AdaptiveD9CompactBand2195Through2209.EndpointChunks.Mark117
import OppermannP2.Analytic.AdaptiveD9CompactBand2195Through2209.EndpointChunks.Mark125
import OppermannP2.Analytic.AdaptiveD9CompactBand2195Through2209.EndpointChunks.Mark133
import OppermannP2.Analytic.AdaptiveD9CompactBand2195Through2209.EndpointChunks.Mark141
import OppermannP2.Analytic.AdaptiveD9CompactBand2195Through2209.EndpointChunks.Mark149
import OppermannP2.Analytic.AdaptiveD9CompactBand2195Through2209.EndpointChunks.Mark157
import OppermannP2.Analytic.AdaptiveD9CompactBand2195Through2209.EndpointChunks.Mark165
import OppermannP2.Analytic.AdaptiveD9CompactBand2195Through2209.EndpointChunks.Mark173
import OppermannP2.Analytic.AdaptiveD9CompactBand2195Through2209.EndpointChunks.Mark181
import OppermannP2.Analytic.AdaptiveD9CompactBand2195Through2209.EndpointChunks.Mark189
import OppermannP2.Analytic.AdaptiveD9CompactBand2195Through2209.EndpointChunks.Mark197
import OppermannP2.Analytic.AdaptiveD9CompactBand2195Through2209.EndpointChunks.Mark205
import OppermannP2.Analytic.AdaptiveD9CompactBand2195Through2209.EndpointChunks.Mark213
import OppermannP2.Analytic.AdaptiveD9CompactBand2195Through2209.EndpointChunks.Mark221
import OppermannP2.Analytic.AdaptiveD9CompactBand2195Through2209.EndpointChunks.Mark229
import OppermannP2.Analytic.AdaptiveD9CompactBand2195Through2209.EndpointChunks.Mark241
import OppermannP2.Analytic.AdaptiveD9CompactBand2195Through2209.EndpointChunks.Pair0
import OppermannP2.Analytic.AdaptiveD9CompactBand2195Through2209.EndpointChunks.Pair72
import OppermannP2.Analytic.AdaptiveD9CompactBand2195Through2209.EndpointChunks.Pair144
import OppermannP2.Analytic.AdaptiveD9CompactBand2195Through2209.EndpointChunks.Pair216
import OppermannP2.Analytic.AdaptiveD9CompactBand2195Through2209.EndpointChunks.Pair288
import OppermannP2.Analytic.AdaptiveD9CompactBand2195Through2209.EndpointChunks.Pair360
import OppermannP2.Analytic.AdaptiveD9CompactBand2195Through2209.EndpointChunks.Pair432
import OppermannP2.Analytic.AdaptiveD9CompactBand2195Through2209.EndpointChunks.Pair504
import OppermannP2.Analytic.AdaptiveD9CompactBand2195Through2209.EndpointChunks.Pair576

/-! Generated integer endpoint certificate. -/

namespace OppermannP2.AdaptiveD9CompactBand2195Through2209

set_option Elab.async false
set_option maxHeartbeats 0
set_option maxRecDepth 60000

private theorem certifiedMarkedConcat (k : Fin 14)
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

private theorem endpointMarkTotal0 : analyticMarkedFor packedPower 0=8385830170739 := by
  have totalAt241 : markedEndpointPart 0 241 3 = 49688682986 :=
    endpointMark0At241
  have totalAt237 : markedEndpointPart 0 237 7 = 115548629179 :=
    certifiedMarkedConcat 0 237 4 3
      65859946193 49688682986 115548629179
      endpointMark0At237 totalAt241 (by decide)
  have totalAt233 : markedEndpointPart 0 233 11 = 181058810218 :=
    certifiedMarkedConcat 0 233 4 7
      65510181039 115548629179 181058810218
      endpointMark0At233 totalAt237 (by decide)
  have totalAt231 : markedEndpointPart 0 231 13 = 213987606295 :=
    certifiedMarkedConcat 0 231 2 11
      32928796077 181058810218 213987606295
      endpointMark0At231 totalAt233 (by decide)
  have totalAt229 : markedEndpointPart 0 229 15 = 247074891375 :=
    certifiedMarkedConcat 0 229 2 13
      33087285080 213987606295 247074891375
      endpointMark0At229 totalAt231 (by decide)
  have totalAt227 : markedEndpointPart 0 227 17 = 280042446248 :=
    certifiedMarkedConcat 0 227 2 15
      32967554873 247074891375 280042446248
      endpointMark0At227 totalAt229 (by decide)
  have totalAt225 : markedEndpointPart 0 225 19 = 312864352898 :=
    certifiedMarkedConcat 0 225 2 17
      32821906650 280042446248 312864352898
      endpointMark0At225 totalAt227 (by decide)
  have totalAt223 : markedEndpointPart 0 223 21 = 345860825151 :=
    certifiedMarkedConcat 0 223 2 19
      32996472253 312864352898 345860825151
      endpointMark0At223 totalAt225 (by decide)
  have totalAt221 : markedEndpointPart 0 221 23 = 379071259517 :=
    certifiedMarkedConcat 0 221 2 21
      33210434366 345860825151 379071259517
      endpointMark0At221 totalAt223 (by decide)
  have totalAt219 : markedEndpointPart 0 219 25 = 412408818573 :=
    certifiedMarkedConcat 0 219 2 23
      33337559056 379071259517 412408818573
      endpointMark0At219 totalAt221 (by decide)
  have totalAt217 : markedEndpointPart 0 217 27 = 445722765457 :=
    certifiedMarkedConcat 0 217 2 25
      33313946884 412408818573 445722765457
      endpointMark0At217 totalAt219 (by decide)
  have totalAt215 : markedEndpointPart 0 215 29 = 479706989313 :=
    certifiedMarkedConcat 0 215 2 27
      33984223856 445722765457 479706989313
      endpointMark0At215 totalAt217 (by decide)
  have totalAt213 : markedEndpointPart 0 213 31 = 514687832058 :=
    certifiedMarkedConcat 0 213 2 29
      34980842745 479706989313 514687832058
      endpointMark0At213 totalAt215 (by decide)
  have totalAt211 : markedEndpointPart 0 211 33 = 550749758358 :=
    certifiedMarkedConcat 0 211 2 31
      36061926300 514687832058 550749758358
      endpointMark0At211 totalAt213 (by decide)
  have totalAt209 : markedEndpointPart 0 209 35 = 587965585528 :=
    certifiedMarkedConcat 0 209 2 33
      37215827170 550749758358 587965585528
      endpointMark0At209 totalAt211 (by decide)
  have totalAt207 : markedEndpointPart 0 207 37 = 626351760767 :=
    certifiedMarkedConcat 0 207 2 35
      38386175239 587965585528 626351760767
      endpointMark0At207 totalAt209 (by decide)
  have totalAt205 : markedEndpointPart 0 205 39 = 665938142692 :=
    certifiedMarkedConcat 0 205 2 37
      39586381925 626351760767 665938142692
      endpointMark0At205 totalAt207 (by decide)
  have totalAt203 : markedEndpointPart 0 203 41 = 706386509280 :=
    certifiedMarkedConcat 0 203 2 39
      40448366588 665938142692 706386509280
      endpointMark0At203 totalAt205 (by decide)
  have totalAt201 : markedEndpointPart 0 201 43 = 748086015465 :=
    certifiedMarkedConcat 0 201 2 41
      41699506185 706386509280 748086015465
      endpointMark0At201 totalAt203 (by decide)
  have totalAt199 : markedEndpointPart 0 199 45 = 790696046929 :=
    certifiedMarkedConcat 0 199 2 43
      42610031464 748086015465 790696046929
      endpointMark0At199 totalAt201 (by decide)
  have totalAt197 : markedEndpointPart 0 197 47 = 834446837016 :=
    certifiedMarkedConcat 0 197 2 45
      43750790087 790696046929 834446837016
      endpointMark0At197 totalAt199 (by decide)
  have totalAt195 : markedEndpointPart 0 195 49 = 879225865383 :=
    certifiedMarkedConcat 0 195 2 47
      44779028367 834446837016 879225865383
      endpointMark0At195 totalAt197 (by decide)
  have totalAt193 : markedEndpointPart 0 193 51 = 925121283008 :=
    certifiedMarkedConcat 0 193 2 49
      45895417625 879225865383 925121283008
      endpointMark0At193 totalAt195 (by decide)
  have totalAt191 : markedEndpointPart 0 191 53 = 971838966747 :=
    certifiedMarkedConcat 0 191 2 51
      46717683739 925121283008 971838966747
      endpointMark0At191 totalAt193 (by decide)
  have totalAt189 : markedEndpointPart 0 189 55 = 1019575621558 :=
    certifiedMarkedConcat 0 189 2 53
      47736654811 971838966747 1019575621558
      endpointMark0At189 totalAt191 (by decide)
  have totalAt187 : markedEndpointPart 0 187 57 = 1068252516848 :=
    certifiedMarkedConcat 0 187 2 55
      48676895290 1019575621558 1068252516848
      endpointMark0At187 totalAt189 (by decide)
  have totalAt185 : markedEndpointPart 0 185 59 = 1118095271626 :=
    certifiedMarkedConcat 0 185 2 57
      49842754778 1068252516848 1118095271626
      endpointMark0At185 totalAt187 (by decide)
  have totalAt183 : markedEndpointPart 0 183 61 = 1168992131788 :=
    certifiedMarkedConcat 0 183 2 59
      50896860162 1118095271626 1168992131788
      endpointMark0At183 totalAt185 (by decide)
  have totalAt181 : markedEndpointPart 0 181 63 = 1220869925687 :=
    certifiedMarkedConcat 0 181 2 61
      51877793899 1168992131788 1220869925687
      endpointMark0At181 totalAt183 (by decide)
  have totalAt179 : markedEndpointPart 0 179 65 = 1273999923794 :=
    certifiedMarkedConcat 0 179 2 63
      53129998107 1220869925687 1273999923794
      endpointMark0At179 totalAt181 (by decide)
  have totalAt177 : markedEndpointPart 0 177 67 = 1327962142333 :=
    certifiedMarkedConcat 0 177 2 65
      53962218539 1273999923794 1327962142333
      endpointMark0At177 totalAt179 (by decide)
  have totalAt175 : markedEndpointPart 0 175 69 = 1383164226374 :=
    certifiedMarkedConcat 0 175 2 67
      55202084041 1327962142333 1383164226374
      endpointMark0At175 totalAt177 (by decide)
  have totalAt173 : markedEndpointPart 0 173 71 = 1439454248636 :=
    certifiedMarkedConcat 0 173 2 69
      56290022262 1383164226374 1439454248636
      endpointMark0At173 totalAt175 (by decide)
  have totalAt171 : markedEndpointPart 0 171 73 = 1496790944787 :=
    certifiedMarkedConcat 0 171 2 71
      57336696151 1439454248636 1496790944787
      endpointMark0At171 totalAt173 (by decide)
  have totalAt169 : markedEndpointPart 0 169 75 = 1555454130287 :=
    certifiedMarkedConcat 0 169 2 73
      58663185500 1496790944787 1555454130287
      endpointMark0At169 totalAt171 (by decide)
  have totalAt167 : markedEndpointPart 0 167 77 = 1614994466442 :=
    certifiedMarkedConcat 0 167 2 75
      59540336155 1555454130287 1614994466442
      endpointMark0At167 totalAt169 (by decide)
  have totalAt165 : markedEndpointPart 0 165 79 = 1675856266107 :=
    certifiedMarkedConcat 0 165 2 77
      60861799665 1614994466442 1675856266107
      endpointMark0At165 totalAt167 (by decide)
  have totalAt163 : markedEndpointPart 0 163 81 = 1737675903761 :=
    certifiedMarkedConcat 0 163 2 79
      61819637654 1675856266107 1737675903761
      endpointMark0At163 totalAt165 (by decide)
  have totalAt161 : markedEndpointPart 0 161 83 = 1800819598299 :=
    certifiedMarkedConcat 0 161 2 81
      63143694538 1737675903761 1800819598299
      endpointMark0At161 totalAt163 (by decide)
  have totalAt159 : markedEndpointPart 0 159 85 = 1865002791416 :=
    certifiedMarkedConcat 0 159 2 83
      64183193117 1800819598299 1865002791416
      endpointMark0At159 totalAt161 (by decide)
  have totalAt157 : markedEndpointPart 0 157 87 = 1930518931068 :=
    certifiedMarkedConcat 0 157 2 85
      65516139652 1865002791416 1930518931068
      endpointMark0At157 totalAt159 (by decide)
  have totalAt155 : markedEndpointPart 0 155 89 = 1997467242637 :=
    certifiedMarkedConcat 0 155 2 87
      66948311569 1930518931068 1997467242637
      endpointMark0At155 totalAt157 (by decide)
  have totalAt153 : markedEndpointPart 0 153 91 = 2065454100348 :=
    certifiedMarkedConcat 0 153 2 89
      67986857711 1997467242637 2065454100348
      endpointMark0At153 totalAt155 (by decide)
  have totalAt151 : markedEndpointPart 0 151 93 = 2134884561632 :=
    certifiedMarkedConcat 0 151 2 91
      69430461284 2065454100348 2134884561632
      endpointMark0At151 totalAt153 (by decide)
  have totalAt149 : markedEndpointPart 0 149 95 = 2205645142100 :=
    certifiedMarkedConcat 0 149 2 93
      70760580468 2134884561632 2205645142100
      endpointMark0At149 totalAt151 (by decide)
  have totalAt147 : markedEndpointPart 0 147 97 = 2277673437132 :=
    certifiedMarkedConcat 0 147 2 95
      72028295032 2205645142100 2277673437132
      endpointMark0At147 totalAt149 (by decide)
  have totalAt145 : markedEndpointPart 0 145 99 = 2351129458592 :=
    certifiedMarkedConcat 0 145 2 97
      73456021460 2277673437132 2351129458592
      endpointMark0At145 totalAt147 (by decide)
  have totalAt143 : markedEndpointPart 0 143 101 = 2425536605892 :=
    certifiedMarkedConcat 0 143 2 99
      74407147300 2351129458592 2425536605892
      endpointMark0At143 totalAt145 (by decide)
  have totalAt141 : markedEndpointPart 0 141 103 = 2500965020663 :=
    certifiedMarkedConcat 0 141 2 101
      75428414771 2425536605892 2500965020663
      endpointMark0At141 totalAt143 (by decide)
  have totalAt139 : markedEndpointPart 0 139 105 = 2577391540155 :=
    certifiedMarkedConcat 0 139 2 103
      76426519492 2500965020663 2577391540155
      endpointMark0At139 totalAt141 (by decide)
  have totalAt137 : markedEndpointPart 0 137 107 = 2654887270645 :=
    certifiedMarkedConcat 0 137 2 105
      77495730490 2577391540155 2654887270645
      endpointMark0At137 totalAt139 (by decide)
  have totalAt135 : markedEndpointPart 0 135 109 = 2733422298420 :=
    certifiedMarkedConcat 0 135 2 107
      78535027775 2654887270645 2733422298420
      endpointMark0At135 totalAt137 (by decide)
  have totalAt133 : markedEndpointPart 0 133 111 = 2813091437302 :=
    certifiedMarkedConcat 0 133 2 109
      79669138882 2733422298420 2813091437302
      endpointMark0At133 totalAt135 (by decide)
  have totalAt131 : markedEndpointPart 0 131 113 = 2893867247963 :=
    certifiedMarkedConcat 0 131 2 111
      80775810661 2813091437302 2893867247963
      endpointMark0At131 totalAt133 (by decide)
  have totalAt129 : markedEndpointPart 0 129 115 = 2975910653681 :=
    certifiedMarkedConcat 0 129 2 113
      82043405718 2893867247963 2975910653681
      endpointMark0At129 totalAt131 (by decide)
  have totalAt127 : markedEndpointPart 0 127 117 = 3059266318217 :=
    certifiedMarkedConcat 0 127 2 115
      83355664536 2975910653681 3059266318217
      endpointMark0At127 totalAt129 (by decide)
  have totalAt125 : markedEndpointPart 0 125 119 = 3144102597867 :=
    certifiedMarkedConcat 0 125 2 117
      84836279650 3059266318217 3144102597867
      endpointMark0At125 totalAt127 (by decide)
  have totalAt123 : markedEndpointPart 0 123 121 = 3230508010021 :=
    certifiedMarkedConcat 0 123 2 119
      86405412154 3144102597867 3230508010021
      endpointMark0At123 totalAt125 (by decide)
  have totalAt121 : markedEndpointPart 0 121 123 = 3318601441078 :=
    certifiedMarkedConcat 0 121 2 121
      88093431057 3230508010021 3318601441078
      endpointMark0At121 totalAt123 (by decide)
  have totalAt119 : markedEndpointPart 0 119 125 = 3408523922986 :=
    certifiedMarkedConcat 0 119 2 123
      89922481908 3318601441078 3408523922986
      endpointMark0At119 totalAt121 (by decide)
  have totalAt117 : markedEndpointPart 0 117 127 = 3500359532239 :=
    certifiedMarkedConcat 0 117 2 125
      91835609253 3408523922986 3500359532239
      endpointMark0At117 totalAt119 (by decide)
  have totalAt115 : markedEndpointPart 0 115 129 = 3594272901313 :=
    certifiedMarkedConcat 0 115 2 127
      93913369074 3500359532239 3594272901313
      endpointMark0At115 totalAt117 (by decide)
  have totalAt113 : markedEndpointPart 0 113 131 = 3690333016196 :=
    certifiedMarkedConcat 0 113 2 129
      96060114883 3594272901313 3690333016196
      endpointMark0At113 totalAt115 (by decide)
  have totalAt111 : markedEndpointPart 0 111 133 = 3788701057532 :=
    certifiedMarkedConcat 0 111 2 131
      98368041336 3690333016196 3788701057532
      endpointMark0At111 totalAt113 (by decide)
  have totalAt109 : markedEndpointPart 0 109 135 = 3889486926165 :=
    certifiedMarkedConcat 0 109 2 133
      100785868633 3788701057532 3889486926165
      endpointMark0At109 totalAt111 (by decide)
  have totalAt107 : markedEndpointPart 0 107 137 = 3992822722996 :=
    certifiedMarkedConcat 0 107 2 135
      103335796831 3889486926165 3992822722996
      endpointMark0At107 totalAt109 (by decide)
  have totalAt105 : markedEndpointPart 0 105 139 = 4098863180724 :=
    certifiedMarkedConcat 0 105 2 137
      106040457728 3992822722996 4098863180724
      endpointMark0At105 totalAt107 (by decide)
  have totalAt103 : markedEndpointPart 0 103 141 = 4207724494765 :=
    certifiedMarkedConcat 0 103 2 139
      108861314041 4098863180724 4207724494765
      endpointMark0At103 totalAt105 (by decide)
  have totalAt101 : markedEndpointPart 0 101 143 = 4319573027397 :=
    certifiedMarkedConcat 0 101 2 141
      111848532632 4207724494765 4319573027397
      endpointMark0At101 totalAt103 (by decide)
  have totalAt99 : markedEndpointPart 0 99 145 = 4434548709490 :=
    certifiedMarkedConcat 0 99 2 143
      114975682093 4319573027397 4434548709490
      endpointMark0At99 totalAt101 (by decide)
  have totalAt97 : markedEndpointPart 0 97 147 = 4552824420189 :=
    certifiedMarkedConcat 0 97 2 145
      118275710699 4434548709490 4552824420189
      endpointMark0At97 totalAt99 (by decide)
  have totalAt95 : markedEndpointPart 0 95 149 = 4674555531688 :=
    certifiedMarkedConcat 0 95 2 147
      121731111499 4552824420189 4674555531688
      endpointMark0At95 totalAt97 (by decide)
  have totalAt93 : markedEndpointPart 0 93 151 = 4799917375135 :=
    certifiedMarkedConcat 0 93 2 149
      125361843447 4674555531688 4799917375135
      endpointMark0At93 totalAt95 (by decide)
  have totalAt91 : markedEndpointPart 0 91 153 = 4929109583643 :=
    certifiedMarkedConcat 0 91 2 151
      129192208508 4799917375135 4929109583643
      endpointMark0At91 totalAt93 (by decide)
  have totalAt89 : markedEndpointPart 0 89 155 = 5062417164390 :=
    certifiedMarkedConcat 0 89 2 153
      133307580747 4929109583643 5062417164390
      endpointMark0At89 totalAt91 (by decide)
  have totalAt87 : markedEndpointPart 0 87 157 = 5199921787564 :=
    certifiedMarkedConcat 0 87 2 155
      137504623174 5062417164390 5199921787564
      endpointMark0At87 totalAt89 (by decide)
  have totalAt85 : markedEndpointPart 0 85 159 = 5341854579822 :=
    certifiedMarkedConcat 0 85 2 157
      141932792258 5199921787564 5341854579822
      endpointMark0At85 totalAt87 (by decide)
  have totalAt83 : markedEndpointPart 0 83 161 = 5488563046775 :=
    certifiedMarkedConcat 0 83 2 159
      146708466953 5341854579822 5488563046775
      endpointMark0At83 totalAt85 (by decide)
  have totalAt81 : markedEndpointPart 0 81 163 = 5640163457185 :=
    certifiedMarkedConcat 0 81 2 161
      151600410410 5488563046775 5640163457185
      endpointMark0At81 totalAt83 (by decide)
  have totalAt79 : markedEndpointPart 0 79 165 = 5797008472263 :=
    certifiedMarkedConcat 0 79 2 163
      156845015078 5640163457185 5797008472263
      endpointMark0At79 totalAt81 (by decide)
  have totalAt77 : markedEndpointPart 0 77 167 = 5959406152325 :=
    certifiedMarkedConcat 0 77 2 165
      162397680062 5797008472263 5959406152325
      endpointMark0At77 totalAt79 (by decide)
  have totalAt75 : markedEndpointPart 0 75 169 = 6127696713746 :=
    certifiedMarkedConcat 0 75 2 167
      168290561421 5959406152325 6127696713746
      endpointMark0At75 totalAt77 (by decide)
  have totalAt73 : markedEndpointPart 0 73 171 = 6302218975719 :=
    certifiedMarkedConcat 0 73 2 169
      174522261973 6127696713746 6302218975719
      endpointMark0At73 totalAt75 (by decide)
  have totalAt71 : markedEndpointPart 0 71 173 = 6483394442684 :=
    certifiedMarkedConcat 0 71 2 171
      181175466965 6302218975719 6483394442684
      endpointMark0At71 totalAt73 (by decide)
  have totalAt69 : markedEndpointPart 0 69 175 = 6671472264003 :=
    certifiedMarkedConcat 0 69 2 173
      188077821319 6483394442684 6671472264003
      endpointMark0At69 totalAt71 (by decide)
  have totalAt67 : markedEndpointPart 0 67 177 = 6866931508046 :=
    certifiedMarkedConcat 0 67 2 175
      195459244043 6671472264003 6866931508046
      endpointMark0At67 totalAt69 (by decide)
  have totalAt65 : markedEndpointPart 0 65 179 = 7070222051915 :=
    certifiedMarkedConcat 0 65 2 177
      203290543869 6866931508046 7070222051915
      endpointMark0At65 totalAt67 (by decide)
  have totalAt63 : markedEndpointPart 0 63 181 = 7281835690562 :=
    certifiedMarkedConcat 0 63 2 179
      211613638647 7070222051915 7281835690562
      endpointMark0At63 totalAt65 (by decide)
  have totalAt61 : markedEndpointPart 0 61 183 = 7502311714610 :=
    certifiedMarkedConcat 0 61 2 181
      220476024048 7281835690562 7502311714610
      endpointMark0At61 totalAt63 (by decide)
  have totalAt59 : markedEndpointPart 0 59 185 = 7732243320093 :=
    certifiedMarkedConcat 0 59 2 183
      229931605483 7502311714610 7732243320093
      endpointMark0At59 totalAt61 (by decide)
  have totalAt57 : markedEndpointPart 0 57 187 = 7972285079965 :=
    certifiedMarkedConcat 0 57 2 185
      240041759872 7732243320093 7972285079965
      endpointMark0At57 totalAt59 (by decide)
  have totalAt55 : markedEndpointPart 0 55 189 = 8223161757148 :=
    certifiedMarkedConcat 0 55 2 187
      250876677183 7972285079965 8223161757148
      endpointMark0At55 totalAt57 (by decide)
  have totalAt53 : markedEndpointPart 0 53 191 = 8385830170739 :=
    certifiedMarkedConcat 0 53 2 189
      162668413591 8223161757148 8385830170739
      endpointMark0At53 totalAt55 (by decide)
  exact (markedEndpoint_whole 0).symm.trans totalAt53

private theorem endpointPairTotal0 : analyticPairWord 0 ⟨0, by decide⟩=236285907586 := by
  have totalAt612 : pairEndpointPart 0 ⟨0, by decide⟩ 612 13 = 1416476785 :=
    endpointPair0At612
  have totalAt594 : pairEndpointPart 0 ⟨0, by decide⟩ 594 31 = 5481711691 :=
    (pairEndpoint_split 0 ⟨0, by decide⟩ 594 18 13).trans
      ((congrArg₂ (fun x y : ℤ => x+y) endpointPair0At594 totalAt612).trans (by decide))
  have totalAt576 : pairEndpointPart 0 ⟨0, by decide⟩ 576 49 = 9711356806 :=
    (pairEndpoint_split 0 ⟨0, by decide⟩ 576 18 31).trans
      ((congrArg₂ (fun x y : ℤ => x+y) endpointPair0At576 totalAt594).trans (by decide))
  have totalAt558 : pairEndpointPart 0 ⟨0, by decide⟩ 558 67 = 13328032433 :=
    (pairEndpoint_split 0 ⟨0, by decide⟩ 558 18 49).trans
      ((congrArg₂ (fun x y : ℤ => x+y) endpointPair0At558 totalAt576).trans (by decide))
  have totalAt540 : pairEndpointPart 0 ⟨0, by decide⟩ 540 85 = 19935661002 :=
    (pairEndpoint_split 0 ⟨0, by decide⟩ 540 18 67).trans
      ((congrArg₂ (fun x y : ℤ => x+y) endpointPair0At540 totalAt558).trans (by decide))
  have totalAt522 : pairEndpointPart 0 ⟨0, by decide⟩ 522 103 = 22790956054 :=
    (pairEndpoint_split 0 ⟨0, by decide⟩ 522 18 85).trans
      ((congrArg₂ (fun x y : ℤ => x+y) endpointPair0At522 totalAt540).trans (by decide))
  have totalAt504 : pairEndpointPart 0 ⟨0, by decide⟩ 504 121 = 30488693513 :=
    (pairEndpoint_split 0 ⟨0, by decide⟩ 504 18 103).trans
      ((congrArg₂ (fun x y : ℤ => x+y) endpointPair0At504 totalAt522).trans (by decide))
  have totalAt486 : pairEndpointPart 0 ⟨0, by decide⟩ 486 139 = 33503540973 :=
    (pairEndpoint_split 0 ⟨0, by decide⟩ 486 18 121).trans
      ((congrArg₂ (fun x y : ℤ => x+y) endpointPair0At486 totalAt504).trans (by decide))
  have totalAt468 : pairEndpointPart 0 ⟨0, by decide⟩ 468 157 = 41471264293 :=
    (pairEndpoint_split 0 ⟨0, by decide⟩ 468 18 139).trans
      ((congrArg₂ (fun x y : ℤ => x+y) endpointPair0At468 totalAt486).trans (by decide))
  have totalAt450 : pairEndpointPart 0 ⟨0, by decide⟩ 450 175 = 45668103403 :=
    (pairEndpoint_split 0 ⟨0, by decide⟩ 450 18 157).trans
      ((congrArg₂ (fun x y : ℤ => x+y) endpointPair0At450 totalAt468).trans (by decide))
  have totalAt432 : pairEndpointPart 0 ⟨0, by decide⟩ 432 193 = 52396649098 :=
    (pairEndpoint_split 0 ⟨0, by decide⟩ 432 18 175).trans
      ((congrArg₂ (fun x y : ℤ => x+y) endpointPair0At432 totalAt450).trans (by decide))
  have totalAt414 : pairEndpointPart 0 ⟨0, by decide⟩ 414 211 = 60078053246 :=
    (pairEndpoint_split 0 ⟨0, by decide⟩ 414 18 193).trans
      ((congrArg₂ (fun x y : ℤ => x+y) endpointPair0At414 totalAt432).trans (by decide))
  have totalAt396 : pairEndpointPart 0 ⟨0, by decide⟩ 396 229 = 64833308598 :=
    (pairEndpoint_split 0 ⟨0, by decide⟩ 396 18 211).trans
      ((congrArg₂ (fun x y : ℤ => x+y) endpointPair0At396 totalAt414).trans (by decide))
  have totalAt378 : pairEndpointPart 0 ⟨0, by decide⟩ 378 247 = 75674335725 :=
    (pairEndpoint_split 0 ⟨0, by decide⟩ 378 18 229).trans
      ((congrArg₂ (fun x y : ℤ => x+y) endpointPair0At378 totalAt396).trans (by decide))
  have totalAt360 : pairEndpointPart 0 ⟨0, by decide⟩ 360 265 = 79967648874 :=
    (pairEndpoint_split 0 ⟨0, by decide⟩ 360 18 247).trans
      ((congrArg₂ (fun x y : ℤ => x+y) endpointPair0At360 totalAt378).trans (by decide))
  have totalAt342 : pairEndpointPart 0 ⟨0, by decide⟩ 342 283 = 87068795672 :=
    (pairEndpoint_split 0 ⟨0, by decide⟩ 342 18 265).trans
      ((congrArg₂ (fun x y : ℤ => x+y) endpointPair0At342 totalAt360).trans (by decide))
  have totalAt324 : pairEndpointPart 0 ⟨0, by decide⟩ 324 301 = 98921077795 :=
    (pairEndpoint_split 0 ⟨0, by decide⟩ 324 18 283).trans
      ((congrArg₂ (fun x y : ℤ => x+y) endpointPair0At324 totalAt342).trans (by decide))
  have totalAt306 : pairEndpointPart 0 ⟨0, by decide⟩ 306 319 = 102281939991 :=
    (pairEndpoint_split 0 ⟨0, by decide⟩ 306 18 301).trans
      ((congrArg₂ (fun x y : ℤ => x+y) endpointPair0At306 totalAt324).trans (by decide))
  have totalAt288 : pairEndpointPart 0 ⟨0, by decide⟩ 288 337 = 111365488429 :=
    (pairEndpoint_split 0 ⟨0, by decide⟩ 288 18 319).trans
      ((congrArg₂ (fun x y : ℤ => x+y) endpointPair0At288 totalAt306).trans (by decide))
  have totalAt270 : pairEndpointPart 0 ⟨0, by decide⟩ 270 355 = 121588918135 :=
    (pairEndpoint_split 0 ⟨0, by decide⟩ 270 18 337).trans
      ((congrArg₂ (fun x y : ℤ => x+y) endpointPair0At270 totalAt288).trans (by decide))
  have totalAt252 : pairEndpointPart 0 ⟨0, by decide⟩ 252 373 = 126039681280 :=
    (pairEndpoint_split 0 ⟨0, by decide⟩ 252 18 355).trans
      ((congrArg₂ (fun x y : ℤ => x+y) endpointPair0At252 totalAt270).trans (by decide))
  have totalAt234 : pairEndpointPart 0 ⟨0, by decide⟩ 234 391 = 136370431552 :=
    (pairEndpoint_split 0 ⟨0, by decide⟩ 234 18 373).trans
      ((congrArg₂ (fun x y : ℤ => x+y) endpointPair0At234 totalAt252).trans (by decide))
  have totalAt216 : pairEndpointPart 0 ⟨0, by decide⟩ 216 409 = 145845972096 :=
    (pairEndpoint_split 0 ⟨0, by decide⟩ 216 18 391).trans
      ((congrArg₂ (fun x y : ℤ => x+y) endpointPair0At216 totalAt234).trans (by decide))
  have totalAt198 : pairEndpointPart 0 ⟨0, by decide⟩ 198 427 = 151071139648 :=
    (pairEndpoint_split 0 ⟨0, by decide⟩ 198 18 409).trans
      ((congrArg₂ (fun x y : ℤ => x+y) endpointPair0At198 totalAt216).trans (by decide))
  have totalAt180 : pairEndpointPart 0 ⟨0, by decide⟩ 180 445 = 162484957512 :=
    (pairEndpoint_split 0 ⟨0, by decide⟩ 180 18 427).trans
      ((congrArg₂ (fun x y : ℤ => x+y) endpointPair0At180 totalAt198).trans (by decide))
  have totalAt162 : pairEndpointPart 0 ⟨0, by decide⟩ 162 463 = 171730826890 :=
    (pairEndpoint_split 0 ⟨0, by decide⟩ 162 18 445).trans
      ((congrArg₂ (fun x y : ℤ => x+y) endpointPair0At162 totalAt180).trans (by decide))
  have totalAt144 : pairEndpointPart 0 ⟨0, by decide⟩ 144 481 = 177185942294 :=
    (pairEndpoint_split 0 ⟨0, by decide⟩ 144 18 463).trans
      ((congrArg₂ (fun x y : ℤ => x+y) endpointPair0At144 totalAt162).trans (by decide))
  have totalAt126 : pairEndpointPart 0 ⟨0, by decide⟩ 126 499 = 188767258815 :=
    (pairEndpoint_split 0 ⟨0, by decide⟩ 126 18 481).trans
      ((congrArg₂ (fun x y : ℤ => x+y) endpointPair0At126 totalAt144).trans (by decide))
  have totalAt108 : pairEndpointPart 0 ⟨0, by decide⟩ 108 517 = 199151824419 :=
    (pairEndpoint_split 0 ⟨0, by decide⟩ 108 18 499).trans
      ((congrArg₂ (fun x y : ℤ => x+y) endpointPair0At108 totalAt126).trans (by decide))
  have totalAt90 : pairEndpointPart 0 ⟨0, by decide⟩ 90 535 = 204504652924 :=
    (pairEndpoint_split 0 ⟨0, by decide⟩ 90 18 517).trans
      ((congrArg₂ (fun x y : ℤ => x+y) endpointPair0At90 totalAt108).trans (by decide))
  have totalAt72 : pairEndpointPart 0 ⟨0, by decide⟩ 72 553 = 216031379685 :=
    (pairEndpoint_split 0 ⟨0, by decide⟩ 72 18 535).trans
      ((congrArg₂ (fun x y : ℤ => x+y) endpointPair0At72 totalAt90).trans (by decide))
  have totalAt54 : pairEndpointPart 0 ⟨0, by decide⟩ 54 571 = 228048203033 :=
    (pairEndpoint_split 0 ⟨0, by decide⟩ 54 18 553).trans
      ((congrArg₂ (fun x y : ℤ => x+y) endpointPair0At54 totalAt72).trans (by decide))
  have totalAt36 : pairEndpointPart 0 ⟨0, by decide⟩ 36 589 = 229182889176 :=
    (pairEndpoint_split 0 ⟨0, by decide⟩ 36 18 571).trans
      ((congrArg₂ (fun x y : ℤ => x+y) endpointPair0At36 totalAt54).trans (by decide))
  have totalAt18 : pairEndpointPart 0 ⟨0, by decide⟩ 18 607 = 231787503980 :=
    (pairEndpoint_split 0 ⟨0, by decide⟩ 18 18 589).trans
      ((congrArg₂ (fun x y : ℤ => x+y) endpointPair0At18 totalAt36).trans (by decide))
  have totalAt0 : pairEndpointPart 0 ⟨0, by decide⟩ 0 625 = 236285907586 :=
    (pairEndpoint_split 0 ⟨0, by decide⟩ 0 18 607).trans
      ((congrArg₂ (fun x y : ℤ => x+y) endpointPair0At0 totalAt18).trans (by decide))
  exact (pairEndpoint_whole 0 ⟨0, by decide⟩).symm.trans totalAt0

private theorem checkedCost0 : signedEndpointCost 0 ⟨0, by decide⟩=8744460994363169 := by
  change (1073:ℤ)*((analyticMarkedFor packedPower 0:ℤ)-analyticPairWord 0 ⟨0, by decide⟩)=8744460994363169
  exact (congrArg₂ (fun mark : ℕ => fun refund : ℤ => (1073:ℤ)*((mark:ℤ)-refund))
    endpointMarkTotal0 endpointPairTotal0).trans (by decide)

private theorem endpointMarkTotal12 : analyticMarkedFor packedPower 12=8367995909586 := by
  have totalAt241 : markedEndpointPart 12 241 3 = 47648847407 :=
    endpointMark12At241
  have totalAt237 : markedEndpointPart 12 237 7 = 111111444561 :=
    certifiedMarkedConcat 12 237 4 3
      63462597154 47648847407 111111444561
      endpointMark12At237 totalAt241 (by decide)
  have totalAt233 : markedEndpointPart 12 233 11 = 174621777361 :=
    certifiedMarkedConcat 12 233 4 7
      63510332800 111111444561 174621777361
      endpointMark12At233 totalAt237 (by decide)
  have totalAt231 : markedEndpointPart 12 231 13 = 206433973501 :=
    certifiedMarkedConcat 12 231 2 11
      31812196140 174621777361 206433973501
      endpointMark12At231 totalAt233 (by decide)
  have totalAt229 : markedEndpointPart 12 229 15 = 238320390305 :=
    certifiedMarkedConcat 12 229 2 13
      31886416804 206433973501 238320390305
      endpointMark12At229 totalAt231 (by decide)
  have totalAt227 : markedEndpointPart 12 227 17 = 270328313530 :=
    certifiedMarkedConcat 12 227 2 15
      32007923225 238320390305 270328313530
      endpointMark12At227 totalAt229 (by decide)
  have totalAt225 : markedEndpointPart 12 225 19 = 302458176902 :=
    certifiedMarkedConcat 12 225 2 17
      32129863372 270328313530 302458176902
      endpointMark12At225 totalAt227 (by decide)
  have totalAt223 : markedEndpointPart 12 223 21 = 334703454163 :=
    certifiedMarkedConcat 12 223 2 19
      32245277261 302458176902 334703454163
      endpointMark12At223 totalAt225 (by decide)
  have totalAt221 : markedEndpointPart 12 221 23 = 367094202046 :=
    certifiedMarkedConcat 12 221 2 21
      32390747883 334703454163 367094202046
      endpointMark12At221 totalAt223 (by decide)
  have totalAt219 : markedEndpointPart 12 219 25 = 399737531374 :=
    certifiedMarkedConcat 12 219 2 23
      32643329328 367094202046 399737531374
      endpointMark12At219 totalAt221 (by decide)
  have totalAt217 : markedEndpointPart 12 217 27 = 432926265687 :=
    certifiedMarkedConcat 12 217 2 25
      33188734313 399737531374 432926265687
      endpointMark12At217 totalAt219 (by decide)
  have totalAt215 : markedEndpointPart 12 215 29 = 466924543093 :=
    certifiedMarkedConcat 12 215 2 27
      33998277406 432926265687 466924543093
      endpointMark12At215 totalAt217 (by decide)
  have totalAt213 : markedEndpointPart 12 213 31 = 501959591499 :=
    certifiedMarkedConcat 12 213 2 29
      35035048406 466924543093 501959591499
      endpointMark12At213 totalAt215 (by decide)
  have totalAt211 : markedEndpointPart 12 211 33 = 538148270996 :=
    certifiedMarkedConcat 12 211 2 31
      36188679497 501959591499 538148270996
      endpointMark12At211 totalAt213 (by decide)
  have totalAt209 : markedEndpointPart 12 209 35 = 575519569972 :=
    certifiedMarkedConcat 12 209 2 33
      37371298976 538148270996 575519569972
      endpointMark12At209 totalAt211 (by decide)
  have totalAt207 : markedEndpointPart 12 207 37 = 614079875393 :=
    certifiedMarkedConcat 12 207 2 35
      38560305421 575519569972 614079875393
      endpointMark12At207 totalAt209 (by decide)
  have totalAt205 : markedEndpointPart 12 205 39 = 653728457611 :=
    certifiedMarkedConcat 12 205 2 37
      39648582218 614079875393 653728457611
      endpointMark12At205 totalAt207 (by decide)
  have totalAt203 : markedEndpointPart 12 203 41 = 694419927336 :=
    certifiedMarkedConcat 12 203 2 39
      40691469725 653728457611 694419927336
      endpointMark12At203 totalAt205 (by decide)
  have totalAt201 : markedEndpointPart 12 201 43 = 736116063295 :=
    certifiedMarkedConcat 12 201 2 41
      41696135959 694419927336 736116063295
      endpointMark12At201 totalAt203 (by decide)
  have totalAt199 : markedEndpointPart 12 199 45 = 778770414691 :=
    certifiedMarkedConcat 12 199 2 43
      42654351396 736116063295 778770414691
      endpointMark12At199 totalAt201 (by decide)
  have totalAt197 : markedEndpointPart 12 197 47 = 822373711012 :=
    certifiedMarkedConcat 12 197 2 45
      43603296321 778770414691 822373711012
      endpointMark12At197 totalAt199 (by decide)
  have totalAt195 : markedEndpointPart 12 195 49 = 867000994949 :=
    certifiedMarkedConcat 12 195 2 47
      44627283937 822373711012 867000994949
      endpointMark12At195 totalAt197 (by decide)
  have totalAt193 : markedEndpointPart 12 193 51 = 912693218545 :=
    certifiedMarkedConcat 12 193 2 49
      45692223596 867000994949 912693218545
      endpointMark12At193 totalAt195 (by decide)
  have totalAt191 : markedEndpointPart 12 191 53 = 959440851421 :=
    certifiedMarkedConcat 12 191 2 51
      46747632876 912693218545 959440851421
      endpointMark12At191 totalAt193 (by decide)
  have totalAt189 : markedEndpointPart 12 189 55 = 1007089110047 :=
    certifiedMarkedConcat 12 189 2 53
      47648258626 959440851421 1007089110047
      endpointMark12At189 totalAt191 (by decide)
  have totalAt187 : markedEndpointPart 12 187 57 = 1055734471749 :=
    certifiedMarkedConcat 12 187 2 55
      48645361702 1007089110047 1055734471749
      endpointMark12At187 totalAt189 (by decide)
  have totalAt185 : markedEndpointPart 12 185 59 = 1105357725128 :=
    certifiedMarkedConcat 12 185 2 57
      49623253379 1055734471749 1105357725128
      endpointMark12At185 totalAt187 (by decide)
  have totalAt183 : markedEndpointPart 12 183 61 = 1156036148884 :=
    certifiedMarkedConcat 12 183 2 59
      50678423756 1105357725128 1156036148884
      endpointMark12At183 totalAt185 (by decide)
  have totalAt181 : markedEndpointPart 12 181 63 = 1207744246423 :=
    certifiedMarkedConcat 12 181 2 61
      51708097539 1156036148884 1207744246423
      endpointMark12At181 totalAt183 (by decide)
  have totalAt179 : markedEndpointPart 12 179 65 = 1260480880283 :=
    certifiedMarkedConcat 12 179 2 63
      52736633860 1207744246423 1260480880283
      endpointMark12At179 totalAt181 (by decide)
  have totalAt177 : markedEndpointPart 12 177 67 = 1314320295276 :=
    certifiedMarkedConcat 12 177 2 65
      53839414993 1260480880283 1314320295276
      endpointMark12At177 totalAt179 (by decide)
  have totalAt175 : markedEndpointPart 12 175 69 = 1369193657442 :=
    certifiedMarkedConcat 12 175 2 67
      54873362166 1314320295276 1369193657442
      endpointMark12At175 totalAt177 (by decide)
  have totalAt173 : markedEndpointPart 12 173 71 = 1425171163460 :=
    certifiedMarkedConcat 12 173 2 69
      55977506018 1369193657442 1425171163460
      endpointMark12At173 totalAt175 (by decide)
  have totalAt171 : markedEndpointPart 12 171 73 = 1482238626284 :=
    certifiedMarkedConcat 12 171 2 71
      57067462824 1425171163460 1482238626284
      endpointMark12At171 totalAt173 (by decide)
  have totalAt169 : markedEndpointPart 12 169 75 = 1540400509671 :=
    certifiedMarkedConcat 12 169 2 73
      58161883387 1482238626284 1540400509671
      endpointMark12At169 totalAt171 (by decide)
  have totalAt167 : markedEndpointPart 12 167 77 = 1599727035894 :=
    certifiedMarkedConcat 12 167 2 75
      59326526223 1540400509671 1599727035894
      endpointMark12At167 totalAt169 (by decide)
  have totalAt165 : markedEndpointPart 12 165 79 = 1660161537838 :=
    certifiedMarkedConcat 12 165 2 77
      60434501944 1599727035894 1660161537838
      endpointMark12At165 totalAt167 (by decide)
  have totalAt163 : markedEndpointPart 12 163 81 = 1721817807688 :=
    certifiedMarkedConcat 12 163 2 79
      61656269850 1660161537838 1721817807688
      endpointMark12At163 totalAt165 (by decide)
  have totalAt161 : markedEndpointPart 12 161 83 = 1784601920974 :=
    certifiedMarkedConcat 12 161 2 81
      62784113286 1721817807688 1784601920974
      endpointMark12At161 totalAt163 (by decide)
  have totalAt159 : markedEndpointPart 12 159 85 = 1848667711450 :=
    certifiedMarkedConcat 12 159 2 83
      64065790476 1784601920974 1848667711450
      endpointMark12At159 totalAt161 (by decide)
  have totalAt157 : markedEndpointPart 12 157 87 = 1913887063670 :=
    certifiedMarkedConcat 12 157 2 85
      65219352220 1848667711450 1913887063670
      endpointMark12At157 totalAt159 (by decide)
  have totalAt155 : markedEndpointPart 12 155 89 = 1980313085213 :=
    certifiedMarkedConcat 12 155 2 87
      66426021543 1913887063670 1980313085213
      endpointMark12At155 totalAt157 (by decide)
  have totalAt153 : markedEndpointPart 12 153 91 = 2048060153115 :=
    certifiedMarkedConcat 12 153 2 89
      67747067902 1980313085213 2048060153115
      endpointMark12At153 totalAt155 (by decide)
  have totalAt151 : markedEndpointPart 12 151 93 = 2117043778936 :=
    certifiedMarkedConcat 12 151 2 91
      68983625821 2048060153115 2117043778936
      endpointMark12At151 totalAt153 (by decide)
  have totalAt149 : markedEndpointPart 12 149 95 = 2187366771192 :=
    certifiedMarkedConcat 12 149 2 93
      70322992256 2117043778936 2187366771192
      endpointMark12At149 totalAt151 (by decide)
  have totalAt147 : markedEndpointPart 12 147 97 = 2259017971698 :=
    certifiedMarkedConcat 12 147 2 95
      71651200506 2187366771192 2259017971698
      endpointMark12At147 totalAt149 (by decide)
  have totalAt145 : markedEndpointPart 12 145 99 = 2331939132464 :=
    certifiedMarkedConcat 12 145 2 97
      72921160766 2259017971698 2331939132464
      endpointMark12At145 totalAt147 (by decide)
  have totalAt143 : markedEndpointPart 12 143 101 = 2406084050600 :=
    certifiedMarkedConcat 12 143 2 99
      74144918136 2331939132464 2406084050600
      endpointMark12At143 totalAt145 (by decide)
  have totalAt141 : markedEndpointPart 12 141 103 = 2481216753377 :=
    certifiedMarkedConcat 12 141 2 101
      75132702777 2406084050600 2481216753377
      endpointMark12At141 totalAt143 (by decide)
  have totalAt139 : markedEndpointPart 12 139 105 = 2557484852278 :=
    certifiedMarkedConcat 12 139 2 103
      76268098901 2481216753377 2557484852278
      endpointMark12At139 totalAt141 (by decide)
  have totalAt137 : markedEndpointPart 12 137 107 = 2634654084363 :=
    certifiedMarkedConcat 12 137 2 105
      77169232085 2557484852278 2634654084363
      endpointMark12At137 totalAt139 (by decide)
  have totalAt135 : markedEndpointPart 12 135 109 = 2713013415006 :=
    certifiedMarkedConcat 12 135 2 107
      78359330643 2634654084363 2713013415006
      endpointMark12At135 totalAt137 (by decide)
  have totalAt133 : markedEndpointPart 12 133 111 = 2792341158555 :=
    certifiedMarkedConcat 12 133 2 109
      79327743549 2713013415006 2792341158555
      endpointMark12At133 totalAt135 (by decide)
  have totalAt131 : markedEndpointPart 12 131 113 = 2872936924102 :=
    certifiedMarkedConcat 12 131 2 111
      80595765547 2792341158555 2872936924102
      endpointMark12At131 totalAt133 (by decide)
  have totalAt129 : markedEndpointPart 12 129 115 = 2954668644617 :=
    certifiedMarkedConcat 12 129 2 113
      81731720515 2872936924102 2954668644617
      endpointMark12At129 totalAt131 (by decide)
  have totalAt127 : markedEndpointPart 12 127 117 = 3037871509315 :=
    certifiedMarkedConcat 12 127 2 115
      83202864698 2954668644617 3037871509315
      endpointMark12At127 totalAt129 (by decide)
  have totalAt125 : markedEndpointPart 12 125 119 = 3122561818927 :=
    certifiedMarkedConcat 12 125 2 117
      84690309612 3037871509315 3122561818927
      endpointMark12At125 totalAt127 (by decide)
  have totalAt123 : markedEndpointPart 12 123 121 = 3208839482720 :=
    certifiedMarkedConcat 12 123 2 119
      86277663793 3122561818927 3208839482720
      endpointMark12At123 totalAt125 (by decide)
  have totalAt121 : markedEndpointPart 12 121 123 = 3296920375456 :=
    certifiedMarkedConcat 12 121 2 121
      88080892736 3208839482720 3296920375456
      endpointMark12At121 totalAt123 (by decide)
  have totalAt119 : markedEndpointPart 12 119 125 = 3386738368228 :=
    certifiedMarkedConcat 12 119 2 123
      89817992772 3296920375456 3386738368228
      endpointMark12At119 totalAt121 (by decide)
  have totalAt117 : markedEndpointPart 12 117 127 = 3478578123399 :=
    certifiedMarkedConcat 12 117 2 125
      91839755171 3386738368228 3478578123399
      endpointMark12At117 totalAt119 (by decide)
  have totalAt115 : markedEndpointPart 12 115 129 = 3572408982136 :=
    certifiedMarkedConcat 12 115 2 127
      93830858737 3478578123399 3572408982136
      endpointMark12At115 totalAt117 (by decide)
  have totalAt113 : markedEndpointPart 12 113 131 = 3668489318259 :=
    certifiedMarkedConcat 12 113 2 129
      96080336123 3572408982136 3668489318259
      endpointMark12At113 totalAt115 (by decide)
  have totalAt111 : markedEndpointPart 12 111 133 = 3766881720247 :=
    certifiedMarkedConcat 12 111 2 131
      98392401988 3668489318259 3766881720247
      endpointMark12At111 totalAt113 (by decide)
  have totalAt109 : markedEndpointPart 12 109 135 = 3867703214099 :=
    certifiedMarkedConcat 12 109 2 133
      100821493852 3766881720247 3867703214099
      endpointMark12At109 totalAt111 (by decide)
  have totalAt107 : markedEndpointPart 12 107 137 = 3971150262312 :=
    certifiedMarkedConcat 12 107 2 135
      103447048213 3867703214099 3971150262312
      endpointMark12At107 totalAt109 (by decide)
  have totalAt105 : markedEndpointPart 12 105 139 = 4077241115164 :=
    certifiedMarkedConcat 12 105 2 137
      106090852852 3971150262312 4077241115164
      endpointMark12At105 totalAt107 (by decide)
  have totalAt103 : markedEndpointPart 12 103 141 = 4186224512017 :=
    certifiedMarkedConcat 12 103 2 139
      108983396853 4077241115164 4186224512017
      endpointMark12At103 totalAt105 (by decide)
  have totalAt101 : markedEndpointPart 12 101 143 = 4298197655318 :=
    certifiedMarkedConcat 12 101 2 141
      111973143301 4186224512017 4298197655318
      endpointMark12At101 totalAt103 (by decide)
  have totalAt99 : markedEndpointPart 12 99 145 = 4413305921774 :=
    certifiedMarkedConcat 12 99 2 143
      115108266456 4298197655318 4413305921774
      endpointMark12At99 totalAt101 (by decide)
  have totalAt97 : markedEndpointPart 12 97 147 = 4531716709562 :=
    certifiedMarkedConcat 12 97 2 145
      118410787788 4413305921774 4531716709562
      endpointMark12At97 totalAt99 (by decide)
  have totalAt95 : markedEndpointPart 12 95 149 = 4653590566964 :=
    certifiedMarkedConcat 12 95 2 147
      121873857402 4531716709562 4653590566964
      endpointMark12At95 totalAt97 (by decide)
  have totalAt93 : markedEndpointPart 12 93 151 = 4779145324397 :=
    certifiedMarkedConcat 12 93 2 149
      125554757433 4653590566964 4779145324397
      endpointMark12At93 totalAt95 (by decide)
  have totalAt91 : markedEndpointPart 12 91 153 = 4908490091492 :=
    certifiedMarkedConcat 12 91 2 151
      129344767095 4779145324397 4908490091492
      endpointMark12At91 totalAt93 (by decide)
  have totalAt89 : markedEndpointPart 12 89 155 = 5041867471111 :=
    certifiedMarkedConcat 12 89 2 153
      133377379619 4908490091492 5041867471111
      endpointMark12At89 totalAt91 (by decide)
  have totalAt87 : markedEndpointPart 12 87 157 = 5179464766431 :=
    certifiedMarkedConcat 12 87 2 155
      137597295320 5041867471111 5179464766431
      endpointMark12At87 totalAt89 (by decide)
  have totalAt85 : markedEndpointPart 12 85 159 = 5321506185259 :=
    certifiedMarkedConcat 12 85 2 157
      142041418828 5179464766431 5321506185259
      endpointMark12At85 totalAt87 (by decide)
  have totalAt83 : markedEndpointPart 12 83 161 = 5468243219118 :=
    certifiedMarkedConcat 12 83 2 159
      146737033859 5321506185259 5468243219118
      endpointMark12At83 totalAt85 (by decide)
  have totalAt81 : markedEndpointPart 12 81 163 = 5619951170992 :=
    certifiedMarkedConcat 12 81 2 161
      151707951874 5468243219118 5619951170992
      endpointMark12At81 totalAt83 (by decide)
  have totalAt79 : markedEndpointPart 12 79 165 = 5776925918641 :=
    certifiedMarkedConcat 12 79 2 163
      156974747649 5619951170992 5776925918641
      endpointMark12At79 totalAt81 (by decide)
  have totalAt77 : markedEndpointPart 12 77 167 = 5939490844832 :=
    certifiedMarkedConcat 12 77 2 165
      162564926191 5776925918641 5939490844832
      endpointMark12At77 totalAt79 (by decide)
  have totalAt75 : markedEndpointPart 12 75 169 = 6107962903574 :=
    certifiedMarkedConcat 12 75 2 167
      168472058742 5939490844832 6107962903574
      endpointMark12At75 totalAt77 (by decide)
  have totalAt73 : markedEndpointPart 12 73 171 = 6282671643292 :=
    certifiedMarkedConcat 12 73 2 169
      174708739718 6107962903574 6282671643292
      endpointMark12At73 totalAt75 (by decide)
  have totalAt71 : markedEndpointPart 12 71 173 = 6463962660549 :=
    certifiedMarkedConcat 12 71 2 171
      181291017257 6282671643292 6463962660549
      endpointMark12At71 totalAt73 (by decide)
  have totalAt69 : markedEndpointPart 12 69 175 = 6652228150187 :=
    certifiedMarkedConcat 12 69 2 173
      188265489638 6463962660549 6652228150187
      endpointMark12At69 totalAt71 (by decide)
  have totalAt67 : markedEndpointPart 12 67 177 = 6847874401751 :=
    certifiedMarkedConcat 12 67 2 175
      195646251564 6652228150187 6847874401751
      endpointMark12At67 totalAt69 (by decide)
  have totalAt65 : markedEndpointPart 12 65 179 = 7051351065842 :=
    certifiedMarkedConcat 12 65 2 177
      203476664091 6847874401751 7051351065842
      endpointMark12At65 totalAt67 (by decide)
  have totalAt63 : markedEndpointPart 12 63 181 = 7263149820218 :=
    certifiedMarkedConcat 12 63 2 179
      211798754376 7051351065842 7263149820218
      endpointMark12At63 totalAt65 (by decide)
  have totalAt61 : markedEndpointPart 12 61 183 = 7483809876983 :=
    certifiedMarkedConcat 12 61 2 181
      220660056765 7263149820218 7483809876983
      endpointMark12At61 totalAt63 (by decide)
  have totalAt59 : markedEndpointPart 12 59 185 = 7713924361006 :=
    certifiedMarkedConcat 12 59 2 183
      230114484023 7483809876983 7713924361006
      endpointMark12At59 totalAt61 (by decide)
  have totalAt57 : markedEndpointPart 12 57 187 = 7954147771312 :=
    certifiedMarkedConcat 12 57 2 185
      240223410306 7713924361006 7954147771312
      endpointMark12At57 totalAt59 (by decide)
  have totalAt55 : markedEndpointPart 12 55 189 = 8205204792042 :=
    certifiedMarkedConcat 12 55 2 187
      251057020730 7954147771312 8205204792042
      endpointMark12At55 totalAt57 (by decide)
  have totalAt53 : markedEndpointPart 12 53 191 = 8367995909586 :=
    certifiedMarkedConcat 12 53 2 189
      162791117544 8205204792042 8367995909586
      endpointMark12At53 totalAt55 (by decide)
  exact (markedEndpoint_whole 12).symm.trans totalAt53

private theorem endpointPairTotal12 : analyticPairWord 0 ⟨6, by decide⟩=238164225441 := by
  have totalAt612 : pairEndpointPart 0 ⟨6, by decide⟩ 612 13 = 1442126555 :=
    endpointPair12At612
  have totalAt594 : pairEndpointPart 0 ⟨6, by decide⟩ 594 31 = 5553680794 :=
    (pairEndpoint_split 0 ⟨6, by decide⟩ 594 18 13).trans
      ((congrArg₂ (fun x y : ℤ => x+y) endpointPair12At594 totalAt612).trans (by decide))
  have totalAt576 : pairEndpointPart 0 ⟨6, by decide⟩ 576 49 = 9829491406 :=
    (pairEndpoint_split 0 ⟨6, by decide⟩ 576 18 31).trans
      ((congrArg₂ (fun x y : ℤ => x+y) endpointPair12At576 totalAt594).trans (by decide))
  have totalAt558 : pairEndpointPart 0 ⟨6, by decide⟩ 558 67 = 13486787309 :=
    (pairEndpoint_split 0 ⟨6, by decide⟩ 558 18 49).trans
      ((congrArg₂ (fun x y : ℤ => x+y) endpointPair12At558 totalAt576).trans (by decide))
  have totalAt540 : pairEndpointPart 0 ⟨6, by decide⟩ 540 85 = 20149578803 :=
    (pairEndpoint_split 0 ⟨6, by decide⟩ 540 18 67).trans
      ((congrArg₂ (fun x y : ℤ => x+y) endpointPair12At540 totalAt558).trans (by decide))
  have totalAt522 : pairEndpointPart 0 ⟨6, by decide⟩ 522 103 = 23048744064 :=
    (pairEndpoint_split 0 ⟨6, by decide⟩ 522 18 85).trans
      ((congrArg₂ (fun x y : ℤ => x+y) endpointPair12At522 totalAt540).trans (by decide))
  have totalAt504 : pairEndpointPart 0 ⟨6, by decide⟩ 504 121 = 30798668309 :=
    (pairEndpoint_split 0 ⟨6, by decide⟩ 504 18 103).trans
      ((congrArg₂ (fun x y : ℤ => x+y) endpointPair12At504 totalAt522).trans (by decide))
  have totalAt486 : pairEndpointPart 0 ⟨6, by decide⟩ 486 139 = 33853235908 :=
    (pairEndpoint_split 0 ⟨6, by decide⟩ 486 18 121).trans
      ((congrArg₂ (fun x y : ℤ => x+y) endpointPair12At486 totalAt504).trans (by decide))
  have totalAt468 : pairEndpointPart 0 ⟨6, by decide⟩ 468 157 = 41881937125 :=
    (pairEndpoint_split 0 ⟨6, by decide⟩ 468 18 139).trans
      ((congrArg₂ (fun x y : ℤ => x+y) endpointPair12At468 totalAt486).trans (by decide))
  have totalAt450 : pairEndpointPart 0 ⟨6, by decide⟩ 450 175 = 46123509699 :=
    (pairEndpoint_split 0 ⟨6, by decide⟩ 450 18 157).trans
      ((congrArg₂ (fun x y : ℤ => x+y) endpointPair12At450 totalAt468).trans (by decide))
  have totalAt432 : pairEndpointPart 0 ⟨6, by decide⟩ 432 193 = 52906802472 :=
    (pairEndpoint_split 0 ⟨6, by decide⟩ 432 18 175).trans
      ((congrArg₂ (fun x y : ℤ => x+y) endpointPair12At432 totalAt450).trans (by decide))
  have totalAt414 : pairEndpointPart 0 ⟨6, by decide⟩ 414 211 = 60636816580 :=
    (pairEndpoint_split 0 ⟨6, by decide⟩ 414 18 193).trans
      ((congrArg₂ (fun x y : ℤ => x+y) endpointPair12At414 totalAt432).trans (by decide))
  have totalAt396 : pairEndpointPart 0 ⟨6, by decide⟩ 396 229 = 65442819655 :=
    (pairEndpoint_split 0 ⟨6, by decide⟩ 396 18 211).trans
      ((congrArg₂ (fun x y : ℤ => x+y) endpointPair12At396 totalAt414).trans (by decide))
  have totalAt378 : pairEndpointPart 0 ⟨6, by decide⟩ 378 247 = 76350277422 :=
    (pairEndpoint_split 0 ⟨6, by decide⟩ 378 18 229).trans
      ((congrArg₂ (fun x y : ℤ => x+y) endpointPair12At378 totalAt396).trans (by decide))
  have totalAt360 : pairEndpointPart 0 ⟨6, by decide⟩ 360 265 = 80691142220 :=
    (pairEndpoint_split 0 ⟨6, by decide⟩ 360 18 247).trans
      ((congrArg₂ (fun x y : ℤ => x+y) endpointPair12At360 totalAt378).trans (by decide))
  have totalAt342 : pairEndpointPart 0 ⟨6, by decide⟩ 342 283 = 87849864754 :=
    (pairEndpoint_split 0 ⟨6, by decide⟩ 342 18 265).trans
      ((congrArg₂ (fun x y : ℤ => x+y) endpointPair12At342 totalAt360).trans (by decide))
  have totalAt324 : pairEndpointPart 0 ⟨6, by decide⟩ 324 301 = 99762847915 :=
    (pairEndpoint_split 0 ⟨6, by decide⟩ 324 18 283).trans
      ((congrArg₂ (fun x y : ℤ => x+y) endpointPair12At324 totalAt342).trans (by decide))
  have totalAt306 : pairEndpointPart 0 ⟨6, by decide⟩ 306 319 = 103168671334 :=
    (pairEndpoint_split 0 ⟨6, by decide⟩ 306 18 301).trans
      ((congrArg₂ (fun x y : ℤ => x+y) endpointPair12At306 totalAt324).trans (by decide))
  have totalAt288 : pairEndpointPart 0 ⟨6, by decide⟩ 288 337 = 112320732226 :=
    (pairEndpoint_split 0 ⟨6, by decide⟩ 288 18 319).trans
      ((congrArg₂ (fun x y : ℤ => x+y) endpointPair12At288 totalAt306).trans (by decide))
  have totalAt270 : pairEndpointPart 0 ⟨6, by decide⟩ 270 355 = 122604512985 :=
    (pairEndpoint_split 0 ⟨6, by decide⟩ 270 18 337).trans
      ((congrArg₂ (fun x y : ℤ => x+y) endpointPair12At270 totalAt288).trans (by decide))
  have totalAt252 : pairEndpointPart 0 ⟨6, by decide⟩ 252 373 = 127109947864 :=
    (pairEndpoint_split 0 ⟨6, by decide⟩ 252 18 355).trans
      ((congrArg₂ (fun x y : ℤ => x+y) endpointPair12At252 totalAt270).trans (by decide))
  have totalAt234 : pairEndpointPart 0 ⟨6, by decide⟩ 234 391 = 137507472556 :=
    (pairEndpoint_split 0 ⟨6, by decide⟩ 234 18 373).trans
      ((congrArg₂ (fun x y : ℤ => x+y) endpointPair12At234 totalAt252).trans (by decide))
  have totalAt216 : pairEndpointPart 0 ⟨6, by decide⟩ 216 409 = 147037419708 :=
    (pairEndpoint_split 0 ⟨6, by decide⟩ 216 18 391).trans
      ((congrArg₂ (fun x y : ℤ => x+y) endpointPair12At216 totalAt234).trans (by decide))
  have totalAt198 : pairEndpointPart 0 ⟨6, by decide⟩ 198 427 = 152318139881 :=
    (pairEndpoint_split 0 ⟨6, by decide⟩ 198 18 409).trans
      ((congrArg₂ (fun x y : ℤ => x+y) endpointPair12At198 totalAt216).trans (by decide))
  have totalAt180 : pairEndpointPart 0 ⟨6, by decide⟩ 180 445 = 163809396100 :=
    (pairEndpoint_split 0 ⟨6, by decide⟩ 180 18 427).trans
      ((congrArg₂ (fun x y : ℤ => x+y) endpointPair12At180 totalAt198).trans (by decide))
  have totalAt162 : pairEndpointPart 0 ⟨6, by decide⟩ 162 463 = 173115531075 :=
    (pairEndpoint_split 0 ⟨6, by decide⟩ 162 18 445).trans
      ((congrArg₂ (fun x y : ℤ => x+y) endpointPair12At162 totalAt180).trans (by decide))
  have totalAt144 : pairEndpointPart 0 ⟨6, by decide⟩ 144 481 = 178630488163 :=
    (pairEndpoint_split 0 ⟨6, by decide⟩ 144 18 463).trans
      ((congrArg₂ (fun x y : ℤ => x+y) endpointPair12At144 totalAt162).trans (by decide))
  have totalAt126 : pairEndpointPart 0 ⟨6, by decide⟩ 126 499 = 190284514213 :=
    (pairEndpoint_split 0 ⟨6, by decide⟩ 126 18 481).trans
      ((congrArg₂ (fun x y : ℤ => x+y) endpointPair12At126 totalAt144).trans (by decide))
  have totalAt108 : pairEndpointPart 0 ⟨6, by decide⟩ 108 517 = 200728332641 :=
    (pairEndpoint_split 0 ⟨6, by decide⟩ 108 18 499).trans
      ((congrArg₂ (fun x y : ℤ => x+y) endpointPair12At108 totalAt126).trans (by decide))
  have totalAt90 : pairEndpointPart 0 ⟨6, by decide⟩ 90 535 = 206138983314 :=
    (pairEndpoint_split 0 ⟨6, by decide⟩ 90 18 517).trans
      ((congrArg₂ (fun x y : ℤ => x+y) endpointPair12At90 totalAt108).trans (by decide))
  have totalAt72 : pairEndpointPart 0 ⟨6, by decide⟩ 72 553 = 217745956719 :=
    (pairEndpoint_split 0 ⟨6, by decide⟩ 72 18 535).trans
      ((congrArg₂ (fun x y : ℤ => x+y) endpointPair12At72 totalAt90).trans (by decide))
  have totalAt54 : pairEndpointPart 0 ⟨6, by decide⟩ 54 571 = 229831484941 :=
    (pairEndpoint_split 0 ⟨6, by decide⟩ 54 18 553).trans
      ((congrArg₂ (fun x y : ℤ => x+y) endpointPair12At54 totalAt72).trans (by decide))
  have totalAt36 : pairEndpointPart 0 ⟨6, by decide⟩ 36 589 = 231002383493 :=
    (pairEndpoint_split 0 ⟨6, by decide⟩ 36 18 571).trans
      ((congrArg₂ (fun x y : ℤ => x+y) endpointPair12At36 totalAt54).trans (by decide))
  have totalAt18 : pairEndpointPart 0 ⟨6, by decide⟩ 18 607 = 233637374405 :=
    (pairEndpoint_split 0 ⟨6, by decide⟩ 18 18 589).trans
      ((congrArg₂ (fun x y : ℤ => x+y) endpointPair12At18 totalAt36).trans (by decide))
  have totalAt0 : pairEndpointPart 0 ⟨6, by decide⟩ 0 625 = 238164225441 :=
    (pairEndpoint_split 0 ⟨6, by decide⟩ 0 18 607).trans
      ((congrArg₂ (fun x y : ℤ => x+y) endpointPair12At0 totalAt18).trans (by decide))
  exact (pairEndpoint_whole 0 ⟨6, by decide⟩).symm.trans totalAt0

private theorem checkedCost12 : signedEndpointCost 0 ⟨6, by decide⟩=8772088387192455 := by
  change (1079:ℤ)*((analyticMarkedFor packedPower 12:ℤ)-analyticPairWord 0 ⟨6, by decide⟩)=8772088387192455
  exact (congrArg₂ (fun mark : ℕ => fun refund : ℤ => (1079:ℤ)*((mark:ℤ)-refund))
    endpointMarkTotal12 endpointPairTotal12).trans (by decide)

private theorem endpointMarkTotal1 : analyticMarkedFor packedPower 1=8376855141811 := by
  have totalAt241 : markedEndpointPart 1 241 3 = 49121565083 :=
    endpointMark1At241
  have totalAt237 : markedEndpointPart 1 237 7 = 114319128379 :=
    certifiedMarkedConcat 1 237 4 3
      65197563296 49121565083 114319128379
      endpointMark1At237 totalAt241 (by decide)
  have totalAt233 : markedEndpointPart 1 233 11 = 179263996729 :=
    certifiedMarkedConcat 1 233 4 7
      64944868350 114319128379 179263996729
      endpointMark1At233 totalAt237 (by decide)
  have totalAt231 : markedEndpointPart 1 231 13 = 211909129258 :=
    certifiedMarkedConcat 1 231 2 11
      32645132529 179263996729 211909129258
      endpointMark1At231 totalAt233 (by decide)
  have totalAt229 : markedEndpointPart 1 229 15 = 244709832593 :=
    certifiedMarkedConcat 1 229 2 13
      32800703335 211909129258 244709832593
      endpointMark1At229 totalAt231 (by decide)
  have totalAt227 : markedEndpointPart 1 227 17 = 277428734176 :=
    certifiedMarkedConcat 1 227 2 15
      32718901583 244709832593 277428734176
      endpointMark1At227 totalAt229 (by decide)
  have totalAt225 : markedEndpointPart 1 225 19 = 310042668263 :=
    certifiedMarkedConcat 1 225 2 17
      32613934087 277428734176 310042668263
      endpointMark1At225 totalAt227 (by decide)
  have totalAt223 : markedEndpointPart 1 223 21 = 342829410352 :=
    certifiedMarkedConcat 1 223 2 19
      32786742089 310042668263 342829410352
      endpointMark1At223 totalAt225 (by decide)
  have totalAt221 : markedEndpointPart 1 221 23 = 375826758999 :=
    certifiedMarkedConcat 1 221 2 21
      32997348647 342829410352 375826758999
      endpointMark1At221 totalAt223 (by decide)
  have totalAt219 : markedEndpointPart 1 219 25 = 408972733416 :=
    certifiedMarkedConcat 1 219 2 23
      33145974417 375826758999 408972733416
      endpointMark1At219 totalAt221 (by decide)
  have totalAt217 : markedEndpointPart 1 217 27 = 442172535985 :=
    certifiedMarkedConcat 1 217 2 25
      33199802569 408972733416 442172535985
      endpointMark1At217 totalAt219 (by decide)
  have totalAt215 : markedEndpointPart 1 215 29 = 476065125787 :=
    certifiedMarkedConcat 1 215 2 27
      33892589802 442172535985 476065125787
      endpointMark1At215 totalAt217 (by decide)
  have totalAt213 : markedEndpointPart 1 213 31 = 510962892244 :=
    certifiedMarkedConcat 1 213 2 29
      34897766457 476065125787 510962892244
      endpointMark1At213 totalAt215 (by decide)
  have totalAt211 : markedEndpointPart 1 211 33 = 546952489035 :=
    certifiedMarkedConcat 1 211 2 31
      35989596791 510962892244 546952489035
      endpointMark1At211 totalAt213 (by decide)
  have totalAt209 : markedEndpointPart 1 209 35 = 584100761628 :=
    certifiedMarkedConcat 1 209 2 33
      37148272593 546952489035 584100761628
      endpointMark1At209 totalAt211 (by decide)
  have totalAt207 : markedEndpointPart 1 207 37 = 622422590858 :=
    certifiedMarkedConcat 1 207 2 35
      38321829230 584100761628 622422590858
      endpointMark1At207 totalAt209 (by decide)
  have totalAt205 : markedEndpointPart 1 205 39 = 661932277362 :=
    certifiedMarkedConcat 1 205 2 37
      39509686504 622422590858 661932277362
      endpointMark1At205 totalAt207 (by decide)
  have totalAt203 : markedEndpointPart 1 203 41 = 702325698445 :=
    certifiedMarkedConcat 1 203 2 39
      40393421083 661932277362 702325698445
      endpointMark1At203 totalAt205 (by decide)
  have totalAt201 : markedEndpointPart 1 201 43 = 743942268017 :=
    certifiedMarkedConcat 1 201 2 41
      41616569572 702325698445 743942268017
      endpointMark1At201 totalAt203 (by decide)
  have totalAt199 : markedEndpointPart 1 199 45 = 786475527010 :=
    certifiedMarkedConcat 1 199 2 43
      42533258993 743942268017 786475527010
      endpointMark1At199 totalAt201 (by decide)
  have totalAt197 : markedEndpointPart 1 197 47 = 830127492963 :=
    certifiedMarkedConcat 1 197 2 45
      43651965953 786475527010 830127492963
      endpointMark1At197 totalAt199 (by decide)
  have totalAt195 : markedEndpointPart 1 195 49 = 874808575260 :=
    certifiedMarkedConcat 1 195 2 47
      44681082297 830127492963 874808575260
      endpointMark1At195 totalAt197 (by decide)
  have totalAt193 : markedEndpointPart 1 193 51 = 920601073013 :=
    certifiedMarkedConcat 1 193 2 49
      45792497753 874808575260 920601073013
      endpointMark1At193 totalAt195 (by decide)
  have totalAt191 : markedEndpointPart 1 191 53 = 967244760248 :=
    certifiedMarkedConcat 1 191 2 51
      46643687235 920601073013 967244760248
      endpointMark1At191 totalAt193 (by decide)
  have totalAt189 : markedEndpointPart 1 189 55 = 1014893916188 :=
    certifiedMarkedConcat 1 189 2 53
      47649155940 967244760248 1014893916188
      endpointMark1At189 totalAt191 (by decide)
  have totalAt187 : markedEndpointPart 1 187 57 = 1063491320953 :=
    certifiedMarkedConcat 1 187 2 55
      48597404765 1014893916188 1063491320953
      endpointMark1At187 totalAt189 (by decide)
  have totalAt185 : markedEndpointPart 1 185 59 = 1113232948963 :=
    certifiedMarkedConcat 1 185 2 57
      49741628010 1063491320953 1113232948963
      endpointMark1At185 totalAt187 (by decide)
  have totalAt183 : markedEndpointPart 1 183 61 = 1164029819747 :=
    certifiedMarkedConcat 1 183 2 59
      50796870784 1113232948963 1164029819747
      endpointMark1At183 totalAt185 (by decide)
  have totalAt181 : markedEndpointPart 1 181 63 = 1215814497961 :=
    certifiedMarkedConcat 1 181 2 61
      51784678214 1164029819747 1215814497961
      endpointMark1At181 totalAt183 (by decide)
  have totalAt179 : markedEndpointPart 1 179 65 = 1268825360211 :=
    certifiedMarkedConcat 1 179 2 63
      53010862250 1215814497961 1268825360211
      endpointMark1At179 totalAt181 (by decide)
  have totalAt177 : markedEndpointPart 1 177 67 = 1322702064124 :=
    certifiedMarkedConcat 1 177 2 65
      53876703913 1268825360211 1322702064124
      endpointMark1At177 totalAt179 (by decide)
  have totalAt175 : markedEndpointPart 1 175 69 = 1377794670853 :=
    certifiedMarkedConcat 1 175 2 67
      55092606729 1322702064124 1377794670853
      endpointMark1At175 totalAt177 (by decide)
  have totalAt173 : markedEndpointPart 1 173 71 = 1433978069815 :=
    certifiedMarkedConcat 1 173 2 69
      56183398962 1377794670853 1433978069815
      endpointMark1At173 totalAt175 (by decide)
  have totalAt171 : markedEndpointPart 1 171 73 = 1491214225686 :=
    certifiedMarkedConcat 1 171 2 71
      57236155871 1433978069815 1491214225686
      endpointMark1At171 totalAt173 (by decide)
  have totalAt169 : markedEndpointPart 1 169 75 = 1549749710745 :=
    certifiedMarkedConcat 1 169 2 73
      58535485059 1491214225686 1549749710745
      endpointMark1At169 totalAt171 (by decide)
  have totalAt167 : markedEndpointPart 1 167 77 = 1609197916576 :=
    certifiedMarkedConcat 1 167 2 75
      59448205831 1549749710745 1609197916576
      endpointMark1At167 totalAt169 (by decide)
  have totalAt165 : markedEndpointPart 1 165 79 = 1669942586274 :=
    certifiedMarkedConcat 1 165 2 77
      60744669698 1609197916576 1669942586274
      endpointMark1At165 totalAt167 (by decide)
  have totalAt163 : markedEndpointPart 1 163 81 = 1731677758565 :=
    certifiedMarkedConcat 1 163 2 79
      61735172291 1669942586274 1731677758565
      endpointMark1At163 totalAt165 (by decide)
  have totalAt161 : markedEndpointPart 1 161 83 = 1794714051795 :=
    certifiedMarkedConcat 1 161 2 81
      63036293230 1731677758565 1794714051795
      endpointMark1At161 totalAt163 (by decide)
  have totalAt159 : markedEndpointPart 1 159 85 = 1858819827814 :=
    certifiedMarkedConcat 1 159 2 83
      64105776019 1794714051795 1858819827814
      endpointMark1At159 totalAt161 (by decide)
  have totalAt157 : markedEndpointPart 1 157 87 = 1924237682724 :=
    certifiedMarkedConcat 1 157 2 85
      65417854910 1858819827814 1924237682724
      endpointMark1At157 totalAt159 (by decide)
  have totalAt155 : markedEndpointPart 1 155 89 = 1991061155420 :=
    certifiedMarkedConcat 1 155 2 87
      66823472696 1924237682724 1991061155420
      endpointMark1At155 totalAt157 (by decide)
  have totalAt153 : markedEndpointPart 1 153 91 = 2058958010584 :=
    certifiedMarkedConcat 1 153 2 89
      67896855164 1991061155420 2058958010584
      endpointMark1At153 totalAt155 (by decide)
  have totalAt151 : markedEndpointPart 1 151 93 = 2128274127573 :=
    certifiedMarkedConcat 1 151 2 91
      69316116989 2058958010584 2128274127573
      endpointMark1At151 totalAt153 (by decide)
  have totalAt149 : markedEndpointPart 1 149 95 = 2198922162958 :=
    certifiedMarkedConcat 1 149 2 93
      70648035385 2128274127573 2198922162958
      endpointMark1At149 totalAt151 (by decide)
  have totalAt147 : markedEndpointPart 1 147 97 = 2270845915872 :=
    certifiedMarkedConcat 1 147 2 95
      71923752914 2198922162958 2270845915872
      endpointMark1At147 totalAt149 (by decide)
  have totalAt145 : markedEndpointPart 1 145 99 = 2344178879115 :=
    certifiedMarkedConcat 1 145 2 97
      73332963243 2270845915872 2344178879115
      endpointMark1At145 totalAt147 (by decide)
  have totalAt143 : markedEndpointPart 1 143 101 = 2418496696703 :=
    certifiedMarkedConcat 1 143 2 99
      74317817588 2344178879115 2418496696703
      endpointMark1At143 totalAt145 (by decide)
  have totalAt141 : markedEndpointPart 1 141 103 = 2493832656330 :=
    certifiedMarkedConcat 1 141 2 101
      75335959627 2418496696703 2493832656330
      endpointMark1At141 totalAt143 (by decide)
  have totalAt139 : markedEndpointPart 1 139 105 = 2570184141265 :=
    certifiedMarkedConcat 1 139 2 103
      76351484935 2493832656330 2570184141265
      endpointMark1At139 totalAt141 (by decide)
  have totalAt137 : markedEndpointPart 1 137 107 = 2647585400391 :=
    certifiedMarkedConcat 1 137 2 105
      77401259126 2570184141265 2647585400391
      endpointMark1At137 totalAt139 (by decide)
  have totalAt135 : markedEndpointPart 1 135 109 = 2726045000508 :=
    certifiedMarkedConcat 1 135 2 107
      78459600117 2647585400391 2726045000508
      endpointMark1At135 totalAt137 (by decide)
  have totalAt133 : markedEndpointPart 1 133 111 = 2805619570797 :=
    certifiedMarkedConcat 1 133 2 109
      79574570289 2726045000508 2805619570797
      endpointMark1At133 totalAt135 (by decide)
  have totalAt131 : markedEndpointPart 1 131 113 = 2886321188510 :=
    certifiedMarkedConcat 1 131 2 111
      80701617713 2805619570797 2886321188510
      endpointMark1At131 totalAt133 (by decide)
  have totalAt129 : markedEndpointPart 1 129 115 = 2968275395389 :=
    certifiedMarkedConcat 1 129 2 113
      81954206879 2886321188510 2968275395389
      endpointMark1At129 totalAt131 (by decide)
  have totalAt127 : markedEndpointPart 1 127 117 = 3051561755160 :=
    certifiedMarkedConcat 1 127 2 115
      83286359771 2968275395389 3051561755160
      endpointMark1At127 totalAt129 (by decide)
  have totalAt125 : markedEndpointPart 1 125 119 = 3136330182954 :=
    certifiedMarkedConcat 1 125 2 117
      84768427794 3051561755160 3136330182954
      endpointMark1At125 totalAt127 (by decide)
  have totalAt123 : markedEndpointPart 1 123 121 = 3222670556264 :=
    certifiedMarkedConcat 1 123 2 119
      86340373310 3136330182954 3222670556264
      endpointMark1At123 totalAt125 (by decide)
  have totalAt121 : markedEndpointPart 1 121 123 = 3310713317418 :=
    certifiedMarkedConcat 1 121 2 121
      88042761154 3222670556264 3310713317418
      endpointMark1At121 totalAt123 (by decide)
  have totalAt119 : markedEndpointPart 1 119 125 = 3400574534680 :=
    certifiedMarkedConcat 1 119 2 123
      89861217262 3310713317418 3400574534680
      endpointMark1At119 totalAt121 (by decide)
  have totalAt117 : markedEndpointPart 1 117 127 = 3492362369142 :=
    certifiedMarkedConcat 1 117 2 125
      91787834462 3400574534680 3492362369142
      endpointMark1At117 totalAt119 (by decide)
  have totalAt115 : markedEndpointPart 1 115 129 = 3586217899648 :=
    certifiedMarkedConcat 1 115 2 127
      93855530506 3492362369142 3586217899648
      endpointMark1At115 totalAt117 (by decide)
  have totalAt113 : markedEndpointPart 1 113 131 = 3682232899895 :=
    certifiedMarkedConcat 1 113 2 129
      96015000247 3586217899648 3682232899895
      endpointMark1At113 totalAt115 (by decide)
  have totalAt111 : markedEndpointPart 1 111 133 = 3780556642844 :=
    certifiedMarkedConcat 1 111 2 131
      98323742949 3682232899895 3780556642844
      endpointMark1At111 totalAt113 (by decide)
  have totalAt109 : markedEndpointPart 1 109 135 = 3881299844832 :=
    certifiedMarkedConcat 1 109 2 133
      100743201988 3780556642844 3881299844832
      endpointMark1At109 totalAt111 (by decide)
  have totalAt107 : markedEndpointPart 1 107 137 = 3984602363257 :=
    certifiedMarkedConcat 1 107 2 135
      103302518425 3881299844832 3984602363257
      endpointMark1At107 totalAt109 (by decide)
  have totalAt105 : markedEndpointPart 1 105 139 = 4090602421008 :=
    certifiedMarkedConcat 1 105 2 137
      106000057751 3984602363257 4090602421008
      endpointMark1At105 totalAt107 (by decide)
  have totalAt103 : markedEndpointPart 1 103 141 = 4199432212528 :=
    certifiedMarkedConcat 1 103 2 139
      108829791520 4090602421008 4199432212528
      endpointMark1At103 totalAt105 (by decide)
  have totalAt101 : markedEndpointPart 1 101 143 = 4311249714089 :=
    certifiedMarkedConcat 1 101 2 141
      111817501561 4199432212528 4311249714089
      endpointMark1At101 totalAt103 (by decide)
  have totalAt99 : markedEndpointPart 1 99 145 = 4426195512372 :=
    certifiedMarkedConcat 1 99 2 143
      114945798283 4311249714089 4426195512372
      endpointMark1At99 totalAt101 (by decide)
  have totalAt97 : markedEndpointPart 1 97 147 = 4544441794234 :=
    certifiedMarkedConcat 1 97 2 145
      118246281862 4426195512372 4544441794234
      endpointMark1At97 totalAt99 (by decide)
  have totalAt95 : markedEndpointPart 1 95 149 = 4666144554257 :=
    certifiedMarkedConcat 1 95 2 147
      121702760023 4544441794234 4666144554257
      endpointMark1At95 totalAt97 (by decide)
  have totalAt93 : markedEndpointPart 1 93 151 = 4791484250382 :=
    certifiedMarkedConcat 1 93 2 149
      125339696125 4666144554257 4791484250382
      endpointMark1At93 totalAt95 (by decide)
  have totalAt91 : markedEndpointPart 1 91 153 = 4920649545447 :=
    certifiedMarkedConcat 1 91 2 151
      129165295065 4791484250382 4920649545447
      endpointMark1At91 totalAt93 (by decide)
  have totalAt89 : markedEndpointPart 1 89 155 = 5053920537117 :=
    certifiedMarkedConcat 1 89 2 153
      133270991670 4920649545447 5053920537117
      endpointMark1At89 totalAt91 (by decide)
  have totalAt87 : markedEndpointPart 1 87 157 = 5191391305910 :=
    certifiedMarkedConcat 1 87 2 155
      137470768793 5053920537117 5191391305910
      endpointMark1At87 totalAt89 (by decide)
  have totalAt85 : markedEndpointPart 1 85 159 = 5333292213406 :=
    certifiedMarkedConcat 1 85 2 157
      141900907496 5191391305910 5333292213406
      endpointMark1At85 totalAt87 (by decide)
  have totalAt83 : markedEndpointPart 1 83 161 = 5479958962406 :=
    certifiedMarkedConcat 1 83 2 159
      146666749000 5333292213406 5479958962406
      endpointMark1At83 totalAt85 (by decide)
  have totalAt81 : markedEndpointPart 1 81 163 = 5631526984514 :=
    certifiedMarkedConcat 1 81 2 161
      151568022108 5479958962406 5631526984514
      endpointMark1At81 totalAt83 (by decide)
  have totalAt79 : markedEndpointPart 1 79 165 = 5788341826502 :=
    certifiedMarkedConcat 1 79 2 163
      156814841988 5631526984514 5788341826502
      endpointMark1At79 totalAt81 (by decide)
  have totalAt77 : markedEndpointPart 1 77 167 = 5950713778739 :=
    certifiedMarkedConcat 1 77 2 165
      162371952237 5788341826502 5950713778739
      endpointMark1At77 totalAt79 (by decide)
  have totalAt75 : markedEndpointPart 1 75 169 = 6118980308879 :=
    certifiedMarkedConcat 1 75 2 167
      168266530140 5950713778739 6118980308879
      endpointMark1At75 totalAt77 (by decide)
  have totalAt73 : markedEndpointPart 1 73 171 = 6293479141966 :=
    certifiedMarkedConcat 1 73 2 169
      174498833087 6118980308879 6293479141966
      endpointMark1At73 totalAt75 (by decide)
  have totalAt71 : markedEndpointPart 1 71 173 = 6474622078954 :=
    certifiedMarkedConcat 1 71 2 171
      181142936988 6293479141966 6474622078954
      endpointMark1At71 totalAt73 (by decide)
  have totalAt69 : markedEndpointPart 1 69 175 = 6662676640372 :=
    certifiedMarkedConcat 1 69 2 173
      188054561418 6474622078954 6662676640372
      endpointMark1At69 totalAt71 (by decide)
  have totalAt67 : markedEndpointPart 1 67 177 = 6858112559329 :=
    certifiedMarkedConcat 1 67 2 175
      195435918957 6662676640372 6858112559329
      endpointMark1At67 totalAt69 (by decide)
  have totalAt65 : markedEndpointPart 1 65 179 = 7061379685864 :=
    certifiedMarkedConcat 1 65 2 177
      203267126535 6858112559329 7061379685864
      endpointMark1At65 totalAt67 (by decide)
  have totalAt63 : markedEndpointPart 1 63 181 = 7272969799231 :=
    certifiedMarkedConcat 1 63 2 179
      211590113367 7061379685864 7272969799231
      endpointMark1At63 totalAt65 (by decide)
  have totalAt61 : markedEndpointPart 1 61 183 = 7493422179862 :=
    certifiedMarkedConcat 1 61 2 181
      220452380631 7272969799231 7493422179862
      endpointMark1At61 totalAt63 (by decide)
  have totalAt59 : markedEndpointPart 1 59 185 = 7723330012602 :=
    certifiedMarkedConcat 1 59 2 183
      229907832740 7493422179862 7723330012602
      endpointMark1At59 totalAt61 (by decide)
  have totalAt57 : markedEndpointPart 1 57 187 = 7963347861443 :=
    certifiedMarkedConcat 1 57 2 185
      240017848841 7723330012602 7963347861443
      endpointMark1At57 totalAt59 (by decide)
  have totalAt55 : markedEndpointPart 1 55 189 = 8214200478674 :=
    certifiedMarkedConcat 1 55 2 187
      250852617231 7963347861443 8214200478674
      endpointMark1At55 totalAt57 (by decide)
  have totalAt53 : markedEndpointPart 1 53 191 = 8376855141811 :=
    certifiedMarkedConcat 1 53 2 189
      162654663137 8214200478674 8376855141811
      endpointMark1At53 totalAt55 (by decide)
  exact (markedEndpoint_whole 1).symm.trans totalAt53

private theorem endpointPairTotal1 : analyticPairWord 1 ⟨0, by decide⟩=235668434453 := by
  have totalAt612 : pairEndpointPart 1 ⟨0, by decide⟩ 612 13 = 1421404570 :=
    endpointPair1At612
  have totalAt594 : pairEndpointPart 1 ⟨0, by decide⟩ 594 31 = 5497173007 :=
    (pairEndpoint_split 1 ⟨0, by decide⟩ 594 18 13).trans
      ((congrArg₂ (fun x y : ℤ => x+y) endpointPair1At594 totalAt612).trans (by decide))
  have totalAt576 : pairEndpointPart 1 ⟨0, by decide⟩ 576 49 = 9737560818 :=
    (pairEndpoint_split 1 ⟨0, by decide⟩ 576 18 31).trans
      ((congrArg₂ (fun x y : ℤ => x+y) endpointPair1At576 totalAt594).trans (by decide))
  have totalAt558 : pairEndpointPart 1 ⟨0, by decide⟩ 558 67 = 13363549306 :=
    (pairEndpoint_split 1 ⟨0, by decide⟩ 558 18 49).trans
      ((congrArg₂ (fun x y : ℤ => x+y) endpointPair1At558 totalAt576).trans (by decide))
  have totalAt540 : pairEndpointPart 1 ⟨0, by decide⟩ 540 85 = 19985682873 :=
    (pairEndpoint_split 1 ⟨0, by decide⟩ 540 18 67).trans
      ((congrArg₂ (fun x y : ℤ => x+y) endpointPair1At540 totalAt558).trans (by decide))
  have totalAt522 : pairEndpointPart 1 ⟨0, by decide⟩ 522 103 = 22849901202 :=
    (pairEndpoint_split 1 ⟨0, by decide⟩ 522 18 85).trans
      ((congrArg₂ (fun x y : ℤ => x+y) endpointPair1At522 totalAt540).trans (by decide))
  have totalAt504 : pairEndpointPart 1 ⟨0, by decide⟩ 504 121 = 30562949954 :=
    (pairEndpoint_split 1 ⟨0, by decide⟩ 504 18 103).trans
      ((congrArg₂ (fun x y : ℤ => x+y) endpointPair1At504 totalAt522).trans (by decide))
  have totalAt486 : pairEndpointPart 1 ⟨0, by decide⟩ 486 139 = 33586376162 :=
    (pairEndpoint_split 1 ⟨0, by decide⟩ 486 18 121).trans
      ((congrArg₂ (fun x y : ℤ => x+y) endpointPair1At486 totalAt504).trans (by decide))
  have totalAt468 : pairEndpointPart 1 ⟨0, by decide⟩ 468 157 = 41570861958 :=
    (pairEndpoint_split 1 ⟨0, by decide⟩ 468 18 139).trans
      ((congrArg₂ (fun x y : ℤ => x+y) endpointPair1At468 totalAt486).trans (by decide))
  have totalAt450 : pairEndpointPart 1 ⟨0, by decide⟩ 450 175 = 45778181311 :=
    (pairEndpoint_split 1 ⟨0, by decide⟩ 450 18 157).trans
      ((congrArg₂ (fun x y : ℤ => x+y) endpointPair1At450 totalAt468).trans (by decide))
  have totalAt432 : pairEndpointPart 1 ⟨0, by decide⟩ 432 193 = 52521396913 :=
    (pairEndpoint_split 1 ⟨0, by decide⟩ 432 18 175).trans
      ((congrArg₂ (fun x y : ℤ => x+y) endpointPair1At432 totalAt450).trans (by decide))
  have totalAt414 : pairEndpointPart 1 ⟨0, by decide⟩ 414 211 = 60217530857 :=
    (pairEndpoint_split 1 ⟨0, by decide⟩ 414 18 193).trans
      ((congrArg₂ (fun x y : ℤ => x+y) endpointPair1At414 totalAt432).trans (by decide))
  have totalAt396 : pairEndpointPart 1 ⟨0, by decide⟩ 396 229 = 64984810033 :=
    (pairEndpoint_split 1 ⟨0, by decide⟩ 396 18 211).trans
      ((congrArg₂ (fun x y : ℤ => x+y) endpointPair1At396 totalAt414).trans (by decide))
  have totalAt378 : pairEndpointPart 1 ⟨0, by decide⟩ 378 247 = 75846386096 :=
    (pairEndpoint_split 1 ⟨0, by decide⟩ 378 18 229).trans
      ((congrArg₂ (fun x y : ℤ => x+y) endpointPair1At378 totalAt396).trans (by decide))
  have totalAt360 : pairEndpointPart 1 ⟨0, by decide⟩ 360 265 = 80150661508 :=
    (pairEndpoint_split 1 ⟨0, by decide⟩ 360 18 247).trans
      ((congrArg₂ (fun x y : ℤ => x+y) endpointPair1At360 totalAt378).trans (by decide))
  have totalAt342 : pairEndpointPart 1 ⟨0, by decide⟩ 342 283 = 87267310135 :=
    (pairEndpoint_split 1 ⟨0, by decide⟩ 342 18 265).trans
      ((congrArg₂ (fun x y : ℤ => x+y) endpointPair1At342 totalAt360).trans (by decide))
  have totalAt324 : pairEndpointPart 1 ⟨0, by decide⟩ 324 301 = 99140394758 :=
    (pairEndpoint_split 1 ⟨0, by decide⟩ 324 18 283).trans
      ((congrArg₂ (fun x y : ℤ => x+y) endpointPair1At324 totalAt342).trans (by decide))
  have totalAt306 : pairEndpointPart 1 ⟨0, by decide⟩ 306 319 = 102511007642 :=
    (pairEndpoint_split 1 ⟨0, by decide⟩ 306 18 301).trans
      ((congrArg₂ (fun x y : ℤ => x+y) endpointPair1At306 totalAt324).trans (by decide))
  have totalAt288 : pairEndpointPart 1 ⟨0, by decide⟩ 288 337 = 111613621397 :=
    (pairEndpoint_split 1 ⟨0, by decide⟩ 288 18 319).trans
      ((congrArg₂ (fun x y : ℤ => x+y) endpointPair1At288 totalAt306).trans (by decide))
  have totalAt270 : pairEndpointPart 1 ⟨0, by decide⟩ 270 355 = 121856014664 :=
    (pairEndpoint_split 1 ⟨0, by decide⟩ 270 18 337).trans
      ((congrArg₂ (fun x y : ℤ => x+y) endpointPair1At270 totalAt288).trans (by decide))
  have totalAt252 : pairEndpointPart 1 ⟨0, by decide⟩ 252 373 = 126319047781 :=
    (pairEndpoint_split 1 ⟨0, by decide⟩ 252 18 355).trans
      ((congrArg₂ (fun x y : ℤ => x+y) endpointPair1At252 totalAt270).trans (by decide))
  have totalAt234 : pairEndpointPart 1 ⟨0, by decide⟩ 234 391 = 136669994602 :=
    (pairEndpoint_split 1 ⟨0, by decide⟩ 234 18 373).trans
      ((congrArg₂ (fun x y : ℤ => x+y) endpointPair1At234 totalAt252).trans (by decide))
  have totalAt216 : pairEndpointPart 1 ⟨0, by decide⟩ 216 409 = 146162938156 :=
    (pairEndpoint_split 1 ⟨0, by decide⟩ 216 18 391).trans
      ((congrArg₂ (fun x y : ℤ => x+y) endpointPair1At216 totalAt234).trans (by decide))
  have totalAt198 : pairEndpointPart 1 ⟨0, by decide⟩ 198 427 = 151401388333 :=
    (pairEndpoint_split 1 ⟨0, by decide⟩ 198 18 409).trans
      ((congrArg₂ (fun x y : ℤ => x+y) endpointPair1At198 totalAt216).trans (by decide))
  have totalAt180 : pairEndpointPart 1 ⟨0, by decide⟩ 180 445 = 162837959354 :=
    (pairEndpoint_split 1 ⟨0, by decide⟩ 180 18 427).trans
      ((congrArg₂ (fun x y : ℤ => x+y) endpointPair1At180 totalAt198).trans (by decide))
  have totalAt162 : pairEndpointPart 1 ⟨0, by decide⟩ 162 463 = 172101745099 :=
    (pairEndpoint_split 1 ⟨0, by decide⟩ 162 18 445).trans
      ((congrArg₂ (fun x y : ℤ => x+y) endpointPair1At162 totalAt180).trans (by decide))
  have totalAt144 : pairEndpointPart 1 ⟨0, by decide⟩ 144 481 = 177570988683 :=
    (pairEndpoint_split 1 ⟨0, by decide⟩ 144 18 463).trans
      ((congrArg₂ (fun x y : ℤ => x+y) endpointPair1At144 totalAt162).trans (by decide))
  have totalAt126 : pairEndpointPart 1 ⟨0, by decide⟩ 126 499 = 189174674779 :=
    (pairEndpoint_split 1 ⟨0, by decide⟩ 126 18 481).trans
      ((congrArg₂ (fun x y : ℤ => x+y) endpointPair1At126 totalAt144).trans (by decide))
  have totalAt108 : pairEndpointPart 1 ⟨0, by decide⟩ 108 517 = 199578269087 :=
    (pairEndpoint_split 1 ⟨0, by decide⟩ 108 18 499).trans
      ((congrArg₂ (fun x y : ℤ => x+y) endpointPair1At108 totalAt126).trans (by decide))
  have totalAt90 : pairEndpointPart 1 ⟨0, by decide⟩ 90 535 = 204944883413 :=
    (pairEndpoint_split 1 ⟨0, by decide⟩ 90 18 517).trans
      ((congrArg₂ (fun x y : ℤ => x+y) endpointPair1At90 totalAt108).trans (by decide))
  have totalAt72 : pairEndpointPart 1 ⟨0, by decide⟩ 72 553 = 216494951587 :=
    (pairEndpoint_split 1 ⟨0, by decide⟩ 72 18 535).trans
      ((congrArg₂ (fun x y : ℤ => x+y) endpointPair1At72 totalAt90).trans (by decide))
  have totalAt54 : pairEndpointPart 1 ⟨0, by decide⟩ 54 571 = 227409277465 :=
    (pairEndpoint_split 1 ⟨0, by decide⟩ 54 18 553).trans
      ((congrArg₂ (fun x y : ℤ => x+y) endpointPair1At54 totalAt72).trans (by decide))
  have totalAt36 : pairEndpointPart 1 ⟨0, by decide⟩ 36 589 = 228549964964 :=
    (pairEndpoint_split 1 ⟨0, by decide⟩ 36 18 571).trans
      ((congrArg₂ (fun x y : ℤ => x+y) endpointPair1At36 totalAt54).trans (by decide))
  have totalAt18 : pairEndpointPart 1 ⟨0, by decide⟩ 18 607 = 231161453754 :=
    (pairEndpoint_split 1 ⟨0, by decide⟩ 18 18 589).trans
      ((congrArg₂ (fun x y : ℤ => x+y) endpointPair1At18 totalAt36).trans (by decide))
  have totalAt0 : pairEndpointPart 1 ⟨0, by decide⟩ 0 625 = 235668434453 :=
    (pairEndpoint_split 1 ⟨0, by decide⟩ 0 18 607).trans
      ((congrArg₂ (fun x y : ℤ => x+y) endpointPair1At0 totalAt18).trans (by decide))
  exact (pairEndpoint_whole 1 ⟨0, by decide⟩).symm.trans totalAt0

private theorem checkedCost1 : signedEndpointCost 1 ⟨0, by decide⟩=8735493336995134 := by
  change (1073:ℤ)*((analyticMarkedFor packedPower 1:ℤ)-analyticPairWord 1 ⟨0, by decide⟩)=8735493336995134
  exact (congrArg₂ (fun mark : ℕ => fun refund : ℤ => (1073:ℤ)*((mark:ℤ)-refund))
    endpointMarkTotal1 endpointPairTotal1).trans (by decide)

private theorem endpointMarkTotal13 : analyticMarkedFor packedPower 13=8364420637314 := by
  have totalAt241 : markedEndpointPart 13 241 3 = 47438724420 :=
    endpointMark13At241
  have totalAt237 : markedEndpointPart 13 237 7 = 110656827094 :=
    certifiedMarkedConcat 13 237 4 3
      63218102674 47438724420 110656827094
      endpointMark13At237 totalAt241 (by decide)
  have totalAt233 : markedEndpointPart 13 233 11 = 173959603419 :=
    certifiedMarkedConcat 13 233 4 7
      63302776325 110656827094 173959603419
      endpointMark13At233 totalAt237 (by decide)
  have totalAt231 : markedEndpointPart 13 231 13 = 205667999234 :=
    certifiedMarkedConcat 13 231 2 11
      31708395815 173959603419 205667999234
      endpointMark13At231 totalAt233 (by decide)
  have totalAt229 : markedEndpointPart 13 229 15 = 237449758347 :=
    certifiedMarkedConcat 13 229 2 13
      31781759113 205667999234 237449758347
      endpointMark13At229 totalAt231 (by decide)
  have totalAt227 : markedEndpointPart 13 227 17 = 269367033734 :=
    certifiedMarkedConcat 13 227 2 15
      31917275387 237449758347 269367033734
      endpointMark13At227 totalAt229 (by decide)
  have totalAt225 : markedEndpointPart 13 225 19 = 301421206862 :=
    certifiedMarkedConcat 13 225 2 17
      32054173128 269367033734 301421206862
      endpointMark13At225 totalAt227 (by decide)
  have totalAt223 : markedEndpointPart 13 223 21 = 333590242433 :=
    certifiedMarkedConcat 13 223 2 19
      32169035571 301421206862 333590242433
      endpointMark13At223 totalAt225 (by decide)
  have totalAt221 : markedEndpointPart 13 221 23 = 365903425402 :=
    certifiedMarkedConcat 13 221 2 21
      32313182969 333590242433 365903425402
      endpointMark13At221 totalAt223 (by decide)
  have totalAt219 : markedEndpointPart 13 219 25 = 398476138158 :=
    certifiedMarkedConcat 13 219 2 23
      32572712756 365903425402 398476138158
      endpointMark13At219 totalAt221 (by decide)
  have totalAt217 : markedEndpointPart 13 217 27 = 431621211889 :=
    certifiedMarkedConcat 13 217 2 25
      33145073731 398476138158 431621211889
      endpointMark13At217 totalAt219 (by decide)
  have totalAt215 : markedEndpointPart 13 215 29 = 465581620360 :=
    certifiedMarkedConcat 13 215 2 27
      33960408471 431621211889 465581620360
      endpointMark13At215 totalAt217 (by decide)
  have totalAt213 : markedEndpointPart 13 213 31 = 500580023761 :=
    certifiedMarkedConcat 13 213 2 29
      34998403401 465581620360 500580023761
      endpointMark13At213 totalAt215 (by decide)
  have totalAt211 : markedEndpointPart 13 211 33 = 536735705164 :=
    certifiedMarkedConcat 13 211 2 31
      36155681403 500580023761 536735705164
      endpointMark13At211 totalAt213 (by decide)
  have totalAt209 : markedEndpointPart 13 209 35 = 574075745040 :=
    certifiedMarkedConcat 13 209 2 33
      37340039876 536735705164 574075745040
      endpointMark13At209 totalAt211 (by decide)
  have totalAt207 : markedEndpointPart 13 207 37 = 612606207869 :=
    certifiedMarkedConcat 13 207 2 35
      38530462829 574075745040 612606207869
      endpointMark13At207 totalAt209 (by decide)
  have totalAt205 : markedEndpointPart 13 205 39 = 652219742970 :=
    certifiedMarkedConcat 13 205 2 37
      39613535101 612606207869 652219742970
      endpointMark13At205 totalAt207 (by decide)
  have totalAt203 : markedEndpointPart 13 203 41 = 692886854786 :=
    certifiedMarkedConcat 13 203 2 39
      40667111816 652219742970 692886854786
      endpointMark13At203 totalAt205 (by decide)
  have totalAt201 : markedEndpointPart 13 201 43 = 734546269032 :=
    certifiedMarkedConcat 13 201 2 41
      41659414246 692886854786 734546269032
      endpointMark13At201 totalAt203 (by decide)
  have totalAt199 : markedEndpointPart 13 199 45 = 777167534641 :=
    certifiedMarkedConcat 13 199 2 43
      42621265609 734546269032 777167534641
      endpointMark13At199 totalAt201 (by decide)
  have totalAt197 : markedEndpointPart 13 197 47 = 820728641263 :=
    certifiedMarkedConcat 13 197 2 45
      43561106622 777167534641 820728641263
      endpointMark13At197 totalAt199 (by decide)
  have totalAt195 : markedEndpointPart 13 195 49 = 865313895103 :=
    certifiedMarkedConcat 13 195 2 47
      44585253840 820728641263 865313895103
      endpointMark13At195 totalAt197 (by decide)
  have totalAt193 : markedEndpointPart 13 193 51 = 910961824097 :=
    certifiedMarkedConcat 13 193 2 49
      45647928994 865313895103 910961824097
      endpointMark13At193 totalAt195 (by decide)
  have totalAt191 : markedEndpointPart 13 191 53 = 957677748896 :=
    certifiedMarkedConcat 13 191 2 51
      46715924799 910961824097 957677748896
      endpointMark13At191 totalAt193 (by decide)
  have totalAt189 : markedEndpointPart 13 189 55 = 1005289127965 :=
    certifiedMarkedConcat 13 189 2 53
      47611379069 957677748896 1005289127965
      endpointMark13At189 totalAt191 (by decide)
  have totalAt187 : markedEndpointPart 13 187 57 = 1053900987647 :=
    certifiedMarkedConcat 13 187 2 55
      48611859682 1005289127965 1053900987647
      endpointMark13At187 totalAt189 (by decide)
  have totalAt185 : markedEndpointPart 13 185 59 = 1103481660859 :=
    certifiedMarkedConcat 13 185 2 57
      49580673212 1053900987647 1103481660859
      endpointMark13At185 totalAt187 (by decide)
  have totalAt183 : markedEndpointPart 13 183 61 = 1154117980297 :=
    certifiedMarkedConcat 13 183 2 59
      50636319438 1103481660859 1154117980297
      endpointMark13At183 totalAt185 (by decide)
  have totalAt181 : markedEndpointPart 13 181 63 = 1205786922403 :=
    certifiedMarkedConcat 13 181 2 61
      51668942106 1154117980297 1205786922403
      endpointMark13At181 totalAt183 (by decide)
  have totalAt179 : markedEndpointPart 13 179 65 = 1258473427705 :=
    certifiedMarkedConcat 13 179 2 63
      52686505302 1205786922403 1258473427705
      endpointMark13At179 totalAt181 (by decide)
  have totalAt177 : markedEndpointPart 13 177 67 = 1312276874178 :=
    certifiedMarkedConcat 13 177 2 65
      53803446473 1258473427705 1312276874178
      endpointMark13At177 totalAt179 (by decide)
  have totalAt175 : markedEndpointPart 13 175 69 = 1367104228436 :=
    certifiedMarkedConcat 13 175 2 67
      54827354258 1312276874178 1367104228436
      endpointMark13At175 totalAt177 (by decide)
  have totalAt173 : markedEndpointPart 13 173 71 = 1423036919582 :=
    certifiedMarkedConcat 13 173 2 69
      55932691146 1367104228436 1423036919582
      endpointMark13At173 totalAt175 (by decide)
  have totalAt171 : markedEndpointPart 13 171 73 = 1480062179383 :=
    certifiedMarkedConcat 13 171 2 71
      57025259801 1423036919582 1480062179383
      endpointMark13At171 totalAt173 (by decide)
  have totalAt169 : markedEndpointPart 13 169 75 = 1538170421003 :=
    certifiedMarkedConcat 13 169 2 73
      58108241620 1480062179383 1538170421003
      endpointMark13At169 totalAt171 (by decide)
  have totalAt167 : markedEndpointPart 13 167 77 = 1597458257677 :=
    certifiedMarkedConcat 13 167 2 75
      59287836674 1538170421003 1597458257677
      endpointMark13At167 totalAt169 (by decide)
  have totalAt165 : markedEndpointPart 13 165 79 = 1657843611871 :=
    certifiedMarkedConcat 13 165 2 77
      60385354194 1597458257677 1657843611871
      endpointMark13At165 totalAt167 (by decide)
  have totalAt163 : markedEndpointPart 13 163 81 = 1719464449773 :=
    certifiedMarkedConcat 13 163 2 79
      61620837902 1657843611871 1719464449773
      endpointMark13At163 totalAt165 (by decide)
  have totalAt161 : markedEndpointPart 13 161 83 = 1782203544387 :=
    certifiedMarkedConcat 13 161 2 81
      62739094614 1719464449773 1782203544387
      endpointMark13At161 totalAt163 (by decide)
  have totalAt159 : markedEndpointPart 13 159 85 = 1846236892493 :=
    certifiedMarkedConcat 13 159 2 83
      64033348106 1782203544387 1846236892493
      endpointMark13At159 totalAt161 (by decide)
  have totalAt157 : markedEndpointPart 13 157 87 = 1911415025817 :=
    certifiedMarkedConcat 13 157 2 85
      65178133324 1846236892493 1911415025817
      endpointMark13At157 totalAt159 (by decide)
  have totalAt155 : markedEndpointPart 13 155 89 = 1977788732504 :=
    certifiedMarkedConcat 13 155 2 87
      66373706687 1911415025817 1977788732504
      endpointMark13At155 totalAt157 (by decide)
  have totalAt153 : markedEndpointPart 13 153 91 = 2045498092097 :=
    certifiedMarkedConcat 13 153 2 89
      67709359593 1977788732504 2045498092097
      endpointMark13At153 totalAt155 (by decide)
  have totalAt151 : markedEndpointPart 13 151 93 = 2114433845663 :=
    certifiedMarkedConcat 13 151 2 91
      68935753566 2045498092097 2114433845663
      endpointMark13At151 totalAt153 (by decide)
  have totalAt149 : markedEndpointPart 13 149 95 = 2184709697531 :=
    certifiedMarkedConcat 13 149 2 93
      70275851868 2114433845663 2184709697531
      endpointMark13At149 totalAt151 (by decide)
  have totalAt147 : markedEndpointPart 13 147 97 = 2256317103336 :=
    certifiedMarkedConcat 13 147 2 95
      71607405805 2184709697531 2256317103336
      endpointMark13At147 totalAt149 (by decide)
  have totalAt145 : markedEndpointPart 13 145 99 = 2329186882222 :=
    certifiedMarkedConcat 13 145 2 97
      72869778886 2256317103336 2329186882222
      endpointMark13At145 totalAt147 (by decide)
  have totalAt143 : markedEndpointPart 13 143 101 = 2403294569404 :=
    certifiedMarkedConcat 13 143 2 99
      74107687182 2329186882222 2403294569404
      endpointMark13At143 totalAt145 (by decide)
  have totalAt141 : markedEndpointPart 13 141 103 = 2478388756786 :=
    certifiedMarkedConcat 13 141 2 101
      75094187382 2403294569404 2478388756786
      endpointMark13At141 totalAt143 (by decide)
  have totalAt139 : markedEndpointPart 13 139 105 = 2554625654971 :=
    certifiedMarkedConcat 13 139 2 103
      76236898185 2478388756786 2554625654971
      endpointMark13At139 totalAt141 (by decide)
  have totalAt137 : markedEndpointPart 13 137 107 = 2631755654275 :=
    certifiedMarkedConcat 13 137 2 105
      77129999304 2554625654971 2631755654275
      endpointMark13At137 totalAt139 (by decide)
  have totalAt135 : markedEndpointPart 13 135 109 = 2710083707468 :=
    certifiedMarkedConcat 13 135 2 107
      78328053193 2631755654275 2710083707468
      endpointMark13At135 totalAt137 (by decide)
  have totalAt133 : markedEndpointPart 13 133 111 = 2789372194999 :=
    certifiedMarkedConcat 13 133 2 109
      79288487531 2710083707468 2789372194999
      endpointMark13At133 totalAt135 (by decide)
  have totalAt131 : markedEndpointPart 13 131 113 = 2869937097965 :=
    certifiedMarkedConcat 13 131 2 111
      80564902966 2789372194999 2869937097965
      endpointMark13At131 totalAt133 (by decide)
  have totalAt129 : markedEndpointPart 13 129 115 = 2951631571485 :=
    certifiedMarkedConcat 13 129 2 113
      81694473520 2869937097965 2951631571485
      endpointMark13At129 totalAt131 (by decide)
  have totalAt127 : markedEndpointPart 13 127 117 = 3034805446878 :=
    certifiedMarkedConcat 13 127 2 115
      83173875393 2951631571485 3034805446878
      endpointMark13At127 totalAt129 (by decide)
  have totalAt125 : markedEndpointPart 13 125 119 = 3119467359153 :=
    certifiedMarkedConcat 13 125 2 117
      84661912275 3034805446878 3119467359153
      endpointMark13At125 totalAt127 (by decide)
  have totalAt123 : markedEndpointPart 13 123 121 = 3205717756818 :=
    certifiedMarkedConcat 13 123 2 119
      86250397665 3119467359153 3205717756818
      endpointMark13At123 totalAt125 (by decide)
  have totalAt121 : markedEndpointPart 13 121 123 = 3293777418341 :=
    certifiedMarkedConcat 13 121 2 121
      88059661523 3205717756818 3293777418341
      endpointMark13At121 totalAt123 (by decide)
  have totalAt119 : markedEndpointPart 13 119 125 = 3383569735727 :=
    certifiedMarkedConcat 13 119 2 123
      89792317386 3293777418341 3383569735727
      endpointMark13At119 totalAt121 (by decide)
  have totalAt117 : markedEndpointPart 13 117 127 = 3475389490125 :=
    certifiedMarkedConcat 13 117 2 125
      91819754398 3383569735727 3475389490125
      endpointMark13At117 totalAt119 (by decide)
  have totalAt115 : markedEndpointPart 13 115 129 = 3569196145664 :=
    certifiedMarkedConcat 13 115 2 127
      93806655539 3475389490125 3569196145664
      endpointMark13At115 totalAt117 (by decide)
  have totalAt113 : markedEndpointPart 13 113 131 = 3665257619795 :=
    certifiedMarkedConcat 13 113 2 129
      96061474131 3569196145664 3665257619795
      endpointMark13At113 totalAt115 (by decide)
  have totalAt111 : markedEndpointPart 13 111 133 = 3763631504487 :=
    certifiedMarkedConcat 13 111 2 131
      98373884692 3665257619795 3763631504487
      endpointMark13At111 totalAt113 (by decide)
  have totalAt109 : markedEndpointPart 13 109 135 = 3864435190927 :=
    certifiedMarkedConcat 13 109 2 133
      100803686440 3763631504487 3864435190927
      endpointMark13At109 totalAt111 (by decide)
  have totalAt107 : markedEndpointPart 13 107 137 = 3967868354718 :=
    certifiedMarkedConcat 13 107 2 135
      103433163791 3864435190927 3967868354718
      endpointMark13At107 totalAt109 (by decide)
  have totalAt105 : markedEndpointPart 13 105 139 = 4073942377738 :=
    certifiedMarkedConcat 13 105 2 137
      106074023020 3967868354718 4073942377738
      endpointMark13At105 totalAt107 (by decide)
  have totalAt103 : markedEndpointPart 13 103 141 = 4182912647928 :=
    certifiedMarkedConcat 13 103 2 139
      108970270190 4073942377738 4182912647928
      endpointMark13At103 totalAt105 (by decide)
  have totalAt101 : markedEndpointPart 13 101 143 = 4294872886244 :=
    certifiedMarkedConcat 13 101 2 141
      111960238316 4182912647928 4294872886244
      endpointMark13At101 totalAt103 (by decide)
  have totalAt99 : markedEndpointPart 13 99 145 = 4409968731936 :=
    certifiedMarkedConcat 13 99 2 143
      115095845692 4294872886244 4409968731936
      endpointMark13At99 totalAt101 (by decide)
  have totalAt97 : markedEndpointPart 13 97 147 = 4528367304926 :=
    certifiedMarkedConcat 13 97 2 145
      118398572990 4409968731936 4528367304926
      endpointMark13At97 totalAt99 (by decide)
  have totalAt95 : markedEndpointPart 13 95 149 = 4650229400762 :=
    certifiedMarkedConcat 13 95 2 147
      121862095836 4528367304926 4650229400762
      endpointMark13At95 totalAt97 (by decide)
  have totalAt93 : markedEndpointPart 13 93 151 = 4775774977284 :=
    certifiedMarkedConcat 13 93 2 149
      125545576522 4650229400762 4775774977284
      endpointMark13At93 totalAt95 (by decide)
  have totalAt91 : markedEndpointPart 13 91 153 = 4905108599909 :=
    certifiedMarkedConcat 13 91 2 151
      129333622625 4775774977284 4905108599909
      endpointMark13At91 totalAt93 (by decide)
  have totalAt89 : markedEndpointPart 13 89 155 = 5038470568678 :=
    certifiedMarkedConcat 13 89 2 153
      133361968769 4905108599909 5038470568678
      endpointMark13At89 totalAt91 (by decide)
  have totalAt87 : markedEndpointPart 13 87 157 = 5176053741617 :=
    certifiedMarkedConcat 13 87 2 155
      137583172939 5038470568678 5176053741617
      endpointMark13At87 totalAt89 (by decide)
  have totalAt85 : markedEndpointPart 13 85 159 = 5318081920828 :=
    certifiedMarkedConcat 13 85 2 157
      142028179211 5176053741617 5318081920828
      endpointMark13At85 totalAt87 (by decide)
  have totalAt83 : markedEndpointPart 13 83 161 = 5464801869210 :=
    certifiedMarkedConcat 13 83 2 159
      146719948382 5318081920828 5464801869210
      endpointMark13At83 totalAt85 (by decide)
  have totalAt81 : markedEndpointPart 13 81 163 = 5616496954127 :=
    certifiedMarkedConcat 13 81 2 161
      151695084917 5464801869210 5616496954127
      endpointMark13At81 totalAt83 (by decide)
  have totalAt79 : markedEndpointPart 13 79 165 = 5773460322757 :=
    certifiedMarkedConcat 13 79 2 163
      156963368630 5616496954127 5773460322757
      endpointMark13At79 totalAt81 (by decide)
  have totalAt77 : markedEndpointPart 13 77 167 = 5936015860939 :=
    certifiedMarkedConcat 13 77 2 165
      162555538182 5773460322757 5936015860939
      endpointMark13At77 totalAt79 (by decide)
  have totalAt75 : markedEndpointPart 13 75 169 = 6104479298232 :=
    certifiedMarkedConcat 13 75 2 167
      168463437293 5936015860939 6104479298232
      endpointMark13At75 totalAt77 (by decide)
  have totalAt73 : markedEndpointPart 13 73 171 = 6279179696257 :=
    certifiedMarkedConcat 13 73 2 169
      174700398025 6104479298232 6279179696257
      endpointMark13At73 totalAt75 (by decide)
  have totalAt71 : markedEndpointPart 13 71 173 = 6460459170477 :=
    certifiedMarkedConcat 13 71 2 171
      181279474220 6279179696257 6460459170477
      endpointMark13At71 totalAt73 (by decide)
  have totalAt69 : markedEndpointPart 13 69 175 = 6648716414857 :=
    certifiedMarkedConcat 13 69 2 173
      188257244380 6460459170477 6648716414857
      endpointMark13At69 totalAt71 (by decide)
  have totalAt67 : markedEndpointPart 13 67 177 = 6844354402320 :=
    certifiedMarkedConcat 13 67 2 175
      195637987463 6648716414857 6844354402320
      endpointMark13At67 totalAt69 (by decide)
  have totalAt65 : markedEndpointPart 13 65 179 = 7047822771045 :=
    certifiedMarkedConcat 13 65 2 177
      203468368725 6844354402320 7047822771045
      endpointMark13At65 totalAt67 (by decide)
  have totalAt63 : markedEndpointPart 13 63 181 = 7259613193469 :=
    certifiedMarkedConcat 13 63 2 179
      211790422424 7047822771045 7259613193469
      endpointMark13At63 totalAt65 (by decide)
  have totalAt61 : markedEndpointPart 13 61 183 = 7480264876618 :=
    certifiedMarkedConcat 13 61 2 181
      220651683149 7259613193469 7480264876618
      endpointMark13At61 totalAt63 (by decide)
  have totalAt59 : markedEndpointPart 13 59 185 = 7710370942068 :=
    certifiedMarkedConcat 13 59 2 183
      230106065450 7480264876618 7710370942068
      endpointMark13At59 totalAt61 (by decide)
  have totalAt57 : markedEndpointPart 13 57 187 = 7950585885958 :=
    certifiedMarkedConcat 13 57 2 185
      240214943890 7710370942068 7950585885958
      endpointMark13At57 totalAt59 (by decide)
  have totalAt55 : markedEndpointPart 13 55 189 = 8201634388187 :=
    certifiedMarkedConcat 13 55 2 187
      251048502229 7950585885958 8201634388187
      endpointMark13At55 totalAt57 (by decide)
  have totalAt53 : markedEndpointPart 13 53 191 = 8364420637314 :=
    certifiedMarkedConcat 13 53 2 189
      162786249127 8201634388187 8364420637314
      endpointMark13At53 totalAt55 (by decide)
  exact (markedEndpoint_whole 13).symm.trans totalAt53

private theorem endpointPairTotal13 : analyticPairWord 1 ⟨6, by decide⟩=237483424996 := by
  have totalAt612 : pairEndpointPart 1 ⟨6, by decide⟩ 612 13 = 1445649711 :=
    endpointPair13At612
  have totalAt594 : pairEndpointPart 1 ⟨6, by decide⟩ 594 31 = 5565628530 :=
    (pairEndpoint_split 1 ⟨6, by decide⟩ 594 18 13).trans
      ((congrArg₂ (fun x y : ℤ => x+y) endpointPair13At594 totalAt612).trans (by decide))
  have totalAt576 : pairEndpointPart 1 ⟨6, by decide⟩ 576 49 = 9850238822 :=
    (pairEndpoint_split 1 ⟨6, by decide⟩ 576 18 31).trans
      ((congrArg₂ (fun x y : ℤ => x+y) endpointPair13At576 totalAt594).trans (by decide))
  have totalAt558 : pairEndpointPart 1 ⟨6, by decide⟩ 558 67 = 13515059998 :=
    (pairEndpoint_split 1 ⟨6, by decide⟩ 558 18 49).trans
      ((congrArg₂ (fun x y : ℤ => x+y) endpointPair13At558 totalAt576).trans (by decide))
  have totalAt540 : pairEndpointPart 1 ⟨6, by decide⟩ 540 85 = 20190461832 :=
    (pairEndpoint_split 1 ⟨6, by decide⟩ 540 18 67).trans
      ((congrArg₂ (fun x y : ℤ => x+y) endpointPair13At540 totalAt558).trans (by decide))
  have totalAt522 : pairEndpointPart 1 ⟨6, by decide⟩ 522 103 = 23096310810 :=
    (pairEndpoint_split 1 ⟨6, by decide⟩ 522 18 85).trans
      ((congrArg₂ (fun x y : ℤ => x+y) endpointPair13At522 totalAt540).trans (by decide))
  have totalAt504 : pairEndpointPart 1 ⟨6, by decide⟩ 504 121 = 30860230465 :=
    (pairEndpoint_split 1 ⟨6, by decide⟩ 504 18 103).trans
      ((congrArg₂ (fun x y : ℤ => x+y) endpointPair13At504 totalAt522).trans (by decide))
  have totalAt486 : pairEndpointPart 1 ⟨6, by decide⟩ 486 139 = 33921557299 :=
    (pairEndpoint_split 1 ⟨6, by decide⟩ 486 18 121).trans
      ((congrArg₂ (fun x y : ℤ => x+y) endpointPair13At486 totalAt504).trans (by decide))
  have totalAt468 : pairEndpointPart 1 ⟨6, by decide⟩ 468 157 = 41965143390 :=
    (pairEndpoint_split 1 ⟨6, by decide⟩ 468 18 139).trans
      ((congrArg₂ (fun x y : ℤ => x+y) endpointPair13At468 totalAt486).trans (by decide))
  have totalAt450 : pairEndpointPart 1 ⟨6, by decide⟩ 450 175 = 46215276197 :=
    (pairEndpoint_split 1 ⟨6, by decide⟩ 450 18 157).trans
      ((congrArg₂ (fun x y : ℤ => x+y) endpointPair13At450 totalAt468).trans (by decide))
  have totalAt432 : pairEndpointPart 1 ⟨6, by decide⟩ 432 193 = 53011592337 :=
    (pairEndpoint_split 1 ⟨6, by decide⟩ 432 18 175).trans
      ((congrArg₂ (fun x y : ℤ => x+y) endpointPair13At432 totalAt450).trans (by decide))
  have totalAt414 : pairEndpointPart 1 ⟨6, by decide⟩ 414 211 = 60755094814 :=
    (pairEndpoint_split 1 ⟨6, by decide⟩ 414 18 193).trans
      ((congrArg₂ (fun x y : ℤ => x+y) endpointPair13At414 totalAt432).trans (by decide))
  have totalAt396 : pairEndpointPart 1 ⟨6, by decide⟩ 396 229 = 65571231333 :=
    (pairEndpoint_split 1 ⟨6, by decide⟩ 396 18 211).trans
      ((congrArg₂ (fun x y : ℤ => x+y) endpointPair13At396 totalAt414).trans (by decide))
  have totalAt378 : pairEndpointPart 1 ⟨6, by decide⟩ 378 247 = 76497730037 :=
    (pairEndpoint_split 1 ⟨6, by decide⟩ 378 18 229).trans
      ((congrArg₂ (fun x y : ℤ => x+y) endpointPair13At378 totalAt396).trans (by decide))
  have totalAt360 : pairEndpointPart 1 ⟨6, by decide⟩ 360 265 = 80847481464 :=
    (pairEndpoint_split 1 ⟨6, by decide⟩ 360 18 247).trans
      ((congrArg₂ (fun x y : ℤ => x+y) endpointPair13At360 totalAt378).trans (by decide))
  have totalAt342 : pairEndpointPart 1 ⟨6, by decide⟩ 342 283 = 88020076916 :=
    (pairEndpoint_split 1 ⟨6, by decide⟩ 342 18 265).trans
      ((congrArg₂ (fun x y : ℤ => x+y) endpointPair13At342 totalAt360).trans (by decide))
  have totalAt324 : pairEndpointPart 1 ⟨6, by decide⟩ 324 301 = 99952903146 :=
    (pairEndpoint_split 1 ⟨6, by decide⟩ 324 18 283).trans
      ((congrArg₂ (fun x y : ℤ => x+y) endpointPair13At324 totalAt342).trans (by decide))
  have totalAt306 : pairEndpointPart 1 ⟨6, by decide⟩ 306 319 = 103366597023 :=
    (pairEndpoint_split 1 ⟨6, by decide⟩ 306 18 301).trans
      ((congrArg₂ (fun x y : ℤ => x+y) endpointPair13At306 totalAt324).trans (by decide))
  have totalAt288 : pairEndpointPart 1 ⟨6, by decide⟩ 288 337 = 112535834751 :=
    (pairEndpoint_split 1 ⟨6, by decide⟩ 288 18 319).trans
      ((congrArg₂ (fun x y : ℤ => x+y) endpointPair13At288 totalAt306).trans (by decide))
  have totalAt270 : pairEndpointPart 1 ⟨6, by decide⟩ 270 355 = 122837116449 :=
    (pairEndpoint_split 1 ⟨6, by decide⟩ 270 18 337).trans
      ((congrArg₂ (fun x y : ℤ => x+y) endpointPair13At270 totalAt288).trans (by decide))
  have totalAt252 : pairEndpointPart 1 ⟨6, by decide⟩ 252 373 = 127352665532 :=
    (pairEndpoint_split 1 ⟨6, by decide⟩ 252 18 355).trans
      ((congrArg₂ (fun x y : ℤ => x+y) endpointPair13At252 totalAt270).trans (by decide))
  have totalAt234 : pairEndpointPart 1 ⟨6, by decide⟩ 234 391 = 137769019837 :=
    (pairEndpoint_split 1 ⟨6, by decide⟩ 234 18 373).trans
      ((congrArg₂ (fun x y : ℤ => x+y) endpointPair13At234 totalAt252).trans (by decide))
  have totalAt216 : pairEndpointPart 1 ⟨6, by decide⟩ 216 409 = 147315181651 :=
    (pairEndpoint_split 1 ⟨6, by decide⟩ 216 18 391).trans
      ((congrArg₂ (fun x y : ℤ => x+y) endpointPair13At216 totalAt234).trans (by decide))
  have totalAt198 : pairEndpointPart 1 ⟨6, by decide⟩ 198 427 = 152607318187 :=
    (pairEndpoint_split 1 ⟨6, by decide⟩ 198 18 409).trans
      ((congrArg₂ (fun x y : ℤ => x+y) endpointPair13At198 totalAt216).trans (by decide))
  have totalAt180 : pairEndpointPart 1 ⟨6, by decide⟩ 180 445 = 164119457833 :=
    (pairEndpoint_split 1 ⟨6, by decide⟩ 180 18 427).trans
      ((congrArg₂ (fun x y : ℤ => x+y) endpointPair13At180 totalAt198).trans (by decide))
  have totalAt162 : pairEndpointPart 1 ⟨6, by decide⟩ 162 463 = 173441816132 :=
    (pairEndpoint_split 1 ⟨6, by decide⟩ 162 18 445).trans
      ((congrArg₂ (fun x y : ℤ => x+y) endpointPair13At162 totalAt180).trans (by decide))
  have totalAt144 : pairEndpointPart 1 ⟨6, by decide⟩ 144 481 = 178968847257 :=
    (pairEndpoint_split 1 ⟨6, by decide⟩ 144 18 463).trans
      ((congrArg₂ (fun x y : ℤ => x+y) endpointPair13At144 totalAt162).trans (by decide))
  have totalAt126 : pairEndpointPart 1 ⟨6, by decide⟩ 126 499 = 190643888159 :=
    (pairEndpoint_split 1 ⟨6, by decide⟩ 126 18 481).trans
      ((congrArg₂ (fun x y : ℤ => x+y) endpointPair13At126 totalAt144).trans (by decide))
  have totalAt108 : pairEndpointPart 1 ⟨6, by decide⟩ 108 517 = 201105471416 :=
    (pairEndpoint_split 1 ⟨6, by decide⟩ 108 18 499).trans
      ((congrArg₂ (fun x y : ℤ => x+y) endpointPair13At108 totalAt126).trans (by decide))
  have totalAt90 : pairEndpointPart 1 ⟨6, by decide⟩ 90 535 = 206528048720 :=
    (pairEndpoint_split 1 ⟨6, by decide⟩ 90 18 517).trans
      ((congrArg₂ (fun x y : ℤ => x+y) endpointPair13At90 totalAt108).trans (by decide))
  have totalAt72 : pairEndpointPart 1 ⟨6, by decide⟩ 72 553 = 218156519291 :=
    (pairEndpoint_split 1 ⟨6, by decide⟩ 72 18 535).trans
      ((congrArg₂ (fun x y : ℤ => x+y) endpointPair13At72 totalAt90).trans (by decide))
  have totalAt54 : pairEndpointPart 1 ⟨6, by decide⟩ 54 571 = 229133666070 :=
    (pairEndpoint_split 1 ⟨6, by decide⟩ 54 18 553).trans
      ((congrArg₂ (fun x y : ℤ => x+y) endpointPair13At54 totalAt72).trans (by decide))
  have totalAt36 : pairEndpointPart 1 ⟨6, by decide⟩ 36 589 = 230308290136 :=
    (pairEndpoint_split 1 ⟨6, by decide⟩ 36 18 571).trans
      ((congrArg₂ (fun x y : ℤ => x+y) endpointPair13At36 totalAt54).trans (by decide))
  have totalAt18 : pairEndpointPart 1 ⟨6, by decide⟩ 18 607 = 232948823952 :=
    (pairEndpoint_split 1 ⟨6, by decide⟩ 18 18 589).trans
      ((congrArg₂ (fun x y : ℤ => x+y) endpointPair13At18 totalAt36).trans (by decide))
  have totalAt0 : pairEndpointPart 1 ⟨6, by decide⟩ 0 625 = 237483424996 :=
    (pairEndpoint_split 1 ⟨6, by decide⟩ 0 18 607).trans
      ((congrArg₂ (fun x y : ℤ => x+y) endpointPair13At0 totalAt18).trans (by decide))
  exact (pairEndpoint_whole 1 ⟨6, by decide⟩).symm.trans totalAt0

private theorem checkedCost13 : signedEndpointCost 1 ⟨6, by decide⟩=8768965252091122 := by
  change (1079:ℤ)*((analyticMarkedFor packedPower 13:ℤ)-analyticPairWord 1 ⟨6, by decide⟩)=8768965252091122
  exact (congrArg₂ (fun mark : ℕ => fun refund : ℤ => (1079:ℤ)*((mark:ℤ)-refund))
    endpointMarkTotal13 endpointPairTotal13).trans (by decide)

theorem verified {n : ℕ} (lo : 2^2195 ≤ (n^2+2*n)^4) (hi : (n^2+2*n)^4 < 2^2209) : HoldsAt n :=
  of_four_signed_costs checkedCost0.le checkedCost12.le checkedCost1.le checkedCost13.le lo hi

def intervalStop : ℕ := 132405965561275475064450908829013340155964210267559676539889581485608010727158095441

set_option exponentiation.threshold 10000000 in
theorem holdsAt_interval {n : ℕ} (lo : 39364529078568512221934334587939312244689116234814871565244508760624827386950752797 ≤ n) (hi : n < intervalStop) : HoldsAt n := by
  have monotone {x y : ℕ} (h : x ≤ y) : (x^2+2*x)^4 ≤ (y^2+2*y)^4 :=
    Nat.pow_le_pow_left (Nat.add_le_add (Nat.pow_le_pow_left h 2) (Nat.mul_le_mul_left 2 h)) 4
  have first : 2^2195 ≤ ((39364529078568512221934334587939312244689116234814871565244508760624827386950752797:ℕ)^2+2*(39364529078568512221934334587939312244689116234814871565244508760624827386950752797:ℕ))^4 := by decide +kernel
  have last : ((132405965561275475064450908829013340155964210267559676539889581485608010727158095440:ℕ)^2+2*132405965561275475064450908829013340155964210267559676539889581485608010727158095440)^4 < 2^2209 := by decide +kernel
  have inside : n ≤ 132405965561275475064450908829013340155964210267559676539889581485608010727158095440 := Nat.le_of_lt_succ hi
  exact verified (first.trans (monotone lo)) ((monotone inside).trans_lt last)

#print axioms verified
#print axioms holdsAt_interval

end OppermannP2.AdaptiveD9CompactBand2195Through2209
