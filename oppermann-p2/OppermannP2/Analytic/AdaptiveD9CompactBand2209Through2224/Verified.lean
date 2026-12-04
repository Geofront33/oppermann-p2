import OppermannP2.Analytic.AdaptiveD9CompactBand2209Through2224.EndpointChunks.Mark53
import OppermannP2.Analytic.AdaptiveD9CompactBand2209Through2224.EndpointChunks.Mark61
import OppermannP2.Analytic.AdaptiveD9CompactBand2209Through2224.EndpointChunks.Mark69
import OppermannP2.Analytic.AdaptiveD9CompactBand2209Through2224.EndpointChunks.Mark77
import OppermannP2.Analytic.AdaptiveD9CompactBand2209Through2224.EndpointChunks.Mark85
import OppermannP2.Analytic.AdaptiveD9CompactBand2209Through2224.EndpointChunks.Mark93
import OppermannP2.Analytic.AdaptiveD9CompactBand2209Through2224.EndpointChunks.Mark101
import OppermannP2.Analytic.AdaptiveD9CompactBand2209Through2224.EndpointChunks.Mark109
import OppermannP2.Analytic.AdaptiveD9CompactBand2209Through2224.EndpointChunks.Mark117
import OppermannP2.Analytic.AdaptiveD9CompactBand2209Through2224.EndpointChunks.Mark125
import OppermannP2.Analytic.AdaptiveD9CompactBand2209Through2224.EndpointChunks.Mark133
import OppermannP2.Analytic.AdaptiveD9CompactBand2209Through2224.EndpointChunks.Mark141
import OppermannP2.Analytic.AdaptiveD9CompactBand2209Through2224.EndpointChunks.Mark149
import OppermannP2.Analytic.AdaptiveD9CompactBand2209Through2224.EndpointChunks.Mark157
import OppermannP2.Analytic.AdaptiveD9CompactBand2209Through2224.EndpointChunks.Mark165
import OppermannP2.Analytic.AdaptiveD9CompactBand2209Through2224.EndpointChunks.Mark173
import OppermannP2.Analytic.AdaptiveD9CompactBand2209Through2224.EndpointChunks.Mark181
import OppermannP2.Analytic.AdaptiveD9CompactBand2209Through2224.EndpointChunks.Mark189
import OppermannP2.Analytic.AdaptiveD9CompactBand2209Through2224.EndpointChunks.Mark197
import OppermannP2.Analytic.AdaptiveD9CompactBand2209Through2224.EndpointChunks.Mark205
import OppermannP2.Analytic.AdaptiveD9CompactBand2209Through2224.EndpointChunks.Mark213
import OppermannP2.Analytic.AdaptiveD9CompactBand2209Through2224.EndpointChunks.Mark221
import OppermannP2.Analytic.AdaptiveD9CompactBand2209Through2224.EndpointChunks.Mark229
import OppermannP2.Analytic.AdaptiveD9CompactBand2209Through2224.EndpointChunks.Mark241
import OppermannP2.Analytic.AdaptiveD9CompactBand2209Through2224.EndpointChunks.Pair0
import OppermannP2.Analytic.AdaptiveD9CompactBand2209Through2224.EndpointChunks.Pair72
import OppermannP2.Analytic.AdaptiveD9CompactBand2209Through2224.EndpointChunks.Pair144
import OppermannP2.Analytic.AdaptiveD9CompactBand2209Through2224.EndpointChunks.Pair216
import OppermannP2.Analytic.AdaptiveD9CompactBand2209Through2224.EndpointChunks.Pair288
import OppermannP2.Analytic.AdaptiveD9CompactBand2209Through2224.EndpointChunks.Pair360
import OppermannP2.Analytic.AdaptiveD9CompactBand2209Through2224.EndpointChunks.Pair432
import OppermannP2.Analytic.AdaptiveD9CompactBand2209Through2224.EndpointChunks.Pair504
import OppermannP2.Analytic.AdaptiveD9CompactBand2209Through2224.EndpointChunks.Pair576
import OppermannP2.Analytic.AdaptiveD9CompactBand2209Through2224.EndpointChunks.Pair648

/-! Generated integer endpoint certificate. -/

namespace OppermannP2.AdaptiveD9CompactBand2209Through2224

set_option Elab.async false
set_option maxHeartbeats 0
set_option maxRecDepth 60000

private theorem certifiedMarkedConcat (k : Fin 15)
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

private theorem endpointMarkTotal0 : analyticMarkedFor packedPower 0=8383679741521 := by
  have totalAt241 : markedEndpointPart 0 241 3 = 48981428117 :=
    endpointMark0At241
  have totalAt237 : markedEndpointPart 0 237 7 = 114531351492 :=
    certifiedMarkedConcat 0 237 4 3
      65549923375 48981428117 114531351492
      endpointMark0At237 totalAt241 (by decide)
  have totalAt233 : markedEndpointPart 0 233 11 = 179500055096 :=
    certifiedMarkedConcat 0 233 4 7
      64968703604 114531351492 179500055096
      endpointMark0At233 totalAt237 (by decide)
  have totalAt231 : markedEndpointPart 0 231 13 = 211976421979 :=
    certifiedMarkedConcat 0 231 2 11
      32476366883 179500055096 211976421979
      endpointMark0At231 totalAt233 (by decide)
  have totalAt229 : markedEndpointPart 0 229 15 = 244617541884 :=
    certifiedMarkedConcat 0 229 2 13
      32641119905 211976421979 244617541884
      endpointMark0At229 totalAt231 (by decide)
  have totalAt227 : markedEndpointPart 0 227 17 = 277389956771 :=
    certifiedMarkedConcat 0 227 2 15
      32772414887 244617541884 277389956771
      endpointMark0At227 totalAt229 (by decide)
  have totalAt225 : markedEndpointPart 0 225 19 = 310334375274 :=
    certifiedMarkedConcat 0 225 2 17
      32944418503 277389956771 310334375274
      endpointMark0At225 totalAt227 (by decide)
  have totalAt223 : markedEndpointPart 0 223 21 = 343211499045 :=
    certifiedMarkedConcat 0 223 2 19
      32877123771 310334375274 343211499045
      endpointMark0At223 totalAt225 (by decide)
  have totalAt221 : markedEndpointPart 0 221 23 = 376114776767 :=
    certifiedMarkedConcat 0 221 2 21
      32903277722 343211499045 376114776767
      endpointMark0At221 totalAt223 (by decide)
  have totalAt219 : markedEndpointPart 0 219 25 = 409029497787 :=
    certifiedMarkedConcat 0 219 2 23
      32914721020 376114776767 409029497787
      endpointMark0At219 totalAt221 (by decide)
  have totalAt217 : markedEndpointPart 0 217 27 = 442430603516 :=
    certifiedMarkedConcat 0 217 2 25
      33401105729 409029497787 442430603516
      endpointMark0At217 totalAt219 (by decide)
  have totalAt215 : markedEndpointPart 0 215 29 = 476695246499 :=
    certifiedMarkedConcat 0 215 2 27
      34264642983 442430603516 476695246499
      endpointMark0At215 totalAt217 (by decide)
  have totalAt213 : markedEndpointPart 0 213 31 = 512139357935 :=
    certifiedMarkedConcat 0 213 2 29
      35444111436 476695246499 512139357935
      endpointMark0At213 totalAt215 (by decide)
  have totalAt211 : markedEndpointPart 0 211 33 = 548691973483 :=
    certifiedMarkedConcat 0 211 2 31
      36552615548 512139357935 548691973483
      endpointMark0At211 totalAt213 (by decide)
  have totalAt209 : markedEndpointPart 0 209 35 = 586428140540 :=
    certifiedMarkedConcat 0 209 2 33
      37736167057 548691973483 586428140540
      endpointMark0At209 totalAt211 (by decide)
  have totalAt207 : markedEndpointPart 0 207 37 = 625328832160 :=
    certifiedMarkedConcat 0 207 2 35
      38900691620 586428140540 625328832160
      endpointMark0At207 totalAt209 (by decide)
  have totalAt205 : markedEndpointPart 0 205 39 = 665189224125 :=
    certifiedMarkedConcat 0 205 2 37
      39860391965 625328832160 665189224125
      endpointMark0At205 totalAt207 (by decide)
  have totalAt203 : markedEndpointPart 0 203 41 = 706298741480 :=
    certifiedMarkedConcat 0 203 2 39
      41109517355 665189224125 706298741480
      endpointMark0At203 totalAt205 (by decide)
  have totalAt201 : markedEndpointPart 0 201 43 = 748166021003 :=
    certifiedMarkedConcat 0 201 2 41
      41867279523 706298741480 748166021003
      endpointMark0At201 totalAt203 (by decide)
  have totalAt199 : markedEndpointPart 0 199 45 = 791054985534 :=
    certifiedMarkedConcat 0 199 2 43
      42888964531 748166021003 791054985534
      endpointMark0At199 totalAt201 (by decide)
  have totalAt197 : markedEndpointPart 0 197 47 = 834807938483 :=
    certifiedMarkedConcat 0 197 2 45
      43752952949 791054985534 834807938483
      endpointMark0At197 totalAt199 (by decide)
  have totalAt195 : markedEndpointPart 0 195 49 = 879588813641 :=
    certifiedMarkedConcat 0 195 2 47
      44780875158 834807938483 879588813641
      endpointMark0At195 totalAt197 (by decide)
  have totalAt193 : markedEndpointPart 0 193 51 = 925452094117 :=
    certifiedMarkedConcat 0 193 2 49
      45863280476 879588813641 925452094117
      endpointMark0At193 totalAt195 (by decide)
  have totalAt191 : markedEndpointPart 0 191 53 = 972416129452 :=
    certifiedMarkedConcat 0 191 2 51
      46964035335 925452094117 972416129452
      endpointMark0At191 totalAt193 (by decide)
  have totalAt189 : markedEndpointPart 0 189 55 = 1020132967803 :=
    certifiedMarkedConcat 0 189 2 53
      47716838351 972416129452 1020132967803
      endpointMark0At189 totalAt191 (by decide)
  have totalAt187 : markedEndpointPart 0 187 57 = 1068812481983 :=
    certifiedMarkedConcat 0 187 2 55
      48679514180 1020132967803 1068812481983
      endpointMark0At187 totalAt189 (by decide)
  have totalAt185 : markedEndpointPart 0 185 59 = 1118537024284 :=
    certifiedMarkedConcat 0 185 2 57
      49724542301 1068812481983 1118537024284
      endpointMark0At185 totalAt187 (by decide)
  have totalAt183 : markedEndpointPart 0 183 61 = 1169300742058 :=
    certifiedMarkedConcat 0 183 2 59
      50763717774 1118537024284 1169300742058
      endpointMark0At183 totalAt185 (by decide)
  have totalAt181 : markedEndpointPart 0 181 63 = 1221071660708 :=
    certifiedMarkedConcat 0 181 2 61
      51770918650 1169300742058 1221071660708
      endpointMark0At181 totalAt183 (by decide)
  have totalAt179 : markedEndpointPart 0 179 65 = 1273944325091 :=
    certifiedMarkedConcat 0 179 2 63
      52872664383 1221071660708 1273944325091
      endpointMark0At179 totalAt181 (by decide)
  have totalAt177 : markedEndpointPart 0 177 67 = 1327809727132 :=
    certifiedMarkedConcat 0 177 2 65
      53865402041 1273944325091 1327809727132
      endpointMark0At177 totalAt179 (by decide)
  have totalAt175 : markedEndpointPart 0 175 69 = 1382777077841 :=
    certifiedMarkedConcat 0 175 2 67
      54967350709 1327809727132 1382777077841
      endpointMark0At175 totalAt177 (by decide)
  have totalAt173 : markedEndpointPart 0 173 71 = 1438842656679 :=
    certifiedMarkedConcat 0 173 2 69
      56065578838 1382777077841 1438842656679
      endpointMark0At173 totalAt175 (by decide)
  have totalAt171 : markedEndpointPart 0 171 73 = 1495964016438 :=
    certifiedMarkedConcat 0 171 2 71
      57121359759 1438842656679 1495964016438
      endpointMark0At171 totalAt173 (by decide)
  have totalAt169 : markedEndpointPart 0 169 75 = 1554266476624 :=
    certifiedMarkedConcat 0 169 2 73
      58302460186 1495964016438 1554266476624
      endpointMark0At169 totalAt171 (by decide)
  have totalAt167 : markedEndpointPart 0 167 77 = 1613608536987 :=
    certifiedMarkedConcat 0 167 2 75
      59342060363 1554266476624 1613608536987
      endpointMark0At167 totalAt169 (by decide)
  have totalAt165 : markedEndpointPart 0 165 79 = 1674138390777 :=
    certifiedMarkedConcat 0 165 2 77
      60529853790 1613608536987 1674138390777
      endpointMark0At165 totalAt167 (by decide)
  have totalAt163 : markedEndpointPart 0 163 81 = 1735774670979 :=
    certifiedMarkedConcat 0 163 2 79
      61636280202 1674138390777 1735774670979
      endpointMark0At163 totalAt165 (by decide)
  have totalAt161 : markedEndpointPart 0 161 83 = 1798611102392 :=
    certifiedMarkedConcat 0 161 2 81
      62836431413 1735774670979 1798611102392
      endpointMark0At161 totalAt163 (by decide)
  have totalAt159 : markedEndpointPart 0 159 85 = 1862622895908 :=
    certifiedMarkedConcat 0 159 2 83
      64011793516 1798611102392 1862622895908
      endpointMark0At159 totalAt161 (by decide)
  have totalAt157 : markedEndpointPart 0 157 87 = 1927853427525 :=
    certifiedMarkedConcat 0 157 2 85
      65230531617 1862622895908 1927853427525
      endpointMark0At157 totalAt159 (by decide)
  have totalAt155 : markedEndpointPart 0 155 89 = 1994373420279 :=
    certifiedMarkedConcat 0 155 2 87
      66519992754 1927853427525 1994373420279
      endpointMark0At155 totalAt157 (by decide)
  have totalAt153 : markedEndpointPart 0 153 91 = 2062093580441 :=
    certifiedMarkedConcat 0 153 2 89
      67720160162 1994373420279 2062093580441
      endpointMark0At153 totalAt155 (by decide)
  have totalAt151 : markedEndpointPart 0 151 93 = 2131125402962 :=
    certifiedMarkedConcat 0 151 2 91
      69031822521 2062093580441 2131125402962
      endpointMark0At151 totalAt153 (by decide)
  have totalAt149 : markedEndpointPart 0 149 95 = 2201479224396 :=
    certifiedMarkedConcat 0 149 2 93
      70353821434 2131125402962 2201479224396
      endpointMark0At149 totalAt151 (by decide)
  have totalAt147 : markedEndpointPart 0 147 97 = 2273134860900 :=
    certifiedMarkedConcat 0 147 2 95
      71655636504 2201479224396 2273134860900
      endpointMark0At147 totalAt149 (by decide)
  have totalAt145 : markedEndpointPart 0 145 99 = 2346068996225 :=
    certifiedMarkedConcat 0 145 2 97
      72934135325 2273134860900 2346068996225
      endpointMark0At145 totalAt147 (by decide)
  have totalAt143 : markedEndpointPart 0 143 101 = 2420079613969 :=
    certifiedMarkedConcat 0 143 2 99
      74010617744 2346068996225 2420079613969
      endpointMark0At143 totalAt145 (by decide)
  have totalAt141 : markedEndpointPart 0 141 103 = 2495077245351 :=
    certifiedMarkedConcat 0 141 2 101
      74997631382 2420079613969 2495077245351
      endpointMark0At141 totalAt143 (by decide)
  have totalAt139 : markedEndpointPart 0 139 105 = 2571164909534 :=
    certifiedMarkedConcat 0 139 2 103
      76087664183 2495077245351 2571164909534
      endpointMark0At139 totalAt141 (by decide)
  have totalAt137 : markedEndpointPart 0 137 107 = 2648196006519 :=
    certifiedMarkedConcat 0 137 2 105
      77031096985 2571164909534 2648196006519
      endpointMark0At137 totalAt139 (by decide)
  have totalAt135 : markedEndpointPart 0 135 109 = 2726374706050 :=
    certifiedMarkedConcat 0 135 2 107
      78178699531 2648196006519 2726374706050
      endpointMark0At135 totalAt137 (by decide)
  have totalAt133 : markedEndpointPart 0 133 111 = 2805563288892 :=
    certifiedMarkedConcat 0 133 2 109
      79188582842 2726374706050 2805563288892
      endpointMark0At133 totalAt135 (by decide)
  have totalAt131 : markedEndpointPart 0 131 113 = 2885988734766 :=
    certifiedMarkedConcat 0 131 2 111
      80425445874 2805563288892 2885988734766
      endpointMark0At131 totalAt133 (by decide)
  have totalAt129 : markedEndpointPart 0 129 115 = 2967616698540 :=
    certifiedMarkedConcat 0 129 2 113
      81627963774 2885988734766 2967616698540
      endpointMark0At129 totalAt131 (by decide)
  have totalAt127 : markedEndpointPart 0 127 117 = 3050693905869 :=
    certifiedMarkedConcat 0 127 2 115
      83077207329 2967616698540 3050693905869
      endpointMark0At127 totalAt129 (by decide)
  have totalAt125 : markedEndpointPart 0 125 119 = 3135280236262 :=
    certifiedMarkedConcat 0 125 2 117
      84586330393 3050693905869 3135280236262
      endpointMark0At125 totalAt127 (by decide)
  have totalAt123 : markedEndpointPart 0 123 121 = 3221471030041 :=
    certifiedMarkedConcat 0 123 2 119
      86190793779 3135280236262 3221471030041
      endpointMark0At123 totalAt125 (by decide)
  have totalAt121 : markedEndpointPart 0 121 123 = 3309451483406 :=
    certifiedMarkedConcat 0 121 2 121
      87980453365 3221471030041 3309451483406
      endpointMark0At121 totalAt123 (by decide)
  have totalAt119 : markedEndpointPart 0 119 125 = 3399216330411 :=
    certifiedMarkedConcat 0 119 2 123
      89764847005 3309451483406 3399216330411
      endpointMark0At119 totalAt121 (by decide)
  have totalAt117 : markedEndpointPart 0 117 127 = 3490989098341 :=
    certifiedMarkedConcat 0 117 2 125
      91772767930 3399216330411 3490989098341
      endpointMark0At117 totalAt119 (by decide)
  have totalAt115 : markedEndpointPart 0 115 129 = 3584795938269 :=
    certifiedMarkedConcat 0 115 2 127
      93806839928 3490989098341 3584795938269
      endpointMark0At115 totalAt117 (by decide)
  have totalAt113 : markedEndpointPart 0 113 131 = 3680838108060 :=
    certifiedMarkedConcat 0 113 2 129
      96042169791 3584795938269 3680838108060
      endpointMark0At113 totalAt115 (by decide)
  have totalAt111 : markedEndpointPart 0 111 133 = 3779205930534 :=
    certifiedMarkedConcat 0 111 2 131
      98367822474 3680838108060 3779205930534
      endpointMark0At111 totalAt113 (by decide)
  have totalAt109 : markedEndpointPart 0 109 135 = 3880014212388 :=
    certifiedMarkedConcat 0 109 2 133
      100808281854 3779205930534 3880014212388
      endpointMark0At109 totalAt111 (by decide)
  have totalAt107 : markedEndpointPart 0 107 137 = 3983438498105 :=
    certifiedMarkedConcat 0 107 2 135
      103424285717 3880014212388 3983438498105
      endpointMark0At107 totalAt109 (by decide)
  have totalAt105 : markedEndpointPart 0 105 139 = 4089537794834 :=
    certifiedMarkedConcat 0 105 2 137
      106099296729 3983438498105 4089537794834
      endpointMark0At105 totalAt107 (by decide)
  have totalAt103 : markedEndpointPart 0 103 141 = 4198519896320 :=
    certifiedMarkedConcat 0 103 2 139
      108982101486 4089537794834 4198519896320
      endpointMark0At103 totalAt105 (by decide)
  have totalAt101 : markedEndpointPart 0 101 143 = 4310502098703 :=
    certifiedMarkedConcat 0 101 2 141
      111982202383 4198519896320 4310502098703
      endpointMark0At101 totalAt103 (by decide)
  have totalAt99 : markedEndpointPart 0 99 145 = 4425627795226 :=
    certifiedMarkedConcat 0 99 2 143
      115125696523 4310502098703 4425627795226
      endpointMark0At99 totalAt101 (by decide)
  have totalAt97 : markedEndpointPart 0 97 147 = 4544065120315 :=
    certifiedMarkedConcat 0 97 2 145
      118437325089 4425627795226 4544065120315
      endpointMark0At97 totalAt99 (by decide)
  have totalAt95 : markedEndpointPart 0 95 149 = 4665972771905 :=
    certifiedMarkedConcat 0 95 2 147
      121907651590 4544065120315 4665972771905
      endpointMark0At95 totalAt97 (by decide)
  have totalAt93 : markedEndpointPart 0 93 151 = 4791654744705 :=
    certifiedMarkedConcat 0 93 2 149
      125681972800 4665972771905 4791654744705
      endpointMark0At93 totalAt95 (by decide)
  have totalAt91 : markedEndpointPart 0 91 153 = 4921128327610 :=
    certifiedMarkedConcat 0 91 2 151
      129473582905 4791654744705 4921128327610
      endpointMark0At91 totalAt93 (by decide)
  have totalAt89 : markedEndpointPart 0 89 155 = 5054633702734 :=
    certifiedMarkedConcat 0 89 2 153
      133505375124 4921128327610 5054633702734
      endpointMark0At89 totalAt91 (by decide)
  have totalAt87 : markedEndpointPart 0 87 157 = 5192389229706 :=
    certifiedMarkedConcat 0 87 2 155
      137755526972 5054633702734 5192389229706
      endpointMark0At87 totalAt89 (by decide)
  have totalAt85 : markedEndpointPart 0 85 159 = 5334567945909 :=
    certifiedMarkedConcat 0 85 2 157
      142178716203 5192389229706 5334567945909
      endpointMark0At85 totalAt87 (by decide)
  have totalAt83 : markedEndpointPart 0 83 161 = 5481473083471 :=
    certifiedMarkedConcat 0 83 2 159
      146905137562 5334567945909 5481473083471
      endpointMark0At83 totalAt85 (by decide)
  have totalAt81 : markedEndpointPart 0 81 163 = 5633304129167 :=
    certifiedMarkedConcat 0 81 2 161
      151831045696 5481473083471 5633304129167
      endpointMark0At81 totalAt83 (by decide)
  have totalAt79 : markedEndpointPart 0 79 165 = 5790478241590 :=
    certifiedMarkedConcat 0 79 2 163
      157174112423 5633304129167 5790478241590
      endpointMark0At79 totalAt81 (by decide)
  have totalAt77 : markedEndpointPart 0 77 167 = 5953218927537 :=
    certifiedMarkedConcat 0 77 2 165
      162740685947 5790478241590 5953218927537
      endpointMark0At77 totalAt79 (by decide)
  have totalAt75 : markedEndpointPart 0 75 169 = 6121858443771 :=
    certifiedMarkedConcat 0 75 2 167
      168639516234 5953218927537 6121858443771
      endpointMark0At75 totalAt77 (by decide)
  have totalAt73 : markedEndpointPart 0 73 171 = 6296732315727 :=
    certifiedMarkedConcat 0 73 2 169
      174873871956 6121858443771 6296732315727
      endpointMark0At73 totalAt75 (by decide)
  have totalAt71 : markedEndpointPart 0 71 173 = 6478194650110 :=
    certifiedMarkedConcat 0 71 2 171
      181462334383 6296732315727 6478194650110
      endpointMark0At71 totalAt73 (by decide)
  have totalAt69 : markedEndpointPart 0 69 175 = 6666626080027 :=
    certifiedMarkedConcat 0 69 2 173
      188431429917 6478194650110 6666626080027
      endpointMark0At69 totalAt71 (by decide)
  have totalAt67 : markedEndpointPart 0 67 177 = 6862439351933 :=
    certifiedMarkedConcat 0 67 2 175
      195813271906 6666626080027 6862439351933
      endpointMark0At67 totalAt69 (by decide)
  have totalAt65 : markedEndpointPart 0 65 179 = 7066084184845 :=
    certifiedMarkedConcat 0 65 2 177
      203644832912 6862439351933 7066084184845
      endpointMark0At65 totalAt67 (by decide)
  have totalAt63 : markedEndpointPart 0 63 181 = 7278052253386 :=
    certifiedMarkedConcat 0 63 2 179
      211968068541 7066084184845 7278052253386
      endpointMark0At63 totalAt65 (by decide)
  have totalAt61 : markedEndpointPart 0 61 183 = 7498882739286 :=
    certifiedMarkedConcat 0 61 2 181
      220830485900 7278052253386 7498882739286
      endpointMark0At61 totalAt63 (by decide)
  have totalAt59 : markedEndpointPart 0 59 185 = 7729168722387 :=
    certifiedMarkedConcat 0 59 2 183
      230285983101 7498882739286 7729168722387
      endpointMark0At59 totalAt61 (by decide)
  have totalAt57 : markedEndpointPart 0 57 187 = 7969564653733 :=
    certifiedMarkedConcat 0 57 2 185
      240395931346 7729168722387 7969564653733
      endpointMark0At57 totalAt59 (by decide)
  have totalAt55 : markedEndpointPart 0 55 189 = 8220795162907 :=
    certifiedMarkedConcat 0 55 2 187
      251230509174 7969564653733 8220795162907
      endpointMark0At55 totalAt57 (by decide)
  have totalAt53 : markedEndpointPart 0 53 191 = 8383679741521 :=
    certifiedMarkedConcat 0 53 2 189
      162884578614 8220795162907 8383679741521
      endpointMark0At53 totalAt55 (by decide)
  exact (markedEndpoint_whole 0).symm.trans totalAt53

private theorem endpointPairTotal0 : analyticPairWord 0 ⟨0, by decide⟩=241093986242 := by
  have totalAt684 : pairEndpointPart 0 ⟨0, by decide⟩ 684 8 = 257324129 :=
    endpointPair0At684
  have totalAt666 : pairEndpointPart 0 ⟨0, by decide⟩ 666 26 = 4102863677 :=
    (pairEndpoint_split 0 ⟨0, by decide⟩ 666 18 8).trans
      ((congrArg₂ (fun x y : ℤ => x+y) endpointPair0At666 totalAt684).trans (by decide))
  have totalAt648 : pairEndpointPart 0 ⟨0, by decide⟩ 648 44 = 6861169039 :=
    (pairEndpoint_split 0 ⟨0, by decide⟩ 648 18 26).trans
      ((congrArg₂ (fun x y : ℤ => x+y) endpointPair0At648 totalAt666).trans (by decide))
  have totalAt630 : pairEndpointPart 0 ⟨0, by decide⟩ 630 62 = 12087657902 :=
    (pairEndpoint_split 0 ⟨0, by decide⟩ 630 18 44).trans
      ((congrArg₂ (fun x y : ℤ => x+y) endpointPair0At630 totalAt648).trans (by decide))
  have totalAt612 : pairEndpointPart 0 ⟨0, by decide⟩ 612 80 = 14960372471 :=
    (pairEndpoint_split 0 ⟨0, by decide⟩ 612 18 62).trans
      ((congrArg₂ (fun x y : ℤ => x+y) endpointPair0At612 totalAt630).trans (by decide))
  have totalAt594 : pairEndpointPart 0 ⟨0, by decide⟩ 594 98 = 20553274734 :=
    (pairEndpoint_split 0 ⟨0, by decide⟩ 594 18 80).trans
      ((congrArg₂ (fun x y : ℤ => x+y) endpointPair0At594 totalAt612).trans (by decide))
  have totalAt576 : pairEndpointPart 0 ⟨0, by decide⟩ 576 116 = 24227609856 :=
    (pairEndpoint_split 0 ⟨0, by decide⟩ 576 18 98).trans
      ((congrArg₂ (fun x y : ℤ => x+y) endpointPair0At576 totalAt594).trans (by decide))
  have totalAt558 : pairEndpointPart 0 ⟨0, by decide⟩ 558 134 = 29151830221 :=
    (pairEndpoint_split 0 ⟨0, by decide⟩ 558 18 116).trans
      ((congrArg₂ (fun x y : ℤ => x+y) endpointPair0At558 totalAt576).trans (by decide))
  have totalAt540 : pairEndpointPart 0 ⟨0, by decide⟩ 540 152 = 35588773419 :=
    (pairEndpoint_split 0 ⟨0, by decide⟩ 540 18 134).trans
      ((congrArg₂ (fun x y : ℤ => x+y) endpointPair0At540 totalAt558).trans (by decide))
  have totalAt522 : pairEndpointPart 0 ⟨0, by decide⟩ 522 170 = 38945311513 :=
    (pairEndpoint_split 0 ⟨0, by decide⟩ 522 18 152).trans
      ((congrArg₂ (fun x y : ℤ => x+y) endpointPair0At522 totalAt540).trans (by decide))
  have totalAt504 : pairEndpointPart 0 ⟨0, by decide⟩ 504 188 = 47680399830 :=
    (pairEndpoint_split 0 ⟨0, by decide⟩ 504 18 170).trans
      ((congrArg₂ (fun x y : ℤ => x+y) endpointPair0At504 totalAt522).trans (by decide))
  have totalAt486 : pairEndpointPart 0 ⟨0, by decide⟩ 486 206 = 50723660358 :=
    (pairEndpoint_split 0 ⟨0, by decide⟩ 486 18 188).trans
      ((congrArg₂ (fun x y : ℤ => x+y) endpointPair0At486 totalAt504).trans (by decide))
  have totalAt468 : pairEndpointPart 0 ⟨0, by decide⟩ 468 224 = 56576860364 :=
    (pairEndpoint_split 0 ⟨0, by decide⟩ 468 18 206).trans
      ((congrArg₂ (fun x y : ℤ => x+y) endpointPair0At468 totalAt486).trans (by decide))
  have totalAt450 : pairEndpointPart 0 ⟨0, by decide⟩ 450 242 = 66544941098 :=
    (pairEndpoint_split 0 ⟨0, by decide⟩ 450 18 224).trans
      ((congrArg₂ (fun x y : ℤ => x+y) endpointPair0At450 totalAt468).trans (by decide))
  have totalAt432 : pairEndpointPart 0 ⟨0, by decide⟩ 432 260 = 68918803214 :=
    (pairEndpoint_split 0 ⟨0, by decide⟩ 432 18 242).trans
      ((congrArg₂ (fun x y : ℤ => x+y) endpointPair0At432 totalAt450).trans (by decide))
  have totalAt414 : pairEndpointPart 0 ⟨0, by decide⟩ 414 278 = 76408313166 :=
    (pairEndpoint_split 0 ⟨0, by decide⟩ 414 18 260).trans
      ((congrArg₂ (fun x y : ℤ => x+y) endpointPair0At414 totalAt432).trans (by decide))
  have totalAt396 : pairEndpointPart 0 ⟨0, by decide⟩ 396 296 = 85577339069 :=
    (pairEndpoint_split 0 ⟨0, by decide⟩ 396 18 278).trans
      ((congrArg₂ (fun x y : ℤ => x+y) endpointPair0At396 totalAt414).trans (by decide))
  have totalAt378 : pairEndpointPart 0 ⟨0, by decide⟩ 378 314 = 88609298785 :=
    (pairEndpoint_split 0 ⟨0, by decide⟩ 378 18 296).trans
      ((congrArg₂ (fun x y : ℤ => x+y) endpointPair0At378 totalAt396).trans (by decide))
  have totalAt360 : pairEndpointPart 0 ⟨0, by decide⟩ 360 332 = 97038298846 :=
    (pairEndpoint_split 0 ⟨0, by decide⟩ 360 18 314).trans
      ((congrArg₂ (fun x y : ℤ => x+y) endpointPair0At360 totalAt378).trans (by decide))
  have totalAt342 : pairEndpointPart 0 ⟨0, by decide⟩ 342 350 = 106197373410 :=
    (pairEndpoint_split 0 ⟨0, by decide⟩ 342 18 332).trans
      ((congrArg₂ (fun x y : ℤ => x+y) endpointPair0At342 totalAt360).trans (by decide))
  have totalAt324 : pairEndpointPart 0 ⟨0, by decide⟩ 324 368 = 109686589985 :=
    (pairEndpoint_split 0 ⟨0, by decide⟩ 324 18 350).trans
      ((congrArg₂ (fun x y : ℤ => x+y) endpointPair0At324 totalAt342).trans (by decide))
  have totalAt306 : pairEndpointPart 0 ⟨0, by decide⟩ 306 386 = 118558771968 :=
    (pairEndpoint_split 0 ⟨0, by decide⟩ 306 18 368).trans
      ((congrArg₂ (fun x y : ℤ => x+y) endpointPair0At306 totalAt324).trans (by decide))
  have totalAt288 : pairEndpointPart 0 ⟨0, by decide⟩ 288 404 = 128132763216 :=
    (pairEndpoint_split 0 ⟨0, by decide⟩ 288 18 386).trans
      ((congrArg₂ (fun x y : ℤ => x+y) endpointPair0At288 totalAt306).trans (by decide))
  have totalAt270 : pairEndpointPart 0 ⟨0, by decide⟩ 270 422 = 131497555841 :=
    (pairEndpoint_split 0 ⟨0, by decide⟩ 270 18 404).trans
      ((congrArg₂ (fun x y : ℤ => x+y) endpointPair0At270 totalAt288).trans (by decide))
  have totalAt252 : pairEndpointPart 0 ⟨0, by decide⟩ 252 440 = 140335051079 :=
    (pairEndpoint_split 0 ⟨0, by decide⟩ 252 18 422).trans
      ((congrArg₂ (fun x y : ℤ => x+y) endpointPair0At252 totalAt270).trans (by decide))
  have totalAt234 : pairEndpointPart 0 ⟨0, by decide⟩ 234 458 = 151748311985 :=
    (pairEndpoint_split 0 ⟨0, by decide⟩ 234 18 440).trans
      ((congrArg₂ (fun x y : ℤ => x+y) endpointPair0At234 totalAt252).trans (by decide))
  have totalAt216 : pairEndpointPart 0 ⟨0, by decide⟩ 216 476 = 154796157088 :=
    (pairEndpoint_split 0 ⟨0, by decide⟩ 216 18 458).trans
      ((congrArg₂ (fun x y : ℤ => x+y) endpointPair0At216 totalAt234).trans (by decide))
  have totalAt198 : pairEndpointPart 0 ⟨0, by decide⟩ 198 494 = 163102951921 :=
    (pairEndpoint_split 0 ⟨0, by decide⟩ 198 18 476).trans
      ((congrArg₂ (fun x y : ℤ => x+y) endpointPair0At198 totalAt216).trans (by decide))
  have totalAt180 : pairEndpointPart 0 ⟨0, by decide⟩ 180 512 = 177005460089 :=
    (pairEndpoint_split 0 ⟨0, by decide⟩ 180 18 494).trans
      ((congrArg₂ (fun x y : ℤ => x+y) endpointPair0At180 totalAt198).trans (by decide))
  have totalAt162 : pairEndpointPart 0 ⟨0, by decide⟩ 162 530 = 179068702359 :=
    (pairEndpoint_split 0 ⟨0, by decide⟩ 162 18 512).trans
      ((congrArg₂ (fun x y : ℤ => x+y) endpointPair0At162 totalAt180).trans (by decide))
  have totalAt144 : pairEndpointPart 0 ⟨0, by decide⟩ 144 548 = 186405483860 :=
    (pairEndpoint_split 0 ⟨0, by decide⟩ 144 18 530).trans
      ((congrArg₂ (fun x y : ℤ => x+y) endpointPair0At144 totalAt162).trans (by decide))
  have totalAt126 : pairEndpointPart 0 ⟨0, by decide⟩ 126 566 = 200136420054 :=
    (pairEndpoint_split 0 ⟨0, by decide⟩ 126 18 548).trans
      ((congrArg₂ (fun x y : ℤ => x+y) endpointPair0At126 totalAt144).trans (by decide))
  have totalAt108 : pairEndpointPart 0 ⟨0, by decide⟩ 108 584 = 205337004965 :=
    (pairEndpoint_split 0 ⟨0, by decide⟩ 108 18 566).trans
      ((congrArg₂ (fun x y : ℤ => x+y) endpointPair0At108 totalAt126).trans (by decide))
  have totalAt90 : pairEndpointPart 0 ⟨0, by decide⟩ 90 602 = 211320776192 :=
    (pairEndpoint_split 0 ⟨0, by decide⟩ 90 18 584).trans
      ((congrArg₂ (fun x y : ℤ => x+y) endpointPair0At90 totalAt108).trans (by decide))
  have totalAt72 : pairEndpointPart 0 ⟨0, by decide⟩ 72 620 = 223293950563 :=
    (pairEndpoint_split 0 ⟨0, by decide⟩ 72 18 602).trans
      ((congrArg₂ (fun x y : ℤ => x+y) endpointPair0At72 totalAt90).trans (by decide))
  have totalAt54 : pairEndpointPart 0 ⟨0, by decide⟩ 54 638 = 233185571995 :=
    (pairEndpoint_split 0 ⟨0, by decide⟩ 54 18 620).trans
      ((congrArg₂ (fun x y : ℤ => x+y) endpointPair0At54 totalAt72).trans (by decide))
  have totalAt36 : pairEndpointPart 0 ⟨0, by decide⟩ 36 656 = 234249000462 :=
    (pairEndpoint_split 0 ⟨0, by decide⟩ 36 18 638).trans
      ((congrArg₂ (fun x y : ℤ => x+y) endpointPair0At36 totalAt54).trans (by decide))
  have totalAt18 : pairEndpointPart 0 ⟨0, by decide⟩ 18 674 = 236767212871 :=
    (pairEndpoint_split 0 ⟨0, by decide⟩ 18 18 656).trans
      ((congrArg₂ (fun x y : ℤ => x+y) endpointPair0At18 totalAt36).trans (by decide))
  have totalAt0 : pairEndpointPart 0 ⟨0, by decide⟩ 0 692 = 241093986242 :=
    (pairEndpoint_split 0 ⟨0, by decide⟩ 0 18 674).trans
      ((congrArg₂ (fun x y : ℤ => x+y) endpointPair0At0 totalAt18).trans (by decide))
  exact (pairEndpoint_whole 0 ⟨0, by decide⟩).symm.trans totalAt0

private theorem checkedCost0 : signedEndpointCost 0 ⟨0, by decide⟩=8802135201456599 := by
  change (1081:ℤ)*((analyticMarkedFor packedPower 0:ℤ)-analyticPairWord 0 ⟨0, by decide⟩)=8802135201456599
  exact (congrArg₂ (fun mark : ℕ => fun refund : ℤ => (1081:ℤ)*((mark:ℤ)-refund))
    endpointMarkTotal0 endpointPairTotal0).trans (by decide)

private theorem endpointMarkTotal14 : analyticMarkedFor packedPower 14=8382137624864 := by
  have totalAt241 : markedEndpointPart 14 241 3 = 47370584033 :=
    endpointMark14At241
  have totalAt237 : markedEndpointPart 14 237 7 = 110308393781 :=
    certifiedMarkedConcat 14 237 4 3
      62937809748 47370584033 110308393781
      endpointMark14At237 totalAt241 (by decide)
  have totalAt233 : markedEndpointPart 14 233 11 = 173428386867 :=
    certifiedMarkedConcat 14 233 4 7
      63119993086 110308393781 173428386867
      endpointMark14At233 totalAt237 (by decide)
  have totalAt231 : markedEndpointPart 14 231 13 = 205058454133 :=
    certifiedMarkedConcat 14 231 2 11
      31630067266 173428386867 205058454133
      endpointMark14At231 totalAt233 (by decide)
  have totalAt229 : markedEndpointPart 14 229 15 = 236748912015 :=
    certifiedMarkedConcat 14 229 2 13
      31690457882 205058454133 236748912015
      endpointMark14At229 totalAt231 (by decide)
  have totalAt227 : markedEndpointPart 14 227 17 = 268517815084 :=
    certifiedMarkedConcat 14 227 2 15
      31768903069 236748912015 268517815084
      endpointMark14At227 totalAt229 (by decide)
  have totalAt225 : markedEndpointPart 14 225 19 = 300389924544 :=
    certifiedMarkedConcat 14 225 2 17
      31872109460 268517815084 300389924544
      endpointMark14At225 totalAt227 (by decide)
  have totalAt223 : markedEndpointPart 14 223 21 = 332436394494 :=
    certifiedMarkedConcat 14 223 2 19
      32046469950 300389924544 332436394494
      endpointMark14At223 totalAt225 (by decide)
  have totalAt221 : markedEndpointPart 14 221 23 = 364696382352 :=
    certifiedMarkedConcat 14 221 2 21
      32259987858 332436394494 364696382352
      endpointMark14At221 totalAt223 (by decide)
  have totalAt219 : markedEndpointPart 14 219 25 = 397424206831 :=
    certifiedMarkedConcat 14 219 2 23
      32727824479 364696382352 397424206831
      endpointMark14At219 totalAt221 (by decide)
  have totalAt217 : markedEndpointPart 14 217 27 = 430894206245 :=
    certifiedMarkedConcat 14 217 2 25
      33469999414 397424206831 430894206245
      endpointMark14At217 totalAt219 (by decide)
  have totalAt215 : markedEndpointPart 14 215 29 = 465340803988 :=
    certifiedMarkedConcat 14 215 2 27
      34446597743 430894206245 465340803988
      endpointMark14At215 totalAt217 (by decide)
  have totalAt213 : markedEndpointPart 14 213 31 = 500865978922 :=
    certifiedMarkedConcat 14 213 2 29
      35525174934 465340803988 500865978922
      endpointMark14At213 totalAt215 (by decide)
  have totalAt211 : markedEndpointPart 14 211 33 = 537543401107 :=
    certifiedMarkedConcat 14 211 2 31
      36677422185 500865978922 537543401107
      endpointMark14At211 totalAt213 (by decide)
  have totalAt209 : markedEndpointPart 14 209 35 = 575399949556 :=
    certifiedMarkedConcat 14 209 2 33
      37856548449 537543401107 575399949556
      endpointMark14At209 totalAt211 (by decide)
  have totalAt207 : markedEndpointPart 14 207 37 = 614428123891 :=
    certifiedMarkedConcat 14 207 2 35
      39028174335 575399949556 614428123891
      endpointMark14At207 totalAt209 (by decide)
  have totalAt205 : markedEndpointPart 14 205 39 = 654545925052 :=
    certifiedMarkedConcat 14 205 2 37
      40117801161 614428123891 654545925052
      endpointMark14At205 totalAt207 (by decide)
  have totalAt203 : markedEndpointPart 14 203 41 = 695631875069 :=
    certifiedMarkedConcat 14 203 2 39
      41085950017 654545925052 695631875069
      endpointMark14At203 totalAt205 (by decide)
  have totalAt201 : markedEndpointPart 14 201 43 = 737730269629 :=
    certifiedMarkedConcat 14 201 2 41
      42098394560 695631875069 737730269629
      endpointMark14At201 totalAt203 (by decide)
  have totalAt199 : markedEndpointPart 14 199 45 = 780702120167 :=
    certifiedMarkedConcat 14 199 2 43
      42971850538 737730269629 780702120167
      endpointMark14At199 totalAt201 (by decide)
  have totalAt197 : markedEndpointPart 14 197 47 = 824612886909 :=
    certifiedMarkedConcat 14 197 2 45
      43910766742 780702120167 824612886909
      endpointMark14At197 totalAt199 (by decide)
  have totalAt195 : markedEndpointPart 14 195 49 = 869533077605 :=
    certifiedMarkedConcat 14 195 2 47
      44920190696 824612886909 869533077605
      endpointMark14At195 totalAt197 (by decide)
  have totalAt193 : markedEndpointPart 14 193 51 = 915492797744 :=
    certifiedMarkedConcat 14 193 2 49
      45959720139 869533077605 915492797744
      endpointMark14At193 totalAt195 (by decide)
  have totalAt191 : markedEndpointPart 14 191 53 = 962499466767 :=
    certifiedMarkedConcat 14 191 2 51
      47006669023 915492797744 962499466767
      endpointMark14At191 totalAt193 (by decide)
  have totalAt189 : markedEndpointPart 14 189 55 = 1010412170680 :=
    certifiedMarkedConcat 14 189 2 53
      47912703913 962499466767 1010412170680
      endpointMark14At189 totalAt191 (by decide)
  have totalAt187 : markedEndpointPart 14 187 57 = 1059326861474 :=
    certifiedMarkedConcat 14 187 2 55
      48914690794 1010412170680 1059326861474
      endpointMark14At187 totalAt189 (by decide)
  have totalAt185 : markedEndpointPart 14 185 59 = 1109146738379 :=
    certifiedMarkedConcat 14 185 2 57
      49819876905 1059326861474 1109146738379
      endpointMark14At185 totalAt187 (by decide)
  have totalAt183 : markedEndpointPart 14 183 61 = 1160007742867 :=
    certifiedMarkedConcat 14 183 2 59
      50861004488 1109146738379 1160007742867
      endpointMark14At183 totalAt185 (by decide)
  have totalAt181 : markedEndpointPart 14 181 63 = 1211904334440 :=
    certifiedMarkedConcat 14 181 2 61
      51896591573 1160007742867 1211904334440
      endpointMark14At181 totalAt183 (by decide)
  have totalAt179 : markedEndpointPart 14 179 65 = 1264742266474 :=
    certifiedMarkedConcat 14 179 2 63
      52837932034 1211904334440 1264742266474
      endpointMark14At179 totalAt181 (by decide)
  have totalAt177 : markedEndpointPart 14 177 67 = 1318761120296 :=
    certifiedMarkedConcat 14 177 2 65
      54018853822 1264742266474 1318761120296
      endpointMark14At177 totalAt179 (by decide)
  have totalAt175 : markedEndpointPart 14 175 69 = 1373734980672 :=
    certifiedMarkedConcat 14 175 2 67
      54973860376 1318761120296 1373734980672
      endpointMark14At175 totalAt177 (by decide)
  have totalAt173 : markedEndpointPart 14 173 71 = 1429807157751 :=
    certifiedMarkedConcat 14 173 2 69
      56072177079 1373734980672 1429807157751
      endpointMark14At173 totalAt175 (by decide)
  have totalAt171 : markedEndpointPart 14 171 73 = 1486972417267 :=
    certifiedMarkedConcat 14 171 2 71
      57165259516 1429807157751 1486972417267
      endpointMark14At171 totalAt173 (by decide)
  have totalAt169 : markedEndpointPart 14 169 75 = 1545144322323 :=
    certifiedMarkedConcat 14 169 2 73
      58171905056 1486972417267 1545144322323
      endpointMark14At169 totalAt171 (by decide)
  have totalAt167 : markedEndpointPart 14 167 77 = 1604564281692 :=
    certifiedMarkedConcat 14 167 2 75
      59419959369 1545144322323 1604564281692
      endpointMark14At167 totalAt169 (by decide)
  have totalAt165 : markedEndpointPart 14 165 79 = 1665012550718 :=
    certifiedMarkedConcat 14 165 2 77
      60448269026 1604564281692 1665012550718
      endpointMark14At165 totalAt167 (by decide)
  have totalAt163 : markedEndpointPart 14 163 81 = 1726758205347 :=
    certifiedMarkedConcat 14 163 2 79
      61745654629 1665012550718 1726758205347
      endpointMark14At163 totalAt165 (by decide)
  have totalAt161 : markedEndpointPart 14 161 83 = 1789557285020 :=
    certifiedMarkedConcat 14 161 2 81
      62799079673 1726758205347 1789557285020
      endpointMark14At161 totalAt163 (by decide)
  have totalAt159 : markedEndpointPart 14 159 85 = 1853706651454 :=
    certifiedMarkedConcat 14 159 2 83
      64149366434 1789557285020 1853706651454
      endpointMark14At159 totalAt161 (by decide)
  have totalAt157 : markedEndpointPart 14 157 87 = 1918939952124 :=
    certifiedMarkedConcat 14 157 2 85
      65233300670 1853706651454 1918939952124
      endpointMark14At157 totalAt159 (by decide)
  have totalAt155 : markedEndpointPart 14 155 89 = 1985297994916 :=
    certifiedMarkedConcat 14 155 2 87
      66358042792 1918939952124 1985297994916
      endpointMark14At155 totalAt157 (by decide)
  have totalAt153 : markedEndpointPart 14 153 91 = 2053057930494 :=
    certifiedMarkedConcat 14 153 2 89
      67759935578 1985297994916 2053057930494
      endpointMark14At153 totalAt155 (by decide)
  have totalAt151 : markedEndpointPart 14 151 93 = 2121978060268 :=
    certifiedMarkedConcat 14 151 2 91
      68920129774 2053057930494 2121978060268
      endpointMark14At151 totalAt153 (by decide)
  have totalAt149 : markedEndpointPart 14 149 95 = 2192228606356 :=
    certifiedMarkedConcat 14 149 2 93
      70250546088 2121978060268 2192228606356
      endpointMark14At149 totalAt151 (by decide)
  have totalAt147 : markedEndpointPart 14 147 97 = 2263818058979 :=
    certifiedMarkedConcat 14 147 2 95
      71589452623 2192228606356 2263818058979
      endpointMark14At147 totalAt149 (by decide)
  have totalAt145 : markedEndpointPart 14 145 99 = 2336603091659 :=
    certifiedMarkedConcat 14 145 2 97
      72785032680 2263818058979 2336603091659
      endpointMark14At145 totalAt147 (by decide)
  have totalAt143 : markedEndpointPart 14 143 101 = 2410678505438 :=
    certifiedMarkedConcat 14 143 2 99
      74075413779 2336603091659 2410678505438
      endpointMark14At143 totalAt145 (by decide)
  have totalAt141 : markedEndpointPart 14 141 103 = 2485719837860 :=
    certifiedMarkedConcat 14 141 2 101
      75041332422 2410678505438 2485719837860
      endpointMark14At141 totalAt143 (by decide)
  have totalAt139 : markedEndpointPart 14 139 105 = 2561939979621 :=
    certifiedMarkedConcat 14 139 2 103
      76220141761 2485719837860 2561939979621
      endpointMark14At139 totalAt141 (by decide)
  have totalAt137 : markedEndpointPart 14 137 107 = 2638994811663 :=
    certifiedMarkedConcat 14 137 2 105
      77054832042 2561939979621 2638994811663
      endpointMark14At137 totalAt139 (by decide)
  have totalAt135 : markedEndpointPart 14 135 109 = 2717288004098 :=
    certifiedMarkedConcat 14 135 2 107
      78293192435 2638994811663 2717288004098
      endpointMark14At135 totalAt137 (by decide)
  have totalAt133 : markedEndpointPart 14 133 111 = 2796484637240 :=
    certifiedMarkedConcat 14 133 2 109
      79196633142 2717288004098 2796484637240
      endpointMark14At133 totalAt135 (by decide)
  have totalAt131 : markedEndpointPart 14 131 113 = 2877020793432 :=
    certifiedMarkedConcat 14 131 2 111
      80536156192 2796484637240 2877020793432
      endpointMark14At131 totalAt133 (by decide)
  have totalAt129 : markedEndpointPart 14 129 115 = 2958672856861 :=
    certifiedMarkedConcat 14 129 2 113
      81652063429 2877020793432 2958672856861
      endpointMark14At129 totalAt131 (by decide)
  have totalAt127 : markedEndpointPart 14 127 117 = 3041870938009 :=
    certifiedMarkedConcat 14 127 2 115
      83198081148 2958672856861 3041870938009
      endpointMark14At127 totalAt129 (by decide)
  have totalAt125 : markedEndpointPart 14 125 119 = 3126579602087 :=
    certifiedMarkedConcat 14 125 2 117
      84708664078 3041870938009 3126579602087
      endpointMark14At125 totalAt127 (by decide)
  have totalAt123 : markedEndpointPart 14 123 121 = 3212901662795 :=
    certifiedMarkedConcat 14 123 2 119
      86322060708 3126579602087 3212901662795
      endpointMark14At123 totalAt125 (by decide)
  have totalAt121 : markedEndpointPart 14 121 123 = 3301083904830 :=
    certifiedMarkedConcat 14 121 2 121
      88182242035 3212901662795 3301083904830
      endpointMark14At121 totalAt123 (by decide)
  have totalAt119 : markedEndpointPart 14 119 125 = 3390990587681 :=
    certifiedMarkedConcat 14 119 2 123
      89906682851 3301083904830 3390990587681
      endpointMark14At119 totalAt121 (by decide)
  have totalAt117 : markedEndpointPart 14 117 127 = 3482972006102 :=
    certifiedMarkedConcat 14 117 2 125
      91981418421 3390990587681 3482972006102
      endpointMark14At117 totalAt119 (by decide)
  have totalAt115 : markedEndpointPart 14 115 129 = 3576931304915 :=
    certifiedMarkedConcat 14 115 2 127
      93959298813 3482972006102 3576931304915
      endpointMark14At115 totalAt117 (by decide)
  have totalAt113 : markedEndpointPart 14 113 131 = 3673189263689 :=
    certifiedMarkedConcat 14 113 2 129
      96257958774 3576931304915 3673189263689
      endpointMark14At113 totalAt115 (by decide)
  have totalAt111 : markedEndpointPart 14 111 133 = 3771774234218 :=
    certifiedMarkedConcat 14 111 2 131
      98584970529 3673189263689 3771774234218
      endpointMark14At111 totalAt113 (by decide)
  have totalAt109 : markedEndpointPart 14 109 135 = 3872805576393 :=
    certifiedMarkedConcat 14 109 2 133
      101031342175 3771774234218 3872805576393
      endpointMark14At109 totalAt111 (by decide)
  have totalAt107 : markedEndpointPart 14 107 137 = 3976499563158 :=
    certifiedMarkedConcat 14 107 2 135
      103693986765 3872805576393 3976499563158
      endpointMark14At107 totalAt109 (by decide)
  have totalAt105 : markedEndpointPart 14 105 139 = 4082829238779 :=
    certifiedMarkedConcat 14 105 2 137
      106329675621 3976499563158 4082829238779
      endpointMark14At105 totalAt107 (by decide)
  have totalAt103 : markedEndpointPart 14 103 141 = 4192086035008 :=
    certifiedMarkedConcat 14 103 2 139
      109256796229 4082829238779 4192086035008
      endpointMark14At103 totalAt105 (by decide)
  have totalAt101 : markedEndpointPart 14 101 143 = 4304343739728 :=
    certifiedMarkedConcat 14 101 2 141
      112257704720 4192086035008 4304343739728
      endpointMark14At101 totalAt103 (by decide)
  have totalAt99 : markedEndpointPart 14 99 145 = 4419749236145 :=
    certifiedMarkedConcat 14 99 2 143
      115405496417 4304343739728 4419749236145
      endpointMark14At99 totalAt101 (by decide)
  have totalAt97 : markedEndpointPart 14 97 147 = 4538467489551 :=
    certifiedMarkedConcat 14 97 2 145
      118718253406 4419749236145 4538467489551
      endpointMark14At97 totalAt99 (by decide)
  have totalAt95 : markedEndpointPart 14 95 149 = 4660660360260 :=
    certifiedMarkedConcat 14 95 2 147
      122192870709 4538467489551 4660660360260
      endpointMark14At95 totalAt97 (by decide)
  have totalAt93 : markedEndpointPart 14 93 151 = 4786514706239 :=
    certifiedMarkedConcat 14 93 2 149
      125854345979 4660660360260 4786514706239
      endpointMark14At93 totalAt95 (by decide)
  have totalAt91 : markedEndpointPart 14 91 153 = 4916152675467 :=
    certifiedMarkedConcat 14 91 2 151
      129637969228 4786514706239 4916152675467
      endpointMark14At91 totalAt93 (by decide)
  have totalAt89 : markedEndpointPart 14 89 155 = 5049830547928 :=
    certifiedMarkedConcat 14 89 2 153
      133677872461 4916152675467 5049830547928
      endpointMark14At89 totalAt91 (by decide)
  have totalAt87 : markedEndpointPart 14 87 157 = 5187723514355 :=
    certifiedMarkedConcat 14 87 2 155
      137892966427 5049830547928 5187723514355
      endpointMark14At87 totalAt89 (by decide)
  have totalAt85 : markedEndpointPart 14 85 159 = 5330066117957 :=
    certifiedMarkedConcat 14 85 2 157
      142342603602 5187723514355 5330066117957
      endpointMark14At85 totalAt87 (by decide)
  have totalAt83 : markedEndpointPart 14 83 161 = 5477116457549 :=
    certifiedMarkedConcat 14 83 2 159
      147050339592 5330066117957 5477116457549
      endpointMark14At83 totalAt85 (by decide)
  have totalAt81 : markedEndpointPart 14 81 163 = 5629161812499 :=
    certifiedMarkedConcat 14 81 2 161
      152045354950 5477116457549 5629161812499
      endpointMark14At81 totalAt83 (by decide)
  have totalAt79 : markedEndpointPart 14 79 165 = 5786483424333 :=
    certifiedMarkedConcat 14 79 2 163
      157321611834 5629161812499 5786483424333
      endpointMark14At79 totalAt81 (by decide)
  have totalAt77 : markedEndpointPart 14 77 167 = 5949404915083 :=
    certifiedMarkedConcat 14 77 2 165
      162921490750 5786483424333 5949404915083
      endpointMark14At77 totalAt79 (by decide)
  have totalAt75 : markedEndpointPart 14 75 169 = 6118237663767 :=
    certifiedMarkedConcat 14 75 2 167
      168832748684 5949404915083 6118237663767
      endpointMark14At75 totalAt77 (by decide)
  have totalAt73 : markedEndpointPart 14 73 171 = 6293308934534 :=
    certifiedMarkedConcat 14 73 2 169
      175071270767 6118237663767 6293308934534
      endpointMark14At73 totalAt75 (by decide)
  have totalAt71 : markedEndpointPart 14 71 173 = 6474969570238 :=
    certifiedMarkedConcat 14 71 2 171
      181660635704 6293308934534 6474969570238
      endpointMark14At71 totalAt73 (by decide)
  have totalAt69 : markedEndpointPart 14 69 175 = 6663598954478 :=
    certifiedMarkedConcat 14 69 2 173
      188629384240 6474969570238 6663598954478
      endpointMark14At69 totalAt71 (by decide)
  have totalAt67 : markedEndpointPart 14 67 177 = 6859609344875 :=
    certifiedMarkedConcat 14 67 2 175
      196010390397 6663598954478 6859609344875
      endpointMark14At67 totalAt69 (by decide)
  have totalAt65 : markedEndpointPart 14 65 179 = 7063450246974 :=
    certifiedMarkedConcat 14 65 2 177
      203840902099 6859609344875 7063450246974
      endpointMark14At65 totalAt67 (by decide)
  have totalAt63 : markedEndpointPart 14 63 181 = 7275613216995 :=
    certifiedMarkedConcat 14 63 2 179
      212162970021 7063450246974 7275613216995
      endpointMark14At63 totalAt65 (by decide)
  have totalAt61 : markedEndpointPart 14 61 183 = 7496637346517 :=
    certifiedMarkedConcat 14 61 2 181
      221024129522 7275613216995 7496637346517
      endpointMark14At61 totalAt63 (by decide)
  have totalAt59 : markedEndpointPart 14 59 185 = 7727115631834 :=
    certifiedMarkedConcat 14 59 2 183
      230478285317 7496637346517 7727115631834
      endpointMark14At59 totalAt61 (by decide)
  have totalAt57 : markedEndpointPart 14 57 187 = 7967702434253 :=
    certifiedMarkedConcat 14 57 2 185
      240586802419 7727115631834 7967702434253
      endpointMark14At57 totalAt59 (by decide)
  have totalAt55 : markedEndpointPart 14 55 189 = 8219122285464 :=
    certifiedMarkedConcat 14 55 2 187
      251419851211 7967702434253 8219122285464
      endpointMark14At55 totalAt57 (by decide)
  have totalAt53 : markedEndpointPart 14 53 191 = 8382137624864 :=
    certifiedMarkedConcat 14 53 2 189
      163015339400 8219122285464 8382137624864
      endpointMark14At53 totalAt55 (by decide)
  exact (markedEndpoint_whole 14).symm.trans totalAt53

private theorem endpointPairTotal14 : analyticPairWord 0 ⟨7, by decide⟩=254339439720 := by
  have totalAt684 : pairEndpointPart 0 ⟨7, by decide⟩ 684 8 = 434231394 :=
    endpointPair14At684
  have totalAt666 : pairEndpointPart 0 ⟨7, by decide⟩ 666 26 = 4759494729 :=
    (pairEndpoint_split 0 ⟨7, by decide⟩ 666 18 8).trans
      ((congrArg₂ (fun x y : ℤ => x+y) endpointPair14At666 totalAt684).trans (by decide))
  have totalAt648 : pairEndpointPart 0 ⟨7, by decide⟩ 648 44 = 7879543575 :=
    (pairEndpoint_split 0 ⟨7, by decide⟩ 648 18 26).trans
      ((congrArg₂ (fun x y : ℤ => x+y) endpointPair14At648 totalAt666).trans (by decide))
  have totalAt630 : pairEndpointPart 0 ⟨7, by decide⟩ 630 62 = 13436680977 :=
    (pairEndpoint_split 0 ⟨7, by decide⟩ 630 18 44).trans
      ((congrArg₂ (fun x y : ℤ => x+y) endpointPair14At630 totalAt648).trans (by decide))
  have totalAt612 : pairEndpointPart 0 ⟨7, by decide⟩ 612 80 = 16654426829 :=
    (pairEndpoint_split 0 ⟨7, by decide⟩ 612 18 62).trans
      ((congrArg₂ (fun x y : ℤ => x+y) endpointPair14At612 totalAt630).trans (by decide))
  have totalAt594 : pairEndpointPart 0 ⟨7, by decide⟩ 594 98 = 22697747833 :=
    (pairEndpoint_split 0 ⟨7, by decide⟩ 594 18 80).trans
      ((congrArg₂ (fun x y : ℤ => x+y) endpointPair14At594 totalAt612).trans (by decide))
  have totalAt576 : pairEndpointPart 0 ⟨7, by decide⟩ 576 116 = 26682761716 :=
    (pairEndpoint_split 0 ⟨7, by decide⟩ 576 18 98).trans
      ((congrArg₂ (fun x y : ℤ => x+y) endpointPair14At576 totalAt594).trans (by decide))
  have totalAt558 : pairEndpointPart 0 ⟨7, by decide⟩ 558 134 = 31977268157 :=
    (pairEndpoint_split 0 ⟨7, by decide⟩ 558 18 116).trans
      ((congrArg₂ (fun x y : ℤ => x+y) endpointPair14At558 totalAt576).trans (by decide))
  have totalAt540 : pairEndpointPart 0 ⟨7, by decide⟩ 540 152 = 38639283756 :=
    (pairEndpoint_split 0 ⟨7, by decide⟩ 540 18 134).trans
      ((congrArg₂ (fun x y : ℤ => x+y) endpointPair14At540 totalAt558).trans (by decide))
  have totalAt522 : pairEndpointPart 0 ⟨7, by decide⟩ 522 170 = 42463963983 :=
    (pairEndpoint_split 0 ⟨7, by decide⟩ 522 18 152).trans
      ((congrArg₂ (fun x y : ℤ => x+y) endpointPair14At522 totalAt540).trans (by decide))
  have totalAt504 : pairEndpointPart 0 ⟨7, by decide⟩ 504 188 = 51515486282 :=
    (pairEndpoint_split 0 ⟨7, by decide⟩ 504 18 170).trans
      ((congrArg₂ (fun x y : ℤ => x+y) endpointPair14At504 totalAt522).trans (by decide))
  have totalAt486 : pairEndpointPart 0 ⟨7, by decide⟩ 486 206 = 54965633166 :=
    (pairEndpoint_split 0 ⟨7, by decide⟩ 486 18 188).trans
      ((congrArg₂ (fun x y : ℤ => x+y) endpointPair14At486 totalAt504).trans (by decide))
  have totalAt468 : pairEndpointPart 0 ⟨7, by decide⟩ 468 224 = 61169220489 :=
    (pairEndpoint_split 0 ⟨7, by decide⟩ 468 18 206).trans
      ((congrArg₂ (fun x y : ℤ => x+y) endpointPair14At468 totalAt486).trans (by decide))
  have totalAt450 : pairEndpointPart 0 ⟨7, by decide⟩ 450 242 = 71296322253 :=
    (pairEndpoint_split 0 ⟨7, by decide⟩ 450 18 224).trans
      ((congrArg₂ (fun x y : ℤ => x+y) endpointPair14At450 totalAt468).trans (by decide))
  have totalAt432 : pairEndpointPart 0 ⟨7, by decide⟩ 432 260 = 74131678966 :=
    (pairEndpoint_split 0 ⟨7, by decide⟩ 432 18 242).trans
      ((congrArg₂ (fun x y : ℤ => x+y) endpointPair14At432 totalAt450).trans (by decide))
  have totalAt414 : pairEndpointPart 0 ⟨7, by decide⟩ 414 278 = 82101211112 :=
    (pairEndpoint_split 0 ⟨7, by decide⟩ 414 18 260).trans
      ((congrArg₂ (fun x y : ℤ => x+y) endpointPair14At414 totalAt432).trans (by decide))
  have totalAt396 : pairEndpointPart 0 ⟨7, by decide⟩ 396 296 = 91477100484 :=
    (pairEndpoint_split 0 ⟨7, by decide⟩ 396 18 278).trans
      ((congrArg₂ (fun x y : ℤ => x+y) endpointPair14At396 totalAt414).trans (by decide))
  have totalAt378 : pairEndpointPart 0 ⟨7, by decide⟩ 378 314 = 94984261832 :=
    (pairEndpoint_split 0 ⟨7, by decide⟩ 378 18 296).trans
      ((congrArg₂ (fun x y : ℤ => x+y) endpointPair14At378 totalAt396).trans (by decide))
  have totalAt360 : pairEndpointPart 0 ⟨7, by decide⟩ 360 332 = 103770420151 :=
    (pairEndpoint_split 0 ⟨7, by decide⟩ 360 18 314).trans
      ((congrArg₂ (fun x y : ℤ => x+y) endpointPair14At360 totalAt378).trans (by decide))
  have totalAt342 : pairEndpointPart 0 ⟨7, by decide⟩ 342 350 = 113112960998 :=
    (pairEndpoint_split 0 ⟨7, by decide⟩ 342 18 332).trans
      ((congrArg₂ (fun x y : ℤ => x+y) endpointPair14At342 totalAt360).trans (by decide))
  have totalAt324 : pairEndpointPart 0 ⟨7, by decide⟩ 324 368 = 117066645571 :=
    (pairEndpoint_split 0 ⟨7, by decide⟩ 324 18 350).trans
      ((congrArg₂ (fun x y : ℤ => x+y) endpointPair14At324 totalAt342).trans (by decide))
  have totalAt306 : pairEndpointPart 0 ⟨7, by decide⟩ 306 386 = 126418571695 :=
    (pairEndpoint_split 0 ⟨7, by decide⟩ 306 18 368).trans
      ((congrArg₂ (fun x y : ℤ => x+y) endpointPair14At306 totalAt324).trans (by decide))
  have totalAt288 : pairEndpointPart 0 ⟨7, by decide⟩ 288 404 = 136232785081 :=
    (pairEndpoint_split 0 ⟨7, by decide⟩ 288 18 386).trans
      ((congrArg₂ (fun x y : ℤ => x+y) endpointPair14At288 totalAt306).trans (by decide))
  have totalAt270 : pairEndpointPart 0 ⟨7, by decide⟩ 270 422 = 140093830461 :=
    (pairEndpoint_split 0 ⟨7, by decide⟩ 270 18 404).trans
      ((congrArg₂ (fun x y : ℤ => x+y) endpointPair14At270 totalAt288).trans (by decide))
  have totalAt252 : pairEndpointPart 0 ⟨7, by decide⟩ 252 440 = 149287689498 :=
    (pairEndpoint_split 0 ⟨7, by decide⟩ 252 18 422).trans
      ((congrArg₂ (fun x y : ℤ => x+y) endpointPair14At252 totalAt270).trans (by decide))
  have totalAt234 : pairEndpointPart 0 ⟨7, by decide⟩ 234 458 = 160894093277 :=
    (pairEndpoint_split 0 ⟨7, by decide⟩ 234 18 440).trans
      ((congrArg₂ (fun x y : ℤ => x+y) endpointPair14At234 totalAt252).trans (by decide))
  have totalAt216 : pairEndpointPart 0 ⟨7, by decide⟩ 216 476 = 164404715113 :=
    (pairEndpoint_split 0 ⟨7, by decide⟩ 216 18 458).trans
      ((congrArg₂ (fun x y : ℤ => x+y) endpointPair14At216 totalAt234).trans (by decide))
  have totalAt198 : pairEndpointPart 0 ⟨7, by decide⟩ 198 494 = 173186512992 :=
    (pairEndpoint_split 0 ⟨7, by decide⟩ 198 18 476).trans
      ((congrArg₂ (fun x y : ℤ => x+y) endpointPair14At198 totalAt216).trans (by decide))
  have totalAt180 : pairEndpointPart 0 ⟨7, by decide⟩ 180 512 = 187318691280 :=
    (pairEndpoint_split 0 ⟨7, by decide⟩ 180 18 494).trans
      ((congrArg₂ (fun x y : ℤ => x+y) endpointPair14At180 totalAt198).trans (by decide))
  have totalAt162 : pairEndpointPart 0 ⟨7, by decide⟩ 162 530 = 189966316556 :=
    (pairEndpoint_split 0 ⟨7, by decide⟩ 162 18 512).trans
      ((congrArg₂ (fun x y : ℤ => x+y) endpointPair14At162 totalAt180).trans (by decide))
  have totalAt144 : pairEndpointPart 0 ⟨7, by decide⟩ 144 548 = 197674821573 :=
    (pairEndpoint_split 0 ⟨7, by decide⟩ 144 18 530).trans
      ((congrArg₂ (fun x y : ℤ => x+y) endpointPair14At144 totalAt162).trans (by decide))
  have totalAt126 : pairEndpointPart 0 ⟨7, by decide⟩ 126 566 = 211689351052 :=
    (pairEndpoint_split 0 ⟨7, by decide⟩ 126 18 548).trans
      ((congrArg₂ (fun x y : ℤ => x+y) endpointPair14At126 totalAt144).trans (by decide))
  have totalAt108 : pairEndpointPart 0 ⟨7, by decide⟩ 108 584 = 217238212823 :=
    (pairEndpoint_split 0 ⟨7, by decide⟩ 108 18 566).trans
      ((congrArg₂ (fun x y : ℤ => x+y) endpointPair14At108 totalAt126).trans (by decide))
  have totalAt90 : pairEndpointPart 0 ⟨7, by decide⟩ 90 602 = 223691668374 :=
    (pairEndpoint_split 0 ⟨7, by decide⟩ 90 18 584).trans
      ((congrArg₂ (fun x y : ℤ => x+y) endpointPair14At90 totalAt108).trans (by decide))
  have totalAt72 : pairEndpointPart 0 ⟨7, by decide⟩ 72 620 = 236126602079 :=
    (pairEndpoint_split 0 ⟨7, by decide⟩ 72 18 602).trans
      ((congrArg₂ (fun x y : ℤ => x+y) endpointPair14At72 totalAt90).trans (by decide))
  have totalAt54 : pairEndpointPart 0 ⟨7, by decide⟩ 54 638 = 246148707184 :=
    (pairEndpoint_split 0 ⟨7, by decide⟩ 54 18 620).trans
      ((congrArg₂ (fun x y : ℤ => x+y) endpointPair14At54 totalAt72).trans (by decide))
  have totalAt36 : pairEndpointPart 0 ⟨7, by decide⟩ 36 656 = 247342644662 :=
    (pairEndpoint_split 0 ⟨7, by decide⟩ 36 18 638).trans
      ((congrArg₂ (fun x y : ℤ => x+y) endpointPair14At36 totalAt54).trans (by decide))
  have totalAt18 : pairEndpointPart 0 ⟨7, by decide⟩ 18 674 = 249951621991 :=
    (pairEndpoint_split 0 ⟨7, by decide⟩ 18 18 656).trans
      ((congrArg₂ (fun x y : ℤ => x+y) endpointPair14At18 totalAt36).trans (by decide))
  have totalAt0 : pairEndpointPart 0 ⟨7, by decide⟩ 0 692 = 254339439720 :=
    (pairEndpoint_split 0 ⟨7, by decide⟩ 0 18 674).trans
      ((congrArg₂ (fun x y : ℤ => x+y) endpointPair14At0 totalAt18).trans (by decide))
  exact (pairEndpoint_whole 0 ⟨7, by decide⟩).symm.trans totalAt0

private theorem checkedCost14 : signedEndpointCost 0 ⟨7, by decide⟩=8843044425436672 := by
  change (1088:ℤ)*((analyticMarkedFor packedPower 14:ℤ)-analyticPairWord 0 ⟨7, by decide⟩)=8843044425436672
  exact (congrArg₂ (fun mark : ℕ => fun refund : ℤ => (1088:ℤ)*((mark:ℤ)-refund))
    endpointMarkTotal14 endpointPairTotal14).trans (by decide)

private theorem endpointMarkTotal1 : analyticMarkedFor packedPower 1=8376528959688 := by
  have totalAt241 : markedEndpointPart 1 241 3 = 48492836786 :=
    endpointMark1At241
  have totalAt237 : markedEndpointPart 1 237 7 = 113385252009 :=
    certifiedMarkedConcat 1 237 4 3
      64892415223 48492836786 113385252009
      endpointMark1At237 totalAt241 (by decide)
  have totalAt233 : markedEndpointPart 1 233 11 = 177828802348 :=
    certifiedMarkedConcat 1 233 4 7
      64443550339 113385252009 177828802348
      endpointMark1At233 totalAt237 (by decide)
  have totalAt231 : markedEndpointPart 1 231 13 = 210064932155 :=
    certifiedMarkedConcat 1 231 2 11
      32236129807 177828802348 210064932155
      endpointMark1At231 totalAt233 (by decide)
  have totalAt229 : markedEndpointPart 1 229 15 = 242461071438 :=
    certifiedMarkedConcat 1 229 2 13
      32396139283 210064932155 242461071438
      endpointMark1At229 totalAt231 (by decide)
  have totalAt227 : markedEndpointPart 1 227 17 = 274989090093 :=
    certifiedMarkedConcat 1 227 2 15
      32528018655 242461071438 274989090093
      endpointMark1At227 totalAt229 (by decide)
  have totalAt225 : markedEndpointPart 1 225 19 = 307687152475 :=
    certifiedMarkedConcat 1 225 2 17
      32698062382 274989090093 307687152475
      endpointMark1At225 totalAt227 (by decide)
  have totalAt223 : markedEndpointPart 1 223 21 = 340351950544 :=
    certifiedMarkedConcat 1 223 2 19
      32664798069 307687152475 340351950544
      endpointMark1At223 totalAt225 (by decide)
  have totalAt221 : markedEndpointPart 1 221 23 = 373070571817 :=
    certifiedMarkedConcat 1 221 2 21
      32718621273 340351950544 373070571817
      endpointMark1At221 totalAt223 (by decide)
  have totalAt219 : markedEndpointPart 1 219 25 = 405859438136 :=
    certifiedMarkedConcat 1 219 2 23
      32788866319 373070571817 405859438136
      endpointMark1At219 totalAt221 (by decide)
  have totalAt217 : markedEndpointPart 1 217 27 = 439169613595 :=
    certifiedMarkedConcat 1 217 2 25
      33310175459 405859438136 439169613595
      endpointMark1At217 totalAt219 (by decide)
  have totalAt215 : markedEndpointPart 1 215 29 = 473360121002 :=
    certifiedMarkedConcat 1 215 2 27
      34190507407 439169613595 473360121002
      endpointMark1At215 totalAt217 (by decide)
  have totalAt213 : markedEndpointPart 1 213 31 = 508722263464 :=
    certifiedMarkedConcat 1 213 2 29
      35362142462 473360121002 508722263464
      endpointMark1At213 totalAt215 (by decide)
  have totalAt211 : markedEndpointPart 1 211 33 = 545199232669 :=
    certifiedMarkedConcat 1 211 2 31
      36476969205 508722263464 545199232669
      endpointMark1At211 totalAt213 (by decide)
  have totalAt209 : markedEndpointPart 1 209 35 = 582860473598 :=
    certifiedMarkedConcat 1 209 2 33
      37661240929 545199232669 582860473598
      endpointMark1At209 totalAt211 (by decide)
  have totalAt207 : markedEndpointPart 1 207 37 = 621687937718 :=
    certifiedMarkedConcat 1 207 2 35
      38827464120 582860473598 621687937718
      endpointMark1At207 totalAt209 (by decide)
  have totalAt205 : markedEndpointPart 1 205 39 = 661489534706 :=
    certifiedMarkedConcat 1 205 2 37
      39801596988 621687937718 661489534706
      endpointMark1At205 totalAt207 (by decide)
  have totalAt203 : markedEndpointPart 1 203 41 = 702511347578 :=
    certifiedMarkedConcat 1 203 2 39
      41021812872 661489534706 702511347578
      endpointMark1At203 totalAt205 (by decide)
  have totalAt201 : markedEndpointPart 1 201 43 = 744318734090 :=
    certifiedMarkedConcat 1 201 2 41
      41807386512 702511347578 744318734090
      endpointMark1At201 totalAt203 (by decide)
  have totalAt199 : markedEndpointPart 1 199 45 = 787132766426 :=
    certifiedMarkedConcat 1 199 2 43
      42814032336 744318734090 787132766426
      endpointMark1At199 totalAt201 (by decide)
  have totalAt197 : markedEndpointPart 1 197 47 = 830819505615 :=
    certifiedMarkedConcat 1 197 2 45
      43686739189 787132766426 830819505615
      endpointMark1At197 totalAt199 (by decide)
  have totalAt195 : markedEndpointPart 1 195 49 = 875533428779 :=
    certifiedMarkedConcat 1 195 2 47
      44713923164 830819505615 875533428779
      endpointMark1At195 totalAt197 (by decide)
  have totalAt193 : markedEndpointPart 1 193 51 = 921326376623 :=
    certifiedMarkedConcat 1 193 2 49
      45792947844 875533428779 921326376623
      endpointMark1At193 totalAt195 (by decide)
  have totalAt191 : markedEndpointPart 1 191 53 = 968215598925 :=
    certifiedMarkedConcat 1 191 2 51
      46889222302 921326376623 968215598925
      endpointMark1At191 totalAt193 (by decide)
  have totalAt189 : markedEndpointPart 1 189 55 = 1015874584017 :=
    certifiedMarkedConcat 1 189 2 53
      47658985092 968215598925 1015874584017
      endpointMark1At189 totalAt191 (by decide)
  have totalAt187 : markedEndpointPart 1 187 57 = 1064501712532 :=
    certifiedMarkedConcat 1 187 2 55
      48627128515 1015874584017 1064501712532
      endpointMark1At187 totalAt189 (by decide)
  have totalAt185 : markedEndpointPart 1 185 59 = 1114159672487 :=
    certifiedMarkedConcat 1 185 2 57
      49657959955 1064501712532 1114159672487
      endpointMark1At185 totalAt187 (by decide)
  have totalAt183 : markedEndpointPart 1 183 61 = 1164857996000 :=
    certifiedMarkedConcat 1 183 2 59
      50698323513 1114159672487 1164857996000
      endpointMark1At183 totalAt185 (by decide)
  have totalAt181 : markedEndpointPart 1 181 63 = 1216567676941 :=
    certifiedMarkedConcat 1 181 2 61
      51709680941 1164857996000 1216567676941
      endpointMark1At181 totalAt183 (by decide)
  have totalAt179 : markedEndpointPart 1 179 65 = 1269362474254 :=
    certifiedMarkedConcat 1 179 2 63
      52794797313 1216567676941 1269362474254
      endpointMark1At179 totalAt181 (by decide)
  have totalAt177 : markedEndpointPart 1 177 67 = 1323171597613 :=
    certifiedMarkedConcat 1 177 2 65
      53809123359 1269362474254 1323171597613
      endpointMark1At177 totalAt179 (by decide)
  have totalAt175 : markedEndpointPart 1 175 69 = 1378067531997 :=
    certifiedMarkedConcat 1 175 2 67
      54895934384 1323171597613 1378067531997
      endpointMark1At175 totalAt177 (by decide)
  have totalAt173 : markedEndpointPart 1 173 71 = 1434062548443 :=
    certifiedMarkedConcat 1 173 2 69
      55995016446 1378067531997 1434062548443
      endpointMark1At173 totalAt175 (by decide)
  have totalAt171 : markedEndpointPart 1 171 73 = 1491118370216 :=
    certifiedMarkedConcat 1 171 2 71
      57055821773 1434062548443 1491118370216
      endpointMark1At171 totalAt173 (by decide)
  have totalAt169 : markedEndpointPart 1 169 75 = 1549336967695 :=
    certifiedMarkedConcat 1 169 2 73
      58218597479 1491118370216 1549336967695
      endpointMark1At169 totalAt171 (by decide)
  have totalAt167 : markedEndpointPart 1 167 77 = 1608618909219 :=
    certifiedMarkedConcat 1 167 2 75
      59281941524 1549336967695 1608618909219
      endpointMark1At167 totalAt169 (by decide)
  have totalAt165 : markedEndpointPart 1 165 79 = 1669071991102 :=
    certifiedMarkedConcat 1 165 2 77
      60453081883 1608618909219 1669071991102
      endpointMark1At165 totalAt167 (by decide)
  have totalAt163 : markedEndpointPart 1 163 81 = 1730653251504 :=
    certifiedMarkedConcat 1 163 2 79
      61581260402 1669071991102 1730653251504
      endpointMark1At163 totalAt165 (by decide)
  have totalAt161 : markedEndpointPart 1 161 83 = 1793419341312 :=
    certifiedMarkedConcat 1 161 2 81
      62766089808 1730653251504 1793419341312
      endpointMark1At161 totalAt163 (by decide)
  have totalAt159 : markedEndpointPart 1 159 85 = 1857380736785 :=
    certifiedMarkedConcat 1 159 2 83
      63961395473 1793419341312 1857380736785
      endpointMark1At159 totalAt161 (by decide)
  have totalAt157 : markedEndpointPart 1 157 87 = 1922546833605 :=
    certifiedMarkedConcat 1 157 2 85
      65166096820 1857380736785 1922546833605
      endpointMark1At157 totalAt159 (by decide)
  have totalAt155 : markedEndpointPart 1 155 89 = 1988985053182 :=
    certifiedMarkedConcat 1 155 2 87
      66438219577 1922546833605 1988985053182
      endpointMark1At155 totalAt157 (by decide)
  have totalAt153 : markedEndpointPart 1 153 91 = 2056646315022 :=
    certifiedMarkedConcat 1 153 2 89
      67661261840 1988985053182 2056646315022
      endpointMark1At153 totalAt155 (by decide)
  have totalAt151 : markedEndpointPart 1 151 93 = 2125603290366 :=
    certifiedMarkedConcat 1 151 2 91
      68956975344 2056646315022 2125603290366
      endpointMark1At151 totalAt153 (by decide)
  have totalAt149 : markedEndpointPart 1 149 95 = 2195883874066 :=
    certifiedMarkedConcat 1 149 2 93
      70280583700 2125603290366 2195883874066
      endpointMark1At149 totalAt151 (by decide)
  have totalAt147 : markedEndpointPart 1 147 97 = 2267471005773 :=
    certifiedMarkedConcat 1 147 2 95
      71587131707 2195883874066 2267471005773
      endpointMark1At147 totalAt149 (by decide)
  have totalAt145 : markedEndpointPart 1 145 99 = 2340328338903 :=
    certifiedMarkedConcat 1 145 2 97
      72857333130 2267471005773 2340328338903
      endpointMark1At145 totalAt147 (by decide)
  have totalAt143 : markedEndpointPart 1 143 101 = 2414286431368 :=
    certifiedMarkedConcat 1 143 2 99
      73958092465 2340328338903 2414286431368
      endpointMark1At143 totalAt145 (by decide)
  have totalAt141 : markedEndpointPart 1 141 103 = 2489230223595 :=
    certifiedMarkedConcat 1 141 2 101
      74943792227 2414286431368 2489230223595
      endpointMark1At141 totalAt143 (by decide)
  have totalAt139 : markedEndpointPart 1 139 105 = 2565274721189 :=
    certifiedMarkedConcat 1 139 2 103
      76044497594 2489230223595 2565274721189
      endpointMark1At139 totalAt141 (by decide)
  have totalAt137 : markedEndpointPart 1 137 107 = 2642251787679 :=
    certifiedMarkedConcat 1 137 2 105
      76977066490 2565274721189 2642251787679
      endpointMark1At137 totalAt139 (by decide)
  have totalAt135 : markedEndpointPart 1 135 109 = 2720387244775 :=
    certifiedMarkedConcat 1 135 2 107
      78135457096 2642251787679 2720387244775
      endpointMark1At135 totalAt137 (by decide)
  have totalAt133 : markedEndpointPart 1 133 111 = 2799521868651 :=
    certifiedMarkedConcat 1 133 2 109
      79134623876 2720387244775 2799521868651
      endpointMark1At133 totalAt135 (by decide)
  have totalAt131 : markedEndpointPart 1 131 113 = 2879905357899 :=
    certifiedMarkedConcat 1 131 2 111
      80383489248 2799521868651 2879905357899
      endpointMark1At131 totalAt133 (by decide)
  have totalAt129 : markedEndpointPart 1 129 115 = 2961482655103 :=
    certifiedMarkedConcat 1 129 2 113
      81577297204 2879905357899 2961482655103
      endpointMark1At129 totalAt131 (by decide)
  have totalAt127 : markedEndpointPart 1 127 117 = 3044520422238 :=
    certifiedMarkedConcat 1 127 2 115
      83037767135 2961482655103 3044520422238
      endpointMark1At127 totalAt129 (by decide)
  have totalAt125 : markedEndpointPart 1 125 119 = 3129068052656 :=
    certifiedMarkedConcat 1 125 2 117
      84547630418 3044520422238 3129068052656
      endpointMark1At125 totalAt127 (by decide)
  have totalAt123 : markedEndpointPart 1 123 121 = 3215221689232 :=
    certifiedMarkedConcat 1 123 2 119
      86153636576 3129068052656 3215221689232
      endpointMark1At123 totalAt125 (by decide)
  have totalAt121 : markedEndpointPart 1 121 123 = 3303173176604 :=
    certifiedMarkedConcat 1 121 2 121
      87951487372 3215221689232 3303173176604
      endpointMark1At121 totalAt123 (by decide)
  have totalAt119 : markedEndpointPart 1 119 125 = 3392902964093 :=
    certifiedMarkedConcat 1 119 2 123
      89729787489 3303173176604 3392902964093
      endpointMark1At119 totalAt121 (by decide)
  have totalAt117 : markedEndpointPart 1 117 127 = 3484648388640 :=
    certifiedMarkedConcat 1 117 2 125
      91745424547 3392902964093 3484648388640
      endpointMark1At117 totalAt119 (by decide)
  have totalAt115 : markedEndpointPart 1 115 129 = 3578422106912 :=
    certifiedMarkedConcat 1 115 2 127
      93773718272 3484648388640 3578422106912
      endpointMark1At115 totalAt117 (by decide)
  have totalAt113 : markedEndpointPart 1 113 131 = 3674438433794 :=
    certifiedMarkedConcat 1 113 2 129
      96016326882 3578422106912 3674438433794
      endpointMark1At113 totalAt115 (by decide)
  have totalAt111 : markedEndpointPart 1 111 133 = 3772780875628 :=
    certifiedMarkedConcat 1 111 2 131
      98342441834 3674438433794 3772780875628
      endpointMark1At111 totalAt113 (by decide)
  have totalAt109 : markedEndpointPart 1 109 135 = 3873564705068 :=
    certifiedMarkedConcat 1 109 2 133
      100783829440 3772780875628 3873564705068
      endpointMark1At109 totalAt111 (by decide)
  have totalAt107 : markedEndpointPart 1 107 137 = 3976969919636 :=
    certifiedMarkedConcat 1 107 2 135
      103405214568 3873564705068 3976969919636
      endpointMark1At107 totalAt109 (by decide)
  have totalAt105 : markedEndpointPart 1 105 139 = 4083046058972 :=
    certifiedMarkedConcat 1 105 2 137
      106076139336 3976969919636 4083046058972
      endpointMark1At105 totalAt107 (by decide)
  have totalAt103 : markedEndpointPart 1 103 141 = 4192010092707 :=
    certifiedMarkedConcat 1 103 2 139
      108964033735 4083046058972 4192010092707
      endpointMark1At103 totalAt105 (by decide)
  have totalAt101 : markedEndpointPart 1 101 143 = 4303974507620 :=
    certifiedMarkedConcat 1 101 2 141
      111964414913 4192010092707 4303974507620
      endpointMark1At101 totalAt103 (by decide)
  have totalAt99 : markedEndpointPart 1 99 145 = 4419083074129 :=
    certifiedMarkedConcat 1 99 2 143
      115108566509 4303974507620 4419083074129
      endpointMark1At99 totalAt101 (by decide)
  have totalAt97 : markedEndpointPart 1 97 147 = 4537503569408 :=
    certifiedMarkedConcat 1 97 2 145
      118420495279 4419083074129 4537503569408
      endpointMark1At97 totalAt99 (by decide)
  have totalAt95 : markedEndpointPart 1 95 149 = 4659395022016 :=
    certifiedMarkedConcat 1 95 2 147
      121891452608 4537503569408 4659395022016
      endpointMark1At95 totalAt97 (by decide)
  have totalAt93 : markedEndpointPart 1 93 151 = 4785048969688 :=
    certifiedMarkedConcat 1 93 2 149
      125653947672 4659395022016 4785048969688
      endpointMark1At93 totalAt95 (by decide)
  have totalAt91 : markedEndpointPart 1 91 153 = 4914493665732 :=
    certifiedMarkedConcat 1 91 2 151
      129444696044 4785048969688 4914493665732
      endpointMark1At91 totalAt93 (by decide)
  have totalAt89 : markedEndpointPart 1 89 155 = 5047971215738 :=
    certifiedMarkedConcat 1 89 2 153
      133477550006 4914493665732 5047971215738
      endpointMark1At89 totalAt91 (by decide)
  have totalAt87 : markedEndpointPart 1 87 157 = 5185695123189 :=
    certifiedMarkedConcat 1 87 2 155
      137723907451 5047971215738 5185695123189
      endpointMark1At87 totalAt89 (by decide)
  have totalAt85 : markedEndpointPart 1 85 159 = 5327844948465 :=
    certifiedMarkedConcat 1 85 2 157
      142149825276 5185695123189 5327844948465
      endpointMark1At85 totalAt87 (by decide)
  have totalAt83 : markedEndpointPart 1 83 161 = 5474718789791 :=
    certifiedMarkedConcat 1 83 2 159
      146873841326 5327844948465 5474718789791
      endpointMark1At83 totalAt85 (by decide)
  have totalAt81 : markedEndpointPart 1 81 163 = 5626525996459 :=
    certifiedMarkedConcat 1 81 2 161
      151807206668 5474718789791 5626525996459
      endpointMark1At81 totalAt83 (by decide)
  have totalAt79 : markedEndpointPart 1 79 165 = 5783668037876 :=
    certifiedMarkedConcat 1 79 2 163
      157142041417 5626525996459 5783668037876
      endpointMark1At79 totalAt81 (by decide)
  have totalAt77 : markedEndpointPart 1 77 167 = 5946380235771 :=
    certifiedMarkedConcat 1 77 2 165
      162712197895 5783668037876 5946380235771
      endpointMark1At77 totalAt79 (by decide)
  have totalAt75 : markedEndpointPart 1 75 169 = 6114992609439 :=
    certifiedMarkedConcat 1 75 2 167
      168612373668 5946380235771 6114992609439
      endpointMark1At75 totalAt77 (by decide)
  have totalAt73 : markedEndpointPart 1 73 171 = 6289839795786 :=
    certifiedMarkedConcat 1 73 2 169
      174847186347 6114992609439 6289839795786
      endpointMark1At73 totalAt75 (by decide)
  have totalAt71 : markedEndpointPart 1 71 173 = 6471275552335 :=
    certifiedMarkedConcat 1 71 2 171
      181435756549 6289839795786 6471275552335
      endpointMark1At71 totalAt73 (by decide)
  have totalAt69 : markedEndpointPart 1 69 175 = 6659680378831 :=
    certifiedMarkedConcat 1 69 2 173
      188404826496 6471275552335 6659680378831
      endpointMark1At69 totalAt71 (by decide)
  have totalAt67 : markedEndpointPart 1 67 177 = 6855466968445 :=
    certifiedMarkedConcat 1 67 2 175
      195786589614 6659680378831 6855466968445
      endpointMark1At67 totalAt69 (by decide)
  have totalAt65 : markedEndpointPart 1 65 179 = 7059085015669 :=
    certifiedMarkedConcat 1 65 2 177
      203618047224 6855466968445 7059085015669
      endpointMark1At65 totalAt67 (by decide)
  have totalAt63 : markedEndpointPart 1 63 181 = 7271026181892 :=
    certifiedMarkedConcat 1 63 2 179
      211941166223 7059085015669 7271026181892
      endpointMark1At63 totalAt65 (by decide)
  have totalAt61 : markedEndpointPart 1 61 183 = 7491829636653 :=
    certifiedMarkedConcat 1 61 2 181
      220803454761 7271026181892 7491829636653
      endpointMark1At61 totalAt63 (by decide)
  have totalAt59 : markedEndpointPart 1 59 185 = 7722088449664 :=
    certifiedMarkedConcat 1 59 2 183
      230258813011 7491829636653 7722088449664
      endpointMark1At59 totalAt61 (by decide)
  have totalAt57 : markedEndpointPart 1 57 187 = 7962457060324 :=
    certifiedMarkedConcat 1 57 2 185
      240368610660 7722088449664 7962457060324
      endpointMark1At57 totalAt59 (by decide)
  have totalAt55 : markedEndpointPart 1 55 189 = 8213660086073 :=
    certifiedMarkedConcat 1 55 2 187
      251203025749 7962457060324 8213660086073
      endpointMark1At55 totalAt57 (by decide)
  have totalAt53 : markedEndpointPart 1 53 191 = 8376528959688 :=
    certifiedMarkedConcat 1 53 2 189
      162868873615 8213660086073 8376528959688
      endpointMark1At53 totalAt55 (by decide)
  exact (markedEndpoint_whole 1).symm.trans totalAt53

private theorem endpointPairTotal1 : analyticPairWord 1 ⟨0, by decide⟩=242839252440 := by
  have totalAt684 : pairEndpointPart 1 ⟨0, by decide⟩ 684 8 = 278310020 :=
    endpointPair1At684
  have totalAt666 : pairEndpointPart 1 ⟨0, by decide⟩ 666 26 = 4184398500 :=
    (pairEndpoint_split 1 ⟨0, by decide⟩ 666 18 8).trans
      ((congrArg₂ (fun x y : ℤ => x+y) endpointPair1At666 totalAt684).trans (by decide))
  have totalAt648 : pairEndpointPart 1 ⟨0, by decide⟩ 648 44 = 6988072783 :=
    (pairEndpoint_split 1 ⟨0, by decide⟩ 648 18 26).trans
      ((congrArg₂ (fun x y : ℤ => x+y) endpointPair1At648 totalAt666).trans (by decide))
  have totalAt630 : pairEndpointPart 1 ⟨0, by decide⟩ 630 62 = 12259093642 :=
    (pairEndpoint_split 1 ⟨0, by decide⟩ 630 18 44).trans
      ((congrArg₂ (fun x y : ℤ => x+y) endpointPair1At630 totalAt648).trans (by decide))
  have totalAt612 : pairEndpointPart 1 ⟨0, by decide⟩ 612 80 = 15164345749 :=
    (pairEndpoint_split 1 ⟨0, by decide⟩ 612 18 62).trans
      ((congrArg₂ (fun x y : ℤ => x+y) endpointPair1At612 totalAt630).trans (by decide))
  have totalAt594 : pairEndpointPart 1 ⟨0, by decide⟩ 594 98 = 20816246815 :=
    (pairEndpoint_split 1 ⟨0, by decide⟩ 594 18 80).trans
      ((congrArg₂ (fun x y : ℤ => x+y) endpointPair1At594 totalAt612).trans (by decide))
  have totalAt576 : pairEndpointPart 1 ⟨0, by decide⟩ 576 116 = 24522072970 :=
    (pairEndpoint_split 1 ⟨0, by decide⟩ 576 18 98).trans
      ((congrArg₂ (fun x y : ℤ => x+y) endpointPair1At576 totalAt594).trans (by decide))
  have totalAt558 : pairEndpointPart 1 ⟨0, by decide⟩ 558 134 = 29495179554 :=
    (pairEndpoint_split 1 ⟨0, by decide⟩ 558 18 116).trans
      ((congrArg₂ (fun x y : ℤ => x+y) endpointPair1At558 totalAt576).trans (by decide))
  have totalAt540 : pairEndpointPart 1 ⟨0, by decide⟩ 540 152 = 35955179044 :=
    (pairEndpoint_split 1 ⟨0, by decide⟩ 540 18 134).trans
      ((congrArg₂ (fun x y : ℤ => x+y) endpointPair1At540 totalAt558).trans (by decide))
  have totalAt522 : pairEndpointPart 1 ⟨0, by decide⟩ 522 170 = 39370386917 :=
    (pairEndpoint_split 1 ⟨0, by decide⟩ 522 18 152).trans
      ((congrArg₂ (fun x y : ℤ => x+y) endpointPair1At522 totalAt540).trans (by decide))
  have totalAt504 : pairEndpointPart 1 ⟨0, by decide⟩ 504 188 = 48152012347 :=
    (pairEndpoint_split 1 ⟨0, by decide⟩ 504 18 170).trans
      ((congrArg₂ (fun x y : ℤ => x+y) endpointPair1At504 totalAt522).trans (by decide))
  have totalAt486 : pairEndpointPart 1 ⟨0, by decide⟩ 486 206 = 51238480074 :=
    (pairEndpoint_split 1 ⟨0, by decide⟩ 486 18 188).trans
      ((congrArg₂ (fun x y : ℤ => x+y) endpointPair1At486 totalAt504).trans (by decide))
  have totalAt468 : pairEndpointPart 1 ⟨0, by decide⟩ 468 224 = 57139257888 :=
    (pairEndpoint_split 1 ⟨0, by decide⟩ 468 18 206).trans
      ((congrArg₂ (fun x y : ℤ => x+y) endpointPair1At468 totalAt486).trans (by decide))
  have totalAt450 : pairEndpointPart 1 ⟨0, by decide⟩ 450 242 = 67127252210 :=
    (pairEndpoint_split 1 ⟨0, by decide⟩ 450 18 224).trans
      ((congrArg₂ (fun x y : ℤ => x+y) endpointPair1At450 totalAt468).trans (by decide))
  have totalAt432 : pairEndpointPart 1 ⟨0, by decide⟩ 432 260 = 69557892906 :=
    (pairEndpoint_split 1 ⟨0, by decide⟩ 432 18 242).trans
      ((congrArg₂ (fun x y : ℤ => x+y) endpointPair1At432 totalAt450).trans (by decide))
  have totalAt414 : pairEndpointPart 1 ⟨0, by decide⟩ 414 278 = 77111945250 :=
    (pairEndpoint_split 1 ⟨0, by decide⟩ 414 18 260).trans
      ((congrArg₂ (fun x y : ℤ => x+y) endpointPair1At414 totalAt432).trans (by decide))
  have totalAt396 : pairEndpointPart 1 ⟨0, by decide⟩ 396 296 = 86314809943 :=
    (pairEndpoint_split 1 ⟨0, by decide⟩ 396 18 278).trans
      ((congrArg₂ (fun x y : ℤ => x+y) endpointPair1At396 totalAt414).trans (by decide))
  have totalAt378 : pairEndpointPart 1 ⟨0, by decide⟩ 378 314 = 89405895549 :=
    (pairEndpoint_split 1 ⟨0, by decide⟩ 378 18 296).trans
      ((congrArg₂ (fun x y : ℤ => x+y) endpointPair1At378 totalAt396).trans (by decide))
  have totalAt360 : pairEndpointPart 1 ⟨0, by decide⟩ 360 332 = 97886029317 :=
    (pairEndpoint_split 1 ⟨0, by decide⟩ 360 18 314).trans
      ((congrArg₂ (fun x y : ℤ => x+y) endpointPair1At360 totalAt378).trans (by decide))
  have totalAt342 : pairEndpointPart 1 ⟨0, by decide⟩ 342 350 = 107067842317 :=
    (pairEndpoint_split 1 ⟨0, by decide⟩ 342 18 332).trans
      ((congrArg₂ (fun x y : ℤ => x+y) endpointPair1At342 totalAt360).trans (by decide))
  have totalAt324 : pairEndpointPart 1 ⟨0, by decide⟩ 324 368 = 110615477954 :=
    (pairEndpoint_split 1 ⟨0, by decide⟩ 324 18 350).trans
      ((congrArg₂ (fun x y : ℤ => x+y) endpointPair1At324 totalAt342).trans (by decide))
  have totalAt306 : pairEndpointPart 1 ⟨0, by decide⟩ 306 386 = 119553675745 :=
    (pairEndpoint_split 1 ⟨0, by decide⟩ 306 18 368).trans
      ((congrArg₂ (fun x y : ℤ => x+y) endpointPair1At306 totalAt324).trans (by decide))
  have totalAt288 : pairEndpointPart 1 ⟨0, by decide⟩ 288 404 = 129165812937 :=
    (pairEndpoint_split 1 ⟨0, by decide⟩ 288 18 386).trans
      ((congrArg₂ (fun x y : ℤ => x+y) endpointPair1At288 totalAt306).trans (by decide))
  have totalAt270 : pairEndpointPart 1 ⟨0, by decide⟩ 270 422 = 132592600021 :=
    (pairEndpoint_split 1 ⟨0, by decide⟩ 270 18 404).trans
      ((congrArg₂ (fun x y : ℤ => x+y) endpointPair1At270 totalAt288).trans (by decide))
  have totalAt252 : pairEndpointPart 1 ⟨0, by decide⟩ 252 440 = 141481615152 :=
    (pairEndpoint_split 1 ⟨0, by decide⟩ 252 18 422).trans
      ((congrArg₂ (fun x y : ℤ => x+y) endpointPair1At252 totalAt270).trans (by decide))
  have totalAt234 : pairEndpointPart 1 ⟨0, by decide⟩ 234 458 = 152922147583 :=
    (pairEndpoint_split 1 ⟨0, by decide⟩ 234 18 440).trans
      ((congrArg₂ (fun x y : ℤ => x+y) endpointPair1At234 totalAt252).trans (by decide))
  have totalAt216 : pairEndpointPart 1 ⟨0, by decide⟩ 216 476 = 156027730671 :=
    (pairEndpoint_split 1 ⟨0, by decide⟩ 216 18 458).trans
      ((congrArg₂ (fun x y : ℤ => x+y) endpointPair1At216 totalAt234).trans (by decide))
  have totalAt198 : pairEndpointPart 1 ⟨0, by decide⟩ 198 494 = 164399446728 :=
    (pairEndpoint_split 1 ⟨0, by decide⟩ 198 18 476).trans
      ((congrArg₂ (fun x y : ℤ => x+y) endpointPair1At198 totalAt216).trans (by decide))
  have totalAt180 : pairEndpointPart 1 ⟨0, by decide⟩ 180 512 = 178343669241 :=
    (pairEndpoint_split 1 ⟨0, by decide⟩ 180 18 494).trans
      ((congrArg₂ (fun x y : ℤ => x+y) endpointPair1At180 totalAt198).trans (by decide))
  have totalAt162 : pairEndpointPart 1 ⟨0, by decide⟩ 162 530 = 180477618830 :=
    (pairEndpoint_split 1 ⟨0, by decide⟩ 162 18 512).trans
      ((congrArg₂ (fun x y : ℤ => x+y) endpointPair1At162 totalAt180).trans (by decide))
  have totalAt144 : pairEndpointPart 1 ⟨0, by decide⟩ 144 548 = 187866209429 :=
    (pairEndpoint_split 1 ⟨0, by decide⟩ 144 18 530).trans
      ((congrArg₂ (fun x y : ℤ => x+y) endpointPair1At144 totalAt162).trans (by decide))
  have totalAt126 : pairEndpointPart 1 ⟨0, by decide⟩ 126 566 = 201645143468 :=
    (pairEndpoint_split 1 ⟨0, by decide⟩ 126 18 548).trans
      ((congrArg₂ (fun x y : ℤ => x+y) endpointPair1At126 totalAt144).trans (by decide))
  have totalAt108 : pairEndpointPart 1 ⟨0, by decide⟩ 108 584 = 206885795781 :=
    (pairEndpoint_split 1 ⟨0, by decide⟩ 108 18 566).trans
      ((congrArg₂ (fun x y : ℤ => x+y) endpointPair1At108 totalAt126).trans (by decide))
  have totalAt90 : pairEndpointPart 1 ⟨0, by decide⟩ 90 602 = 212931421047 :=
    (pairEndpoint_split 1 ⟨0, by decide⟩ 90 18 584).trans
      ((congrArg₂ (fun x y : ℤ => x+y) endpointPair1At90 totalAt108).trans (by decide))
  have totalAt72 : pairEndpointPart 1 ⟨0, by decide⟩ 72 620 = 224971824306 :=
    (pairEndpoint_split 1 ⟨0, by decide⟩ 72 18 602).trans
      ((congrArg₂ (fun x y : ℤ => x+y) endpointPair1At72 totalAt90).trans (by decide))
  have totalAt54 : pairEndpointPart 1 ⟨0, by decide⟩ 54 638 = 234889148655 :=
    (pairEndpoint_split 1 ⟨0, by decide⟩ 54 18 620).trans
      ((congrArg₂ (fun x y : ℤ => x+y) endpointPair1At54 totalAt72).trans (by decide))
  have totalAt36 : pairEndpointPart 1 ⟨0, by decide⟩ 36 656 = 235969096868 :=
    (pairEndpoint_split 1 ⟨0, by decide⟩ 36 18 638).trans
      ((congrArg₂ (fun x y : ℤ => x+y) endpointPair1At36 totalAt54).trans (by decide))
  have totalAt18 : pairEndpointPart 1 ⟨0, by decide⟩ 18 674 = 238500733626 :=
    (pairEndpoint_split 1 ⟨0, by decide⟩ 18 18 656).trans
      ((congrArg₂ (fun x y : ℤ => x+y) endpointPair1At18 totalAt36).trans (by decide))
  have totalAt0 : pairEndpointPart 1 ⟨0, by decide⟩ 0 692 = 242839252440 :=
    (pairEndpoint_split 1 ⟨0, by decide⟩ 0 18 674).trans
      ((congrArg₂ (fun x y : ℤ => x+y) endpointPair1At0 totalAt18).trans (by decide))
  exact (pairEndpoint_whole 1 ⟨0, by decide⟩).symm.trans totalAt0

private theorem checkedCost1 : signedEndpointCost 1 ⟨0, by decide⟩=8792518573535088 := by
  change (1081:ℤ)*((analyticMarkedFor packedPower 1:ℤ)-analyticPairWord 1 ⟨0, by decide⟩)=8792518573535088
  exact (congrArg₂ (fun mark : ℕ => fun refund : ℤ => (1081:ℤ)*((mark:ℤ)-refund))
    endpointMarkTotal1 endpointPairTotal1).trans (by decide)

private theorem endpointMarkTotal13 : analyticMarkedFor packedPower 13=8376036131274 := by
  have totalAt241 : markedEndpointPart 13 241 3 = 47177862782 :=
    endpointMark13At241
  have totalAt237 : markedEndpointPart 13 237 7 = 109917980772 :=
    certifiedMarkedConcat 13 237 4 3
      62740117990 47177862782 109917980772
      endpointMark13At237 totalAt241 (by decide)
  have totalAt233 : markedEndpointPart 13 233 11 = 172845411958 :=
    certifiedMarkedConcat 13 233 4 7
      62927431186 109917980772 172845411958
      endpointMark13At233 totalAt237 (by decide)
  have totalAt231 : markedEndpointPart 13 231 13 = 204387201662 :=
    certifiedMarkedConcat 13 231 2 11
      31541789704 172845411958 204387201662
      endpointMark13At231 totalAt233 (by decide)
  have totalAt229 : markedEndpointPart 13 229 15 = 235999940009 :=
    certifiedMarkedConcat 13 229 2 13
      31612738347 204387201662 235999940009
      endpointMark13At229 totalAt231 (by decide)
  have totalAt227 : markedEndpointPart 13 227 17 = 267699002062 :=
    certifiedMarkedConcat 13 227 2 15
      31699062053 235999940009 267699002062
      endpointMark13At227 totalAt229 (by decide)
  have totalAt225 : markedEndpointPart 13 225 19 = 299509209252 :=
    certifiedMarkedConcat 13 225 2 17
      31810207190 267699002062 299509209252
      endpointMark13At225 totalAt227 (by decide)
  have totalAt223 : markedEndpointPart 13 223 21 = 331488909941 :=
    certifiedMarkedConcat 13 223 2 19
      31979700689 299509209252 331488909941
      endpointMark13At223 totalAt225 (by decide)
  have totalAt221 : markedEndpointPart 13 221 23 = 363679277636 :=
    certifiedMarkedConcat 13 221 2 21
      32190367695 331488909941 363679277636
      endpointMark13At221 totalAt223 (by decide)
  have totalAt219 : markedEndpointPart 13 219 25 = 396323388668 :=
    certifiedMarkedConcat 13 219 2 23
      32644111032 363679277636 396323388668
      endpointMark13At219 totalAt221 (by decide)
  have totalAt217 : markedEndpointPart 13 217 27 = 429703035457 :=
    certifiedMarkedConcat 13 217 2 25
      33379646789 396323388668 429703035457
      endpointMark13At217 totalAt219 (by decide)
  have totalAt215 : markedEndpointPart 13 215 29 = 464057281829 :=
    certifiedMarkedConcat 13 215 2 27
      34354246372 429703035457 464057281829
      endpointMark13At215 totalAt217 (by decide)
  have totalAt213 : markedEndpointPart 13 213 31 = 499496719439 :=
    certifiedMarkedConcat 13 213 2 29
      35439437610 464057281829 499496719439
      endpointMark13At213 totalAt215 (by decide)
  have totalAt211 : markedEndpointPart 13 211 33 = 536087666941 :=
    certifiedMarkedConcat 13 211 2 31
      36590947502 499496719439 536087666941
      endpointMark13At211 totalAt213 (by decide)
  have totalAt209 : markedEndpointPart 13 209 35 = 573858908814 :=
    certifiedMarkedConcat 13 209 2 33
      37771241873 536087666941 573858908814
      endpointMark13At209 totalAt211 (by decide)
  have totalAt207 : markedEndpointPart 13 207 37 = 612802289695 :=
    certifiedMarkedConcat 13 207 2 35
      38943380881 573858908814 612802289695
      endpointMark13At207 totalAt209 (by decide)
  have totalAt205 : markedEndpointPart 13 205 39 = 652830114884 :=
    certifiedMarkedConcat 13 205 2 37
      40027825189 612802289695 652830114884
      endpointMark13At205 totalAt207 (by decide)
  have totalAt203 : markedEndpointPart 13 203 41 = 693839877919 :=
    certifiedMarkedConcat 13 203 2 39
      41009763035 652830114884 693839877919
      endpointMark13At203 totalAt205 (by decide)
  have totalAt201 : markedEndpointPart 13 201 43 = 735851336409 :=
    certifiedMarkedConcat 13 201 2 41
      42011458490 693839877919 735851336409
      endpointMark13At201 totalAt203 (by decide)
  have totalAt199 : markedEndpointPart 13 199 45 = 778743910770 :=
    certifiedMarkedConcat 13 199 2 43
      42892574361 735851336409 778743910770
      endpointMark13At199 totalAt201 (by decide)
  have totalAt197 : markedEndpointPart 13 197 47 = 822572874603 :=
    certifiedMarkedConcat 13 197 2 45
      43828963833 778743910770 822572874603
      endpointMark13At197 totalAt199 (by decide)
  have totalAt195 : markedEndpointPart 13 195 49 = 867413164992 :=
    certifiedMarkedConcat 13 195 2 47
      44840290389 822572874603 867413164992
      endpointMark13At195 totalAt197 (by decide)
  have totalAt193 : markedEndpointPart 13 193 51 = 913295943004 :=
    certifiedMarkedConcat 13 193 2 49
      45882778012 867413164992 913295943004
      endpointMark13At193 totalAt195 (by decide)
  have totalAt191 : markedEndpointPart 13 191 53 = 960229140807 :=
    certifiedMarkedConcat 13 191 2 51
      46933197803 913295943004 960229140807
      endpointMark13At191 totalAt193 (by decide)
  have totalAt189 : markedEndpointPart 13 189 55 = 1008062241879 :=
    certifiedMarkedConcat 13 189 2 53
      47833101072 960229140807 1008062241879
      endpointMark13At189 totalAt191 (by decide)
  have totalAt187 : markedEndpointPart 13 187 57 = 1056896625278 :=
    certifiedMarkedConcat 13 187 2 55
      48834383399 1008062241879 1056896625278
      endpointMark13At187 totalAt189 (by decide)
  have totalAt185 : markedEndpointPart 13 185 59 = 1106643330403 :=
    certifiedMarkedConcat 13 185 2 57
      49746705125 1056896625278 1106643330403
      endpointMark13At185 totalAt187 (by decide)
  have totalAt183 : markedEndpointPart 13 183 61 = 1157431952643 :=
    certifiedMarkedConcat 13 183 2 59
      50788622240 1106643330403 1157431952643
      endpointMark13At183 totalAt185 (by decide)
  have totalAt181 : markedEndpointPart 13 181 63 = 1209255835364 :=
    certifiedMarkedConcat 13 181 2 61
      51823882721 1157431952643 1209255835364
      endpointMark13At181 totalAt183 (by decide)
  have totalAt179 : markedEndpointPart 13 179 65 = 1262028946905 :=
    certifiedMarkedConcat 13 179 2 63
      52773111541 1209255835364 1262028946905
      endpointMark13At179 totalAt181 (by decide)
  have totalAt177 : markedEndpointPart 13 177 67 = 1315975576571 :=
    certifiedMarkedConcat 13 177 2 65
      53946629666 1262028946905 1315975576571
      endpointMark13At177 totalAt179 (by decide)
  have totalAt175 : markedEndpointPart 13 175 69 = 1370884504382 :=
    certifiedMarkedConcat 13 175 2 67
      54908927811 1315975576571 1370884504382
      endpointMark13At175 totalAt177 (by decide)
  have totalAt173 : markedEndpointPart 13 173 71 = 1426892506492 :=
    certifiedMarkedConcat 13 173 2 69
      56008002110 1370884504382 1426892506492
      endpointMark13At173 totalAt175 (by decide)
  have totalAt171 : markedEndpointPart 13 171 73 = 1483992779814 :=
    certifiedMarkedConcat 13 171 2 71
      57100273322 1426892506492 1483992779814
      endpointMark13At171 totalAt173 (by decide)
  have totalAt169 : markedEndpointPart 13 169 75 = 1542108053644 :=
    certifiedMarkedConcat 13 169 2 73
      58115273830 1483992779814 1542108053644
      endpointMark13At169 totalAt171 (by decide)
  have totalAt167 : markedEndpointPart 13 167 77 = 1601463045570 :=
    certifiedMarkedConcat 13 167 2 75
      59354991926 1542108053644 1601463045570
      endpointMark13At167 totalAt169 (by decide)
  have totalAt165 : markedEndpointPart 13 165 79 = 1661854052580 :=
    certifiedMarkedConcat 13 165 2 77
      60391007010 1601463045570 1661854052580
      endpointMark13At165 totalAt167 (by decide)
  have totalAt163 : markedEndpointPart 13 163 81 = 1723534818789 :=
    certifiedMarkedConcat 13 163 2 79
      61680766209 1661854052580 1723534818789
      endpointMark13At163 totalAt165 (by decide)
  have totalAt161 : markedEndpointPart 13 161 83 = 1786276111646 :=
    certifiedMarkedConcat 13 161 2 81
      62741292857 1723534818789 1786276111646
      endpointMark13At161 totalAt163 (by decide)
  have totalAt159 : markedEndpointPart 13 159 85 = 1850360723519 :=
    certifiedMarkedConcat 13 159 2 83
      64084611873 1786276111646 1850360723519
      endpointMark13At159 totalAt161 (by decide)
  have totalAt157 : markedEndpointPart 13 157 87 = 1915535828552 :=
    certifiedMarkedConcat 13 157 2 85
      65175105033 1850360723519 1915535828552
      endpointMark13At157 totalAt159 (by decide)
  have totalAt155 : markedEndpointPart 13 155 89 = 1981843502625 :=
    certifiedMarkedConcat 13 155 2 87
      66307674073 1915535828552 1981843502625
      endpointMark13At155 totalAt157 (by decide)
  have totalAt153 : markedEndpointPart 13 153 91 = 2049544931727 :=
    certifiedMarkedConcat 13 153 2 89
      67701429102 1981843502625 2049544931727
      endpointMark13At153 totalAt155 (by decide)
  have totalAt151 : markedEndpointPart 13 151 93 = 2118413761943 :=
    certifiedMarkedConcat 13 151 2 91
      68868830216 2049544931727 2118413761943
      endpointMark13At151 totalAt153 (by decide)
  have totalAt149 : markedEndpointPart 13 149 95 = 2188613245591 :=
    certifiedMarkedConcat 13 149 2 93
      70199483648 2118413761943 2188613245591
      endpointMark13At149 totalAt151 (by decide)
  have totalAt147 : markedEndpointPart 13 147 97 = 2260150619750 :=
    certifiedMarkedConcat 13 147 2 95
      71537374159 2188613245591 2260150619750
      endpointMark13At147 totalAt149 (by decide)
  have totalAt145 : markedEndpointPart 13 145 99 = 2332887872601 :=
    certifiedMarkedConcat 13 145 2 97
      72737252851 2260150619750 2332887872601
      endpointMark13At145 totalAt147 (by decide)
  have totalAt143 : markedEndpointPart 13 143 101 = 2406906938407 :=
    certifiedMarkedConcat 13 143 2 99
      74019065806 2332887872601 2406906938407
      endpointMark13At143 totalAt145 (by decide)
  have totalAt141 : markedEndpointPart 13 141 103 = 2481893722501 :=
    certifiedMarkedConcat 13 141 2 101
      74986784094 2406906938407 2481893722501
      endpointMark13At141 totalAt143 (by decide)
  have totalAt139 : markedEndpointPart 13 139 105 = 2558056264620 :=
    certifiedMarkedConcat 13 139 2 103
      76162542119 2481893722501 2558056264620
      endpointMark13At139 totalAt141 (by decide)
  have totalAt137 : markedEndpointPart 13 137 107 = 2635059153701 :=
    certifiedMarkedConcat 13 137 2 105
      77002889081 2558056264620 2635059153701
      endpointMark13At137 totalAt139 (by decide)
  have totalAt135 : markedEndpointPart 13 135 109 = 2713297195465 :=
    certifiedMarkedConcat 13 135 2 107
      78238041764 2635059153701 2713297195465
      endpointMark13At135 totalAt137 (by decide)
  have totalAt133 : markedEndpointPart 13 133 111 = 2792444153180 :=
    certifiedMarkedConcat 13 133 2 109
      79146957715 2713297195465 2792444153180
      endpointMark13At133 totalAt135 (by decide)
  have totalAt131 : markedEndpointPart 13 131 113 = 2872926839276 :=
    certifiedMarkedConcat 13 131 2 111
      80482686096 2792444153180 2872926839276
      endpointMark13At131 totalAt133 (by decide)
  have totalAt129 : markedEndpointPart 13 129 115 = 2954529905648 :=
    certifiedMarkedConcat 13 129 2 113
      81603066372 2872926839276 2954529905648
      endpointMark13At129 totalAt131 (by decide)
  have totalAt127 : markedEndpointPart 13 127 117 = 3037675337948 :=
    certifiedMarkedConcat 13 127 2 115
      83145432300 2954529905648 3037675337948
      endpointMark13At127 totalAt129 (by decide)
  have totalAt125 : markedEndpointPart 13 125 119 = 3122331819338 :=
    certifiedMarkedConcat 13 125 2 117
      84656481390 3037675337948 3122331819338
      endpointMark13At125 totalAt127 (by decide)
  have totalAt123 : markedEndpointPart 13 123 121 = 3208601812680 :=
    certifiedMarkedConcat 13 123 2 119
      86269993342 3122331819338 3208601812680
      endpointMark13At123 totalAt125 (by decide)
  have totalAt121 : markedEndpointPart 13 121 123 = 3296729338687 :=
    certifiedMarkedConcat 13 121 2 121
      88127526007 3208601812680 3296729338687
      endpointMark13At121 totalAt123 (by decide)
  have totalAt119 : markedEndpointPart 13 119 125 = 3386584346043 :=
    certifiedMarkedConcat 13 119 2 123
      89855007356 3296729338687 3386584346043
      endpointMark13At119 totalAt121 (by decide)
  have totalAt117 : markedEndpointPart 13 117 127 = 3478511537556 :=
    certifiedMarkedConcat 13 117 2 125
      91927191513 3386584346043 3478511537556
      endpointMark13At117 totalAt119 (by decide)
  have totalAt115 : markedEndpointPart 13 115 129 = 3572419401715 :=
    certifiedMarkedConcat 13 115 2 127
      93907864159 3478511537556 3572419401715
      endpointMark13At115 totalAt117 (by decide)
  have totalAt113 : markedEndpointPart 13 113 131 = 3668623474875 :=
    certifiedMarkedConcat 13 113 2 129
      96204073160 3572419401715 3668623474875
      endpointMark13At113 totalAt115 (by decide)
  have totalAt111 : markedEndpointPart 13 111 133 = 3767154781687 :=
    certifiedMarkedConcat 13 111 2 131
      98531306812 3668623474875 3767154781687
      endpointMark13At111 totalAt113 (by decide)
  have totalAt109 : markedEndpointPart 13 109 135 = 3868132460625 :=
    certifiedMarkedConcat 13 109 2 133
      100977678938 3767154781687 3868132460625
      endpointMark13At109 totalAt111 (by decide)
  have totalAt107 : markedEndpointPart 13 107 137 = 3971770993678 :=
    certifiedMarkedConcat 13 107 2 135
      103638533053 3868132460625 3971770993678
      endpointMark13At107 totalAt109 (by decide)
  have totalAt105 : markedEndpointPart 13 105 139 = 4078047134026 :=
    certifiedMarkedConcat 13 105 2 137
      106276140348 3971770993678 4078047134026
      endpointMark13At105 totalAt107 (by decide)
  have totalAt103 : markedEndpointPart 13 103 141 = 4187248672367 :=
    certifiedMarkedConcat 13 103 2 139
      109201538341 4078047134026 4187248672367
      endpointMark13At103 totalAt105 (by decide)
  have totalAt101 : markedEndpointPart 13 101 143 = 4299451258920 :=
    certifiedMarkedConcat 13 101 2 141
      112202586553 4187248672367 4299451258920
      endpointMark13At101 totalAt103 (by decide)
  have totalAt99 : markedEndpointPart 13 99 145 = 4414801618283 :=
    certifiedMarkedConcat 13 99 2 143
      115350359363 4299451258920 4414801618283
      endpointMark13At99 totalAt101 (by decide)
  have totalAt97 : markedEndpointPart 13 97 147 = 4533464839813 :=
    certifiedMarkedConcat 13 97 2 145
      118663221530 4414801618283 4533464839813
      endpointMark13At97 totalAt99 (by decide)
  have totalAt95 : markedEndpointPart 13 95 149 = 4655602634396 :=
    certifiedMarkedConcat 13 95 2 147
      122137794583 4533464839813 4655602634396
      endpointMark13At95 totalAt97 (by decide)
  have totalAt93 : markedEndpointPart 13 93 151 = 4781407107684 :=
    certifiedMarkedConcat 13 93 2 149
      125804473288 4655602634396 4781407107684
      endpointMark13At93 totalAt95 (by decide)
  have totalAt91 : markedEndpointPart 13 91 153 = 4910995610873 :=
    certifiedMarkedConcat 13 91 2 151
      129588503189 4781407107684 4910995610873
      endpointMark13At91 totalAt93 (by decide)
  have totalAt89 : markedEndpointPart 13 89 155 = 5044623799069 :=
    certifiedMarkedConcat 13 89 2 153
      133628188196 4910995610873 5044623799069
      endpointMark13At89 totalAt91 (by decide)
  have totalAt87 : markedEndpointPart 13 87 157 = 5182468657794 :=
    certifiedMarkedConcat 13 87 2 155
      137844858725 5044623799069 5182468657794
      endpointMark13At87 totalAt89 (by decide)
  have totalAt85 : markedEndpointPart 13 85 159 = 5324761956322 :=
    certifiedMarkedConcat 13 85 2 157
      142293298528 5182468657794 5324761956322
      endpointMark13At85 totalAt87 (by decide)
  have totalAt83 : markedEndpointPart 13 83 161 = 5471763622943 :=
    certifiedMarkedConcat 13 83 2 159
      147001666621 5324761956322 5471763622943
      endpointMark13At83 totalAt85 (by decide)
  have totalAt81 : markedEndpointPart 13 81 163 = 5623757271114 :=
    certifiedMarkedConcat 13 81 2 161
      151993648171 5471763622943 5623757271114
      endpointMark13At81 totalAt83 (by decide)
  have totalAt79 : markedEndpointPart 13 79 165 = 5781029563641 :=
    certifiedMarkedConcat 13 79 2 163
      157272292527 5623757271114 5781029563641
      endpointMark13At79 totalAt81 (by decide)
  have totalAt77 : markedEndpointPart 13 77 167 = 5943900274289 :=
    certifiedMarkedConcat 13 77 2 165
      162870710648 5781029563641 5943900274289
      endpointMark13At77 totalAt79 (by decide)
  have totalAt75 : markedEndpointPart 13 75 169 = 6112681707822 :=
    certifiedMarkedConcat 13 75 2 167
      168781433533 5943900274289 6112681707822
      endpointMark13At75 totalAt77 (by decide)
  have totalAt73 : markedEndpointPart 13 73 171 = 6287701492614 :=
    certifiedMarkedConcat 13 73 2 169
      175019784792 6112681707822 6287701492614
      endpointMark13At73 totalAt75 (by decide)
  have totalAt71 : markedEndpointPart 13 71 173 = 6469310616345 :=
    certifiedMarkedConcat 13 71 2 171
      181609123731 6287701492614 6469310616345
      endpointMark13At71 totalAt73 (by decide)
  have totalAt69 : markedEndpointPart 13 69 175 = 6657888517156 :=
    certifiedMarkedConcat 13 69 2 173
      188577900811 6469310616345 6657888517156
      endpointMark13At69 totalAt71 (by decide)
  have totalAt67 : markedEndpointPart 13 67 177 = 6853847474165 :=
    certifiedMarkedConcat 13 67 2 175
      195958957009 6657888517156 6853847474165
      endpointMark13At67 totalAt69 (by decide)
  have totalAt65 : markedEndpointPart 13 65 179 = 7057637001618 :=
    certifiedMarkedConcat 13 65 2 177
      203789527453 6853847474165 7057637001618
      endpointMark13At65 totalAt67 (by decide)
  have totalAt63 : markedEndpointPart 13 63 181 = 7269748659138 :=
    certifiedMarkedConcat 13 63 2 179
      212111657520 7057637001618 7269748659138
      endpointMark13At63 totalAt65 (by decide)
  have totalAt61 : markedEndpointPart 13 61 183 = 7490721541697 :=
    certifiedMarkedConcat 13 61 2 181
      220972882559 7269748659138 7490721541697
      endpointMark13At61 totalAt63 (by decide)
  have totalAt59 : markedEndpointPart 13 59 185 = 7721148648452 :=
    certifiedMarkedConcat 13 59 2 183
      230427106755 7490721541697 7721148648452
      endpointMark13At59 totalAt61 (by decide)
  have totalAt57 : markedEndpointPart 13 57 187 = 7961684343114 :=
    certifiedMarkedConcat 13 57 2 185
      240535694662 7721148648452 7961684343114
      endpointMark13At57 totalAt59 (by decide)
  have totalAt55 : markedEndpointPart 13 55 189 = 8213053160356 :=
    certifiedMarkedConcat 13 55 2 187
      251368817242 7961684343114 8213053160356
      endpointMark13At55 totalAt57 (by decide)
  have totalAt53 : markedEndpointPart 13 53 191 = 8376036131274 :=
    certifiedMarkedConcat 13 53 2 189
      162982970918 8213053160356 8376036131274
      endpointMark13At53 totalAt55 (by decide)
  exact (markedEndpoint_whole 13).symm.trans totalAt53

private theorem endpointPairTotal13 : analyticPairWord 1 ⟨6, by decide⟩=254244553658 := by
  have totalAt684 : pairEndpointPart 1 ⟨6, by decide⟩ 684 8 = 428039904 :=
    endpointPair13At684
  have totalAt666 : pairEndpointPart 1 ⟨6, by decide⟩ 666 26 = 4739906067 :=
    (pairEndpoint_split 1 ⟨6, by decide⟩ 666 18 8).trans
      ((congrArg₂ (fun x y : ℤ => x+y) endpointPair13At666 totalAt684).trans (by decide))
  have totalAt648 : pairEndpointPart 1 ⟨6, by decide⟩ 648 44 = 7849783066 :=
    (pairEndpoint_split 1 ⟨6, by decide⟩ 648 18 26).trans
      ((congrArg₂ (fun x y : ℤ => x+y) endpointPair13At648 totalAt666).trans (by decide))
  have totalAt630 : pairEndpointPart 1 ⟨6, by decide⟩ 630 62 = 13400601680 :=
    (pairEndpoint_split 1 ⟨6, by decide⟩ 630 18 44).trans
      ((congrArg₂ (fun x y : ℤ => x+y) endpointPair13At630 totalAt648).trans (by decide))
  have totalAt612 : pairEndpointPart 1 ⟨6, by decide⟩ 612 80 = 16620571533 :=
    (pairEndpoint_split 1 ⟨6, by decide⟩ 612 18 62).trans
      ((congrArg₂ (fun x y : ℤ => x+y) endpointPair13At612 totalAt630).trans (by decide))
  have totalAt594 : pairEndpointPart 1 ⟨6, by decide⟩ 594 98 = 22653553240 :=
    (pairEndpoint_split 1 ⟨6, by decide⟩ 594 18 80).trans
      ((congrArg₂ (fun x y : ℤ => x+y) endpointPair13At594 totalAt612).trans (by decide))
  have totalAt576 : pairEndpointPart 1 ⟨6, by decide⟩ 576 116 = 26649716348 :=
    (pairEndpoint_split 1 ⟨6, by decide⟩ 576 18 98).trans
      ((congrArg₂ (fun x y : ℤ => x+y) endpointPair13At576 totalAt594).trans (by decide))
  have totalAt558 : pairEndpointPart 1 ⟨6, by decide⟩ 558 134 = 31936160046 :=
    (pairEndpoint_split 1 ⟨6, by decide⟩ 558 18 116).trans
      ((congrArg₂ (fun x y : ℤ => x+y) endpointPair13At558 totalAt576).trans (by decide))
  have totalAt540 : pairEndpointPart 1 ⟨6, by decide⟩ 540 152 = 38609495716 :=
    (pairEndpoint_split 1 ⟨6, by decide⟩ 540 18 134).trans
      ((congrArg₂ (fun x y : ℤ => x+y) endpointPair13At540 totalAt558).trans (by decide))
  have totalAt522 : pairEndpointPart 1 ⟨6, by decide⟩ 522 170 = 42420752465 :=
    (pairEndpoint_split 1 ⟨6, by decide⟩ 522 18 152).trans
      ((congrArg₂ (fun x y : ℤ => x+y) endpointPair13At522 totalAt540).trans (by decide))
  have totalAt504 : pairEndpointPart 1 ⟨6, by decide⟩ 504 188 = 51470369853 :=
    (pairEndpoint_split 1 ⟨6, by decide⟩ 504 18 170).trans
      ((congrArg₂ (fun x y : ℤ => x+y) endpointPair13At504 totalAt522).trans (by decide))
  have totalAt486 : pairEndpointPart 1 ⟨6, by decide⟩ 486 206 = 54928410843 :=
    (pairEndpoint_split 1 ⟨6, by decide⟩ 486 18 188).trans
      ((congrArg₂ (fun x y : ℤ => x+y) endpointPair13At486 totalAt504).trans (by decide))
  have totalAt468 : pairEndpointPart 1 ⟨6, by decide⟩ 468 224 = 61125761283 :=
    (pairEndpoint_split 1 ⟨6, by decide⟩ 468 18 206).trans
      ((congrArg₂ (fun x y : ℤ => x+y) endpointPair13At468 totalAt486).trans (by decide))
  have totalAt450 : pairEndpointPart 1 ⟨6, by decide⟩ 450 242 = 71271295595 :=
    (pairEndpoint_split 1 ⟨6, by decide⟩ 450 18 224).trans
      ((congrArg₂ (fun x y : ℤ => x+y) endpointPair13At450 totalAt468).trans (by decide))
  have totalAt432 : pairEndpointPart 1 ⟨6, by decide⟩ 432 260 = 74092416296 :=
    (pairEndpoint_split 1 ⟨6, by decide⟩ 432 18 242).trans
      ((congrArg₂ (fun x y : ℤ => x+y) endpointPair13At432 totalAt450).trans (by decide))
  have totalAt414 : pairEndpointPart 1 ⟨6, by decide⟩ 414 278 = 82052694973 :=
    (pairEndpoint_split 1 ⟨6, by decide⟩ 414 18 260).trans
      ((congrArg₂ (fun x y : ℤ => x+y) endpointPair13At414 totalAt432).trans (by decide))
  have totalAt396 : pairEndpointPart 1 ⟨6, by decide⟩ 396 296 = 91431183005 :=
    (pairEndpoint_split 1 ⟨6, by decide⟩ 396 18 278).trans
      ((congrArg₂ (fun x y : ℤ => x+y) endpointPair13At396 totalAt414).trans (by decide))
  have totalAt378 : pairEndpointPart 1 ⟨6, by decide⟩ 378 314 = 94924404426 :=
    (pairEndpoint_split 1 ⟨6, by decide⟩ 378 18 296).trans
      ((congrArg₂ (fun x y : ℤ => x+y) endpointPair13At378 totalAt396).trans (by decide))
  have totalAt360 : pairEndpointPart 1 ⟨6, by decide⟩ 360 332 = 103706904454 :=
    (pairEndpoint_split 1 ⟨6, by decide⟩ 360 18 314).trans
      ((congrArg₂ (fun x y : ℤ => x+y) endpointPair13At360 totalAt378).trans (by decide))
  have totalAt342 : pairEndpointPart 1 ⟨6, by decide⟩ 342 350 = 113067008852 :=
    (pairEndpoint_split 1 ⟨6, by decide⟩ 342 18 332).trans
      ((congrArg₂ (fun x y : ℤ => x+y) endpointPair13At342 totalAt360).trans (by decide))
  have totalAt324 : pairEndpointPart 1 ⟨6, by decide⟩ 324 368 = 117007674490 :=
    (pairEndpoint_split 1 ⟨6, by decide⟩ 324 18 350).trans
      ((congrArg₂ (fun x y : ℤ => x+y) endpointPair13At324 totalAt342).trans (by decide))
  have totalAt306 : pairEndpointPart 1 ⟨6, by decide⟩ 306 386 = 126351891694 :=
    (pairEndpoint_split 1 ⟨6, by decide⟩ 306 18 368).trans
      ((congrArg₂ (fun x y : ℤ => x+y) endpointPair13At306 totalAt324).trans (by decide))
  have totalAt288 : pairEndpointPart 1 ⟨6, by decide⟩ 288 404 = 136167951632 :=
    (pairEndpoint_split 1 ⟨6, by decide⟩ 288 18 386).trans
      ((congrArg₂ (fun x y : ℤ => x+y) endpointPair13At288 totalAt306).trans (by decide))
  have totalAt270 : pairEndpointPart 1 ⟨6, by decide⟩ 270 422 = 140014672770 :=
    (pairEndpoint_split 1 ⟨6, by decide⟩ 270 18 404).trans
      ((congrArg₂ (fun x y : ℤ => x+y) endpointPair13At270 totalAt288).trans (by decide))
  have totalAt252 : pairEndpointPart 1 ⟨6, by decide⟩ 252 440 = 149205436283 :=
    (pairEndpoint_split 1 ⟨6, by decide⟩ 252 18 422).trans
      ((congrArg₂ (fun x y : ℤ => x+y) endpointPair13At252 totalAt270).trans (by decide))
  have totalAt234 : pairEndpointPart 1 ⟨6, by decide⟩ 234 458 = 160832644601 :=
    (pairEndpoint_split 1 ⟨6, by decide⟩ 234 18 440).trans
      ((congrArg₂ (fun x y : ℤ => x+y) endpointPair13At234 totalAt252).trans (by decide))
  have totalAt216 : pairEndpointPart 1 ⟨6, by decide⟩ 216 476 = 164329849948 :=
    (pairEndpoint_split 1 ⟨6, by decide⟩ 216 18 458).trans
      ((congrArg₂ (fun x y : ℤ => x+y) endpointPair13At216 totalAt234).trans (by decide))
  have totalAt198 : pairEndpointPart 1 ⟨6, by decide⟩ 198 494 = 173103626746 :=
    (pairEndpoint_split 1 ⟨6, by decide⟩ 198 18 476).trans
      ((congrArg₂ (fun x y : ℤ => x+y) endpointPair13At198 totalAt216).trans (by decide))
  have totalAt180 : pairEndpointPart 1 ⟨6, by decide⟩ 180 512 = 187242685598 :=
    (pairEndpoint_split 1 ⟨6, by decide⟩ 180 18 494).trans
      ((congrArg₂ (fun x y : ℤ => x+y) endpointPair13At180 totalAt198).trans (by decide))
  have totalAt162 : pairEndpointPart 1 ⟨6, by decide⟩ 162 530 = 189871376688 :=
    (pairEndpoint_split 1 ⟨6, by decide⟩ 162 18 512).trans
      ((congrArg₂ (fun x y : ℤ => x+y) endpointPair13At162 totalAt180).trans (by decide))
  have totalAt144 : pairEndpointPart 1 ⟨6, by decide⟩ 144 548 = 197574700279 :=
    (pairEndpoint_split 1 ⟨6, by decide⟩ 144 18 530).trans
      ((congrArg₂ (fun x y : ℤ => x+y) endpointPair13At144 totalAt162).trans (by decide))
  have totalAt126 : pairEndpointPart 1 ⟨6, by decide⟩ 126 566 = 211594079347 :=
    (pairEndpoint_split 1 ⟨6, by decide⟩ 126 18 548).trans
      ((congrArg₂ (fun x y : ℤ => x+y) endpointPair13At126 totalAt144).trans (by decide))
  have totalAt108 : pairEndpointPart 1 ⟨6, by decide⟩ 108 584 = 217152527174 :=
    (pairEndpoint_split 1 ⟨6, by decide⟩ 108 18 566).trans
      ((congrArg₂ (fun x y : ℤ => x+y) endpointPair13At108 totalAt126).trans (by decide))
  have totalAt90 : pairEndpointPart 1 ⟨6, by decide⟩ 90 602 = 223595738893 :=
    (pairEndpoint_split 1 ⟨6, by decide⟩ 90 18 584).trans
      ((congrArg₂ (fun x y : ℤ => x+y) endpointPair13At90 totalAt108).trans (by decide))
  have totalAt72 : pairEndpointPart 1 ⟨6, by decide⟩ 72 620 = 236027108083 :=
    (pairEndpoint_split 1 ⟨6, by decide⟩ 72 18 602).trans
      ((congrArg₂ (fun x y : ℤ => x+y) endpointPair13At72 totalAt90).trans (by decide))
  have totalAt54 : pairEndpointPart 1 ⟨6, by decide⟩ 54 638 = 246055304357 :=
    (pairEndpoint_split 1 ⟨6, by decide⟩ 54 18 620).trans
      ((congrArg₂ (fun x y : ℤ => x+y) endpointPair13At54 totalAt72).trans (by decide))
  have totalAt36 : pairEndpointPart 1 ⟨6, by decide⟩ 36 656 = 247245699118 :=
    (pairEndpoint_split 1 ⟨6, by decide⟩ 36 18 638).trans
      ((congrArg₂ (fun x y : ℤ => x+y) endpointPair13At36 totalAt54).trans (by decide))
  have totalAt18 : pairEndpointPart 1 ⟨6, by decide⟩ 18 674 = 249854218333 :=
    (pairEndpoint_split 1 ⟨6, by decide⟩ 18 18 656).trans
      ((congrArg₂ (fun x y : ℤ => x+y) endpointPair13At18 totalAt36).trans (by decide))
  have totalAt0 : pairEndpointPart 1 ⟨6, by decide⟩ 0 692 = 254244553658 :=
    (pairEndpoint_split 1 ⟨6, by decide⟩ 0 18 674).trans
      ((congrArg₂ (fun x y : ℤ => x+y) endpointPair13At0 totalAt18).trans (by decide))
  exact (pairEndpoint_whole 1 ⟨6, by decide⟩).symm.trans totalAt0

private theorem checkedCost13 : signedEndpointCost 1 ⟨6, by decide⟩=8828387444868592 := by
  change (1087:ℤ)*((analyticMarkedFor packedPower 13:ℤ)-analyticPairWord 1 ⟨6, by decide⟩)=8828387444868592
  exact (congrArg₂ (fun mark : ℕ => fun refund : ℤ => (1087:ℤ)*((mark:ℤ)-refund))
    endpointMarkTotal13 endpointPairTotal13).trans (by decide)

theorem verified {n : ℕ} (lo : 2^2209 ≤ (n^2+2*n)^4) (hi : (n^2+2*n)^4 < 2^2224) : HoldsAt n :=
  of_four_signed_costs checkedCost0.le checkedCost14.le checkedCost1.le checkedCost13.le lo hi

def intervalStop : ℕ := 485667223056432267729865476705879726660601709763034880312953102434726071301302124544

set_option exponentiation.threshold 10000000 in
theorem holdsAt_interval {n : ℕ} (lo : 132405965561275475064450908829013340155964210267559676539889581485608010727158095441 ≤ n) (hi : n < intervalStop) : HoldsAt n := by
  have monotone {x y : ℕ} (h : x ≤ y) : (x^2+2*x)^4 ≤ (y^2+2*y)^4 :=
    Nat.pow_le_pow_left (Nat.add_le_add (Nat.pow_le_pow_left h 2) (Nat.mul_le_mul_left 2 h)) 4
  have first : 2^2209 ≤ ((132405965561275475064450908829013340155964210267559676539889581485608010727158095441:ℕ)^2+2*(132405965561275475064450908829013340155964210267559676539889581485608010727158095441:ℕ))^4 := by decide +kernel
  have last : ((485667223056432267729865476705879726660601709763034880312953102434726071301302124543:ℕ)^2+2*485667223056432267729865476705879726660601709763034880312953102434726071301302124543)^4 < 2^2224 := by decide +kernel
  have inside : n ≤ 485667223056432267729865476705879726660601709763034880312953102434726071301302124543 := Nat.le_of_lt_succ hi
  exact verified (first.trans (monotone lo)) ((monotone inside).trans_lt last)

#print axioms verified
#print axioms holdsAt_interval

end OppermannP2.AdaptiveD9CompactBand2209Through2224
