import OppermannP2.Analytic.AdaptiveD9CompactBand2233Through2251.EndpointChunks.Mark57
import OppermannP2.Analytic.AdaptiveD9CompactBand2233Through2251.EndpointChunks.Mark65
import OppermannP2.Analytic.AdaptiveD9CompactBand2233Through2251.EndpointChunks.Mark73
import OppermannP2.Analytic.AdaptiveD9CompactBand2233Through2251.EndpointChunks.Mark81
import OppermannP2.Analytic.AdaptiveD9CompactBand2233Through2251.EndpointChunks.Mark89
import OppermannP2.Analytic.AdaptiveD9CompactBand2233Through2251.EndpointChunks.Mark97
import OppermannP2.Analytic.AdaptiveD9CompactBand2233Through2251.EndpointChunks.Mark105
import OppermannP2.Analytic.AdaptiveD9CompactBand2233Through2251.EndpointChunks.Mark113
import OppermannP2.Analytic.AdaptiveD9CompactBand2233Through2251.EndpointChunks.Mark121
import OppermannP2.Analytic.AdaptiveD9CompactBand2233Through2251.EndpointChunks.Mark129
import OppermannP2.Analytic.AdaptiveD9CompactBand2233Through2251.EndpointChunks.Mark137
import OppermannP2.Analytic.AdaptiveD9CompactBand2233Through2251.EndpointChunks.Mark145
import OppermannP2.Analytic.AdaptiveD9CompactBand2233Through2251.EndpointChunks.Mark153
import OppermannP2.Analytic.AdaptiveD9CompactBand2233Through2251.EndpointChunks.Mark161
import OppermannP2.Analytic.AdaptiveD9CompactBand2233Through2251.EndpointChunks.Mark169
import OppermannP2.Analytic.AdaptiveD9CompactBand2233Through2251.EndpointChunks.Mark177
import OppermannP2.Analytic.AdaptiveD9CompactBand2233Through2251.EndpointChunks.Mark185
import OppermannP2.Analytic.AdaptiveD9CompactBand2233Through2251.EndpointChunks.Mark193
import OppermannP2.Analytic.AdaptiveD9CompactBand2233Through2251.EndpointChunks.Mark201
import OppermannP2.Analytic.AdaptiveD9CompactBand2233Through2251.EndpointChunks.Mark209
import OppermannP2.Analytic.AdaptiveD9CompactBand2233Through2251.EndpointChunks.Mark217
import OppermannP2.Analytic.AdaptiveD9CompactBand2233Through2251.EndpointChunks.Mark225
import OppermannP2.Analytic.AdaptiveD9CompactBand2233Through2251.EndpointChunks.Mark233
import OppermannP2.Analytic.AdaptiveD9CompactBand2233Through2251.EndpointChunks.Mark245
import OppermannP2.Analytic.AdaptiveD9CompactBand2233Through2251.EndpointChunks.Pair0
import OppermannP2.Analytic.AdaptiveD9CompactBand2233Through2251.EndpointChunks.Pair72
import OppermannP2.Analytic.AdaptiveD9CompactBand2233Through2251.EndpointChunks.Pair144
import OppermannP2.Analytic.AdaptiveD9CompactBand2233Through2251.EndpointChunks.Pair216
import OppermannP2.Analytic.AdaptiveD9CompactBand2233Through2251.EndpointChunks.Pair288
import OppermannP2.Analytic.AdaptiveD9CompactBand2233Through2251.EndpointChunks.Pair360
import OppermannP2.Analytic.AdaptiveD9CompactBand2233Through2251.EndpointChunks.Pair432

/-! Generated integer endpoint certificate. -/

namespace OppermannP2.AdaptiveD9CompactBand2233Through2251

set_option Elab.async false
set_option maxHeartbeats 0
set_option maxRecDepth 60000

private theorem certifiedMarkedConcat (k : Fin 18)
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

private theorem endpointMarkTotal0 : analyticMarkedFor packedPower 0=8309566835592 := by
  have totalAt249 : markedEndpointPart 0 249 4 = 66662807922 :=
    endpointMark0At249
  have totalAt245 : markedEndpointPart 0 245 8 = 132988596382 :=
    certifiedMarkedConcat 0 245 4 4
      66325788460 66662807922 132988596382
      endpointMark0At245 totalAt249 (by decide)
  have totalAt241 : markedEndpointPart 0 241 12 = 199519724122 :=
    certifiedMarkedConcat 0 241 4 8
      66531127740 132988596382 199519724122
      endpointMark0At241 totalAt245 (by decide)
  have totalAt237 : markedEndpointPart 0 237 16 = 265732855601 :=
    certifiedMarkedConcat 0 237 4 12
      66213131479 199519724122 265732855601
      endpointMark0At237 totalAt241 (by decide)
  have totalAt235 : markedEndpointPart 0 235 18 = 298969334040 :=
    certifiedMarkedConcat 0 235 2 16
      33236478439 265732855601 298969334040
      endpointMark0At235 totalAt237 (by decide)
  have totalAt233 : markedEndpointPart 0 233 20 = 332329430633 :=
    certifiedMarkedConcat 0 233 2 18
      33360096593 298969334040 332329430633
      endpointMark0At233 totalAt235 (by decide)
  have totalAt231 : markedEndpointPart 0 231 22 = 365830870470 :=
    certifiedMarkedConcat 0 231 2 20
      33501439837 332329430633 365830870470
      endpointMark0At231 totalAt233 (by decide)
  have totalAt229 : markedEndpointPart 0 229 24 = 399370569762 :=
    certifiedMarkedConcat 0 229 2 22
      33539699292 365830870470 399370569762
      endpointMark0At229 totalAt231 (by decide)
  have totalAt227 : markedEndpointPart 0 227 26 = 432949618303 :=
    certifiedMarkedConcat 0 227 2 24
      33579048541 399370569762 432949618303
      endpointMark0At227 totalAt229 (by decide)
  have totalAt225 : markedEndpointPart 0 225 28 = 466703153302 :=
    certifiedMarkedConcat 0 225 2 26
      33753534999 432949618303 466703153302
      endpointMark0At225 totalAt227 (by decide)
  have totalAt223 : markedEndpointPart 0 223 30 = 500706967903 :=
    certifiedMarkedConcat 0 223 2 28
      34003814601 466703153302 500706967903
      endpointMark0At223 totalAt225 (by decide)
  have totalAt221 : markedEndpointPart 0 221 32 = 534953190682 :=
    certifiedMarkedConcat 0 221 2 30
      34246222779 500706967903 534953190682
      endpointMark0At221 totalAt223 (by decide)
  have totalAt219 : markedEndpointPart 0 219 34 = 569839543181 :=
    certifiedMarkedConcat 0 219 2 32
      34886352499 534953190682 569839543181
      endpointMark0At219 totalAt221 (by decide)
  have totalAt217 : markedEndpointPart 0 217 36 = 605721525187 :=
    certifiedMarkedConcat 0 217 2 34
      35881982006 569839543181 605721525187
      endpointMark0At217 totalAt219 (by decide)
  have totalAt215 : markedEndpointPart 0 215 38 = 642698653998 :=
    certifiedMarkedConcat 0 215 2 36
      36977128811 605721525187 642698653998
      endpointMark0At215 totalAt217 (by decide)
  have totalAt213 : markedEndpointPart 0 213 40 = 680938427753 :=
    certifiedMarkedConcat 0 213 2 38
      38239773755 642698653998 680938427753
      endpointMark0At213 totalAt215 (by decide)
  have totalAt211 : markedEndpointPart 0 211 42 = 720303372620 :=
    certifiedMarkedConcat 0 211 2 40
      39364944867 680938427753 720303372620
      endpointMark0At211 totalAt213 (by decide)
  have totalAt209 : markedEndpointPart 0 209 44 = 760831944696 :=
    certifiedMarkedConcat 0 209 2 42
      40528572076 720303372620 760831944696
      endpointMark0At209 totalAt211 (by decide)
  have totalAt207 : markedEndpointPart 0 207 46 = 802456381608 :=
    certifiedMarkedConcat 0 207 2 44
      41624436912 760831944696 802456381608
      endpointMark0At207 totalAt209 (by decide)
  have totalAt205 : markedEndpointPart 0 205 48 = 845179859734 :=
    certifiedMarkedConcat 0 205 2 46
      42723478126 802456381608 845179859734
      endpointMark0At205 totalAt207 (by decide)
  have totalAt203 : markedEndpointPart 0 203 50 = 888914815331 :=
    certifiedMarkedConcat 0 203 2 48
      43734955597 845179859734 888914815331
      endpointMark0At203 totalAt205 (by decide)
  have totalAt201 : markedEndpointPart 0 201 52 = 933852600408 :=
    certifiedMarkedConcat 0 201 2 50
      44937785077 888914815331 933852600408
      endpointMark0At201 totalAt203 (by decide)
  have totalAt199 : markedEndpointPart 0 199 54 = 979705870202 :=
    certifiedMarkedConcat 0 199 2 52
      45853269794 933852600408 979705870202
      endpointMark0At199 totalAt201 (by decide)
  have totalAt197 : markedEndpointPart 0 197 56 = 1026827397341 :=
    certifiedMarkedConcat 0 197 2 54
      47121527139 979705870202 1026827397341
      endpointMark0At197 totalAt199 (by decide)
  have totalAt195 : markedEndpointPart 0 195 58 = 1074674052356 :=
    certifiedMarkedConcat 0 195 2 56
      47846655015 1026827397341 1074674052356
      endpointMark0At195 totalAt197 (by decide)
  have totalAt193 : markedEndpointPart 0 193 60 = 1123639999650 :=
    certifiedMarkedConcat 0 193 2 58
      48965947294 1074674052356 1123639999650
      endpointMark0At193 totalAt195 (by decide)
  have totalAt191 : markedEndpointPart 0 191 62 = 1173660582187 :=
    certifiedMarkedConcat 0 191 2 60
      50020582537 1123639999650 1173660582187
      endpointMark0At191 totalAt193 (by decide)
  have totalAt189 : markedEndpointPart 0 189 64 = 1224690680393 :=
    certifiedMarkedConcat 0 189 2 62
      51030098206 1173660582187 1224690680393
      endpointMark0At189 totalAt191 (by decide)
  have totalAt187 : markedEndpointPart 0 187 66 = 1276899029196 :=
    certifiedMarkedConcat 0 187 2 64
      52208348803 1224690680393 1276899029196
      endpointMark0At187 totalAt189 (by decide)
  have totalAt185 : markedEndpointPart 0 185 68 = 1330032600645 :=
    certifiedMarkedConcat 0 185 2 66
      53133571449 1276899029196 1330032600645
      endpointMark0At185 totalAt187 (by decide)
  have totalAt183 : markedEndpointPart 0 183 70 = 1384334853178 :=
    certifiedMarkedConcat 0 183 2 68
      54302252533 1330032600645 1384334853178
      endpointMark0At183 totalAt185 (by decide)
  have totalAt181 : markedEndpointPart 0 181 72 = 1439740272681 :=
    certifiedMarkedConcat 0 181 2 70
      55405419503 1384334853178 1439740272681
      endpointMark0At181 totalAt183 (by decide)
  have totalAt179 : markedEndpointPart 0 179 74 = 1496188153109 :=
    certifiedMarkedConcat 0 179 2 72
      56447880428 1439740272681 1496188153109
      endpointMark0At179 totalAt181 (by decide)
  have totalAt177 : markedEndpointPart 0 177 76 = 1553889020423 :=
    certifiedMarkedConcat 0 177 2 74
      57700867314 1496188153109 1553889020423
      endpointMark0At177 totalAt179 (by decide)
  have totalAt175 : markedEndpointPart 0 175 78 = 1612540321218 :=
    certifiedMarkedConcat 0 175 2 76
      58651300795 1553889020423 1612540321218
      endpointMark0At175 totalAt177 (by decide)
  have totalAt173 : markedEndpointPart 0 173 80 = 1672440425605 :=
    certifiedMarkedConcat 0 173 2 78
      59900104387 1612540321218 1672440425605
      endpointMark0At173 totalAt175 (by decide)
  have totalAt171 : markedEndpointPart 0 171 82 = 1733492577303 :=
    certifiedMarkedConcat 0 171 2 80
      61052151698 1672440425605 1733492577303
      endpointMark0At171 totalAt173 (by decide)
  have totalAt169 : markedEndpointPart 0 169 84 = 1795663089130 :=
    certifiedMarkedConcat 0 169 2 82
      62170511827 1733492577303 1795663089130
      endpointMark0At169 totalAt171 (by decide)
  have totalAt167 : markedEndpointPart 0 167 86 = 1859021475587 :=
    certifiedMarkedConcat 0 167 2 84
      63358386457 1795663089130 1859021475587
      endpointMark0At167 totalAt169 (by decide)
  have totalAt165 : markedEndpointPart 0 165 88 = 1923540103373 :=
    certifiedMarkedConcat 0 165 2 86
      64518627786 1859021475587 1923540103373
      endpointMark0At165 totalAt167 (by decide)
  have totalAt163 : markedEndpointPart 0 163 90 = 1989398680807 :=
    certifiedMarkedConcat 0 163 2 88
      65858577434 1923540103373 1989398680807
      endpointMark0At163 totalAt165 (by decide)
  have totalAt161 : markedEndpointPart 0 161 92 = 2056350847960 :=
    certifiedMarkedConcat 0 161 2 90
      66952167153 1989398680807 2056350847960
      endpointMark0At161 totalAt163 (by decide)
  have totalAt159 : markedEndpointPart 0 159 94 = 2124653935156 :=
    certifiedMarkedConcat 0 159 2 92
      68303087196 2056350847960 2124653935156
      endpointMark0At159 totalAt161 (by decide)
  have totalAt157 : markedEndpointPart 0 157 96 = 2194247153901 :=
    certifiedMarkedConcat 0 157 2 94
      69593218745 2124653935156 2194247153901
      endpointMark0At157 totalAt159 (by decide)
  have totalAt155 : markedEndpointPart 0 155 98 = 2265095021530 :=
    certifiedMarkedConcat 0 155 2 96
      70847867629 2194247153901 2265095021530
      endpointMark0At155 totalAt157 (by decide)
  have totalAt153 : markedEndpointPart 0 153 100 = 2337403572177 :=
    certifiedMarkedConcat 0 153 2 98
      72308550647 2265095021530 2337403572177
      endpointMark0At153 totalAt155 (by decide)
  have totalAt151 : markedEndpointPart 0 151 102 = 2410905631070 :=
    certifiedMarkedConcat 0 151 2 100
      73502058893 2337403572177 2410905631070
      endpointMark0At151 totalAt153 (by decide)
  have totalAt149 : markedEndpointPart 0 149 104 = 2485872052525 :=
    certifiedMarkedConcat 0 149 2 102
      74966421455 2410905631070 2485872052525
      endpointMark0At149 totalAt151 (by decide)
  have totalAt147 : markedEndpointPart 0 147 106 = 2562148259419 :=
    certifiedMarkedConcat 0 147 2 104
      76276206894 2485872052525 2562148259419
      endpointMark0At147 totalAt149 (by decide)
  have totalAt145 : markedEndpointPart 0 145 108 = 2639478983846 :=
    certifiedMarkedConcat 0 145 2 106
      77330724427 2562148259419 2639478983846
      endpointMark0At145 totalAt147 (by decide)
  have totalAt143 : markedEndpointPart 0 143 110 = 2717981592248 :=
    certifiedMarkedConcat 0 143 2 108
      78502608402 2639478983846 2717981592248
      endpointMark0At143 totalAt145 (by decide)
  have totalAt141 : markedEndpointPart 0 141 112 = 2797413164653 :=
    certifiedMarkedConcat 0 141 2 110
      79431572405 2717981592248 2797413164653
      endpointMark0At141 totalAt143 (by decide)
  have totalAt139 : markedEndpointPart 0 139 114 = 2878032529001 :=
    certifiedMarkedConcat 0 139 2 112
      80619364348 2797413164653 2878032529001
      endpointMark0At139 totalAt141 (by decide)
  have totalAt137 : markedEndpointPart 0 137 116 = 2959636561824 :=
    certifiedMarkedConcat 0 137 2 114
      81604032823 2878032529001 2959636561824
      endpointMark0At137 totalAt139 (by decide)
  have totalAt135 : markedEndpointPart 0 135 118 = 3042496096854 :=
    certifiedMarkedConcat 0 135 2 116
      82859535030 2959636561824 3042496096854
      endpointMark0At135 totalAt137 (by decide)
  have totalAt133 : markedEndpointPart 0 133 120 = 3126400340773 :=
    certifiedMarkedConcat 0 133 2 118
      83904243919 3042496096854 3126400340773
      endpointMark0At133 totalAt135 (by decide)
  have totalAt131 : markedEndpointPart 0 131 122 = 3211633520795 :=
    certifiedMarkedConcat 0 131 2 120
      85233180022 3126400340773 3211633520795
      endpointMark0At131 totalAt133 (by decide)
  have totalAt129 : markedEndpointPart 0 129 124 = 3297986657772 :=
    certifiedMarkedConcat 0 129 2 122
      86353136977 3211633520795 3297986657772
      endpointMark0At129 totalAt131 (by decide)
  have totalAt127 : markedEndpointPart 0 127 126 = 3385738132659 :=
    certifiedMarkedConcat 0 127 2 124
      87751474887 3297986657772 3385738132659
      endpointMark0At127 totalAt129 (by decide)
  have totalAt125 : markedEndpointPart 0 125 128 = 3474724040435 :=
    certifiedMarkedConcat 0 125 2 126
      88985907776 3385738132659 3474724040435
      endpointMark0At125 totalAt127 (by decide)
  have totalAt123 : markedEndpointPart 0 123 130 = 3565201924093 :=
    certifiedMarkedConcat 0 123 2 128
      90477883658 3474724040435 3565201924093
      endpointMark0At123 totalAt125 (by decide)
  have totalAt121 : markedEndpointPart 0 121 132 = 3657255518336 :=
    certifiedMarkedConcat 0 121 2 130
      92053594243 3565201924093 3657255518336
      endpointMark0At121 totalAt123 (by decide)
  have totalAt119 : markedEndpointPart 0 119 134 = 3751042110375 :=
    certifiedMarkedConcat 0 119 2 132
      93786592039 3657255518336 3751042110375
      endpointMark0At119 totalAt121 (by decide)
  have totalAt117 : markedEndpointPart 0 117 136 = 3846649175231 :=
    certifiedMarkedConcat 0 117 2 134
      95607064856 3751042110375 3846649175231
      endpointMark0At117 totalAt119 (by decide)
  have totalAt115 : markedEndpointPart 0 115 138 = 3944142847734 :=
    certifiedMarkedConcat 0 115 2 136
      97493672503 3846649175231 3944142847734
      endpointMark0At115 totalAt117 (by decide)
  have totalAt113 : markedEndpointPart 0 113 140 = 4043798117416 :=
    certifiedMarkedConcat 0 113 2 138
      99655269682 3944142847734 4043798117416
      endpointMark0At113 totalAt115 (by decide)
  have totalAt111 : markedEndpointPart 0 111 142 = 4145587018153 :=
    certifiedMarkedConcat 0 111 2 140
      101788900737 4043798117416 4145587018153
      endpointMark0At111 totalAt113 (by decide)
  have totalAt109 : markedEndpointPart 0 109 144 = 4249803088792 :=
    certifiedMarkedConcat 0 109 2 142
      104216070639 4145587018153 4249803088792
      endpointMark0At109 totalAt111 (by decide)
  have totalAt107 : markedEndpointPart 0 107 146 = 4356413445590 :=
    certifiedMarkedConcat 0 107 2 144
      106610356798 4249803088792 4356413445590
      endpointMark0At107 totalAt109 (by decide)
  have totalAt105 : markedEndpointPart 0 105 148 = 4465653070354 :=
    certifiedMarkedConcat 0 105 2 146
      109239624764 4356413445590 4465653070354
      endpointMark0At105 totalAt107 (by decide)
  have totalAt103 : markedEndpointPart 0 103 150 = 4577642021124 :=
    certifiedMarkedConcat 0 103 2 148
      111988950770 4465653070354 4577642021124
      endpointMark0At103 totalAt105 (by decide)
  have totalAt101 : markedEndpointPart 0 101 152 = 4692492369638 :=
    certifiedMarkedConcat 0 101 2 150
      114850348514 4577642021124 4692492369638
      endpointMark0At101 totalAt103 (by decide)
  have totalAt99 : markedEndpointPart 0 99 154 = 4810457644320 :=
    certifiedMarkedConcat 0 99 2 152
      117965274682 4692492369638 4810457644320
      endpointMark0At99 totalAt101 (by decide)
  have totalAt97 : markedEndpointPart 0 97 156 = 4931597182029 :=
    certifiedMarkedConcat 0 97 2 154
      121139537709 4810457644320 4931597182029
      endpointMark0At97 totalAt99 (by decide)
  have totalAt95 : markedEndpointPart 0 95 158 = 5056187881781 :=
    certifiedMarkedConcat 0 95 2 156
      124590699752 4931597182029 5056187881781
      endpointMark0At95 totalAt97 (by decide)
  have totalAt93 : markedEndpointPart 0 93 160 = 5184296991138 :=
    certifiedMarkedConcat 0 93 2 158
      128109109357 5056187881781 5184296991138
      endpointMark0At93 totalAt95 (by decide)
  have totalAt91 : markedEndpointPart 0 91 162 = 5316175767556 :=
    certifiedMarkedConcat 0 91 2 160
      131878776418 5184296991138 5316175767556
      endpointMark0At91 totalAt93 (by decide)
  have totalAt89 : markedEndpointPart 0 89 164 = 5452006570848 :=
    certifiedMarkedConcat 0 89 2 162
      135830803292 5316175767556 5452006570848
      endpointMark0At89 totalAt91 (by decide)
  have totalAt87 : markedEndpointPart 0 87 166 = 5591976554903 :=
    certifiedMarkedConcat 0 87 2 164
      139969984055 5452006570848 5591976554903
      endpointMark0At87 totalAt89 (by decide)
  have totalAt85 : markedEndpointPart 0 85 168 = 5736403330389 :=
    certifiedMarkedConcat 0 85 2 166
      144426775486 5591976554903 5736403330389
      endpointMark0At85 totalAt87 (by decide)
  have totalAt83 : markedEndpointPart 0 83 170 = 5885477995561 :=
    certifiedMarkedConcat 0 83 2 168
      149074665172 5736403330389 5885477995561
      endpointMark0At83 totalAt85 (by decide)
  have totalAt81 : markedEndpointPart 0 81 172 = 6039458260414 :=
    certifiedMarkedConcat 0 81 2 170
      153980264853 5885477995561 6039458260414
      endpointMark0At81 totalAt83 (by decide)
  have totalAt79 : markedEndpointPart 0 79 174 = 6198736637350 :=
    certifiedMarkedConcat 0 79 2 172
      159278376936 6039458260414 6198736637350
      endpointMark0At79 totalAt81 (by decide)
  have totalAt77 : markedEndpointPart 0 77 176 = 6363603583049 :=
    certifiedMarkedConcat 0 77 2 174
      164866945699 6198736637350 6363603583049
      endpointMark0At77 totalAt79 (by decide)
  have totalAt75 : markedEndpointPart 0 75 178 = 6534381234778 :=
    certifiedMarkedConcat 0 75 2 176
      170777651729 6363603583049 6534381234778
      endpointMark0At75 totalAt77 (by decide)
  have totalAt73 : markedEndpointPart 0 73 180 = 6711401591739 :=
    certifiedMarkedConcat 0 73 2 178
      177020356961 6534381234778 6711401591739
      endpointMark0At73 totalAt75 (by decide)
  have totalAt71 : markedEndpointPart 0 71 182 = 6895017746176 :=
    certifiedMarkedConcat 0 71 2 180
      183616154437 6711401591739 6895017746176
      endpointMark0At71 totalAt73 (by decide)
  have totalAt69 : markedEndpointPart 0 69 184 = 7085610496414 :=
    certifiedMarkedConcat 0 69 2 182
      190592750238 6895017746176 7085610496414
      endpointMark0At69 totalAt71 (by decide)
  have totalAt67 : markedEndpointPart 0 67 186 = 7283593271600 :=
    certifiedMarkedConcat 0 67 2 184
      197982775186 7085610496414 7283593271600
      endpointMark0At67 totalAt69 (by decide)
  have totalAt65 : markedEndpointPart 0 65 188 = 7489416725232 :=
    certifiedMarkedConcat 0 65 2 186
      205823453632 7283593271600 7489416725232
      endpointMark0At65 totalAt67 (by decide)
  have totalAt63 : markedEndpointPart 0 63 190 = 7703573624486 :=
    certifiedMarkedConcat 0 63 2 188
      214156899254 7489416725232 7703573624486
      endpointMark0At63 totalAt65 (by decide)
  have totalAt61 : markedEndpointPart 0 61 192 = 7926604374584 :=
    certifiedMarkedConcat 0 61 2 190
      223030750098 7703573624486 7926604374584
      endpointMark0At61 totalAt63 (by decide)
  have totalAt59 : markedEndpointPart 0 59 194 = 8159103413751 :=
    certifiedMarkedConcat 0 59 2 192
      232499039167 7926604374584 8159103413751
      endpointMark0At59 totalAt61 (by decide)
  have totalAt57 : markedEndpointPart 0 57 196 = 8309566835592 :=
    certifiedMarkedConcat 0 57 2 194
      150463421841 8159103413751 8309566835592
      endpointMark0At57 totalAt59 (by decide)
  exact (markedEndpoint_whole 0).symm.trans totalAt57

private theorem endpointPairTotal0 : analyticPairWord 0 ⟨0, by decide⟩=148638330285 := by
  have totalAt450 : pairEndpointPart 0 ⟨0, by decide⟩ 450 14 = 1265371692 :=
    endpointPair0At450
  have totalAt432 : pairEndpointPart 0 ⟨0, by decide⟩ 432 32 = 7325336072 :=
    (pairEndpoint_split 0 ⟨0, by decide⟩ 432 18 14).trans
      ((congrArg₂ (fun x y : ℤ => x+y) endpointPair0At432 totalAt450).trans (by decide))
  have totalAt414 : pairEndpointPart 0 ⟨0, by decide⟩ 414 50 = 9592567582 :=
    (pairEndpoint_split 0 ⟨0, by decide⟩ 414 18 32).trans
      ((congrArg₂ (fun x y : ℤ => x+y) endpointPair0At414 totalAt432).trans (by decide))
  have totalAt396 : pairEndpointPart 0 ⟨0, by decide⟩ 396 68 = 16403353148 :=
    (pairEndpoint_split 0 ⟨0, by decide⟩ 396 18 50).trans
      ((congrArg₂ (fun x y : ℤ => x+y) endpointPair0At396 totalAt414).trans (by decide))
  have totalAt378 : pairEndpointPart 0 ⟨0, by decide⟩ 378 86 = 18920485549 :=
    (pairEndpoint_split 0 ⟨0, by decide⟩ 378 18 68).trans
      ((congrArg₂ (fun x y : ℤ => x+y) endpointPair0At378 totalAt396).trans (by decide))
  have totalAt360 : pairEndpointPart 0 ⟨0, by decide⟩ 360 104 = 25395721954 :=
    (pairEndpoint_split 0 ⟨0, by decide⟩ 360 18 86).trans
      ((congrArg₂ (fun x y : ℤ => x+y) endpointPair0At360 totalAt378).trans (by decide))
  have totalAt342 : pairEndpointPart 0 ⟨0, by decide⟩ 342 122 = 29961772549 :=
    (pairEndpoint_split 0 ⟨0, by decide⟩ 342 18 104).trans
      ((congrArg₂ (fun x y : ℤ => x+y) endpointPair0At342 totalAt360).trans (by decide))
  have totalAt324 : pairEndpointPart 0 ⟨0, by decide⟩ 324 140 = 35048659289 :=
    (pairEndpoint_split 0 ⟨0, by decide⟩ 324 18 122).trans
      ((congrArg₂ (fun x y : ℤ => x+y) endpointPair0At324 totalAt342).trans (by decide))
  have totalAt306 : pairEndpointPart 0 ⟨0, by decide⟩ 306 158 = 43434729503 :=
    (pairEndpoint_split 0 ⟨0, by decide⟩ 306 18 140).trans
      ((congrArg₂ (fun x y : ℤ => x+y) endpointPair0At306 totalAt324).trans (by decide))
  have totalAt288 : pairEndpointPart 0 ⟨0, by decide⟩ 288 176 = 46177905819 :=
    (pairEndpoint_split 0 ⟨0, by decide⟩ 288 18 158).trans
      ((congrArg₂ (fun x y : ℤ => x+y) endpointPair0At288 totalAt306).trans (by decide))
  have totalAt270 : pairEndpointPart 0 ⟨0, by decide⟩ 270 194 = 54289778528 :=
    (pairEndpoint_split 0 ⟨0, by decide⟩ 270 18 176).trans
      ((congrArg₂ (fun x y : ℤ => x+y) endpointPair0At270 totalAt288).trans (by decide))
  have totalAt252 : pairEndpointPart 0 ⟨0, by decide⟩ 252 212 = 60775355825 :=
    (pairEndpoint_split 0 ⟨0, by decide⟩ 252 18 194).trans
      ((congrArg₂ (fun x y : ℤ => x+y) endpointPair0At252 totalAt270).trans (by decide))
  have totalAt234 : pairEndpointPart 0 ⟨0, by decide⟩ 234 230 = 65335455065 :=
    (pairEndpoint_split 0 ⟨0, by decide⟩ 234 18 212).trans
      ((congrArg₂ (fun x y : ℤ => x+y) endpointPair0At234 totalAt252).trans (by decide))
  have totalAt216 : pairEndpointPart 0 ⟨0, by decide⟩ 216 248 = 75556417105 :=
    (pairEndpoint_split 0 ⟨0, by decide⟩ 216 18 230).trans
      ((congrArg₂ (fun x y : ℤ => x+y) endpointPair0At216 totalAt234).trans (by decide))
  have totalAt198 : pairEndpointPart 0 ⟨0, by decide⟩ 198 266 = 79676012654 :=
    (pairEndpoint_split 0 ⟨0, by decide⟩ 198 18 248).trans
      ((congrArg₂ (fun x y : ℤ => x+y) endpointPair0At198 totalAt216).trans (by decide))
  have totalAt180 : pairEndpointPart 0 ⟨0, by decide⟩ 180 284 = 85624617862 :=
    (pairEndpoint_split 0 ⟨0, by decide⟩ 180 18 266).trans
      ((congrArg₂ (fun x y : ℤ => x+y) endpointPair0At180 totalAt198).trans (by decide))
  have totalAt162 : pairEndpointPart 0 ⟨0, by decide⟩ 162 302 = 97444703414 :=
    (pairEndpoint_split 0 ⟨0, by decide⟩ 162 18 284).trans
      ((congrArg₂ (fun x y : ℤ => x+y) endpointPair0At162 totalAt180).trans (by decide))
  have totalAt144 : pairEndpointPart 0 ⟨0, by decide⟩ 144 320 = 100185951659 :=
    (pairEndpoint_split 0 ⟨0, by decide⟩ 144 18 302).trans
      ((congrArg₂ (fun x y : ℤ => x+y) endpointPair0At144 totalAt162).trans (by decide))
  have totalAt126 : pairEndpointPart 0 ⟨0, by decide⟩ 126 338 = 107225088097 :=
    (pairEndpoint_split 0 ⟨0, by decide⟩ 126 18 320).trans
      ((congrArg₂ (fun x y : ℤ => x+y) endpointPair0At126 totalAt144).trans (by decide))
  have totalAt108 : pairEndpointPart 0 ⟨0, by decide⟩ 108 356 = 119483400115 :=
    (pairEndpoint_split 0 ⟨0, by decide⟩ 108 18 338).trans
      ((congrArg₂ (fun x y : ℤ => x+y) endpointPair0At108 totalAt126).trans (by decide))
  have totalAt90 : pairEndpointPart 0 ⟨0, by decide⟩ 90 374 = 121782162028 :=
    (pairEndpoint_split 0 ⟨0, by decide⟩ 90 18 356).trans
      ((congrArg₂ (fun x y : ℤ => x+y) endpointPair0At90 totalAt108).trans (by decide))
  have totalAt72 : pairEndpointPart 0 ⟨0, by decide⟩ 72 392 = 129391787432 :=
    (pairEndpoint_split 0 ⟨0, by decide⟩ 72 18 374).trans
      ((congrArg₂ (fun x y : ℤ => x+y) endpointPair0At72 totalAt90).trans (by decide))
  have totalAt54 : pairEndpointPart 0 ⟨0, by decide⟩ 54 410 = 142328031438 :=
    (pairEndpoint_split 0 ⟨0, by decide⟩ 54 18 392).trans
      ((congrArg₂ (fun x y : ℤ => x+y) endpointPair0At54 totalAt72).trans (by decide))
  have totalAt36 : pairEndpointPart 0 ⟨0, by decide⟩ 36 428 = 142972844276 :=
    (pairEndpoint_split 0 ⟨0, by decide⟩ 36 18 410).trans
      ((congrArg₂ (fun x y : ℤ => x+y) endpointPair0At36 totalAt54).trans (by decide))
  have totalAt18 : pairEndpointPart 0 ⟨0, by decide⟩ 18 446 = 144973740373 :=
    (pairEndpoint_split 0 ⟨0, by decide⟩ 18 18 428).trans
      ((congrArg₂ (fun x y : ℤ => x+y) endpointPair0At18 totalAt36).trans (by decide))
  have totalAt0 : pairEndpointPart 0 ⟨0, by decide⟩ 0 464 = 148638330285 :=
    (pairEndpoint_split 0 ⟨0, by decide⟩ 0 18 446).trans
      ((congrArg₂ (fun x y : ℤ => x+y) endpointPair0At0 totalAt18).trans (by decide))
  exact (pairEndpoint_whole 0 ⟨0, by decide⟩).symm.trans totalAt0

private theorem checkedCost0 : signedEndpointCost 0 ⟨0, by decide⟩=8903572999289937 := by
  change (1091:ℤ)*((analyticMarkedFor packedPower 0:ℤ)-analyticPairWord 0 ⟨0, by decide⟩)=8903572999289937
  exact (congrArg₂ (fun mark : ℕ => fun refund : ℤ => (1091:ℤ)*((mark:ℤ)-refund))
    endpointMarkTotal0 endpointPairTotal0).trans (by decide)

private theorem endpointMarkTotal16 : analyticMarkedFor packedPower 16=8303883807770 := by
  have totalAt249 : markedEndpointPart 16 249 4 = 66585468321 :=
    endpointMark16At249
  have totalAt245 : markedEndpointPart 16 245 8 = 132950573399 :=
    certifiedMarkedConcat 16 245 4 4
      66365105078 66585468321 132950573399
      endpointMark16At245 totalAt249 (by decide)
  have totalAt241 : markedEndpointPart 16 241 12 = 198752980881 :=
    certifiedMarkedConcat 16 241 4 8
      65802407482 132950573399 198752980881
      endpointMark16At241 totalAt245 (by decide)
  have totalAt237 : markedEndpointPart 16 237 16 = 264986563571 :=
    certifiedMarkedConcat 16 237 4 12
      66233582690 198752980881 264986563571
      endpointMark16At237 totalAt241 (by decide)
  have totalAt235 : markedEndpointPart 16 235 18 = 298082437378 :=
    certifiedMarkedConcat 16 235 2 16
      33095873807 264986563571 298082437378
      endpointMark16At235 totalAt237 (by decide)
  have totalAt233 : markedEndpointPart 16 233 20 = 331203089308 :=
    certifiedMarkedConcat 16 233 2 18
      33120651930 298082437378 331203089308
      endpointMark16At233 totalAt235 (by decide)
  have totalAt231 : markedEndpointPart 16 231 22 = 364376296511 :=
    certifiedMarkedConcat 16 231 2 20
      33173207203 331203089308 364376296511
      endpointMark16At231 totalAt233 (by decide)
  have totalAt229 : markedEndpointPart 16 229 24 = 397758792875 :=
    certifiedMarkedConcat 16 229 2 22
      33382496364 364376296511 397758792875
      endpointMark16At229 totalAt231 (by decide)
  have totalAt227 : markedEndpointPart 16 227 26 = 431346040258 :=
    certifiedMarkedConcat 16 227 2 24
      33587247383 397758792875 431346040258
      endpointMark16At227 totalAt229 (by decide)
  have totalAt225 : markedEndpointPart 16 225 28 = 465037438354 :=
    certifiedMarkedConcat 16 225 2 26
      33691398096 431346040258 465037438354
      endpointMark16At225 totalAt227 (by decide)
  have totalAt223 : markedEndpointPart 16 223 30 = 498878371371 :=
    certifiedMarkedConcat 16 223 2 28
      33840933017 465037438354 498878371371
      endpointMark16At223 totalAt225 (by decide)
  have totalAt221 : markedEndpointPart 16 221 32 = 533292681899 :=
    certifiedMarkedConcat 16 221 2 30
      34414310528 498878371371 533292681899
      endpointMark16At221 totalAt223 (by decide)
  have totalAt219 : markedEndpointPart 16 219 34 = 568527591785 :=
    certifiedMarkedConcat 16 219 2 32
      35234909886 533292681899 568527591785
      endpointMark16At219 totalAt221 (by decide)
  have totalAt217 : markedEndpointPart 16 217 36 = 604805345169 :=
    certifiedMarkedConcat 16 217 2 34
      36277753384 568527591785 604805345169
      endpointMark16At217 totalAt219 (by decide)
  have totalAt215 : markedEndpointPart 16 215 38 = 642272289162 :=
    certifiedMarkedConcat 16 215 2 36
      37466943993 604805345169 642272289162
      endpointMark16At215 totalAt217 (by decide)
  have totalAt213 : markedEndpointPart 16 213 40 = 680850540921 :=
    certifiedMarkedConcat 16 213 2 38
      38578251759 642272289162 680850540921
      endpointMark16At213 totalAt215 (by decide)
  have totalAt211 : markedEndpointPart 16 211 42 = 720612578779 :=
    certifiedMarkedConcat 16 211 2 40
      39762037858 680850540921 720612578779
      endpointMark16At211 totalAt213 (by decide)
  have totalAt209 : markedEndpointPart 16 209 44 = 761443566540 :=
    certifiedMarkedConcat 16 209 2 42
      40830987761 720612578779 761443566540
      endpointMark16At209 totalAt211 (by decide)
  have totalAt207 : markedEndpointPart 16 207 46 = 803317201001 :=
    certifiedMarkedConcat 16 207 2 44
      41873634461 761443566540 803317201001
      endpointMark16At207 totalAt209 (by decide)
  have totalAt205 : markedEndpointPart 16 205 48 = 846243824717 :=
    certifiedMarkedConcat 16 205 2 46
      42926623716 803317201001 846243824717
      endpointMark16At205 totalAt207 (by decide)
  have totalAt203 : markedEndpointPart 16 203 50 = 890185861062 :=
    certifiedMarkedConcat 16 203 2 48
      43942036345 846243824717 890185861062
      endpointMark16At203 totalAt205 (by decide)
  have totalAt201 : markedEndpointPart 16 201 52 = 935078544679 :=
    certifiedMarkedConcat 16 201 2 50
      44892683617 890185861062 935078544679
      endpointMark16At201 totalAt203 (by decide)
  have totalAt199 : markedEndpointPart 16 199 54 = 981108370714 :=
    certifiedMarkedConcat 16 199 2 52
      46029826035 935078544679 981108370714
      endpointMark16At199 totalAt201 (by decide)
  have totalAt197 : markedEndpointPart 16 197 56 = 1028116387552 :=
    certifiedMarkedConcat 16 197 2 54
      47008016838 981108370714 1028116387552
      endpointMark16At197 totalAt199 (by decide)
  have totalAt195 : markedEndpointPart 16 195 58 = 1076198592836 :=
    certifiedMarkedConcat 16 195 2 56
      48082205284 1028116387552 1076198592836
      endpointMark16At195 totalAt197 (by decide)
  have totalAt193 : markedEndpointPart 16 193 60 = 1125210355883 :=
    certifiedMarkedConcat 16 193 2 58
      49011763047 1076198592836 1125210355883
      endpointMark16At193 totalAt195 (by decide)
  have totalAt191 : markedEndpointPart 16 191 62 = 1175279965827 :=
    certifiedMarkedConcat 16 191 2 60
      50069609944 1125210355883 1175279965827
      endpointMark16At191 totalAt193 (by decide)
  have totalAt189 : markedEndpointPart 16 189 64 = 1226396895635 :=
    certifiedMarkedConcat 16 189 2 62
      51116929808 1175279965827 1226396895635
      endpointMark16At189 totalAt191 (by decide)
  have totalAt187 : markedEndpointPart 16 187 66 = 1278475236024 :=
    certifiedMarkedConcat 16 187 2 64
      52078340389 1226396895635 1278475236024
      endpointMark16At187 totalAt189 (by decide)
  have totalAt185 : markedEndpointPart 16 185 68 = 1331734494442 :=
    certifiedMarkedConcat 16 185 2 66
      53259258418 1278475236024 1331734494442
      endpointMark16At185 totalAt187 (by decide)
  have totalAt183 : markedEndpointPart 16 183 70 = 1385962339785 :=
    certifiedMarkedConcat 16 183 2 68
      54227845343 1331734494442 1385962339785
      endpointMark16At183 totalAt185 (by decide)
  have totalAt181 : markedEndpointPart 16 181 72 = 1441294116108 :=
    certifiedMarkedConcat 16 181 2 70
      55331776323 1385962339785 1441294116108
      endpointMark16At181 totalAt183 (by decide)
  have totalAt179 : markedEndpointPart 16 179 74 = 1497718773648 :=
    certifiedMarkedConcat 16 179 2 72
      56424657540 1441294116108 1497718773648
      endpointMark16At179 totalAt181 (by decide)
  have totalAt177 : markedEndpointPart 16 177 76 = 1555159709345 :=
    certifiedMarkedConcat 16 177 2 74
      57440935697 1497718773648 1555159709345
      endpointMark16At177 totalAt179 (by decide)
  have totalAt175 : markedEndpointPart 16 175 78 = 1613835595399 :=
    certifiedMarkedConcat 16 175 2 76
      58675886054 1555159709345 1613835595399
      endpointMark16At175 totalAt177 (by decide)
  have totalAt173 : markedEndpointPart 16 173 80 = 1673542410707 :=
    certifiedMarkedConcat 16 173 2 78
      59706815308 1613835595399 1673542410707
      endpointMark16At173 totalAt175 (by decide)
  have totalAt171 : markedEndpointPart 16 171 82 = 1734417199012 :=
    certifiedMarkedConcat 16 171 2 80
      60874788305 1673542410707 1734417199012
      endpointMark16At171 totalAt173 (by decide)
  have totalAt169 : markedEndpointPart 16 169 84 = 1796455315650 :=
    certifiedMarkedConcat 16 169 2 82
      62038116638 1734417199012 1796455315650
      endpointMark16At169 totalAt171 (by decide)
  have totalAt167 : markedEndpointPart 16 167 86 = 1859696102153 :=
    certifiedMarkedConcat 16 167 2 84
      63240786503 1796455315650 1859696102153
      endpointMark16At167 totalAt169 (by decide)
  have totalAt165 : markedEndpointPart 16 165 88 = 1924138822383 :=
    certifiedMarkedConcat 16 165 2 86
      64442720230 1859696102153 1924138822383
      endpointMark16At165 totalAt167 (by decide)
  have totalAt163 : markedEndpointPart 16 163 90 = 1989696153097 :=
    certifiedMarkedConcat 16 163 2 88
      65557330714 1924138822383 1989696153097
      endpointMark16At163 totalAt165 (by decide)
  have totalAt161 : markedEndpointPart 16 161 92 = 2056623443385 :=
    certifiedMarkedConcat 16 161 2 90
      66927290288 1989696153097 2056623443385
      endpointMark16At161 totalAt163 (by decide)
  have totalAt159 : markedEndpointPart 16 159 94 = 2124694658984 :=
    certifiedMarkedConcat 16 159 2 92
      68071215599 2056623443385 2124694658984
      endpointMark16At159 totalAt161 (by decide)
  have totalAt157 : markedEndpointPart 16 157 96 = 2194068408709 :=
    certifiedMarkedConcat 16 157 2 94
      69373749725 2124694658984 2194068408709
      endpointMark16At157 totalAt159 (by decide)
  have totalAt155 : markedEndpointPart 16 155 98 = 2264748529825 :=
    certifiedMarkedConcat 16 155 2 96
      70680121116 2194068408709 2264748529825
      endpointMark16At155 totalAt157 (by decide)
  have totalAt153 : markedEndpointPart 16 153 100 = 2336652029447 :=
    certifiedMarkedConcat 16 153 2 98
      71903499622 2264748529825 2336652029447
      endpointMark16At153 totalAt155 (by decide)
  have totalAt151 : markedEndpointPart 16 151 102 = 2410044189187 :=
    certifiedMarkedConcat 16 151 2 100
      73392159740 2336652029447 2410044189187
      endpointMark16At151 totalAt153 (by decide)
  have totalAt149 : markedEndpointPart 16 149 104 = 2484695254364 :=
    certifiedMarkedConcat 16 149 2 102
      74651065177 2410044189187 2484695254364
      endpointMark16At149 totalAt151 (by decide)
  have totalAt147 : markedEndpointPart 16 147 106 = 2560573117991 :=
    certifiedMarkedConcat 16 147 2 104
      75877863627 2484695254364 2560573117991
      endpointMark16At147 totalAt149 (by decide)
  have totalAt145 : markedEndpointPart 16 145 108 = 2637612181593 :=
    certifiedMarkedConcat 16 145 2 106
      77039063602 2560573117991 2637612181593
      endpointMark16At145 totalAt147 (by decide)
  have totalAt143 : markedEndpointPart 16 143 110 = 2715532799926 :=
    certifiedMarkedConcat 16 143 2 108
      77920618333 2637612181593 2715532799926
      endpointMark16At143 totalAt145 (by decide)
  have totalAt141 : markedEndpointPart 16 141 112 = 2794612615738 :=
    certifiedMarkedConcat 16 141 2 110
      79079815812 2715532799926 2794612615738
      endpointMark16At141 totalAt143 (by decide)
  have totalAt139 : markedEndpointPart 16 139 114 = 2874621298662 :=
    certifiedMarkedConcat 16 139 2 112
      80008682924 2794612615738 2874621298662
      endpointMark16At139 totalAt141 (by decide)
  have totalAt137 : markedEndpointPart 16 137 116 = 2955848446762 :=
    certifiedMarkedConcat 16 137 2 114
      81227148100 2874621298662 2955848446762
      endpointMark16At137 totalAt139 (by decide)
  have totalAt135 : markedEndpointPart 16 135 118 = 3038071517269 :=
    certifiedMarkedConcat 16 135 2 116
      82223070507 2955848446762 3038071517269
      endpointMark16At135 totalAt137 (by decide)
  have totalAt133 : markedEndpointPart 16 133 120 = 3121579758687 :=
    certifiedMarkedConcat 16 133 2 118
      83508241418 3038071517269 3121579758687
      endpointMark16At133 totalAt135 (by decide)
  have totalAt131 : markedEndpointPart 16 131 122 = 3206156584639 :=
    certifiedMarkedConcat 16 131 2 120
      84576825952 3121579758687 3206156584639
      endpointMark16At131 totalAt133 (by decide)
  have totalAt129 : markedEndpointPart 16 129 124 = 3292093829282 :=
    certifiedMarkedConcat 16 129 2 122
      85937244643 3206156584639 3292093829282
      endpointMark16At129 totalAt131 (by decide)
  have totalAt127 : markedEndpointPart 16 127 126 = 3379184672520 :=
    certifiedMarkedConcat 16 127 2 124
      87090843238 3292093829282 3379184672520
      endpointMark16At127 totalAt129 (by decide)
  have totalAt125 : markedEndpointPart 16 125 128 = 3467770745825 :=
    certifiedMarkedConcat 16 125 2 126
      88586073305 3379184672520 3467770745825
      endpointMark16At125 totalAt127 (by decide)
  have totalAt123 : markedEndpointPart 16 123 130 = 3557858373053 :=
    certifiedMarkedConcat 16 123 2 128
      90087627228 3467770745825 3557858373053
      endpointMark16At123 totalAt125 (by decide)
  have totalAt121 : markedEndpointPart 16 121 132 = 3649549484903 :=
    certifiedMarkedConcat 16 121 2 130
      91691111850 3557858373053 3649549484903
      endpointMark16At121 totalAt123 (by decide)
  have totalAt119 : markedEndpointPart 16 119 134 = 3742982745169 :=
    certifiedMarkedConcat 16 119 2 132
      93433260266 3649549484903 3742982745169
      endpointMark16At119 totalAt121 (by decide)
  have totalAt117 : markedEndpointPart 16 117 136 = 3838262942399 :=
    certifiedMarkedConcat 16 117 2 134
      95280197230 3742982745169 3838262942399
      endpointMark16At117 totalAt119 (by decide)
  have totalAt115 : markedEndpointPart 16 115 138 = 3935612326039 :=
    certifiedMarkedConcat 16 115 2 136
      97349383640 3838262942399 3935612326039
      endpointMark16At115 totalAt117 (by decide)
  have totalAt113 : markedEndpointPart 16 113 140 = 4034974709056 :=
    certifiedMarkedConcat 16 113 2 138
      99362383017 3935612326039 4034974709056
      endpointMark16At113 totalAt115 (by decide)
  have totalAt111 : markedEndpointPart 16 111 142 = 4136644209124 :=
    certifiedMarkedConcat 16 111 2 140
      101669500068 4034974709056 4136644209124
      endpointMark16At111 totalAt113 (by decide)
  have totalAt109 : markedEndpointPart 16 109 144 = 4240599689567 :=
    certifiedMarkedConcat 16 109 2 142
      103955480443 4136644209124 4240599689567
      endpointMark16At109 totalAt111 (by decide)
  have totalAt107 : markedEndpointPart 16 107 146 = 4347114461996 :=
    certifiedMarkedConcat 16 107 2 144
      106514772429 4240599689567 4347114461996
      endpointMark16At107 totalAt109 (by decide)
  have totalAt105 : markedEndpointPart 16 105 148 = 4456263474385 :=
    certifiedMarkedConcat 16 105 2 146
      109149012389 4347114461996 4456263474385
      endpointMark16At105 totalAt107 (by decide)
  have totalAt103 : markedEndpointPart 16 103 150 = 4568179622126 :=
    certifiedMarkedConcat 16 103 2 148
      111916147741 4456263474385 4568179622126
      endpointMark16At103 totalAt105 (by decide)
  have totalAt101 : markedEndpointPart 16 101 152 = 4683079966267 :=
    certifiedMarkedConcat 16 101 2 150
      114900344141 4568179622126 4683079966267
      endpointMark16At101 totalAt103 (by decide)
  have totalAt99 : markedEndpointPart 16 99 154 = 4800996362037 :=
    certifiedMarkedConcat 16 99 2 152
      117916395770 4683079966267 4800996362037
      endpointMark16At99 totalAt101 (by decide)
  have totalAt97 : markedEndpointPart 16 97 156 = 4922203845959 :=
    certifiedMarkedConcat 16 97 2 154
      121207483922 4800996362037 4922203845959
      endpointMark16At97 totalAt99 (by decide)
  have totalAt95 : markedEndpointPart 16 95 158 = 5046768390203 :=
    certifiedMarkedConcat 16 95 2 156
      124564544244 4922203845959 5046768390203
      endpointMark16At95 totalAt97 (by decide)
  have totalAt93 : markedEndpointPart 16 93 160 = 5174962215698 :=
    certifiedMarkedConcat 16 93 2 158
      128193825495 5046768390203 5174962215698
      endpointMark16At93 totalAt95 (by decide)
  have totalAt91 : markedEndpointPart 16 91 162 = 5306929274247 :=
    certifiedMarkedConcat 16 91 2 160
      131967058549 5174962215698 5306929274247
      endpointMark16At91 totalAt93 (by decide)
  have totalAt89 : markedEndpointPart 16 89 164 = 5442859817832 :=
    certifiedMarkedConcat 16 89 2 162
      135930543585 5306929274247 5442859817832
      endpointMark16At89 totalAt91 (by decide)
  have totalAt87 : markedEndpointPart 16 87 166 = 5583009101730 :=
    certifiedMarkedConcat 16 87 2 164
      140149283898 5442859817832 5583009101730
      endpointMark16At87 totalAt89 (by decide)
  have totalAt85 : markedEndpointPart 16 85 168 = 5727520931128 :=
    certifiedMarkedConcat 16 85 2 166
      144511829398 5583009101730 5727520931128
      endpointMark16At85 totalAt87 (by decide)
  have totalAt83 : markedEndpointPart 16 83 170 = 5876715045090 :=
    certifiedMarkedConcat 16 83 2 168
      149194113962 5727520931128 5876715045090
      endpointMark16At83 totalAt85 (by decide)
  have totalAt81 : markedEndpointPart 16 81 172 = 6030937459233 :=
    certifiedMarkedConcat 16 81 2 170
      154222414143 5876715045090 6030937459233
      endpointMark16At81 totalAt83 (by decide)
  have totalAt79 : markedEndpointPart 16 79 174 = 6190437157851 :=
    certifiedMarkedConcat 16 79 2 172
      159499698618 6030937459233 6190437157851
      endpointMark16At79 totalAt81 (by decide)
  have totalAt77 : markedEndpointPart 16 77 176 = 6355549072270 :=
    certifiedMarkedConcat 16 77 2 174
      165111914419 6190437157851 6355549072270
      endpointMark16At77 totalAt79 (by decide)
  have totalAt75 : markedEndpointPart 16 75 178 = 6526579886825 :=
    certifiedMarkedConcat 16 75 2 176
      171030814555 6355549072270 6526579886825
      endpointMark16At75 totalAt77 (by decide)
  have totalAt73 : markedEndpointPart 16 73 180 = 6703855471627 :=
    certifiedMarkedConcat 16 73 2 178
      177275584802 6526579886825 6703855471627
      endpointMark16At73 totalAt75 (by decide)
  have totalAt71 : markedEndpointPart 16 71 182 = 6887726562739 :=
    certifiedMarkedConcat 16 71 2 180
      183871091112 6703855471627 6887726562739
      endpointMark16At71 totalAt73 (by decide)
  have totalAt69 : markedEndpointPart 16 69 184 = 7078573054715 :=
    certifiedMarkedConcat 16 69 2 182
      190846491976 6887726562739 7078573054715
      endpointMark16At69 totalAt71 (by decide)
  have totalAt67 : markedEndpointPart 16 67 186 = 7276808008940 :=
    certifiedMarkedConcat 16 67 2 184
      198234954225 7078573054715 7276808008940
      endpointMark16At67 totalAt69 (by decide)
  have totalAt65 : markedEndpointPart 16 65 188 = 7482881902989 :=
    certifiedMarkedConcat 16 65 2 186
      206073894049 7276808008940 7482881902989
      endpointMark16At65 totalAt67 (by decide)
  have totalAt63 : markedEndpointPart 16 63 190 = 7697287391503 :=
    certifiedMarkedConcat 16 63 2 188
      214405488514 7482881902989 7697287391503
      endpointMark16At63 totalAt65 (by decide)
  have totalAt61 : markedEndpointPart 16 61 192 = 7920564786343 :=
    certifiedMarkedConcat 16 61 2 190
      223277394840 7697287391503 7920564786343
      endpointMark16At61 totalAt63 (by decide)
  have totalAt59 : markedEndpointPart 16 59 194 = 8153308430954 :=
    certifiedMarkedConcat 16 59 2 192
      232743644611 7920564786343 8153308430954
      endpointMark16At59 totalAt61 (by decide)
  have totalAt57 : markedEndpointPart 16 57 196 = 8303883807770 :=
    certifiedMarkedConcat 16 57 2 194
      150575376816 8153308430954 8303883807770
      endpointMark16At57 totalAt59 (by decide)
  exact (markedEndpoint_whole 16).symm.trans totalAt57

private theorem endpointPairTotal16 : analyticPairWord 0 ⟨8, by decide⟩=155618340423 := by
  have totalAt450 : pairEndpointPart 0 ⟨8, by decide⟩ 450 14 = 1546405998 :=
    endpointPair16At450
  have totalAt432 : pairEndpointPart 0 ⟨8, by decide⟩ 432 32 = 7832198612 :=
    (pairEndpoint_split 0 ⟨8, by decide⟩ 432 18 14).trans
      ((congrArg₂ (fun x y : ℤ => x+y) endpointPair16At432 totalAt450).trans (by decide))
  have totalAt414 : pairEndpointPart 0 ⟨8, by decide⟩ 414 50 = 10460584029 :=
    (pairEndpoint_split 0 ⟨8, by decide⟩ 414 18 32).trans
      ((congrArg₂ (fun x y : ℤ => x+y) endpointPair16At414 totalAt432).trans (by decide))
  have totalAt396 : pairEndpointPart 0 ⟨8, by decide⟩ 396 68 = 17553297315 :=
    (pairEndpoint_split 0 ⟨8, by decide⟩ 396 18 50).trans
      ((congrArg₂ (fun x y : ℤ => x+y) endpointPair16At396 totalAt414).trans (by decide))
  have totalAt378 : pairEndpointPart 0 ⟨8, by decide⟩ 378 86 = 20389883459 :=
    (pairEndpoint_split 0 ⟨8, by decide⟩ 378 18 68).trans
      ((congrArg₂ (fun x y : ℤ => x+y) endpointPair16At378 totalAt396).trans (by decide))
  have totalAt360 : pairEndpointPart 0 ⟨8, by decide⟩ 360 104 = 27131958047 :=
    (pairEndpoint_split 0 ⟨8, by decide⟩ 360 18 86).trans
      ((congrArg₂ (fun x y : ℤ => x+y) endpointPair16At360 totalAt378).trans (by decide))
  have totalAt342 : pairEndpointPart 0 ⟨8, by decide⟩ 342 122 = 31950123905 :=
    (pairEndpoint_split 0 ⟨8, by decide⟩ 342 18 104).trans
      ((congrArg₂ (fun x y : ℤ => x+y) endpointPair16At342 totalAt360).trans (by decide))
  have totalAt324 : pairEndpointPart 0 ⟨8, by decide⟩ 324 140 = 37430555731 :=
    (pairEndpoint_split 0 ⟨8, by decide⟩ 324 18 122).trans
      ((congrArg₂ (fun x y : ℤ => x+y) endpointPair16At324 totalAt342).trans (by decide))
  have totalAt306 : pairEndpointPart 0 ⟨8, by decide⟩ 306 158 = 45998237079 :=
    (pairEndpoint_split 0 ⟨8, by decide⟩ 306 18 140).trans
      ((congrArg₂ (fun x y : ℤ => x+y) endpointPair16At306 totalAt324).trans (by decide))
  have totalAt288 : pairEndpointPart 0 ⟨8, by decide⟩ 288 176 = 49103781905 :=
    (pairEndpoint_split 0 ⟨8, by decide⟩ 288 18 158).trans
      ((congrArg₂ (fun x y : ℤ => x+y) endpointPair16At288 totalAt306).trans (by decide))
  have totalAt270 : pairEndpointPart 0 ⟨8, by decide⟩ 270 194 = 57476417088 :=
    (pairEndpoint_split 0 ⟨8, by decide⟩ 270 18 176).trans
      ((congrArg₂ (fun x y : ℤ => x+y) endpointPair16At270 totalAt288).trans (by decide))
  have totalAt252 : pairEndpointPart 0 ⟨8, by decide⟩ 252 212 = 64181627807 :=
    (pairEndpoint_split 0 ⟨8, by decide⟩ 252 18 194).trans
      ((congrArg₂ (fun x y : ℤ => x+y) endpointPair16At252 totalAt270).trans (by decide))
  have totalAt234 : pairEndpointPart 0 ⟨8, by decide⟩ 234 230 = 69130543046 :=
    (pairEndpoint_split 0 ⟨8, by decide⟩ 234 18 212).trans
      ((congrArg₂ (fun x y : ℤ => x+y) endpointPair16At234 totalAt252).trans (by decide))
  have totalAt216 : pairEndpointPart 0 ⟨8, by decide⟩ 216 248 = 79605361280 :=
    (pairEndpoint_split 0 ⟨8, by decide⟩ 216 18 230).trans
      ((congrArg₂ (fun x y : ℤ => x+y) endpointPair16At216 totalAt234).trans (by decide))
  have totalAt198 : pairEndpointPart 0 ⟨8, by decide⟩ 198 266 = 84059184191 :=
    (pairEndpoint_split 0 ⟨8, by decide⟩ 198 18 248).trans
      ((congrArg₂ (fun x y : ℤ => x+y) endpointPair16At198 totalAt216).trans (by decide))
  have totalAt180 : pairEndpointPart 0 ⟨8, by decide⟩ 180 284 = 90318306448 :=
    (pairEndpoint_split 0 ⟨8, by decide⟩ 180 18 266).trans
      ((congrArg₂ (fun x y : ℤ => x+y) endpointPair16At180 totalAt198).trans (by decide))
  have totalAt162 : pairEndpointPart 0 ⟨8, by decide⟩ 162 302 = 102315337856 :=
    (pairEndpoint_split 0 ⟨8, by decide⟩ 162 18 284).trans
      ((congrArg₂ (fun x y : ℤ => x+y) endpointPair16At162 totalAt180).trans (by decide))
  have totalAt144 : pairEndpointPart 0 ⟨8, by decide⟩ 144 320 = 105416589168 :=
    (pairEndpoint_split 0 ⟨8, by decide⟩ 144 18 302).trans
      ((congrArg₂ (fun x y : ℤ => x+y) endpointPair16At144 totalAt162).trans (by decide))
  have totalAt126 : pairEndpointPart 0 ⟨8, by decide⟩ 126 338 = 112853364868 :=
    (pairEndpoint_split 0 ⟨8, by decide⟩ 126 18 320).trans
      ((congrArg₂ (fun x y : ℤ => x+y) endpointPair16At126 totalAt144).trans (by decide))
  have totalAt108 : pairEndpointPart 0 ⟨8, by decide⟩ 108 356 = 125293588174 :=
    (pairEndpoint_split 0 ⟨8, by decide⟩ 108 18 338).trans
      ((congrArg₂ (fun x y : ℤ => x+y) endpointPair16At108 totalAt126).trans (by decide))
  have totalAt90 : pairEndpointPart 0 ⟨8, by decide⟩ 90 374 = 128032788685 :=
    (pairEndpoint_split 0 ⟨8, by decide⟩ 90 18 356).trans
      ((congrArg₂ (fun x y : ℤ => x+y) endpointPair16At90 totalAt108).trans (by decide))
  have totalAt72 : pairEndpointPart 0 ⟨8, by decide⟩ 72 392 = 135942886497 :=
    (pairEndpoint_split 0 ⟨8, by decide⟩ 72 18 374).trans
      ((congrArg₂ (fun x y : ℤ => x+y) endpointPair16At72 totalAt90).trans (by decide))
  have totalAt54 : pairEndpointPart 0 ⟨8, by decide⟩ 54 410 = 149052086290 :=
    (pairEndpoint_split 0 ⟨8, by decide⟩ 54 18 392).trans
      ((congrArg₂ (fun x y : ℤ => x+y) endpointPair16At54 totalAt72).trans (by decide))
  have totalAt36 : pairEndpointPart 0 ⟨8, by decide⟩ 36 428 = 149793292874 :=
    (pairEndpoint_split 0 ⟨8, by decide⟩ 36 18 410).trans
      ((congrArg₂ (fun x y : ℤ => x+y) endpointPair16At36 totalAt54).trans (by decide))
  have totalAt18 : pairEndpointPart 0 ⟨8, by decide⟩ 18 446 = 151895725345 :=
    (pairEndpoint_split 0 ⟨8, by decide⟩ 18 18 428).trans
      ((congrArg₂ (fun x y : ℤ => x+y) endpointPair16At18 totalAt36).trans (by decide))
  have totalAt0 : pairEndpointPart 0 ⟨8, by decide⟩ 0 464 = 155618340423 :=
    (pairEndpoint_split 0 ⟨8, by decide⟩ 0 18 446).trans
      ((congrArg₂ (fun x y : ℤ => x+y) endpointPair16At0 totalAt18).trans (by decide))
  exact (pairEndpoint_whole 0 ⟨8, by decide⟩).symm.trans totalAt0

private theorem checkedCost16 : signedEndpointCost 0 ⟨8, by decide⟩=8954943748614353 := by
  change (1099:ℤ)*((analyticMarkedFor packedPower 16:ℤ)-analyticPairWord 0 ⟨8, by decide⟩)=8954943748614353
  exact (congrArg₂ (fun mark : ℕ => fun refund : ℤ => (1099:ℤ)*((mark:ℤ)-refund))
    endpointMarkTotal16 endpointPairTotal16).trans (by decide)

private theorem endpointMarkTotal1 : analyticMarkedFor packedPower 1=8300537611517 := by
  have totalAt249 : markedEndpointPart 1 249 4 = 66075347755 :=
    endpointMark1At249
  have totalAt245 : markedEndpointPart 1 245 8 = 131923871467 :=
    certifiedMarkedConcat 1 245 4 4
      65848523712 66075347755 131923871467
      endpointMark1At245 totalAt249 (by decide)
  have totalAt241 : markedEndpointPart 1 241 12 = 197964950288 :=
    certifiedMarkedConcat 1 241 4 8
      66041078821 131923871467 197964950288
      endpointMark1At241 totalAt245 (by decide)
  have totalAt237 : markedEndpointPart 1 237 16 = 263820686253 :=
    certifiedMarkedConcat 1 237 4 12
      65855735965 197964950288 263820686253
      endpointMark1At237 totalAt241 (by decide)
  have totalAt235 : markedEndpointPart 1 235 18 = 296878049936 :=
    certifiedMarkedConcat 1 235 2 16
      33057363683 263820686253 296878049936
      endpointMark1At235 totalAt237 (by decide)
  have totalAt233 : markedEndpointPart 1 233 20 = 330057331066 :=
    certifiedMarkedConcat 1 233 2 18
      33179281130 296878049936 330057331066
      endpointMark1At233 totalAt235 (by decide)
  have totalAt231 : markedEndpointPart 1 231 22 = 363376377467 :=
    certifiedMarkedConcat 1 231 2 20
      33319046401 330057331066 363376377467
      endpointMark1At231 totalAt233 (by decide)
  have totalAt229 : markedEndpointPart 1 229 24 = 396759460496 :=
    certifiedMarkedConcat 1 229 2 22
      33383083029 363376377467 396759460496
      endpointMark1At229 totalAt231 (by decide)
  have totalAt227 : markedEndpointPart 1 227 26 = 430206515960 :=
    certifiedMarkedConcat 1 227 2 24
      33447055464 396759460496 430206515960
      endpointMark1At227 totalAt229 (by decide)
  have totalAt225 : markedEndpointPart 1 225 28 = 463826551124 :=
    certifiedMarkedConcat 1 225 2 26
      33620035164 430206515960 463826551124
      endpointMark1At225 totalAt227 (by decide)
  have totalAt223 : markedEndpointPart 1 223 30 = 497691982190 :=
    certifiedMarkedConcat 1 223 2 28
      33865431066 463826551124 497691982190
      endpointMark1At223 totalAt225 (by decide)
  have totalAt221 : markedEndpointPart 1 221 32 = 531841401042 :=
    certifiedMarkedConcat 1 221 2 30
      34149418852 497691982190 531841401042
      endpointMark1At221 totalAt223 (by decide)
  have totalAt219 : markedEndpointPart 1 219 34 = 566655631944 :=
    certifiedMarkedConcat 1 219 2 32
      34814230902 531841401042 566655631944
      endpointMark1At219 totalAt221 (by decide)
  have totalAt217 : markedEndpointPart 1 217 36 = 602474406333 :=
    certifiedMarkedConcat 1 217 2 34
      35818774389 566655631944 602474406333
      endpointMark1At217 totalAt219 (by decide)
  have totalAt215 : markedEndpointPart 1 215 38 = 639400065681 :=
    certifiedMarkedConcat 1 215 2 36
      36925659348 602474406333 639400065681
      endpointMark1At215 totalAt217 (by decide)
  have totalAt213 : markedEndpointPart 1 213 40 = 677575000363 :=
    certifiedMarkedConcat 1 213 2 38
      38174934682 639400065681 677575000363
      endpointMark1At213 totalAt215 (by decide)
  have totalAt211 : markedEndpointPart 1 211 42 = 716881556461 :=
    certifiedMarkedConcat 1 211 2 40
      39306556098 677575000363 716881556461
      endpointMark1At211 totalAt213 (by decide)
  have totalAt209 : markedEndpointPart 1 209 44 = 757342887962 :=
    certifiedMarkedConcat 1 209 2 42
      40461331501 716881556461 757342887962
      endpointMark1At209 totalAt211 (by decide)
  have totalAt207 : markedEndpointPart 1 207 46 = 798895687787 :=
    certifiedMarkedConcat 1 207 2 44
      41552799825 757342887962 798895687787
      endpointMark1At207 totalAt209 (by decide)
  have totalAt205 : markedEndpointPart 1 205 48 = 841544098984 :=
    certifiedMarkedConcat 1 205 2 46
      42648411197 798895687787 841544098984
      endpointMark1At205 totalAt207 (by decide)
  have totalAt203 : markedEndpointPart 1 203 50 = 885205235756 :=
    certifiedMarkedConcat 1 203 2 48
      43661136772 841544098984 885205235756
      endpointMark1At203 totalAt205 (by decide)
  have totalAt201 : markedEndpointPart 1 201 52 = 930045071388 :=
    certifiedMarkedConcat 1 201 2 50
      44839835632 885205235756 930045071388
      endpointMark1At201 totalAt203 (by decide)
  have totalAt199 : markedEndpointPart 1 199 54 = 975824293719 :=
    certifiedMarkedConcat 1 199 2 52
      45779222331 930045071388 975824293719
      endpointMark1At199 totalAt201 (by decide)
  have totalAt197 : markedEndpointPart 1 197 56 = 1022843950013 :=
    certifiedMarkedConcat 1 197 2 54
      47019656294 975824293719 1022843950013
      endpointMark1At197 totalAt199 (by decide)
  have totalAt195 : markedEndpointPart 1 195 58 = 1070624691173 :=
    certifiedMarkedConcat 1 195 2 56
      47780741160 1022843950013 1070624691173
      endpointMark1At195 totalAt197 (by decide)
  have totalAt193 : markedEndpointPart 1 193 60 = 1119506667832 :=
    certifiedMarkedConcat 1 193 2 58
      48881976659 1070624691173 1119506667832
      endpointMark1At193 totalAt195 (by decide)
  have totalAt191 : markedEndpointPart 1 191 62 = 1169444816927 :=
    certifiedMarkedConcat 1 191 2 60
      49938149095 1119506667832 1169444816927
      endpointMark1At191 totalAt193 (by decide)
  have totalAt189 : markedEndpointPart 1 189 64 = 1220397509235 :=
    certifiedMarkedConcat 1 189 2 62
      50952692308 1169444816927 1220397509235
      endpointMark1At189 totalAt191 (by decide)
  have totalAt187 : markedEndpointPart 1 187 66 = 1272507536535 :=
    certifiedMarkedConcat 1 187 2 64
      52110027300 1220397509235 1272507536535
      endpointMark1At187 totalAt189 (by decide)
  have totalAt185 : markedEndpointPart 1 185 68 = 1325569974851 :=
    certifiedMarkedConcat 1 185 2 66
      53062438316 1272507536535 1325569974851
      endpointMark1At185 totalAt187 (by decide)
  have totalAt183 : markedEndpointPart 1 183 70 = 1379781782130 :=
    certifiedMarkedConcat 1 183 2 68
      54211807279 1325569974851 1379781782130
      endpointMark1At183 totalAt185 (by decide)
  have totalAt181 : markedEndpointPart 1 181 72 = 1435097891723 :=
    certifiedMarkedConcat 1 181 2 70
      55316109593 1379781782130 1435097891723
      endpointMark1At181 totalAt183 (by decide)
  have totalAt179 : markedEndpointPart 1 179 74 = 1491462638919 :=
    certifiedMarkedConcat 1 179 2 72
      56364747196 1435097891723 1491462638919
      endpointMark1At179 totalAt181 (by decide)
  have totalAt177 : markedEndpointPart 1 177 76 = 1549057250987 :=
    certifiedMarkedConcat 1 177 2 74
      57594612068 1491462638919 1549057250987
      endpointMark1At177 totalAt179 (by decide)
  have totalAt175 : markedEndpointPart 1 175 78 = 1607632339630 :=
    certifiedMarkedConcat 1 175 2 76
      58575088643 1549057250987 1607632339630
      endpointMark1At175 totalAt177 (by decide)
  have totalAt173 : markedEndpointPart 1 173 80 = 1667434933751 :=
    certifiedMarkedConcat 1 173 2 78
      59802594121 1607632339630 1667434933751
      endpointMark1At173 totalAt175 (by decide)
  have totalAt171 : markedEndpointPart 1 171 82 = 1728392149009 :=
    certifiedMarkedConcat 1 171 2 80
      60957215258 1667434933751 1728392149009
      endpointMark1At171 totalAt173 (by decide)
  have totalAt169 : markedEndpointPart 1 169 84 = 1790473215388 :=
    certifiedMarkedConcat 1 169 2 82
      62081066379 1728392149009 1790473215388
      endpointMark1At169 totalAt171 (by decide)
  have totalAt167 : markedEndpointPart 1 167 86 = 1853744577542 :=
    certifiedMarkedConcat 1 167 2 84
      63271362154 1790473215388 1853744577542
      endpointMark1At167 totalAt169 (by decide)
  have totalAt165 : markedEndpointPart 1 165 88 = 1918181350035 :=
    certifiedMarkedConcat 1 165 2 86
      64436772493 1853744577542 1918181350035
      endpointMark1At165 totalAt167 (by decide)
  have totalAt163 : markedEndpointPart 1 163 90 = 1983935876870 :=
    certifiedMarkedConcat 1 163 2 88
      65754526835 1918181350035 1983935876870
      endpointMark1At163 totalAt165 (by decide)
  have totalAt161 : markedEndpointPart 1 161 92 = 2050813068477 :=
    certifiedMarkedConcat 1 161 2 90
      66877191607 1983935876870 2050813068477
      endpointMark1At161 totalAt163 (by decide)
  have totalAt159 : markedEndpointPart 1 159 94 = 2119020835430 :=
    certifiedMarkedConcat 1 159 2 92
      68207766953 2050813068477 2119020835430
      endpointMark1At159 totalAt161 (by decide)
  have totalAt157 : markedEndpointPart 1 157 96 = 2188520815957 :=
    certifiedMarkedConcat 1 157 2 94
      69499980527 2119020835430 2188520815957
      endpointMark1At157 totalAt159 (by decide)
  have totalAt155 : markedEndpointPart 1 155 98 = 2259281550863 :=
    certifiedMarkedConcat 1 155 2 96
      70760734906 2188520815957 2259281550863
      endpointMark1At155 totalAt157 (by decide)
  have totalAt153 : markedEndpointPart 1 153 100 = 2331479436590 :=
    certifiedMarkedConcat 1 153 2 98
      72197885727 2259281550863 2331479436590
      endpointMark1At153 totalAt155 (by decide)
  have totalAt151 : markedEndpointPart 1 151 102 = 2404901764306 :=
    certifiedMarkedConcat 1 151 2 100
      73422327716 2331479436590 2404901764306
      endpointMark1At151 totalAt153 (by decide)
  have totalAt149 : markedEndpointPart 1 149 104 = 2479768241610 :=
    certifiedMarkedConcat 1 149 2 102
      74866477304 2404901764306 2479768241610
      endpointMark1At149 totalAt151 (by decide)
  have totalAt147 : markedEndpointPart 1 147 106 = 2555937031769 :=
    certifiedMarkedConcat 1 147 2 104
      76168790159 2479768241610 2555937031769
      endpointMark1At147 totalAt149 (by decide)
  have totalAt145 : markedEndpointPart 1 145 108 = 2633172159339 :=
    certifiedMarkedConcat 1 145 2 106
      77235127570 2555937031769 2633172159339
      endpointMark1At145 totalAt147 (by decide)
  have totalAt143 : markedEndpointPart 1 143 110 = 2711550768661 :=
    certifiedMarkedConcat 1 143 2 108
      78378609322 2633172159339 2711550768661
      endpointMark1At143 totalAt145 (by decide)
  have totalAt141 : markedEndpointPart 1 141 112 = 2790882860493 :=
    certifiedMarkedConcat 1 141 2 110
      79332091832 2711550768661 2790882860493
      endpointMark1At141 totalAt143 (by decide)
  have totalAt139 : markedEndpointPart 1 139 114 = 2871377452457 :=
    certifiedMarkedConcat 1 139 2 112
      80494591964 2790882860493 2871377452457
      endpointMark1At139 totalAt141 (by decide)
  have totalAt137 : markedEndpointPart 1 137 116 = 2952881462761 :=
    certifiedMarkedConcat 1 137 2 114
      81504010304 2871377452457 2952881462761
      endpointMark1At137 totalAt139 (by decide)
  have totalAt135 : markedEndpointPart 1 135 118 = 3035615474348 :=
    certifiedMarkedConcat 1 135 2 116
      82734011587 2952881462761 3035615474348
      endpointMark1At135 totalAt137 (by decide)
  have totalAt133 : markedEndpointPart 1 133 120 = 3119419553156 :=
    certifiedMarkedConcat 1 133 2 118
      83804078808 3035615474348 3119419553156
      endpointMark1At133 totalAt135 (by decide)
  have totalAt131 : markedEndpointPart 1 131 122 = 3204526879193 :=
    certifiedMarkedConcat 1 131 2 120
      85107326037 3119419553156 3204526879193
      endpointMark1At131 totalAt133 (by decide)
  have totalAt129 : markedEndpointPart 1 129 124 = 3290779491514 :=
    certifiedMarkedConcat 1 129 2 122
      86252612321 3204526879193 3290779491514
      endpointMark1At129 totalAt131 (by decide)
  have totalAt127 : markedEndpointPart 1 127 126 = 3378406255357 :=
    certifiedMarkedConcat 1 127 2 124
      87626763843 3290779491514 3378406255357
      endpointMark1At127 totalAt129 (by decide)
  have totalAt125 : markedEndpointPart 1 125 128 = 3467294805073 :=
    certifiedMarkedConcat 1 125 2 126
      88888549716 3378406255357 3467294805073
      endpointMark1At125 totalAt127 (by decide)
  have totalAt123 : markedEndpointPart 1 123 130 = 3557677004202 :=
    certifiedMarkedConcat 1 123 2 128
      90382199129 3467294805073 3557677004202
      endpointMark1At123 totalAt125 (by decide)
  have totalAt121 : markedEndpointPart 1 121 132 = 3649638336767 :=
    certifiedMarkedConcat 1 121 2 130
      91961332565 3557677004202 3649638336767
      endpointMark1At121 totalAt123 (by decide)
  have totalAt119 : markedEndpointPart 1 119 134 = 3743334182052 :=
    certifiedMarkedConcat 1 119 2 132
      93695845285 3649638336767 3743334182052
      endpointMark1At119 totalAt121 (by decide)
  have totalAt117 : markedEndpointPart 1 117 136 = 3838853689018 :=
    certifiedMarkedConcat 1 117 2 134
      95519506966 3743334182052 3838853689018
      endpointMark1At117 totalAt119 (by decide)
  have totalAt115 : markedEndpointPart 1 115 138 = 3936278985367 :=
    certifiedMarkedConcat 1 115 2 136
      97425296349 3838853689018 3936278985367
      endpointMark1At115 totalAt117 (by decide)
  have totalAt113 : markedEndpointPart 1 113 140 = 4035851057830 :=
    certifiedMarkedConcat 1 113 2 138
      99572072463 3936278985367 4035851057830
      endpointMark1At113 totalAt115 (by decide)
  have totalAt111 : markedEndpointPart 1 111 142 = 4137574957774 :=
    certifiedMarkedConcat 1 111 2 140
      101723899944 4035851057830 4137574957774
      endpointMark1At111 totalAt113 (by decide)
  have totalAt109 : markedEndpointPart 1 109 144 = 4241711875192 :=
    certifiedMarkedConcat 1 109 2 142
      104136917418 4137574957774 4241711875192
      endpointMark1At109 totalAt111 (by decide)
  have totalAt107 : markedEndpointPart 1 107 146 = 4348260361086 :=
    certifiedMarkedConcat 1 107 2 144
      106548485894 4241711875192 4348260361086
      endpointMark1At107 totalAt109 (by decide)
  have totalAt105 : markedEndpointPart 1 105 148 = 4457438910306 :=
    certifiedMarkedConcat 1 105 2 146
      109178549220 4348260361086 4457438910306
      endpointMark1At105 totalAt107 (by decide)
  have totalAt103 : markedEndpointPart 1 103 150 = 4569368902257 :=
    certifiedMarkedConcat 1 103 2 148
      111929991951 4457438910306 4569368902257
      endpointMark1At103 totalAt105 (by decide)
  have totalAt101 : markedEndpointPart 1 101 152 = 4684173217561 :=
    certifiedMarkedConcat 1 101 2 150
      114804315304 4569368902257 4684173217561
      endpointMark1At101 totalAt103 (by decide)
  have totalAt99 : markedEndpointPart 1 99 154 = 4802082682476 :=
    certifiedMarkedConcat 1 99 2 152
      117909464915 4684173217561 4802082682476
      endpointMark1At99 totalAt101 (by decide)
  have totalAt97 : markedEndpointPart 1 97 156 = 4923178658864 :=
    certifiedMarkedConcat 1 97 2 154
      121095976388 4802082682476 4923178658864
      endpointMark1At97 totalAt99 (by decide)
  have totalAt95 : markedEndpointPart 1 95 158 = 5047716455714 :=
    certifiedMarkedConcat 1 95 2 156
      124537796850 4923178658864 5047716455714
      endpointMark1At95 totalAt97 (by decide)
  have totalAt93 : markedEndpointPart 1 93 160 = 5175784209745 :=
    certifiedMarkedConcat 1 93 2 158
      128067754031 5047716455714 5175784209745
      endpointMark1At93 totalAt95 (by decide)
  have totalAt91 : markedEndpointPart 1 91 162 = 5307622194100 :=
    certifiedMarkedConcat 1 91 2 160
      131837984355 5175784209745 5307622194100
      endpointMark1At91 totalAt93 (by decide)
  have totalAt89 : markedEndpointPart 1 89 164 = 5443413537432 :=
    certifiedMarkedConcat 1 89 2 162
      135791343332 5307622194100 5443413537432
      endpointMark1At89 totalAt91 (by decide)
  have totalAt87 : markedEndpointPart 1 87 166 = 5583352244227 :=
    certifiedMarkedConcat 1 87 2 164
      139938706795 5443413537432 5583352244227
      endpointMark1At87 totalAt89 (by decide)
  have totalAt85 : markedEndpointPart 1 85 168 = 5727737929745 :=
    certifiedMarkedConcat 1 85 2 166
      144385685518 5583352244227 5727737929745
      endpointMark1At85 totalAt87 (by decide)
  have totalAt83 : markedEndpointPart 1 83 170 = 5876774765882 :=
    certifiedMarkedConcat 1 83 2 168
      149036836137 5727737929745 5876774765882
      endpointMark1At83 totalAt85 (by decide)
  have totalAt81 : markedEndpointPart 1 81 172 = 6030729565044 :=
    certifiedMarkedConcat 1 81 2 170
      153954799162 5876774765882 6030729565044
      endpointMark1At81 totalAt83 (by decide)
  have totalAt79 : markedEndpointPart 1 79 174 = 6189979776344 :=
    certifiedMarkedConcat 1 79 2 172
      159250211300 6030729565044 6189979776344
      endpointMark1At79 totalAt81 (by decide)
  have totalAt77 : markedEndpointPart 1 77 176 = 6354820916322 :=
    certifiedMarkedConcat 1 77 2 174
      164841139978 6189979776344 6354820916322
      endpointMark1At77 totalAt79 (by decide)
  have totalAt75 : markedEndpointPart 1 75 178 = 6525573594069 :=
    certifiedMarkedConcat 1 75 2 176
      170752677747 6354820916322 6525573594069
      endpointMark1At75 totalAt77 (by decide)
  have totalAt73 : markedEndpointPart 1 73 180 = 6702569202255 :=
    certifiedMarkedConcat 1 73 2 178
      176995608186 6525573594069 6702569202255
      endpointMark1At73 totalAt75 (by decide)
  have totalAt71 : markedEndpointPart 1 71 182 = 6886160599505 :=
    certifiedMarkedConcat 1 71 2 180
      183591397250 6702569202255 6886160599505
      endpointMark1At71 totalAt73 (by decide)
  have totalAt69 : markedEndpointPart 1 69 184 = 7076728493565 :=
    certifiedMarkedConcat 1 69 2 182
      190567894060 6886160599505 7076728493565
      endpointMark1At69 totalAt71 (by decide)
  have totalAt67 : markedEndpointPart 1 67 186 = 7274686276439 :=
    certifiedMarkedConcat 1 67 2 184
      197957782874 7076728493565 7274686276439
      endpointMark1At67 totalAt69 (by decide)
  have totalAt65 : markedEndpointPart 1 65 188 = 7480484581293 :=
    certifiedMarkedConcat 1 65 2 186
      205798304854 7274686276439 7480484581293
      endpointMark1At65 totalAt67 (by decide)
  have totalAt63 : markedEndpointPart 1 63 190 = 7694616162549 :=
    certifiedMarkedConcat 1 63 2 188
      214131581256 7480484581293 7694616162549
      endpointMark1At63 totalAt65 (by decide)
  have totalAt61 : markedEndpointPart 1 61 192 = 7917621413565 :=
    certifiedMarkedConcat 1 61 2 190
      223005251016 7694616162549 7917621413565
      endpointMark1At61 totalAt63 (by decide)
  have totalAt59 : markedEndpointPart 1 59 194 = 8150094762000 :=
    certifiedMarkedConcat 1 59 2 192
      232473348435 7917621413565 8150094762000
      endpointMark1At59 totalAt61 (by decide)
  have totalAt57 : markedEndpointPart 1 57 196 = 8300537611517 :=
    certifiedMarkedConcat 1 57 2 194
      150442849517 8150094762000 8300537611517
      endpointMark1At57 totalAt59 (by decide)
  exact (markedEndpoint_whole 1).symm.trans totalAt57

private theorem endpointPairTotal1 : analyticPairWord 1 ⟨0, by decide⟩=149514271721 := by
  have totalAt450 : pairEndpointPart 1 ⟨0, by decide⟩ 450 14 = 1297486591 :=
    endpointPair1At450
  have totalAt432 : pairEndpointPart 1 ⟨0, by decide⟩ 432 32 = 7388494870 :=
    (pairEndpoint_split 1 ⟨0, by decide⟩ 432 18 14).trans
      ((congrArg₂ (fun x y : ℤ => x+y) endpointPair1At432 totalAt450).trans (by decide))
  have totalAt414 : pairEndpointPart 1 ⟨0, by decide⟩ 414 50 = 9697683893 :=
    (pairEndpoint_split 1 ⟨0, by decide⟩ 414 18 32).trans
      ((congrArg₂ (fun x y : ℤ => x+y) endpointPair1At414 totalAt432).trans (by decide))
  have totalAt396 : pairEndpointPart 1 ⟨0, by decide⟩ 396 68 = 16546435628 :=
    (pairEndpoint_split 1 ⟨0, by decide⟩ 396 18 50).trans
      ((congrArg₂ (fun x y : ℤ => x+y) endpointPair1At396 totalAt414).trans (by decide))
  have totalAt378 : pairEndpointPart 1 ⟨0, by decide⟩ 378 86 = 19089222158 :=
    (pairEndpoint_split 1 ⟨0, by decide⟩ 378 18 68).trans
      ((congrArg₂ (fun x y : ℤ => x+y) endpointPair1At378 totalAt396).trans (by decide))
  have totalAt360 : pairEndpointPart 1 ⟨0, by decide⟩ 360 104 = 25600466065 :=
    (pairEndpoint_split 1 ⟨0, by decide⟩ 360 18 86).trans
      ((congrArg₂ (fun x y : ℤ => x+y) endpointPair1At360 totalAt378).trans (by decide))
  have totalAt342 : pairEndpointPart 1 ⟨0, by decide⟩ 342 122 = 30198768813 :=
    (pairEndpoint_split 1 ⟨0, by decide⟩ 342 18 104).trans
      ((congrArg₂ (fun x y : ℤ => x+y) endpointPair1At342 totalAt360).trans (by decide))
  have totalAt324 : pairEndpointPart 1 ⟨0, by decide⟩ 324 140 = 35334196592 :=
    (pairEndpoint_split 1 ⟨0, by decide⟩ 324 18 122).trans
      ((congrArg₂ (fun x y : ℤ => x+y) endpointPair1At324 totalAt342).trans (by decide))
  have totalAt306 : pairEndpointPart 1 ⟨0, by decide⟩ 306 158 = 43737574421 :=
    (pairEndpoint_split 1 ⟨0, by decide⟩ 306 18 140).trans
      ((congrArg₂ (fun x y : ℤ => x+y) endpointPair1At306 totalAt324).trans (by decide))
  have totalAt288 : pairEndpointPart 1 ⟨0, by decide⟩ 288 176 = 46523392266 :=
    (pairEndpoint_split 1 ⟨0, by decide⟩ 288 18 158).trans
      ((congrArg₂ (fun x y : ℤ => x+y) endpointPair1At288 totalAt306).trans (by decide))
  have totalAt270 : pairEndpointPart 1 ⟨0, by decide⟩ 270 194 = 54672259421 :=
    (pairEndpoint_split 1 ⟨0, by decide⟩ 270 18 176).trans
      ((congrArg₂ (fun x y : ℤ => x+y) endpointPair1At270 totalAt288).trans (by decide))
  have totalAt252 : pairEndpointPart 1 ⟨0, by decide⟩ 252 212 = 61188402879 :=
    (pairEndpoint_split 1 ⟨0, by decide⟩ 252 18 194).trans
      ((congrArg₂ (fun x y : ℤ => x+y) endpointPair1At252 totalAt270).trans (by decide))
  have totalAt234 : pairEndpointPart 1 ⟨0, by decide⟩ 234 230 = 65795987624 :=
    (pairEndpoint_split 1 ⟨0, by decide⟩ 234 18 212).trans
      ((congrArg₂ (fun x y : ℤ => x+y) endpointPair1At234 totalAt252).trans (by decide))
  have totalAt216 : pairEndpointPart 1 ⟨0, by decide⟩ 216 248 = 76055268481 :=
    (pairEndpoint_split 1 ⟨0, by decide⟩ 216 18 230).trans
      ((congrArg₂ (fun x y : ℤ => x+y) endpointPair1At216 totalAt234).trans (by decide))
  have totalAt198 : pairEndpointPart 1 ⟨0, by decide⟩ 198 266 = 80205443569 :=
    (pairEndpoint_split 1 ⟨0, by decide⟩ 198 18 248).trans
      ((congrArg₂ (fun x y : ℤ => x+y) endpointPair1At198 totalAt216).trans (by decide))
  have totalAt180 : pairEndpointPart 1 ⟨0, by decide⟩ 180 284 = 86194373138 :=
    (pairEndpoint_split 1 ⟨0, by decide⟩ 180 18 266).trans
      ((congrArg₂ (fun x y : ℤ => x+y) endpointPair1At180 totalAt198).trans (by decide))
  have totalAt162 : pairEndpointPart 1 ⟨0, by decide⟩ 162 302 = 98045882334 :=
    (pairEndpoint_split 1 ⟨0, by decide⟩ 162 18 284).trans
      ((congrArg₂ (fun x y : ℤ => x+y) endpointPair1At162 totalAt180).trans (by decide))
  have totalAt144 : pairEndpointPart 1 ⟨0, by decide⟩ 144 320 = 100829427775 :=
    (pairEndpoint_split 1 ⟨0, by decide⟩ 144 18 302).trans
      ((congrArg₂ (fun x y : ℤ => x+y) endpointPair1At144 totalAt162).trans (by decide))
  have totalAt126 : pairEndpointPart 1 ⟨0, by decide⟩ 126 338 = 107919587267 :=
    (pairEndpoint_split 1 ⟨0, by decide⟩ 126 18 320).trans
      ((congrArg₂ (fun x y : ℤ => x+y) endpointPair1At126 totalAt144).trans (by decide))
  have totalAt108 : pairEndpointPart 1 ⟨0, by decide⟩ 108 356 = 120201052170 :=
    (pairEndpoint_split 1 ⟨0, by decide⟩ 108 18 338).trans
      ((congrArg₂ (fun x y : ℤ => x+y) endpointPair1At108 totalAt126).trans (by decide))
  have totalAt90 : pairEndpointPart 1 ⟨0, by decide⟩ 90 374 = 122550501257 :=
    (pairEndpoint_split 1 ⟨0, by decide⟩ 90 18 356).trans
      ((congrArg₂ (fun x y : ℤ => x+y) endpointPair1At90 totalAt108).trans (by decide))
  have totalAt72 : pairEndpointPart 1 ⟨0, by decide⟩ 72 392 = 130201062750 :=
    (pairEndpoint_split 1 ⟨0, by decide⟩ 72 18 374).trans
      ((congrArg₂ (fun x y : ℤ => x+y) endpointPair1At72 totalAt90).trans (by decide))
  have totalAt54 : pairEndpointPart 1 ⟨0, by decide⟩ 54 410 = 143169387955 :=
    (pairEndpoint_split 1 ⟨0, by decide⟩ 54 18 392).trans
      ((congrArg₂ (fun x y : ℤ => x+y) endpointPair1At54 totalAt72).trans (by decide))
  have totalAt36 : pairEndpointPart 1 ⟨0, by decide⟩ 36 428 = 143825465191 :=
    (pairEndpoint_split 1 ⟨0, by decide⟩ 36 18 410).trans
      ((congrArg₂ (fun x y : ℤ => x+y) endpointPair1At36 totalAt54).trans (by decide))
  have totalAt18 : pairEndpointPart 1 ⟨0, by decide⟩ 18 446 = 145839602725 :=
    (pairEndpoint_split 1 ⟨0, by decide⟩ 18 18 428).trans
      ((congrArg₂ (fun x y : ℤ => x+y) endpointPair1At18 totalAt36).trans (by decide))
  have totalAt0 : pairEndpointPart 1 ⟨0, by decide⟩ 0 464 = 149514271721 :=
    (pairEndpoint_split 1 ⟨0, by decide⟩ 0 18 446).trans
      ((congrArg₂ (fun x y : ℤ => x+y) endpointPair1At0 totalAt18).trans (by decide))
  exact (pairEndpoint_whole 1 ⟨0, by decide⟩).symm.trans totalAt0

private theorem checkedCost1 : signedEndpointCost 1 ⟨0, by decide⟩=8892766463717436 := by
  change (1091:ℤ)*((analyticMarkedFor packedPower 1:ℤ)-analyticPairWord 1 ⟨0, by decide⟩)=8892766463717436
  exact (congrArg₂ (fun mark : ℕ => fun refund : ℤ => (1091:ℤ)*((mark:ℤ)-refund))
    endpointMarkTotal1 endpointPairTotal1).trans (by decide)

private theorem endpointMarkTotal17 : analyticMarkedFor packedPower 17=8301213796141 := by
  have totalAt249 : markedEndpointPart 17 249 4 = 66430496835 :=
    endpointMark17At249
  have totalAt245 : markedEndpointPart 17 245 8 = 132669021664 :=
    certifiedMarkedConcat 17 245 4 4
      66238524829 66430496835 132669021664
      endpointMark17At245 totalAt249 (by decide)
  have totalAt241 : markedEndpointPart 17 241 12 = 198341942363 :=
    certifiedMarkedConcat 17 241 4 8
      65672920699 132669021664 198341942363
      endpointMark17At241 totalAt245 (by decide)
  have totalAt237 : markedEndpointPart 17 237 16 = 264481666817 :=
    certifiedMarkedConcat 17 237 4 12
      66139724454 198341942363 264481666817
      endpointMark17At237 totalAt241 (by decide)
  have totalAt235 : markedEndpointPart 17 235 18 = 297530705080 :=
    certifiedMarkedConcat 17 235 2 16
      33049038263 264481666817 297530705080
      endpointMark17At235 totalAt237 (by decide)
  have totalAt233 : markedEndpointPart 17 233 20 = 330604196115 :=
    certifiedMarkedConcat 17 233 2 18
      33073491035 297530705080 330604196115
      endpointMark17At233 totalAt235 (by decide)
  have totalAt231 : markedEndpointPart 17 231 22 = 363729942381 :=
    certifiedMarkedConcat 17 231 2 20
      33125746266 330604196115 363729942381
      endpointMark17At231 totalAt233 (by decide)
  have totalAt229 : markedEndpointPart 17 229 24 = 397071773487 :=
    certifiedMarkedConcat 17 229 2 22
      33341831106 363729942381 397071773487
      endpointMark17At229 totalAt231 (by decide)
  have totalAt227 : markedEndpointPart 17 227 26 = 430624803570 :=
    certifiedMarkedConcat 17 227 2 24
      33553030083 397071773487 430624803570
      endpointMark17At227 totalAt229 (by decide)
  have totalAt225 : markedEndpointPart 17 225 28 = 464281580697 :=
    certifiedMarkedConcat 17 225 2 26
      33656777127 430624803570 464281580697
      endpointMark17At225 totalAt227 (by decide)
  have totalAt223 : markedEndpointPart 17 223 30 = 498086121920 :=
    certifiedMarkedConcat 17 223 2 28
      33804541223 464281580697 498086121920
      endpointMark17At223 totalAt225 (by decide)
  have totalAt221 : markedEndpointPart 17 221 32 = 532473823402 :=
    certifiedMarkedConcat 17 221 2 30
      34387701482 498086121920 532473823402
      endpointMark17At221 totalAt223 (by decide)
  have totalAt219 : markedEndpointPart 17 219 34 = 567686903693 :=
    certifiedMarkedConcat 17 219 2 32
      35213080291 532473823402 567686903693
      endpointMark17At219 totalAt221 (by decide)
  have totalAt217 : markedEndpointPart 17 217 36 = 603943684591 :=
    certifiedMarkedConcat 17 217 2 34
      36256780898 567686903693 603943684591
      endpointMark17At217 totalAt219 (by decide)
  have totalAt215 : markedEndpointPart 17 215 38 = 641392674453 :=
    certifiedMarkedConcat 17 215 2 36
      37448989862 603943684591 641392674453
      endpointMark17At215 totalAt217 (by decide)
  have totalAt213 : markedEndpointPart 17 213 40 = 679948091755 :=
    certifiedMarkedConcat 17 213 2 38
      38555417302 641392674453 679948091755
      endpointMark17At213 totalAt215 (by decide)
  have totalAt211 : markedEndpointPart 17 211 42 = 719689959732 :=
    certifiedMarkedConcat 17 211 2 40
      39741867977 679948091755 719689959732
      endpointMark17At211 totalAt213 (by decide)
  have totalAt209 : markedEndpointPart 17 209 44 = 760498437018 :=
    certifiedMarkedConcat 17 209 2 42
      40808477286 719689959732 760498437018
      endpointMark17At209 totalAt211 (by decide)
  have totalAt207 : markedEndpointPart 17 207 46 = 802348497654 :=
    certifiedMarkedConcat 17 207 2 44
      41850060636 760498437018 802348497654
      endpointMark17At207 totalAt209 (by decide)
  have totalAt205 : markedEndpointPart 17 205 48 = 845250560353 :=
    certifiedMarkedConcat 17 205 2 46
      42902062699 802348497654 845250560353
      endpointMark17At205 totalAt207 (by decide)
  have totalAt203 : markedEndpointPart 17 203 50 = 889168931940 :=
    certifiedMarkedConcat 17 203 2 48
      43918371587 845250560353 889168931940
      endpointMark17At203 totalAt205 (by decide)
  have totalAt201 : markedEndpointPart 17 201 52 = 934030149229 :=
    certifiedMarkedConcat 17 201 2 50
      44861217289 889168931940 934030149229
      endpointMark17At201 totalAt203 (by decide)
  have totalAt199 : markedEndpointPart 17 199 54 = 980036086988 :=
    certifiedMarkedConcat 17 199 2 52
      46005937759 934030149229 980036086988
      endpointMark17At199 totalAt201 (by decide)
  have totalAt197 : markedEndpointPart 17 197 56 = 1027010997860 :=
    certifiedMarkedConcat 17 197 2 54
      46974910872 980036086988 1027010997860
      endpointMark17At197 totalAt199 (by decide)
  have totalAt195 : markedEndpointPart 17 195 58 = 1075072354957 :=
    certifiedMarkedConcat 17 195 2 56
      48061357097 1027010997860 1075072354957
      endpointMark17At195 totalAt197 (by decide)
  have totalAt193 : markedEndpointPart 17 193 60 = 1124057593391 :=
    certifiedMarkedConcat 17 193 2 58
      48985238434 1075072354957 1124057593391
      endpointMark17At193 totalAt195 (by decide)
  have totalAt191 : markedEndpointPart 17 191 62 = 1174101163514 :=
    certifiedMarkedConcat 17 191 2 60
      50043570123 1124057593391 1174101163514
      endpointMark17At191 totalAt193 (by decide)
  have totalAt189 : markedEndpointPart 17 189 64 = 1225193688273 :=
    certifiedMarkedConcat 17 189 2 62
      51092524759 1174101163514 1225193688273
      endpointMark17At189 totalAt191 (by decide)
  have totalAt187 : markedEndpointPart 17 187 66 = 1277241003778 :=
    certifiedMarkedConcat 17 187 2 64
      52047315505 1225193688273 1277241003778
      endpointMark17At187 totalAt189 (by decide)
  have totalAt185 : markedEndpointPart 17 185 68 = 1330477827919 :=
    certifiedMarkedConcat 17 185 2 66
      53236824141 1277241003778 1330477827919
      endpointMark17At185 totalAt187 (by decide)
  have totalAt183 : markedEndpointPart 17 183 70 = 1384677182892 :=
    certifiedMarkedConcat 17 183 2 68
      54199354973 1330477827919 1384677182892
      endpointMark17At183 totalAt185 (by decide)
  have totalAt181 : markedEndpointPart 17 181 72 = 1439980821732 :=
    certifiedMarkedConcat 17 181 2 70
      55303638840 1384677182892 1439980821732
      endpointMark17At181 totalAt183 (by decide)
  have totalAt179 : markedEndpointPart 17 179 74 = 1496379333795 :=
    certifiedMarkedConcat 17 179 2 72
      56398512063 1439980821732 1496379333795
      endpointMark17At179 totalAt181 (by decide)
  have totalAt177 : markedEndpointPart 17 177 76 = 1553786821808 :=
    certifiedMarkedConcat 17 177 2 74
      57407488013 1496379333795 1553786821808
      endpointMark17At177 totalAt179 (by decide)
  have totalAt175 : markedEndpointPart 17 175 78 = 1612438727229 :=
    certifiedMarkedConcat 17 175 2 76
      58651905421 1553786821808 1612438727229
      endpointMark17At175 totalAt177 (by decide)
  have totalAt173 : markedEndpointPart 17 173 80 = 1672114894594 :=
    certifiedMarkedConcat 17 173 2 78
      59676167365 1612438727229 1672114894594
      endpointMark17At173 totalAt175 (by decide)
  have totalAt171 : markedEndpointPart 17 171 82 = 1732959836405 :=
    certifiedMarkedConcat 17 171 2 80
      60844941811 1672114894594 1732959836405
      endpointMark17At171 totalAt173 (by decide)
  have totalAt169 : markedEndpointPart 17 169 84 = 1794969879737 :=
    certifiedMarkedConcat 17 169 2 82
      62010043332 1732959836405 1794969879737
      endpointMark17At169 totalAt171 (by decide)
  have totalAt167 : markedEndpointPart 17 167 86 = 1858183338291 :=
    certifiedMarkedConcat 17 167 2 84
      63213458554 1794969879737 1858183338291
      endpointMark17At167 totalAt169 (by decide)
  have totalAt165 : markedEndpointPart 17 165 88 = 1922600350461 :=
    certifiedMarkedConcat 17 165 2 86
      64417012170 1858183338291 1922600350461
      endpointMark17At165 totalAt167 (by decide)
  have totalAt163 : markedEndpointPart 17 163 90 = 1988125036511 :=
    certifiedMarkedConcat 17 163 2 88
      65524686050 1922600350461 1988125036511
      endpointMark17At163 totalAt165 (by decide)
  have totalAt161 : markedEndpointPart 17 161 92 = 2055028811964 :=
    certifiedMarkedConcat 17 161 2 90
      66903775453 1988125036511 2055028811964
      endpointMark17At161 totalAt163 (by decide)
  have totalAt159 : markedEndpointPart 17 159 94 = 2123070160642 :=
    certifiedMarkedConcat 17 159 2 92
      68041348678 2055028811964 2123070160642
      endpointMark17At159 totalAt161 (by decide)
  have totalAt157 : markedEndpointPart 17 157 96 = 2192414678641 :=
    certifiedMarkedConcat 17 157 2 94
      69344517999 2123070160642 2192414678641
      endpointMark17At157 totalAt159 (by decide)
  have totalAt155 : markedEndpointPart 17 155 98 = 2263067477599 :=
    certifiedMarkedConcat 17 155 2 96
      70652798958 2192414678641 2263067477599
      endpointMark17At155 totalAt157 (by decide)
  have totalAt153 : markedEndpointPart 17 153 100 = 2334936309998 :=
    certifiedMarkedConcat 17 153 2 98
      71868832399 2263067477599 2334936309998
      endpointMark17At153 totalAt155 (by decide)
  have totalAt151 : markedEndpointPart 17 151 102 = 2408303499420 :=
    certifiedMarkedConcat 17 151 2 100
      73367189422 2334936309998 2408303499420
      endpointMark17At151 totalAt153 (by decide)
  have totalAt149 : markedEndpointPart 17 149 104 = 2482923235559 :=
    certifiedMarkedConcat 17 149 2 102
      74619736139 2408303499420 2482923235559
      endpointMark17At149 totalAt151 (by decide)
  have totalAt147 : markedEndpointPart 17 147 106 = 2558767297047 :=
    certifiedMarkedConcat 17 147 2 104
      75844061488 2482923235559 2558767297047
      endpointMark17At147 totalAt149 (by decide)
  have totalAt145 : markedEndpointPart 17 145 108 = 2635776321646 :=
    certifiedMarkedConcat 17 145 2 106
      77009024599 2558767297047 2635776321646
      endpointMark17At145 totalAt147 (by decide)
  have totalAt143 : markedEndpointPart 17 143 110 = 2713657817454 :=
    certifiedMarkedConcat 17 143 2 108
      77881495808 2635776321646 2713657817454
      endpointMark17At143 totalAt145 (by decide)
  have totalAt141 : markedEndpointPart 17 141 112 = 2792706231300 :=
    certifiedMarkedConcat 17 141 2 110
      79048413846 2713657817454 2792706231300
      endpointMark17At141 totalAt143 (by decide)
  have totalAt139 : markedEndpointPart 17 139 114 = 2872675449344 :=
    certifiedMarkedConcat 17 139 2 112
      79969218044 2792706231300 2872675449344
      endpointMark17At139 totalAt141 (by decide)
  have totalAt137 : markedEndpointPart 17 137 116 = 2953870986089 :=
    certifiedMarkedConcat 17 137 2 114
      81195536745 2872675449344 2953870986089
      endpointMark17At137 totalAt139 (by decide)
  have totalAt135 : markedEndpointPart 17 135 118 = 3036054381197 :=
    certifiedMarkedConcat 17 135 2 116
      82183395108 2953870986089 3036054381197
      endpointMark17At135 totalAt137 (by decide)
  have totalAt133 : markedEndpointPart 17 133 120 = 3119531009122 :=
    certifiedMarkedConcat 17 133 2 118
      83476627925 3036054381197 3119531009122
      endpointMark17At133 totalAt135 (by decide)
  have totalAt131 : markedEndpointPart 17 131 122 = 3204068140193 :=
    certifiedMarkedConcat 17 131 2 120
      84537131071 3119531009122 3204068140193
      endpointMark17At131 totalAt133 (by decide)
  have totalAt129 : markedEndpointPart 17 129 124 = 3289973724999 :=
    certifiedMarkedConcat 17 129 2 122
      85905584806 3204068140193 3289973724999
      endpointMark17At129 totalAt131 (by decide)
  have totalAt127 : markedEndpointPart 17 127 126 = 3377025333481 :=
    certifiedMarkedConcat 17 127 2 124
      87051608482 3289973724999 3377025333481
      endpointMark17At127 totalAt129 (by decide)
  have totalAt125 : markedEndpointPart 17 125 128 = 3465580825694 :=
    certifiedMarkedConcat 17 125 2 126
      88555492213 3377025333481 3465580825694
      endpointMark17At125 totalAt127 (by decide)
  have totalAt123 : markedEndpointPart 17 123 130 = 3555638411890 :=
    certifiedMarkedConcat 17 123 2 128
      90057586196 3465580825694 3555638411890
      endpointMark17At123 totalAt125 (by decide)
  have totalAt121 : markedEndpointPart 17 121 132 = 3647300624215 :=
    certifiedMarkedConcat 17 121 2 130
      91662212325 3555638411890 3647300624215
      endpointMark17At121 totalAt123 (by decide)
  have totalAt119 : markedEndpointPart 17 119 134 = 3740705473045 :=
    certifiedMarkedConcat 17 119 2 132
      93404848830 3647300624215 3740705473045
      endpointMark17At119 totalAt121 (by decide)
  have totalAt117 : markedEndpointPart 17 117 136 = 3835958320628 :=
    certifiedMarkedConcat 17 117 2 134
      95252847583 3740705473045 3835958320628
      endpointMark17At117 totalAt119 (by decide)
  have totalAt115 : markedEndpointPart 17 115 138 = 3933286356751 :=
    certifiedMarkedConcat 17 115 2 136
      97328036123 3835958320628 3933286356751
      endpointMark17At115 totalAt117 (by decide)
  have totalAt113 : markedEndpointPart 17 113 140 = 4032622822373 :=
    certifiedMarkedConcat 17 113 2 138
      99336465622 3933286356751 4032622822373
      endpointMark17At113 totalAt115 (by decide)
  have totalAt111 : markedEndpointPart 17 111 142 = 4134272083426 :=
    certifiedMarkedConcat 17 111 2 140
      101649261053 4032622822373 4134272083426
      endpointMark17At111 totalAt113 (by decide)
  have totalAt109 : markedEndpointPart 17 109 144 = 4238202971180 :=
    certifiedMarkedConcat 17 109 2 142
      103930887754 4134272083426 4238202971180
      endpointMark17At109 totalAt111 (by decide)
  have totalAt107 : markedEndpointPart 17 107 146 = 4344698529769 :=
    certifiedMarkedConcat 17 107 2 144
      106495558589 4238202971180 4344698529769
      endpointMark17At107 totalAt109 (by decide)
  have totalAt105 : markedEndpointPart 17 105 148 = 4453828607872 :=
    certifiedMarkedConcat 17 105 2 146
      109130078103 4344698529769 4453828607872
      endpointMark17At105 totalAt107 (by decide)
  have totalAt103 : markedEndpointPart 17 103 150 = 4565726493282 :=
    certifiedMarkedConcat 17 103 2 148
      111897885410 4453828607872 4565726493282
      endpointMark17At103 totalAt105 (by decide)
  have totalAt101 : markedEndpointPart 17 101 152 = 4680612549886 :=
    certifiedMarkedConcat 17 101 2 150
      114886056604 4565726493282 4680612549886
      endpointMark17At101 totalAt103 (by decide)
  have totalAt99 : markedEndpointPart 17 99 154 = 4798511530172 :=
    certifiedMarkedConcat 17 99 2 152
      117898980286 4680612549886 4798511530172
      endpointMark17At99 totalAt101 (by decide)
  have totalAt97 : markedEndpointPart 17 97 156 = 4919705382251 :=
    certifiedMarkedConcat 17 97 2 154
      121193852079 4798511530172 4919705382251
      endpointMark17At97 totalAt99 (by decide)
  have totalAt95 : markedEndpointPart 17 95 158 = 5044253310672 :=
    certifiedMarkedConcat 17 95 2 156
      124547928421 4919705382251 5044253310672
      endpointMark17At95 totalAt97 (by decide)
  have totalAt93 : markedEndpointPart 17 93 160 = 5172434131345 :=
    certifiedMarkedConcat 17 93 2 158
      128180820673 5044253310672 5172434131345
      endpointMark17At93 totalAt95 (by decide)
  have totalAt91 : markedEndpointPart 17 91 162 = 5304388345885 :=
    certifiedMarkedConcat 17 91 2 160
      131954214540 5172434131345 5304388345885
      endpointMark17At91 totalAt93 (by decide)
  have totalAt89 : markedEndpointPart 17 89 164 = 5440306467744 :=
    certifiedMarkedConcat 17 89 2 162
      135918121859 5304388345885 5440306467744
      endpointMark17At89 totalAt91 (by decide)
  have totalAt87 : markedEndpointPart 17 87 166 = 5580445978370 :=
    certifiedMarkedConcat 17 87 2 164
      140139510626 5440306467744 5580445978370
      endpointMark17At87 totalAt89 (by decide)
  have totalAt85 : markedEndpointPart 17 85 168 = 5724945219705 :=
    certifiedMarkedConcat 17 85 2 166
      144499241335 5580445978370 5724945219705
      endpointMark17At85 totalAt87 (by decide)
  have totalAt83 : markedEndpointPart 17 83 170 = 5874128106260 :=
    certifiedMarkedConcat 17 83 2 168
      149182886555 5724945219705 5874128106260
      endpointMark17At83 totalAt85 (by decide)
  have totalAt81 : markedEndpointPart 17 81 172 = 6028343388980 :=
    certifiedMarkedConcat 17 81 2 170
      154215282720 5874128106260 6028343388980
      endpointMark17At81 totalAt83 (by decide)
  have totalAt79 : markedEndpointPart 17 79 174 = 6187835640739 :=
    certifiedMarkedConcat 17 79 2 172
      159492251759 6028343388980 6187835640739
      endpointMark17At79 totalAt81 (by decide)
  have totalAt77 : markedEndpointPart 17 77 176 = 6352940935198 :=
    certifiedMarkedConcat 17 77 2 174
      165105294459 6187835640739 6352940935198
      endpointMark17At77 totalAt79 (by decide)
  have totalAt75 : markedEndpointPart 17 75 178 = 6523965431654 :=
    certifiedMarkedConcat 17 75 2 176
      171024496456 6352940935198 6523965431654
      endpointMark17At75 totalAt77 (by decide)
  have totalAt73 : markedEndpointPart 17 73 180 = 6701234791021 :=
    certifiedMarkedConcat 17 73 2 178
      177269359367 6523965431654 6701234791021
      endpointMark17At73 totalAt75 (by decide)
  have totalAt71 : markedEndpointPart 17 71 182 = 6885099669419 :=
    certifiedMarkedConcat 17 71 2 180
      183864878398 6701234791021 6885099669419
      endpointMark17At71 totalAt73 (by decide)
  have totalAt69 : markedEndpointPart 17 69 184 = 7075939929090 :=
    certifiedMarkedConcat 17 69 2 182
      190840259671 6885099669419 7075939929090
      endpointMark17At69 totalAt71 (by decide)
  have totalAt67 : markedEndpointPart 17 67 186 = 7274168619208 :=
    certifiedMarkedConcat 17 67 2 184
      198228690118 7075939929090 7274168619208
      endpointMark17At67 totalAt69 (by decide)
  have totalAt65 : markedEndpointPart 17 65 188 = 7480236211385 :=
    certifiedMarkedConcat 17 65 2 186
      206067592177 7274168619208 7480236211385
      endpointMark17At65 totalAt67 (by decide)
  have totalAt63 : markedEndpointPart 17 63 190 = 7694635356969 :=
    certifiedMarkedConcat 17 63 2 188
      214399145584 7480236211385 7694635356969
      endpointMark17At63 totalAt65 (by decide)
  have totalAt61 : markedEndpointPart 17 61 192 = 7917906363310 :=
    certifiedMarkedConcat 17 61 2 190
      223271006341 7694635356969 7917906363310
      endpointMark17At61 totalAt63 (by decide)
  have totalAt59 : markedEndpointPart 17 59 194 = 8150643572672 :=
    certifiedMarkedConcat 17 59 2 192
      232737209362 7917906363310 8150643572672
      endpointMark17At59 totalAt61 (by decide)
  have totalAt57 : markedEndpointPart 17 57 196 = 8301213796141 :=
    certifiedMarkedConcat 17 57 2 194
      150570223469 8150643572672 8301213796141
      endpointMark17At57 totalAt59 (by decide)
  exact (markedEndpoint_whole 17).symm.trans totalAt57

private theorem endpointPairTotal17 : analyticPairWord 1 ⟨8, by decide⟩=156124625615 := by
  have totalAt450 : pairEndpointPart 1 ⟨8, by decide⟩ 450 14 = 1557051889 :=
    endpointPair17At450
  have totalAt432 : pairEndpointPart 1 ⟨8, by decide⟩ 432 32 = 7858831894 :=
    (pairEndpoint_split 1 ⟨8, by decide⟩ 432 18 14).trans
      ((congrArg₂ (fun x y : ℤ => x+y) endpointPair17At432 totalAt450).trans (by decide))
  have totalAt414 : pairEndpointPart 1 ⟨8, by decide⟩ 414 50 = 10501829471 :=
    (pairEndpoint_split 1 ⟨8, by decide⟩ 414 18 32).trans
      ((congrArg₂ (fun x y : ℤ => x+y) endpointPair17At414 totalAt432).trans (by decide))
  have totalAt396 : pairEndpointPart 1 ⟨8, by decide⟩ 396 68 = 17613305371 :=
    (pairEndpoint_split 1 ⟨8, by decide⟩ 396 18 50).trans
      ((congrArg₂ (fun x y : ℤ => x+y) endpointPair17At396 totalAt414).trans (by decide))
  have totalAt378 : pairEndpointPart 1 ⟨8, by decide⟩ 378 86 = 20479425277 :=
    (pairEndpoint_split 1 ⟨8, by decide⟩ 378 18 68).trans
      ((congrArg₂ (fun x y : ℤ => x+y) endpointPair17At378 totalAt396).trans (by decide))
  have totalAt360 : pairEndpointPart 1 ⟨8, by decide⟩ 360 104 = 27239449692 :=
    (pairEndpoint_split 1 ⟨8, by decide⟩ 360 18 86).trans
      ((congrArg₂ (fun x y : ℤ => x+y) endpointPair17At360 totalAt378).trans (by decide))
  have totalAt342 : pairEndpointPart 1 ⟨8, by decide⟩ 342 122 = 32072151756 :=
    (pairEndpoint_split 1 ⟨8, by decide⟩ 342 18 104).trans
      ((congrArg₂ (fun x y : ℤ => x+y) endpointPair17At342 totalAt360).trans (by decide))
  have totalAt324 : pairEndpointPart 1 ⟨8, by decide⟩ 324 140 = 37572463151 :=
    (pairEndpoint_split 1 ⟨8, by decide⟩ 324 18 122).trans
      ((congrArg₂ (fun x y : ℤ => x+y) endpointPair17At324 totalAt342).trans (by decide))
  have totalAt306 : pairEndpointPart 1 ⟨8, by decide⟩ 306 158 = 46174540191 :=
    (pairEndpoint_split 1 ⟨8, by decide⟩ 306 18 140).trans
      ((congrArg₂ (fun x y : ℤ => x+y) endpointPair17At306 totalAt324).trans (by decide))
  have totalAt288 : pairEndpointPart 1 ⟨8, by decide⟩ 288 176 = 49295670694 :=
    (pairEndpoint_split 1 ⟨8, by decide⟩ 288 18 158).trans
      ((congrArg₂ (fun x y : ℤ => x+y) endpointPair17At288 totalAt306).trans (by decide))
  have totalAt270 : pairEndpointPart 1 ⟨8, by decide⟩ 270 194 = 57688482048 :=
    (pairEndpoint_split 1 ⟨8, by decide⟩ 270 18 176).trans
      ((congrArg₂ (fun x y : ℤ => x+y) endpointPair17At270 totalAt288).trans (by decide))
  have totalAt252 : pairEndpointPart 1 ⟨8, by decide⟩ 252 212 = 64409893041 :=
    (pairEndpoint_split 1 ⟨8, by decide⟩ 252 18 194).trans
      ((congrArg₂ (fun x y : ℤ => x+y) endpointPair17At252 totalAt270).trans (by decide))
  have totalAt234 : pairEndpointPart 1 ⟨8, by decide⟩ 234 230 = 69377987565 :=
    (pairEndpoint_split 1 ⟨8, by decide⟩ 234 18 212).trans
      ((congrArg₂ (fun x y : ℤ => x+y) endpointPair17At234 totalAt252).trans (by decide))
  have totalAt216 : pairEndpointPart 1 ⟨8, by decide⟩ 216 248 = 79875584453 :=
    (pairEndpoint_split 1 ⟨8, by decide⟩ 216 18 230).trans
      ((congrArg₂ (fun x y : ℤ => x+y) endpointPair17At216 totalAt234).trans (by decide))
  have totalAt198 : pairEndpointPart 1 ⟨8, by decide⟩ 198 266 = 84363366867 :=
    (pairEndpoint_split 1 ⟨8, by decide⟩ 198 18 248).trans
      ((congrArg₂ (fun x y : ℤ => x+y) endpointPair17At198 totalAt216).trans (by decide))
  have totalAt180 : pairEndpointPart 1 ⟨8, by decide⟩ 180 284 = 90641436205 :=
    (pairEndpoint_split 1 ⟨8, by decide⟩ 180 18 266).trans
      ((congrArg₂ (fun x y : ℤ => x+y) endpointPair17At180 totalAt198).trans (by decide))
  have totalAt162 : pairEndpointPart 1 ⟨8, by decide⟩ 162 302 = 102661083874 :=
    (pairEndpoint_split 1 ⟨8, by decide⟩ 162 18 284).trans
      ((congrArg₂ (fun x y : ℤ => x+y) endpointPair17At162 totalAt180).trans (by decide))
  have totalAt144 : pairEndpointPart 1 ⟨8, by decide⟩ 144 320 = 105777869398 :=
    (pairEndpoint_split 1 ⟨8, by decide⟩ 144 18 302).trans
      ((congrArg₂ (fun x y : ℤ => x+y) endpointPair17At144 totalAt162).trans (by decide))
  have totalAt126 : pairEndpointPart 1 ⟨8, by decide⟩ 126 338 = 113237816162 :=
    (pairEndpoint_split 1 ⟨8, by decide⟩ 126 18 320).trans
      ((congrArg₂ (fun x y : ℤ => x+y) endpointPair17At126 totalAt144).trans (by decide))
  have totalAt108 : pairEndpointPart 1 ⟨8, by decide⟩ 108 356 = 125719833833 :=
    (pairEndpoint_split 1 ⟨8, by decide⟩ 108 18 338).trans
      ((congrArg₂ (fun x y : ℤ => x+y) endpointPair17At108 totalAt126).trans (by decide))
  have totalAt90 : pairEndpointPart 1 ⟨8, by decide⟩ 90 374 = 128476577547 :=
    (pairEndpoint_split 1 ⟨8, by decide⟩ 90 18 356).trans
      ((congrArg₂ (fun x y : ℤ => x+y) endpointPair17At90 totalAt108).trans (by decide))
  have totalAt72 : pairEndpointPart 1 ⟨8, by decide⟩ 72 392 = 136407864566 :=
    (pairEndpoint_split 1 ⟨8, by decide⟩ 72 18 374).trans
      ((congrArg₂ (fun x y : ℤ => x+y) endpointPair17At72 totalAt90).trans (by decide))
  have totalAt54 : pairEndpointPart 1 ⟨8, by decide⟩ 54 410 = 149541068593 :=
    (pairEndpoint_split 1 ⟨8, by decide⟩ 54 18 392).trans
      ((congrArg₂ (fun x y : ℤ => x+y) endpointPair17At54 totalAt72).trans (by decide))
  have totalAt36 : pairEndpointPart 1 ⟨8, by decide⟩ 36 428 = 150286326174 :=
    (pairEndpoint_split 1 ⟨8, by decide⟩ 36 18 410).trans
      ((congrArg₂ (fun x y : ℤ => x+y) endpointPair17At36 totalAt54).trans (by decide))
  have totalAt18 : pairEndpointPart 1 ⟨8, by decide⟩ 18 446 = 152394983941 :=
    (pairEndpoint_split 1 ⟨8, by decide⟩ 18 18 428).trans
      ((congrArg₂ (fun x y : ℤ => x+y) endpointPair17At18 totalAt36).trans (by decide))
  have totalAt0 : pairEndpointPart 1 ⟨8, by decide⟩ 0 464 = 156124625615 :=
    (pairEndpoint_split 1 ⟨8, by decide⟩ 0 18 446).trans
      ((congrArg₂ (fun x y : ℤ => x+y) endpointPair17At0 totalAt18).trans (by decide))
  exact (pairEndpoint_whole 1 ⟨8, by decide⟩).symm.trans totalAt0

private theorem checkedCost17 : signedEndpointCost 1 ⟨8, by decide⟩=8951452998408074 := by
  change (1099:ℤ)*((analyticMarkedFor packedPower 17:ℤ)-analyticPairWord 1 ⟨8, by decide⟩)=8951452998408074
  exact (congrArg₂ (fun mark : ℕ => fun refund : ℤ => (1099:ℤ)*((mark:ℤ)-refund))
    endpointMarkTotal17 endpointPairTotal17).trans (by decide)

theorem verified {n : ℕ} (lo : 2^2233 ≤ (n^2+2*n)^4) (hi : (n^2+2*n)^4 < 2^2251) : HoldsAt n :=
  of_four_signed_costs checkedCost0.le checkedCost16.le checkedCost1.le checkedCost17.le lo hi

def intervalStop : ℕ := 5038659722056769564407594827256231967320206878056303560351297121359977905529696358098

set_option exponentiation.threshold 10000000 in
theorem holdsAt_interval {n : ℕ} (lo : 1059247724490203800515607270632106721247713682140477412319116651884864085817264763532 ≤ n) (hi : n < intervalStop) : HoldsAt n := by
  have monotone {x y : ℕ} (h : x ≤ y) : (x^2+2*x)^4 ≤ (y^2+2*y)^4 :=
    Nat.pow_le_pow_left (Nat.add_le_add (Nat.pow_le_pow_left h 2) (Nat.mul_le_mul_left 2 h)) 4
  have first : 2^2233 ≤ ((1059247724490203800515607270632106721247713682140477412319116651884864085817264763532:ℕ)^2+2*(1059247724490203800515607270632106721247713682140477412319116651884864085817264763532:ℕ))^4 := by decide +kernel
  have last : ((5038659722056769564407594827256231967320206878056303560351297121359977905529696358097:ℕ)^2+2*5038659722056769564407594827256231967320206878056303560351297121359977905529696358097)^4 < 2^2251 := by decide +kernel
  have inside : n ≤ 5038659722056769564407594827256231967320206878056303560351297121359977905529696358097 := Nat.le_of_lt_succ hi
  exact verified (first.trans (monotone lo)) ((monotone inside).trans_lt last)

#print axioms verified
#print axioms holdsAt_interval

end OppermannP2.AdaptiveD9CompactBand2233Through2251
