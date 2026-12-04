import OppermannP2.Analytic.AdaptiveD9CompactBand2224Through2233.EndpointChunks.Mark53
import OppermannP2.Analytic.AdaptiveD9CompactBand2224Through2233.EndpointChunks.Mark61
import OppermannP2.Analytic.AdaptiveD9CompactBand2224Through2233.EndpointChunks.Mark69
import OppermannP2.Analytic.AdaptiveD9CompactBand2224Through2233.EndpointChunks.Mark77
import OppermannP2.Analytic.AdaptiveD9CompactBand2224Through2233.EndpointChunks.Mark85
import OppermannP2.Analytic.AdaptiveD9CompactBand2224Through2233.EndpointChunks.Mark93
import OppermannP2.Analytic.AdaptiveD9CompactBand2224Through2233.EndpointChunks.Mark101
import OppermannP2.Analytic.AdaptiveD9CompactBand2224Through2233.EndpointChunks.Mark109
import OppermannP2.Analytic.AdaptiveD9CompactBand2224Through2233.EndpointChunks.Mark117
import OppermannP2.Analytic.AdaptiveD9CompactBand2224Through2233.EndpointChunks.Mark125
import OppermannP2.Analytic.AdaptiveD9CompactBand2224Through2233.EndpointChunks.Mark133
import OppermannP2.Analytic.AdaptiveD9CompactBand2224Through2233.EndpointChunks.Mark141
import OppermannP2.Analytic.AdaptiveD9CompactBand2224Through2233.EndpointChunks.Mark149
import OppermannP2.Analytic.AdaptiveD9CompactBand2224Through2233.EndpointChunks.Mark157
import OppermannP2.Analytic.AdaptiveD9CompactBand2224Through2233.EndpointChunks.Mark165
import OppermannP2.Analytic.AdaptiveD9CompactBand2224Through2233.EndpointChunks.Mark173
import OppermannP2.Analytic.AdaptiveD9CompactBand2224Through2233.EndpointChunks.Mark181
import OppermannP2.Analytic.AdaptiveD9CompactBand2224Through2233.EndpointChunks.Mark189
import OppermannP2.Analytic.AdaptiveD9CompactBand2224Through2233.EndpointChunks.Mark197
import OppermannP2.Analytic.AdaptiveD9CompactBand2224Through2233.EndpointChunks.Mark205
import OppermannP2.Analytic.AdaptiveD9CompactBand2224Through2233.EndpointChunks.Mark213
import OppermannP2.Analytic.AdaptiveD9CompactBand2224Through2233.EndpointChunks.Mark221
import OppermannP2.Analytic.AdaptiveD9CompactBand2224Through2233.EndpointChunks.Mark229
import OppermannP2.Analytic.AdaptiveD9CompactBand2224Through2233.EndpointChunks.Mark241
import OppermannP2.Analytic.AdaptiveD9CompactBand2224Through2233.EndpointChunks.Pair0
import OppermannP2.Analytic.AdaptiveD9CompactBand2224Through2233.EndpointChunks.Pair72
import OppermannP2.Analytic.AdaptiveD9CompactBand2224Through2233.EndpointChunks.Pair144
import OppermannP2.Analytic.AdaptiveD9CompactBand2224Through2233.EndpointChunks.Pair216
import OppermannP2.Analytic.AdaptiveD9CompactBand2224Through2233.EndpointChunks.Pair288
import OppermannP2.Analytic.AdaptiveD9CompactBand2224Through2233.EndpointChunks.Pair360
import OppermannP2.Analytic.AdaptiveD9CompactBand2224Through2233.EndpointChunks.Pair432
import OppermannP2.Analytic.AdaptiveD9CompactBand2224Through2233.EndpointChunks.Pair504
import OppermannP2.Analytic.AdaptiveD9CompactBand2224Through2233.EndpointChunks.Pair576
import OppermannP2.Analytic.AdaptiveD9CompactBand2224Through2233.EndpointChunks.Pair648

/-! Generated integer endpoint certificate. -/

namespace OppermannP2.AdaptiveD9CompactBand2224Through2233

set_option Elab.async false
set_option maxHeartbeats 0
set_option maxRecDepth 60000

private theorem certifiedMarkedConcat (k : Fin 9)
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

private theorem endpointMarkTotal0 : analyticMarkedFor packedPower 0=8381417742773 := by
  have totalAt241 : markedEndpointPart 0 241 3 = 47869042843 :=
    endpointMark0At241
  have totalAt237 : markedEndpointPart 0 237 7 = 111861116271 :=
    certifiedMarkedConcat 0 237 4 3
      63992073428 47869042843 111861116271
      endpointMark0At237 totalAt241 (by decide)
  have totalAt233 : markedEndpointPart 0 233 11 = 175778861955 :=
    certifiedMarkedConcat 0 233 4 7
      63917745684 111861116271 175778861955
      endpointMark0At233 totalAt237 (by decide)
  have totalAt231 : markedEndpointPart 0 231 13 = 207652148036 :=
    certifiedMarkedConcat 0 231 2 11
      31873286081 175778861955 207652148036
      endpointMark0At231 totalAt233 (by decide)
  have totalAt229 : markedEndpointPart 0 229 15 = 239667737453 :=
    certifiedMarkedConcat 0 229 2 13
      32015589417 207652148036 239667737453
      endpointMark0At229 totalAt231 (by decide)
  have totalAt227 : markedEndpointPart 0 227 17 = 271807450347 :=
    certifiedMarkedConcat 0 227 2 15
      32139712894 239667737453 271807450347
      endpointMark0At227 totalAt229 (by decide)
  have totalAt225 : markedEndpointPart 0 225 19 = 304111822597 :=
    certifiedMarkedConcat 0 225 2 17
      32304372250 271807450347 304111822597
      endpointMark0At225 totalAt227 (by decide)
  have totalAt223 : markedEndpointPart 0 223 21 = 336457477685 :=
    certifiedMarkedConcat 0 223 2 19
      32345655088 304111822597 336457477685
      endpointMark0At223 totalAt225 (by decide)
  have totalAt221 : markedEndpointPart 0 221 23 = 368893202411 :=
    certifiedMarkedConcat 0 221 2 21
      32435724726 336457477685 368893202411
      endpointMark0At221 totalAt223 (by decide)
  have totalAt219 : markedEndpointPart 0 219 25 = 401677909191 :=
    certifiedMarkedConcat 0 219 2 23
      32784706780 368893202411 401677909191
      endpointMark0At219 totalAt221 (by decide)
  have totalAt217 : markedEndpointPart 0 217 27 = 435337682049 :=
    certifiedMarkedConcat 0 217 2 25
      33659772858 401677909191 435337682049
      endpointMark0At217 totalAt219 (by decide)
  have totalAt215 : markedEndpointPart 0 215 29 = 469936788447 :=
    certifiedMarkedConcat 0 215 2 27
      34599106398 435337682049 469936788447
      endpointMark0At215 totalAt217 (by decide)
  have totalAt213 : markedEndpointPart 0 213 31 = 505617216233 :=
    certifiedMarkedConcat 0 213 2 29
      35680427786 469936788447 505617216233
      endpointMark0At213 totalAt215 (by decide)
  have totalAt211 : markedEndpointPart 0 211 33 = 542449010578 :=
    certifiedMarkedConcat 0 211 2 31
      36831794345 505617216233 542449010578
      endpointMark0At211 totalAt213 (by decide)
  have totalAt209 : markedEndpointPart 0 209 35 = 580450978207 :=
    certifiedMarkedConcat 0 209 2 33
      38001967629 542449010578 580450978207
      endpointMark0At209 totalAt211 (by decide)
  have totalAt207 : markedEndpointPart 0 207 37 = 619597062602 :=
    certifiedMarkedConcat 0 207 2 35
      39146084395 580450978207 619597062602
      endpointMark0At207 totalAt209 (by decide)
  have totalAt205 : markedEndpointPart 0 205 39 = 659873456366 :=
    certifiedMarkedConcat 0 205 2 37
      40276393764 619597062602 659873456366
      endpointMark0At205 totalAt207 (by decide)
  have totalAt203 : markedEndpointPart 0 203 41 = 701097216972 :=
    certifiedMarkedConcat 0 203 2 39
      41223760606 659873456366 701097216972
      endpointMark0At203 totalAt205 (by decide)
  have totalAt201 : markedEndpointPart 0 201 43 = 743174593188 :=
    certifiedMarkedConcat 0 201 2 41
      42077376216 701097216972 743174593188
      endpointMark0At201 totalAt203 (by decide)
  have totalAt199 : markedEndpointPart 0 199 45 = 786156928969 :=
    certifiedMarkedConcat 0 199 2 43
      42982335781 743174593188 786156928969
      endpointMark0At199 totalAt201 (by decide)
  have totalAt197 : markedEndpointPart 0 197 47 = 830012396639 :=
    certifiedMarkedConcat 0 197 2 45
      43855467670 786156928969 830012396639
      endpointMark0At197 totalAt199 (by decide)
  have totalAt195 : markedEndpointPart 0 195 49 = 874876292065 :=
    certifiedMarkedConcat 0 195 2 47
      44863895426 830012396639 874876292065
      endpointMark0At195 totalAt197 (by decide)
  have totalAt193 : markedEndpointPart 0 193 51 = 920804181695 :=
    certifiedMarkedConcat 0 193 2 49
      45927889630 874876292065 920804181695
      endpointMark0At193 totalAt195 (by decide)
  have totalAt191 : markedEndpointPart 0 191 53 = 967795710809 :=
    certifiedMarkedConcat 0 191 2 51
      46991529114 920804181695 967795710809
      endpointMark0At191 totalAt193 (by decide)
  have totalAt189 : markedEndpointPart 0 189 55 = 1015712267725 :=
    certifiedMarkedConcat 0 189 2 53
      47916556916 967795710809 1015712267725
      endpointMark0At189 totalAt191 (by decide)
  have totalAt187 : markedEndpointPart 0 187 57 = 1064477678657 :=
    certifiedMarkedConcat 0 187 2 55
      48765410932 1015712267725 1064477678657
      endpointMark0At187 totalAt189 (by decide)
  have totalAt185 : markedEndpointPart 0 185 59 = 1114194723342 :=
    certifiedMarkedConcat 0 185 2 57
      49717044685 1064477678657 1114194723342
      endpointMark0At185 totalAt187 (by decide)
  have totalAt183 : markedEndpointPart 0 183 61 = 1164943303743 :=
    certifiedMarkedConcat 0 183 2 59
      50748580401 1114194723342 1164943303743
      endpointMark0At183 totalAt185 (by decide)
  have totalAt181 : markedEndpointPart 0 181 63 = 1216709676541 :=
    certifiedMarkedConcat 0 181 2 61
      51766372798 1164943303743 1216709676541
      endpointMark0At181 totalAt183 (by decide)
  have totalAt179 : markedEndpointPart 0 179 65 = 1269472432547 :=
    certifiedMarkedConcat 0 179 2 63
      52762756006 1216709676541 1269472432547
      endpointMark0At179 totalAt181 (by decide)
  have totalAt177 : markedEndpointPart 0 177 67 = 1323334935530 :=
    certifiedMarkedConcat 0 177 2 65
      53862502983 1269472432547 1323334935530
      endpointMark0At177 totalAt179 (by decide)
  have totalAt175 : markedEndpointPart 0 175 69 = 1378202516562 :=
    certifiedMarkedConcat 0 175 2 67
      54867581032 1323334935530 1378202516562
      endpointMark0At175 totalAt177 (by decide)
  have totalAt173 : markedEndpointPart 0 173 71 = 1434157794555 :=
    certifiedMarkedConcat 0 173 2 69
      55955277993 1378202516562 1434157794555
      endpointMark0At173 totalAt175 (by decide)
  have totalAt171 : markedEndpointPart 0 171 73 = 1491187758303 :=
    certifiedMarkedConcat 0 171 2 71
      57029963748 1434157794555 1491187758303
      endpointMark0At171 totalAt173 (by decide)
  have totalAt169 : markedEndpointPart 0 169 75 = 1549280649687 :=
    certifiedMarkedConcat 0 169 2 73
      58092891384 1491187758303 1549280649687
      endpointMark0At169 totalAt171 (by decide)
  have totalAt167 : markedEndpointPart 0 167 77 = 1608537624342 :=
    certifiedMarkedConcat 0 167 2 75
      59256974655 1549280649687 1608537624342
      endpointMark0At167 totalAt169 (by decide)
  have totalAt165 : markedEndpointPart 0 165 79 = 1668874079929 :=
    certifiedMarkedConcat 0 165 2 77
      60336455587 1608537624342 1668874079929
      endpointMark0At165 totalAt167 (by decide)
  have totalAt163 : markedEndpointPart 0 163 81 = 1730430167304 :=
    certifiedMarkedConcat 0 163 2 79
      61556087375 1668874079929 1730430167304
      endpointMark0At163 totalAt165 (by decide)
  have totalAt161 : markedEndpointPart 0 161 83 = 1793086820498 :=
    certifiedMarkedConcat 0 161 2 81
      62656653194 1730430167304 1793086820498
      endpointMark0At161 totalAt163 (by decide)
  have totalAt159 : markedEndpointPart 0 159 85 = 1857021596090 :=
    certifiedMarkedConcat 0 159 2 83
      63934775592 1793086820498 1857021596090
      endpointMark0At159 totalAt161 (by decide)
  have totalAt157 : markedEndpointPart 0 157 87 = 1922083210327 :=
    certifiedMarkedConcat 0 157 2 85
      65061614237 1857021596090 1922083210327
      endpointMark0At157 totalAt159 (by decide)
  have totalAt155 : markedEndpointPart 0 155 89 = 1988326791378 :=
    certifiedMarkedConcat 0 155 2 87
      66243581051 1922083210327 1988326791378
      endpointMark0At155 totalAt157 (by decide)
  have totalAt153 : markedEndpointPart 0 153 91 = 2055886885119 :=
    certifiedMarkedConcat 0 153 2 89
      67560093741 1988326791378 2055886885119
      endpointMark0At153 totalAt155 (by decide)
  have totalAt151 : markedEndpointPart 0 151 93 = 2124659464377 :=
    certifiedMarkedConcat 0 151 2 91
      68772579258 2055886885119 2124659464377
      endpointMark0At151 totalAt153 (by decide)
  have totalAt149 : markedEndpointPart 0 149 95 = 2194750578081 :=
    certifiedMarkedConcat 0 149 2 93
      70091113704 2124659464377 2194750578081
      endpointMark0At149 totalAt151 (by decide)
  have totalAt147 : markedEndpointPart 0 147 97 = 2266160833690 :=
    certifiedMarkedConcat 0 147 2 95
      71410255609 2194750578081 2266160833690
      endpointMark0At147 totalAt149 (by decide)
  have totalAt145 : markedEndpointPart 0 145 99 = 2338766003340 :=
    certifiedMarkedConcat 0 145 2 97
      72605169650 2266160833690 2338766003340
      endpointMark0At145 totalAt147 (by decide)
  have totalAt143 : markedEndpointPart 0 143 101 = 2412558805258 :=
    certifiedMarkedConcat 0 143 2 99
      73792801918 2338766003340 2412558805258
      endpointMark0At143 totalAt145 (by decide)
  have totalAt141 : markedEndpointPart 0 141 103 = 2487315118717 :=
    certifiedMarkedConcat 0 141 2 101
      74756313459 2412558805258 2487315118717
      endpointMark0At141 totalAt143 (by decide)
  have totalAt139 : markedEndpointPart 0 139 105 = 2563221004147 :=
    certifiedMarkedConcat 0 139 2 103
      75905885430 2487315118717 2563221004147
      endpointMark0At139 totalAt141 (by decide)
  have totalAt137 : markedEndpointPart 0 137 107 = 2639989678997 :=
    certifiedMarkedConcat 0 137 2 105
      76768674850 2563221004147 2639989678997
      endpointMark0At137 totalAt139 (by decide)
  have totalAt135 : markedEndpointPart 0 135 109 = 2717967455804 :=
    certifiedMarkedConcat 0 135 2 107
      77977776807 2639989678997 2717967455804
      endpointMark0At135 totalAt137 (by decide)
  have totalAt133 : markedEndpointPart 0 133 111 = 2796883835908 :=
    certifiedMarkedConcat 0 133 2 109
      78916380104 2717967455804 2796883835908
      endpointMark0At133 totalAt135 (by decide)
  have totalAt131 : markedEndpointPart 0 131 113 = 2877135060568 :=
    certifiedMarkedConcat 0 131 2 111
      80251224660 2796883835908 2877135060568
      endpointMark0At131 totalAt133 (by decide)
  have totalAt129 : markedEndpointPart 0 129 115 = 2958558929153 :=
    certifiedMarkedConcat 0 129 2 113
      81423868585 2877135060568 2958558929153
      endpointMark0At129 totalAt131 (by decide)
  have totalAt127 : markedEndpointPart 0 127 117 = 3041522514449 :=
    certifiedMarkedConcat 0 127 2 115
      82963585296 2958558929153 3041522514449
      endpointMark0At127 totalAt129 (by decide)
  have totalAt125 : markedEndpointPart 0 125 119 = 3126019885586 :=
    certifiedMarkedConcat 0 125 2 117
      84497371137 3041522514449 3126019885586
      endpointMark0At125 totalAt127 (by decide)
  have totalAt123 : markedEndpointPart 0 123 121 = 3212150353074 :=
    certifiedMarkedConcat 0 123 2 119
      86130467488 3126019885586 3212150353074
      endpointMark0At123 totalAt125 (by decide)
  have totalAt121 : markedEndpointPart 0 121 123 = 3300137917683 :=
    certifiedMarkedConcat 0 121 2 121
      87987564609 3212150353074 3300137917683
      endpointMark0At121 totalAt123 (by decide)
  have totalAt119 : markedEndpointPart 0 119 125 = 3389889662662 :=
    certifiedMarkedConcat 0 119 2 123
      89751744979 3300137917683 3389889662662
      endpointMark0At119 totalAt121 (by decide)
  have totalAt117 : markedEndpointPart 0 117 127 = 3481711973318 :=
    certifiedMarkedConcat 0 117 2 125
      91822310656 3389889662662 3481711973318
      endpointMark0At117 totalAt119 (by decide)
  have totalAt115 : markedEndpointPart 0 115 129 = 3575547797795 :=
    certifiedMarkedConcat 0 115 2 127
      93835824477 3481711973318 3575547797795
      endpointMark0At115 totalAt117 (by decide)
  have totalAt113 : markedEndpointPart 0 113 131 = 3671677291834 :=
    certifiedMarkedConcat 0 113 2 129
      96129494039 3575547797795 3671677291834
      endpointMark0At113 totalAt115 (by decide)
  have totalAt111 : markedEndpointPart 0 111 133 = 3770147945589 :=
    certifiedMarkedConcat 0 111 2 131
      98470653755 3671677291834 3770147945589
      endpointMark0At111 totalAt113 (by decide)
  have totalAt109 : markedEndpointPart 0 109 135 = 3871077350782 :=
    certifiedMarkedConcat 0 109 2 133
      100929405193 3770147945589 3871077350782
      endpointMark0At109 totalAt111 (by decide)
  have totalAt107 : markedEndpointPart 0 107 137 = 3974666644888 :=
    certifiedMarkedConcat 0 107 2 135
      103589294106 3871077350782 3974666644888
      endpointMark0At107 totalAt109 (by decide)
  have totalAt105 : markedEndpointPart 0 105 139 = 4080917438539 :=
    certifiedMarkedConcat 0 105 2 137
      106250793651 3974666644888 4080917438539
      endpointMark0At105 totalAt107 (by decide)
  have totalAt103 : markedEndpointPart 0 103 141 = 4190092052992 :=
    certifiedMarkedConcat 0 103 2 139
      109174614453 4080917438539 4190092052992
      endpointMark0At103 totalAt105 (by decide)
  have totalAt101 : markedEndpointPart 0 101 143 = 4302278134376 :=
    certifiedMarkedConcat 0 101 2 141
      112186081384 4190092052992 4302278134376
      endpointMark0At101 totalAt103 (by decide)
  have totalAt99 : markedEndpointPart 0 99 145 = 4417621109238 :=
    certifiedMarkedConcat 0 99 2 143
      115342974862 4302278134376 4417621109238
      endpointMark0At99 totalAt101 (by decide)
  have totalAt97 : markedEndpointPart 0 97 147 = 4536285896347 :=
    certifiedMarkedConcat 0 97 2 145
      118664787109 4417621109238 4536285896347
      endpointMark0At97 totalAt99 (by decide)
  have totalAt95 : markedEndpointPart 0 95 149 = 4658458563821 :=
    certifiedMarkedConcat 0 95 2 147
      122172667474 4536285896347 4658458563821
      endpointMark0At95 totalAt97 (by decide)
  have totalAt93 : markedEndpointPart 0 93 151 = 4784301925460 :=
    certifiedMarkedConcat 0 93 2 149
      125843361639 4658458563821 4784301925460
      endpointMark0At93 totalAt95 (by decide)
  have totalAt91 : markedEndpointPart 0 91 153 = 4913982897825 :=
    certifiedMarkedConcat 0 91 2 151
      129680972365 4784301925460 4913982897825
      endpointMark0At91 totalAt93 (by decide)
  have totalAt89 : markedEndpointPart 0 89 155 = 5047686283305 :=
    certifiedMarkedConcat 0 89 2 153
      133703385480 4913982897825 5047686283305
      endpointMark0At89 totalAt91 (by decide)
  have totalAt87 : markedEndpointPart 0 87 157 = 5185667693401 :=
    certifiedMarkedConcat 0 87 2 155
      137981410096 5047686283305 5185667693401
      endpointMark0At87 totalAt89 (by decide)
  have totalAt85 : markedEndpointPart 0 85 159 = 5328075803487 :=
    certifiedMarkedConcat 0 85 2 157
      142408110086 5185667693401 5328075803487
      endpointMark0At85 totalAt87 (by decide)
  have totalAt83 : markedEndpointPart 0 83 161 = 5475178420756 :=
    certifiedMarkedConcat 0 83 2 159
      147102617269 5328075803487 5475178420756
      endpointMark0At83 totalAt85 (by decide)
  have totalAt81 : markedEndpointPart 0 81 163 = 5627289200689 :=
    certifiedMarkedConcat 0 81 2 161
      152110779933 5475178420756 5627289200689
      endpointMark0At81 totalAt83 (by decide)
  have totalAt79 : markedEndpointPart 0 79 165 = 5784710489003 :=
    certifiedMarkedConcat 0 79 2 163
      157421288314 5627289200689 5784710489003
      endpointMark0At79 totalAt81 (by decide)
  have totalAt77 : markedEndpointPart 0 77 167 = 5947717842375 :=
    certifiedMarkedConcat 0 77 2 165
      163007353372 5784710489003 5947717842375
      endpointMark0At77 totalAt79 (by decide)
  have totalAt75 : markedEndpointPart 0 75 169 = 6116631669040 :=
    certifiedMarkedConcat 0 75 2 167
      168913826665 5947717842375 6116631669040
      endpointMark0At75 totalAt77 (by decide)
  have totalAt73 : markedEndpointPart 0 73 171 = 6291782802497 :=
    certifiedMarkedConcat 0 73 2 169
      175151133457 6116631669040 6291782802497
      endpointMark0At73 totalAt75 (by decide)
  have totalAt71 : markedEndpointPart 0 71 173 = 6473523442748 :=
    certifiedMarkedConcat 0 71 2 171
      181740640251 6291782802497 6473523442748
      endpointMark0At71 totalAt73 (by decide)
  have totalAt69 : markedEndpointPart 0 69 175 = 6662233448077 :=
    certifiedMarkedConcat 0 69 2 173
      188710005329 6473523442748 6662233448077
      endpointMark0At69 totalAt71 (by decide)
  have totalAt67 : markedEndpointPart 0 67 177 = 6858325226674 :=
    certifiedMarkedConcat 0 67 2 175
      196091778597 6662233448077 6858325226674
      endpointMark0At67 totalAt69 (by decide)
  have totalAt65 : markedEndpointPart 0 65 179 = 7062248317640 :=
    certifiedMarkedConcat 0 65 2 177
      203923090966 6858325226674 7062248317640
      endpointMark0At65 totalAt67 (by decide)
  have totalAt63 : markedEndpointPart 0 63 181 = 7274494265912 :=
    certifiedMarkedConcat 0 63 2 179
      212245948272 7062248317640 7274494265912
      endpointMark0At63 totalAt65 (by decide)
  have totalAt61 : markedEndpointPart 0 61 183 = 7495602136729 :=
    certifiedMarkedConcat 0 61 2 181
      221107870817 7274494265912 7495602136729
      endpointMark0At61 totalAt63 (by decide)
  have totalAt59 : markedEndpointPart 0 59 185 = 7726164890585 :=
    certifiedMarkedConcat 0 59 2 183
      230562753856 7495602136729 7726164890585
      endpointMark0At59 totalAt61 (by decide)
  have totalAt57 : markedEndpointPart 0 57 187 = 7966836849607 :=
    certifiedMarkedConcat 0 57 2 185
      240671959022 7726164890585 7966836849607
      endpointMark0At57 totalAt59 (by decide)
  have totalAt55 : markedEndpointPart 0 55 189 = 8218342502459 :=
    certifiedMarkedConcat 0 55 2 187
      251505652852 7966836849607 8218342502459
      endpointMark0At55 totalAt57 (by decide)
  have totalAt53 : markedEndpointPart 0 53 191 = 8381417742773 :=
    certifiedMarkedConcat 0 53 2 189
      163075240314 8218342502459 8381417742773
      endpointMark0At53 totalAt55 (by decide)
  exact (markedEndpoint_whole 0).symm.trans totalAt53

private theorem endpointPairTotal0 : analyticPairWord 0 ⟨0, by decide⟩=239572483767 := by
  have totalAt684 : pairEndpointPart 0 ⟨0, by decide⟩ 684 12 = 654977044 :=
    endpointPair0At684
  have totalAt666 : pairEndpointPart 0 ⟨0, by decide⟩ 666 30 = 5497382502 :=
    (pairEndpoint_split 0 ⟨0, by decide⟩ 666 18 12).trans
      ((congrArg₂ (fun x y : ℤ => x+y) endpointPair0At666 totalAt684).trans (by decide))
  have totalAt648 : pairEndpointPart 0 ⟨0, by decide⟩ 648 48 = 8016990499 :=
    (pairEndpoint_split 0 ⟨0, by decide⟩ 648 18 30).trans
      ((congrArg₂ (fun x y : ℤ => x+y) endpointPair0At648 totalAt666).trans (by decide))
  have totalAt630 : pairEndpointPart 0 ⟨0, by decide⟩ 630 66 = 13857967283 :=
    (pairEndpoint_split 0 ⟨0, by decide⟩ 630 18 48).trans
      ((congrArg₂ (fun x y : ℤ => x+y) endpointPair0At630 totalAt648).trans (by decide))
  have totalAt612 : pairEndpointPart 0 ⟨0, by decide⟩ 612 84 = 16399360460 :=
    (pairEndpoint_split 0 ⟨0, by decide⟩ 612 18 66).trans
      ((congrArg₂ (fun x y : ℤ => x+y) endpointPair0At612 totalAt630).trans (by decide))
  have totalAt594 : pairEndpointPart 0 ⟨0, by decide⟩ 594 102 = 22132090480 :=
    (pairEndpoint_split 0 ⟨0, by decide⟩ 594 18 84).trans
      ((congrArg₂ (fun x y : ℤ => x+y) endpointPair0At594 totalAt612).trans (by decide))
  have totalAt576 : pairEndpointPart 0 ⟨0, by decide⟩ 576 120 = 26330440096 :=
    (pairEndpoint_split 0 ⟨0, by decide⟩ 576 18 102).trans
      ((congrArg₂ (fun x y : ℤ => x+y) endpointPair0At576 totalAt594).trans (by decide))
  have totalAt558 : pairEndpointPart 0 ⟨0, by decide⟩ 558 138 = 31065580212 :=
    (pairEndpoint_split 0 ⟨0, by decide⟩ 558 18 120).trans
      ((congrArg₂ (fun x y : ℤ => x+y) endpointPair0At558 totalAt576).trans (by decide))
  have totalAt540 : pairEndpointPart 0 ⟨0, by decide⟩ 540 156 = 38350939752 :=
    (pairEndpoint_split 0 ⟨0, by decide⟩ 540 18 138).trans
      ((congrArg₂ (fun x y : ℤ => x+y) endpointPair0At540 totalAt558).trans (by decide))
  have totalAt522 : pairEndpointPart 0 ⟨0, by decide⟩ 522 174 = 41077527569 :=
    (pairEndpoint_split 0 ⟨0, by decide⟩ 522 18 156).trans
      ((congrArg₂ (fun x y : ℤ => x+y) endpointPair0At522 totalAt540).trans (by decide))
  have totalAt504 : pairEndpointPart 0 ⟨0, by decide⟩ 504 192 = 48962683205 :=
    (pairEndpoint_split 0 ⟨0, by decide⟩ 504 18 174).trans
      ((congrArg₂ (fun x y : ℤ => x+y) endpointPair0At504 totalAt522).trans (by decide))
  have totalAt486 : pairEndpointPart 0 ⟨0, by decide⟩ 486 210 = 54028033872 :=
    (pairEndpoint_split 0 ⟨0, by decide⟩ 486 18 192).trans
      ((congrArg₂ (fun x y : ℤ => x+y) endpointPair0At486 totalAt504).trans (by decide))
  have totalAt468 : pairEndpointPart 0 ⟨0, by decide⟩ 468 228 = 58807493294 :=
    (pairEndpoint_split 0 ⟨0, by decide⟩ 468 18 210).trans
      ((congrArg₂ (fun x y : ℤ => x+y) endpointPair0At468 totalAt486).trans (by decide))
  have totalAt450 : pairEndpointPart 0 ⟨0, by decide⟩ 450 246 = 68989488349 :=
    (pairEndpoint_split 0 ⟨0, by decide⟩ 450 18 228).trans
      ((congrArg₂ (fun x y : ℤ => x+y) endpointPair0At450 totalAt468).trans (by decide))
  have totalAt432 : pairEndpointPart 0 ⟨0, by decide⟩ 432 264 = 71794815041 :=
    (pairEndpoint_split 0 ⟨0, by decide⟩ 432 18 246).trans
      ((congrArg₂ (fun x y : ℤ => x+y) endpointPair0At432 totalAt450).trans (by decide))
  have totalAt414 : pairEndpointPart 0 ⟨0, by decide⟩ 414 282 = 77881773083 :=
    (pairEndpoint_split 0 ⟨0, by decide⟩ 414 18 264).trans
      ((congrArg₂ (fun x y : ℤ => x+y) endpointPair0At414 totalAt432).trans (by decide))
  have totalAt396 : pairEndpointPart 0 ⟨0, by decide⟩ 396 300 = 88802001250 :=
    (pairEndpoint_split 0 ⟨0, by decide⟩ 396 18 282).trans
      ((congrArg₂ (fun x y : ℤ => x+y) endpointPair0At396 totalAt414).trans (by decide))
  have totalAt378 : pairEndpointPart 0 ⟨0, by decide⟩ 378 318 = 91045539371 :=
    (pairEndpoint_split 0 ⟨0, by decide⟩ 378 18 300).trans
      ((congrArg₂ (fun x y : ℤ => x+y) endpointPair0At378 totalAt396).trans (by decide))
  have totalAt360 : pairEndpointPart 0 ⟨0, by decide⟩ 360 336 = 98213801478 :=
    (pairEndpoint_split 0 ⟨0, by decide⟩ 360 18 318).trans
      ((congrArg₂ (fun x y : ℤ => x+y) endpointPair0At360 totalAt378).trans (by decide))
  have totalAt342 : pairEndpointPart 0 ⟨0, by decide⟩ 342 354 = 108666001654 :=
    (pairEndpoint_split 0 ⟨0, by decide⟩ 342 18 336).trans
      ((congrArg₂ (fun x y : ℤ => x+y) endpointPair0At342 totalAt360).trans (by decide))
  have totalAt324 : pairEndpointPart 0 ⟨0, by decide⟩ 324 372 = 111246406632 :=
    (pairEndpoint_split 0 ⟨0, by decide⟩ 324 18 354).trans
      ((congrArg₂ (fun x y : ℤ => x+y) endpointPair0At324 totalAt342).trans (by decide))
  have totalAt306 : pairEndpointPart 0 ⟨0, by decide⟩ 306 390 = 118952280880 :=
    (pairEndpoint_split 0 ⟨0, by decide⟩ 306 18 372).trans
      ((congrArg₂ (fun x y : ℤ => x+y) endpointPair0At306 totalAt324).trans (by decide))
  have totalAt288 : pairEndpointPart 0 ⟨0, by decide⟩ 288 408 = 129995693523 :=
    (pairEndpoint_split 0 ⟨0, by decide⟩ 288 18 390).trans
      ((congrArg₂ (fun x y : ℤ => x+y) endpointPair0At288 totalAt306).trans (by decide))
  have totalAt270 : pairEndpointPart 0 ⟨0, by decide⟩ 270 426 = 132816771118 :=
    (pairEndpoint_split 0 ⟨0, by decide⟩ 270 18 408).trans
      ((congrArg₂ (fun x y : ℤ => x+y) endpointPair0At270 totalAt288).trans (by decide))
  have totalAt252 : pairEndpointPart 0 ⟨0, by decide⟩ 252 444 = 140696870103 :=
    (pairEndpoint_split 0 ⟨0, by decide⟩ 252 18 426).trans
      ((congrArg₂ (fun x y : ℤ => x+y) endpointPair0At252 totalAt270).trans (by decide))
  have totalAt234 : pairEndpointPart 0 ⟨0, by decide⟩ 234 462 = 152882627562 :=
    (pairEndpoint_split 0 ⟨0, by decide⟩ 234 18 444).trans
      ((congrArg₂ (fun x y : ℤ => x+y) endpointPair0At234 totalAt252).trans (by decide))
  have totalAt216 : pairEndpointPart 0 ⟨0, by decide⟩ 216 480 = 155284641565 :=
    (pairEndpoint_split 0 ⟨0, by decide⟩ 216 18 462).trans
      ((congrArg₂ (fun x y : ℤ => x+y) endpointPair0At216 totalAt234).trans (by decide))
  have totalAt198 : pairEndpointPart 0 ⟨0, by decide⟩ 198 498 = 162773213920 :=
    (pairEndpoint_split 0 ⟨0, by decide⟩ 198 18 480).trans
      ((congrArg₂ (fun x y : ℤ => x+y) endpointPair0At198 totalAt216).trans (by decide))
  have totalAt180 : pairEndpointPart 0 ⟨0, by decide⟩ 180 516 = 176469989620 :=
    (pairEndpoint_split 0 ⟨0, by decide⟩ 180 18 498).trans
      ((congrArg₂ (fun x y : ℤ => x+y) endpointPair0At180 totalAt198).trans (by decide))
  have totalAt162 : pairEndpointPart 0 ⟨0, by decide⟩ 162 534 = 179307400179 :=
    (pairEndpoint_split 0 ⟨0, by decide⟩ 162 18 516).trans
      ((congrArg₂ (fun x y : ℤ => x+y) endpointPair0At162 totalAt180).trans (by decide))
  have totalAt144 : pairEndpointPart 0 ⟨0, by decide⟩ 144 552 = 186102966214 :=
    (pairEndpoint_split 0 ⟨0, by decide⟩ 144 18 534).trans
      ((congrArg₂ (fun x y : ℤ => x+y) endpointPair0At144 totalAt162).trans (by decide))
  have totalAt126 : pairEndpointPart 0 ⟨0, by decide⟩ 126 570 = 198972097243 :=
    (pairEndpoint_split 0 ⟨0, by decide⟩ 126 18 552).trans
      ((congrArg₂ (fun x y : ℤ => x+y) endpointPair0At126 totalAt144).trans (by decide))
  have totalAt108 : pairEndpointPart 0 ⟨0, by decide⟩ 108 588 = 204688891642 :=
    (pairEndpoint_split 0 ⟨0, by decide⟩ 108 18 570).trans
      ((congrArg₂ (fun x y : ℤ => x+y) endpointPair0At108 totalAt126).trans (by decide))
  have totalAt90 : pairEndpointPart 0 ⟨0, by decide⟩ 90 606 = 210209804867 :=
    (pairEndpoint_split 0 ⟨0, by decide⟩ 90 18 588).trans
      ((congrArg₂ (fun x y : ℤ => x+y) endpointPair0At90 totalAt108).trans (by decide))
  have totalAt72 : pairEndpointPart 0 ⟨0, by decide⟩ 72 624 = 221534745986 :=
    (pairEndpoint_split 0 ⟨0, by decide⟩ 72 18 606).trans
      ((congrArg₂ (fun x y : ℤ => x+y) endpointPair0At72 totalAt90).trans (by decide))
  have totalAt54 : pairEndpointPart 0 ⟨0, by decide⟩ 54 642 = 231915953904 :=
    (pairEndpoint_split 0 ⟨0, by decide⟩ 54 18 624).trans
      ((congrArg₂ (fun x y : ℤ => x+y) endpointPair0At54 totalAt72).trans (by decide))
  have totalAt36 : pairEndpointPart 0 ⟨0, by decide⟩ 36 660 = 232969574561 :=
    (pairEndpoint_split 0 ⟨0, by decide⟩ 36 18 642).trans
      ((congrArg₂ (fun x y : ℤ => x+y) endpointPair0At36 totalAt54).trans (by decide))
  have totalAt18 : pairEndpointPart 0 ⟨0, by decide⟩ 18 678 = 235401582490 :=
    (pairEndpoint_split 0 ⟨0, by decide⟩ 18 18 660).trans
      ((congrArg₂ (fun x y : ℤ => x+y) endpointPair0At18 totalAt36).trans (by decide))
  have totalAt0 : pairEndpointPart 0 ⟨0, by decide⟩ 0 696 = 239572483767 :=
    (pairEndpoint_split 0 ⟨0, by decide⟩ 0 18 678).trans
      ((congrArg₂ (fun x y : ℤ => x+y) endpointPair0At0 totalAt18).trans (by decide))
  exact (pairEndpoint_whole 0 ⟨0, by decide⟩).symm.trans totalAt0

private theorem checkedCost0 : signedEndpointCost 0 ⟨0, by decide⟩=8866469487057534 := by
  change (1089:ℤ)*((analyticMarkedFor packedPower 0:ℤ)-analyticPairWord 0 ⟨0, by decide⟩)=8866469487057534
  exact (congrArg₂ (fun mark : ℕ => fun refund : ℤ => (1089:ℤ)*((mark:ℤ)-refund))
    endpointMarkTotal0 endpointPairTotal0).trans (by decide)

private theorem endpointMarkTotal8 : analyticMarkedFor packedPower 8=8384319470140 := by
  have totalAt241 : markedEndpointPart 8 241 3 = 46934134140 :=
    endpointMark8At241
  have totalAt237 : markedEndpointPart 8 237 7 = 109445845317 :=
    certifiedMarkedConcat 8 237 4 3
      62511711177 46934134140 109445845317
      endpointMark8At237 totalAt241 (by decide)
  have totalAt233 : markedEndpointPart 8 233 11 = 172089415113 :=
    certifiedMarkedConcat 8 233 4 7
      62643569796 109445845317 172089415113
      endpointMark8At233 totalAt237 (by decide)
  have totalAt231 : markedEndpointPart 8 231 13 = 203488285721 :=
    certifiedMarkedConcat 8 231 2 11
      31398870608 172089415113 203488285721
      endpointMark8At231 totalAt233 (by decide)
  have totalAt229 : markedEndpointPart 8 229 15 = 234975557860 :=
    certifiedMarkedConcat 8 229 2 13
      31487272139 203488285721 234975557860
      endpointMark8At229 totalAt231 (by decide)
  have totalAt227 : markedEndpointPart 8 227 17 = 266559884087 :=
    certifiedMarkedConcat 8 227 2 15
      31584326227 234975557860 266559884087
      endpointMark8At227 totalAt229 (by decide)
  have totalAt225 : markedEndpointPart 8 225 19 = 298270434916 :=
    certifiedMarkedConcat 8 225 2 17
      31710550829 266559884087 298270434916
      endpointMark8At225 totalAt227 (by decide)
  have totalAt223 : markedEndpointPart 8 223 21 = 330143972290 :=
    certifiedMarkedConcat 8 223 2 19
      31873537374 298270434916 330143972290
      endpointMark8At223 totalAt225 (by decide)
  have totalAt221 : markedEndpointPart 8 221 23 = 362303474631 :=
    certifiedMarkedConcat 8 221 2 21
      32159502341 330143972290 362303474631
      endpointMark8At221 totalAt223 (by decide)
  have totalAt219 : markedEndpointPart 8 219 25 = 395054027642 :=
    certifiedMarkedConcat 8 219 2 23
      32750553011 362303474631 395054027642
      endpointMark8At219 totalAt221 (by decide)
  have totalAt217 : markedEndpointPart 8 217 27 = 428680487515 :=
    certifiedMarkedConcat 8 217 2 25
      33626459873 395054027642 428680487515
      endpointMark8At217 totalAt219 (by decide)
  have totalAt215 : markedEndpointPart 8 215 29 = 463348626826 :=
    certifiedMarkedConcat 8 215 2 27
      34668139311 428680487515 463348626826
      endpointMark8At215 totalAt217 (by decide)
  have totalAt213 : markedEndpointPart 8 213 31 = 499132934180 :=
    certifiedMarkedConcat 8 213 2 29
      35784307354 463348626826 499132934180
      endpointMark8At213 totalAt215 (by decide)
  have totalAt211 : markedEndpointPart 8 211 33 = 536071116423 :=
    certifiedMarkedConcat 8 211 2 31
      36938182243 499132934180 536071116423
      endpointMark8At211 totalAt213 (by decide)
  have totalAt209 : markedEndpointPart 8 209 35 = 574174554409 :=
    certifiedMarkedConcat 8 209 2 33
      38103437986 536071116423 574174554409
      endpointMark8At209 totalAt211 (by decide)
  have totalAt207 : markedEndpointPart 8 207 37 = 613430224667 :=
    certifiedMarkedConcat 8 207 2 35
      39255670258 574174554409 613430224667
      endpointMark8At207 totalAt209 (by decide)
  have totalAt205 : markedEndpointPart 8 205 39 = 653748977036 :=
    certifiedMarkedConcat 8 205 2 37
      40318752369 613430224667 653748977036
      endpointMark8At205 totalAt207 (by decide)
  have totalAt203 : markedEndpointPart 8 203 41 = 695021526052 :=
    certifiedMarkedConcat 8 203 2 39
      41272549016 653748977036 695021526052
      endpointMark8At203 totalAt205 (by decide)
  have totalAt201 : markedEndpointPart 8 201 43 = 737276153798 :=
    certifiedMarkedConcat 8 201 2 41
      42254627746 695021526052 737276153798
      endpointMark8At201 totalAt203 (by decide)
  have totalAt199 : markedEndpointPart 8 199 45 = 780378362797 :=
    certifiedMarkedConcat 8 199 2 43
      43102208999 737276153798 780378362797
      endpointMark8At199 totalAt201 (by decide)
  have totalAt197 : markedEndpointPart 8 197 47 = 824393747882 :=
    certifiedMarkedConcat 8 197 2 45
      44015385085 780378362797 824393747882
      endpointMark8At197 totalAt199 (by decide)
  have totalAt195 : markedEndpointPart 8 195 49 = 869410726590 :=
    certifiedMarkedConcat 8 195 2 47
      45016978708 824393747882 869410726590
      endpointMark8At195 totalAt197 (by decide)
  have totalAt193 : markedEndpointPart 8 193 51 = 915462937741 :=
    certifiedMarkedConcat 8 193 2 49
      46052211151 869410726590 915462937741
      endpointMark8At193 totalAt195 (by decide)
  have totalAt191 : markedEndpointPart 8 191 53 = 962554129326 :=
    certifiedMarkedConcat 8 191 2 51
      47091191585 915462937741 962554129326
      endpointMark8At191 totalAt193 (by decide)
  have totalAt189 : markedEndpointPart 8 189 55 = 1010512921347 :=
    certifiedMarkedConcat 8 189 2 53
      47958792021 962554129326 1010512921347
      endpointMark8At189 totalAt191 (by decide)
  have totalAt187 : markedEndpointPart 8 187 57 = 1059476364012 :=
    certifiedMarkedConcat 8 187 2 55
      48963442665 1010512921347 1059476364012
      endpointMark8At187 totalAt189 (by decide)
  have totalAt185 : markedEndpointPart 8 185 59 = 1109329332473 :=
    certifiedMarkedConcat 8 185 2 57
      49852968461 1059476364012 1109329332473
      endpointMark8At185 totalAt187 (by decide)
  have totalAt183 : markedEndpointPart 8 183 61 = 1160215556816 :=
    certifiedMarkedConcat 8 183 2 59
      50886224343 1109329332473 1160215556816
      endpointMark8At183 totalAt185 (by decide)
  have totalAt181 : markedEndpointPart 8 181 63 = 1212128718112 :=
    certifiedMarkedConcat 8 181 2 61
      51913161296 1160215556816 1212128718112
      endpointMark8At181 totalAt183 (by decide)
  have totalAt179 : markedEndpointPart 8 179 65 = 1264969167044 :=
    certifiedMarkedConcat 8 179 2 63
      52840448932 1212128718112 1264969167044
      endpointMark8At179 totalAt181 (by decide)
  have totalAt177 : markedEndpointPart 8 177 67 = 1318988097982 :=
    certifiedMarkedConcat 8 177 2 65
      54018930938 1264969167044 1318988097982
      endpointMark8At177 totalAt179 (by decide)
  have totalAt175 : markedEndpointPart 8 175 69 = 1373948434222 :=
    certifiedMarkedConcat 8 175 2 67
      54960336240 1318988097982 1373948434222
      endpointMark8At175 totalAt177 (by decide)
  have totalAt173 : markedEndpointPart 8 173 71 = 1429997758026 :=
    certifiedMarkedConcat 8 173 2 69
      56049323804 1373948434222 1429997758026
      endpointMark8At173 totalAt175 (by decide)
  have totalAt171 : markedEndpointPart 8 171 73 = 1487134562119 :=
    certifiedMarkedConcat 8 171 2 71
      57136804093 1429997758026 1487134562119
      endpointMark8At171 totalAt173 (by decide)
  have totalAt169 : markedEndpointPart 8 169 75 = 1545261878887 :=
    certifiedMarkedConcat 8 169 2 73
      58127316768 1487134562119 1545261878887
      endpointMark8At169 totalAt171 (by decide)
  have totalAt167 : markedEndpointPart 8 167 77 = 1604638177084 :=
    certifiedMarkedConcat 8 167 2 75
      59376298197 1545261878887 1604638177084
      endpointMark8At167 totalAt169 (by decide)
  have totalAt165 : markedEndpointPart 8 165 79 = 1665027311522 :=
    certifiedMarkedConcat 8 165 2 77
      60389134438 1604638177084 1665027311522
      endpointMark8At165 totalAt167 (by decide)
  have totalAt163 : markedEndpointPart 8 163 81 = 1726713916298 :=
    certifiedMarkedConcat 8 163 2 79
      61686604776 1665027311522 1726713916298
      endpointMark8At163 totalAt165 (by decide)
  have totalAt161 : markedEndpointPart 8 161 83 = 1789440214206 :=
    certifiedMarkedConcat 8 161 2 81
      62726297908 1726713916298 1789440214206
      endpointMark8At161 totalAt163 (by decide)
  have totalAt159 : markedEndpointPart 8 159 85 = 1853515836586 :=
    certifiedMarkedConcat 8 159 2 83
      64075622380 1789440214206 1853515836586
      endpointMark8At159 totalAt161 (by decide)
  have totalAt157 : markedEndpointPart 8 157 87 = 1918662149225 :=
    certifiedMarkedConcat 8 157 2 85
      65146312639 1853515836586 1918662149225
      endpointMark8At157 totalAt159 (by decide)
  have totalAt155 : markedEndpointPart 8 155 89 = 1984918519685 :=
    certifiedMarkedConcat 8 155 2 87
      66256370460 1918662149225 1984918519685
      endpointMark8At155 totalAt157 (by decide)
  have totalAt153 : markedEndpointPart 8 153 91 = 2052576826029 :=
    certifiedMarkedConcat 8 153 2 89
      67658306344 1984918519685 2052576826029
      endpointMark8At153 totalAt155 (by decide)
  have totalAt151 : markedEndpointPart 8 151 93 = 2121382042943 :=
    certifiedMarkedConcat 8 151 2 91
      68805216914 2052576826029 2121382042943
      endpointMark8At151 totalAt153 (by decide)
  have totalAt149 : markedEndpointPart 8 149 95 = 2191509782770 :=
    certifiedMarkedConcat 8 149 2 93
      70127739827 2121382042943 2191509782770
      endpointMark8At149 totalAt151 (by decide)
  have totalAt147 : markedEndpointPart 8 147 97 = 2262970305211 :=
    certifiedMarkedConcat 8 147 2 95
      71460522441 2191509782770 2262970305211
      endpointMark8At147 totalAt149 (by decide)
  have totalAt145 : markedEndpointPart 8 145 99 = 2335601875135 :=
    certifiedMarkedConcat 8 145 2 97
      72631569924 2262970305211 2335601875135
      endpointMark8At145 totalAt147 (by decide)
  have totalAt143 : markedEndpointPart 8 143 101 = 2409517903864 :=
    certifiedMarkedConcat 8 143 2 99
      73916028729 2335601875135 2409517903864
      endpointMark8At143 totalAt145 (by decide)
  have totalAt141 : markedEndpointPart 8 141 103 = 2484390293658 :=
    certifiedMarkedConcat 8 141 2 101
      74872389794 2409517903864 2484390293658
      endpointMark8At141 totalAt143 (by decide)
  have totalAt139 : markedEndpointPart 8 139 105 = 2560444412878 :=
    certifiedMarkedConcat 8 139 2 103
      76054119220 2484390293658 2560444412878
      endpointMark8At139 totalAt141 (by decide)
  have totalAt137 : markedEndpointPart 8 137 107 = 2637318988343 :=
    certifiedMarkedConcat 8 137 2 105
      76874575465 2560444412878 2637318988343
      endpointMark8At137 totalAt139 (by decide)
  have totalAt135 : markedEndpointPart 8 135 109 = 2715435832497 :=
    certifiedMarkedConcat 8 135 2 107
      78116844154 2637318988343 2715435832497
      endpointMark8At135 totalAt137 (by decide)
  have totalAt133 : markedEndpointPart 8 133 111 = 2794451834824 :=
    certifiedMarkedConcat 8 133 2 109
      79016002327 2715435832497 2794451834824
      endpointMark8At133 totalAt135 (by decide)
  have totalAt131 : markedEndpointPart 8 131 113 = 2874839234907 :=
    certifiedMarkedConcat 8 131 2 111
      80387400083 2794451834824 2874839234907
      endpointMark8At131 totalAt133 (by decide)
  have totalAt129 : markedEndpointPart 8 129 115 = 2956366045416 :=
    certifiedMarkedConcat 8 129 2 113
      81526810509 2874839234907 2956366045416
      endpointMark8At129 totalAt131 (by decide)
  have totalAt127 : markedEndpointPart 8 127 117 = 3039467197223 :=
    certifiedMarkedConcat 8 127 2 115
      83101151807 2956366045416 3039467197223
      endpointMark8At127 totalAt129 (by decide)
  have totalAt125 : markedEndpointPart 8 125 119 = 3124101660737 :=
    certifiedMarkedConcat 8 125 2 117
      84634463514 3039467197223 3124101660737
      endpointMark8At125 totalAt127 (by decide)
  have totalAt123 : markedEndpointPart 8 123 121 = 3210371602087 :=
    certifiedMarkedConcat 8 123 2 119
      86269941350 3124101660737 3210371602087
      endpointMark8At123 totalAt125 (by decide)
  have totalAt121 : markedEndpointPart 8 121 123 = 3298523856831 :=
    certifiedMarkedConcat 8 121 2 121
      88152254744 3210371602087 3298523856831
      endpointMark8At121 totalAt123 (by decide)
  have totalAt119 : markedEndpointPart 8 119 125 = 3388417383022 :=
    certifiedMarkedConcat 8 119 2 123
      89893526191 3298523856831 3388417383022
      endpointMark8At119 totalAt121 (by decide)
  have totalAt117 : markedEndpointPart 8 117 127 = 3480405460846 :=
    certifiedMarkedConcat 8 117 2 125
      91988077824 3388417383022 3480405460846
      endpointMark8At117 totalAt119 (by decide)
  have totalAt115 : markedEndpointPart 8 115 129 = 3574385672322 :=
    certifiedMarkedConcat 8 115 2 127
      93980211476 3480405460846 3574385672322
      endpointMark8At115 totalAt117 (by decide)
  have totalAt113 : markedEndpointPart 8 113 131 = 3670682362678 :=
    certifiedMarkedConcat 8 113 2 129
      96296690356 3574385672322 3670682362678
      endpointMark8At113 totalAt115 (by decide)
  have totalAt111 : markedEndpointPart 8 111 133 = 3769320211234 :=
    certifiedMarkedConcat 8 111 2 131
      98637848556 3670682362678 3769320211234
      endpointMark8At111 totalAt113 (by decide)
  have totalAt109 : markedEndpointPart 8 109 135 = 3870418497073 :=
    certifiedMarkedConcat 8 109 2 133
      101098285839 3769320211234 3870418497073
      endpointMark8At109 totalAt111 (by decide)
  have totalAt107 : markedEndpointPart 8 107 137 = 3974193478473 :=
    certifiedMarkedConcat 8 107 2 135
      103774981400 3870418497073 3974193478473
      endpointMark8At107 totalAt109 (by decide)
  have totalAt105 : markedEndpointPart 8 105 139 = 4080615025886 :=
    certifiedMarkedConcat 8 105 2 137
      106421547413 3974193478473 4080615025886
      endpointMark8At105 totalAt107 (by decide)
  have totalAt103 : markedEndpointPart 8 103 141 = 4189976411651 :=
    certifiedMarkedConcat 8 103 2 139
      109361385765 4080615025886 4189976411651
      endpointMark8At103 totalAt105 (by decide)
  have totalAt101 : markedEndpointPart 8 101 143 = 4302349420571 :=
    certifiedMarkedConcat 8 101 2 141
      112373008920 4189976411651 4302349420571
      endpointMark8At101 totalAt103 (by decide)
  have totalAt99 : markedEndpointPart 8 99 145 = 4417880747620 :=
    certifiedMarkedConcat 8 99 2 143
      115531327049 4302349420571 4417880747620
      endpointMark8At99 totalAt101 (by decide)
  have totalAt97 : markedEndpointPart 8 97 147 = 4536734164154 :=
    certifiedMarkedConcat 8 97 2 145
      118853416534 4417880747620 4536734164154
      endpointMark8At97 totalAt99 (by decide)
  have totalAt95 : markedEndpointPart 8 95 149 = 4659058079056 :=
    certifiedMarkedConcat 8 95 2 147
      122323914902 4536734164154 4659058079056
      endpointMark8At95 totalAt97 (by decide)
  have totalAt93 : markedEndpointPart 8 93 151 = 4785050779526 :=
    certifiedMarkedConcat 8 93 2 149
      125992700470 4659058079056 4785050779526
      endpointMark8At93 totalAt95 (by decide)
  have totalAt91 : markedEndpointPart 8 91 153 = 4914836774722 :=
    certifiedMarkedConcat 8 91 2 151
      129785995196 4785050779526 4914836774722
      endpointMark8At91 totalAt93 (by decide)
  have totalAt89 : markedEndpointPart 8 89 155 = 5048657585729 :=
    certifiedMarkedConcat 8 89 2 153
      133820811007 4914836774722 5048657585729
      endpointMark8At89 totalAt91 (by decide)
  have totalAt87 : markedEndpointPart 8 87 157 = 5186705785843 :=
    certifiedMarkedConcat 8 87 2 155
      138048200114 5048657585729 5186705785843
      endpointMark8At87 totalAt89 (by decide)
  have totalAt85 : markedEndpointPart 8 85 159 = 5329201643997 :=
    certifiedMarkedConcat 8 85 2 157
      142495858154 5186705785843 5329201643997
      endpointMark8At85 totalAt87 (by decide)
  have totalAt83 : markedEndpointPart 8 83 161 = 5476416689122 :=
    certifiedMarkedConcat 8 83 2 159
      147215045125 5329201643997 5476416689122
      endpointMark8At83 totalAt85 (by decide)
  have totalAt81 : markedEndpointPart 8 81 163 = 5628631876369 :=
    certifiedMarkedConcat 8 81 2 161
      152215187247 5476416689122 5628631876369
      endpointMark8At81 totalAt83 (by decide)
  have totalAt79 : markedEndpointPart 8 79 165 = 5786149602847 :=
    certifiedMarkedConcat 8 79 2 163
      157517726478 5628631876369 5786149602847
      endpointMark8At79 totalAt81 (by decide)
  have totalAt77 : markedEndpointPart 8 77 167 = 5949268294180 :=
    certifiedMarkedConcat 8 77 2 165
      163118691333 5786149602847 5949268294180
      endpointMark8At77 totalAt79 (by decide)
  have totalAt75 : markedEndpointPart 8 75 169 = 6118298975972 :=
    certifiedMarkedConcat 8 75 2 167
      169030681792 5949268294180 6118298975972
      endpointMark8At75 totalAt77 (by decide)
  have totalAt73 : markedEndpointPart 8 73 171 = 6293568761847 :=
    certifiedMarkedConcat 8 73 2 169
      175269785875 6118298975972 6293568761847
      endpointMark8At73 totalAt75 (by decide)
  have totalAt71 : markedEndpointPart 8 71 173 = 6475428389929 :=
    certifiedMarkedConcat 8 71 2 171
      181859628082 6293568761847 6475428389929
      endpointMark8At71 totalAt73 (by decide)
  have totalAt69 : markedEndpointPart 8 69 175 = 6664257162248 :=
    certifiedMarkedConcat 8 69 2 173
      188828772319 6475428389929 6664257162248
      endpointMark8At69 totalAt71 (by decide)
  have totalAt67 : markedEndpointPart 8 67 177 = 6860467268404 :=
    certifiedMarkedConcat 8 67 2 175
      196210106156 6664257162248 6860467268404
      endpointMark8At67 totalAt69 (by decide)
  have totalAt65 : markedEndpointPart 8 65 179 = 7064508149563 :=
    certifiedMarkedConcat 8 65 2 177
      204040881159 6860467268404 7064508149563
      endpointMark8At65 totalAt67 (by decide)
  have totalAt63 : markedEndpointPart 8 63 181 = 7276871293619 :=
    certifiedMarkedConcat 8 63 2 179
      212363144056 7064508149563 7276871293619
      endpointMark8At63 totalAt65 (by decide)
  have totalAt61 : markedEndpointPart 8 61 183 = 7498095720704 :=
    certifiedMarkedConcat 8 61 2 181
      221224427085 7276871293619 7498095720704
      endpointMark8At61 totalAt63 (by decide)
  have totalAt59 : markedEndpointPart 8 59 185 = 7728774348546 :=
    certifiedMarkedConcat 8 59 2 183
      230678627842 7498095720704 7728774348546
      endpointMark8At59 totalAt61 (by decide)
  have totalAt57 : markedEndpointPart 8 57 187 = 7969561452518 :=
    certifiedMarkedConcat 8 57 2 185
      240787103972 7728774348546 7969561452518
      endpointMark8At57 totalAt59 (by decide)
  have totalAt55 : markedEndpointPart 8 55 189 = 8221181470255 :=
    certifiedMarkedConcat 8 55 2 187
      251620017737 7969561452518 8221181470255
      endpointMark8At55 totalAt57 (by decide)
  have totalAt53 : markedEndpointPart 8 53 191 = 8384319470140 :=
    certifiedMarkedConcat 8 53 2 189
      163137999885 8221181470255 8384319470140
      endpointMark8At53 totalAt55 (by decide)
  exact (markedEndpoint_whole 8).symm.trans totalAt53

private theorem endpointPairTotal8 : analyticPairWord 0 ⟨4, by decide⟩=247371522372 := by
  have totalAt684 : pairEndpointPart 0 ⟨4, by decide⟩ 684 12 = 845059932 :=
    endpointPair8At684
  have totalAt666 : pairEndpointPart 0 ⟨4, by decide⟩ 666 30 = 5915733665 :=
    (pairEndpoint_split 0 ⟨4, by decide⟩ 666 18 12).trans
      ((congrArg₂ (fun x y : ℤ => x+y) endpointPair8At666 totalAt684).trans (by decide))
  have totalAt648 : pairEndpointPart 0 ⟨4, by decide⟩ 648 48 = 8635532817 :=
    (pairEndpoint_split 0 ⟨4, by decide⟩ 648 18 30).trans
      ((congrArg₂ (fun x y : ℤ => x+y) endpointPair8At648 totalAt666).trans (by decide))
  have totalAt630 : pairEndpointPart 0 ⟨4, by decide⟩ 630 66 = 14683714450 :=
    (pairEndpoint_split 0 ⟨4, by decide⟩ 630 18 48).trans
      ((congrArg₂ (fun x y : ℤ => x+y) endpointPair8At630 totalAt648).trans (by decide))
  have totalAt612 : pairEndpointPart 0 ⟨4, by decide⟩ 612 84 = 17478439824 :=
    (pairEndpoint_split 0 ⟨4, by decide⟩ 612 18 66).trans
      ((congrArg₂ (fun x y : ℤ => x+y) endpointPair8At612 totalAt630).trans (by decide))
  have totalAt594 : pairEndpointPart 0 ⟨4, by decide⟩ 594 102 = 23437088798 :=
    (pairEndpoint_split 0 ⟨4, by decide⟩ 594 18 84).trans
      ((congrArg₂ (fun x y : ℤ => x+y) endpointPair8At594 totalAt612).trans (by decide))
  have totalAt576 : pairEndpointPart 0 ⟨4, by decide⟩ 576 120 = 27786062508 :=
    (pairEndpoint_split 0 ⟨4, by decide⟩ 576 18 102).trans
      ((congrArg₂ (fun x y : ℤ => x+y) endpointPair8At576 totalAt594).trans (by decide))
  have totalAt558 : pairEndpointPart 0 ⟨4, by decide⟩ 558 138 = 32779334312 :=
    (pairEndpoint_split 0 ⟨4, by decide⟩ 558 18 120).trans
      ((congrArg₂ (fun x y : ℤ => x+y) endpointPair8At558 totalAt576).trans (by decide))
  have totalAt540 : pairEndpointPart 0 ⟨4, by decide⟩ 540 156 = 40193309930 :=
    (pairEndpoint_split 0 ⟨4, by decide⟩ 540 18 138).trans
      ((congrArg₂ (fun x y : ℤ => x+y) endpointPair8At540 totalAt558).trans (by decide))
  have totalAt522 : pairEndpointPart 0 ⟨4, by decide⟩ 522 174 = 43226505642 :=
    (pairEndpoint_split 0 ⟨4, by decide⟩ 522 18 156).trans
      ((congrArg₂ (fun x y : ℤ => x+y) endpointPair8At522 totalAt540).trans (by decide))
  have totalAt504 : pairEndpointPart 0 ⟨4, by decide⟩ 504 192 = 51279236879 :=
    (pairEndpoint_split 0 ⟨4, by decide⟩ 504 18 174).trans
      ((congrArg₂ (fun x y : ℤ => x+y) endpointPair8At504 totalAt522).trans (by decide))
  have totalAt486 : pairEndpointPart 0 ⟨4, by decide⟩ 486 210 = 56508960409 :=
    (pairEndpoint_split 0 ⟨4, by decide⟩ 486 18 192).trans
      ((congrArg₂ (fun x y : ℤ => x+y) endpointPair8At486 totalAt504).trans (by decide))
  have totalAt468 : pairEndpointPart 0 ⟨4, by decide⟩ 468 228 = 61544580140 :=
    (pairEndpoint_split 0 ⟨4, by decide⟩ 468 18 210).trans
      ((congrArg₂ (fun x y : ℤ => x+y) endpointPair8At468 totalAt486).trans (by decide))
  have totalAt450 : pairEndpointPart 0 ⟨4, by decide⟩ 450 246 = 71860366714 :=
    (pairEndpoint_split 0 ⟨4, by decide⟩ 450 18 228).trans
      ((congrArg₂ (fun x y : ℤ => x+y) endpointPair8At450 totalAt468).trans (by decide))
  have totalAt432 : pairEndpointPart 0 ⟨4, by decide⟩ 432 264 = 74941165622 :=
    (pairEndpoint_split 0 ⟨4, by decide⟩ 432 18 246).trans
      ((congrArg₂ (fun x y : ℤ => x+y) endpointPair8At432 totalAt450).trans (by decide))
  have totalAt414 : pairEndpointPart 0 ⟨4, by decide⟩ 414 282 = 81274391295 :=
    (pairEndpoint_split 0 ⟨4, by decide⟩ 414 18 264).trans
      ((congrArg₂ (fun x y : ℤ => x+y) endpointPair8At414 totalAt432).trans (by decide))
  have totalAt396 : pairEndpointPart 0 ⟨4, by decide⟩ 396 300 = 92295088948 :=
    (pairEndpoint_split 0 ⟨4, by decide⟩ 396 18 282).trans
      ((congrArg₂ (fun x y : ℤ => x+y) endpointPair8At396 totalAt414).trans (by decide))
  have totalAt378 : pairEndpointPart 0 ⟨4, by decide⟩ 378 318 = 94788082711 :=
    (pairEndpoint_split 0 ⟨4, by decide⟩ 378 18 300).trans
      ((congrArg₂ (fun x y : ℤ => x+y) endpointPair8At378 totalAt396).trans (by decide))
  have totalAt360 : pairEndpointPart 0 ⟨4, by decide⟩ 360 336 = 102215297828 :=
    (pairEndpoint_split 0 ⟨4, by decide⟩ 360 18 318).trans
      ((congrArg₂ (fun x y : ℤ => x+y) endpointPair8At360 totalAt378).trans (by decide))
  have totalAt342 : pairEndpointPart 0 ⟨4, by decide⟩ 342 354 = 112784829609 :=
    (pairEndpoint_split 0 ⟨4, by decide⟩ 342 18 336).trans
      ((congrArg₂ (fun x y : ℤ => x+y) endpointPair8At342 totalAt360).trans (by decide))
  have totalAt324 : pairEndpointPart 0 ⟨4, by decide⟩ 324 372 = 115690038967 :=
    (pairEndpoint_split 0 ⟨4, by decide⟩ 324 18 354).trans
      ((congrArg₂ (fun x y : ℤ => x+y) endpointPair8At324 totalAt342).trans (by decide))
  have totalAt306 : pairEndpointPart 0 ⟨4, by decide⟩ 306 390 = 123610476685 :=
    (pairEndpoint_split 0 ⟨4, by decide⟩ 306 18 372).trans
      ((congrArg₂ (fun x y : ℤ => x+y) endpointPair8At306 totalAt324).trans (by decide))
  have totalAt288 : pairEndpointPart 0 ⟨4, by decide⟩ 288 408 = 134771893408 :=
    (pairEndpoint_split 0 ⟨4, by decide⟩ 288 18 390).trans
      ((congrArg₂ (fun x y : ℤ => x+y) endpointPair8At288 totalAt306).trans (by decide))
  have totalAt270 : pairEndpointPart 0 ⟨4, by decide⟩ 270 426 = 137843568622 :=
    (pairEndpoint_split 0 ⟨4, by decide⟩ 270 18 408).trans
      ((congrArg₂ (fun x y : ℤ => x+y) endpointPair8At270 totalAt288).trans (by decide))
  have totalAt252 : pairEndpointPart 0 ⟨4, by decide⟩ 252 444 = 145982057117 :=
    (pairEndpoint_split 0 ⟨4, by decide⟩ 252 18 426).trans
      ((congrArg₂ (fun x y : ℤ => x+y) endpointPair8At252 totalAt270).trans (by decide))
  have totalAt234 : pairEndpointPart 0 ⟨4, by decide⟩ 234 462 = 158294064837 :=
    (pairEndpoint_split 0 ⟨4, by decide⟩ 234 18 444).trans
      ((congrArg₂ (fun x y : ℤ => x+y) endpointPair8At234 totalAt252).trans (by decide))
  have totalAt216 : pairEndpointPart 0 ⟨4, by decide⟩ 216 480 = 161027523533 :=
    (pairEndpoint_split 0 ⟨4, by decide⟩ 216 18 462).trans
      ((congrArg₂ (fun x y : ℤ => x+y) endpointPair8At216 totalAt234).trans (by decide))
  have totalAt198 : pairEndpointPart 0 ⟨4, by decide⟩ 198 498 = 168751377425 :=
    (pairEndpoint_split 0 ⟨4, by decide⟩ 198 18 480).trans
      ((congrArg₂ (fun x y : ℤ => x+y) endpointPair8At198 totalAt216).trans (by decide))
  have totalAt180 : pairEndpointPart 0 ⟨4, by decide⟩ 180 516 = 182576225597 :=
    (pairEndpoint_split 0 ⟨4, by decide⟩ 180 18 498).trans
      ((congrArg₂ (fun x y : ℤ => x+y) endpointPair8At180 totalAt198).trans (by decide))
  have totalAt162 : pairEndpointPart 0 ⟨4, by decide⟩ 162 534 = 185652549539 :=
    (pairEndpoint_split 0 ⟨4, by decide⟩ 162 18 516).trans
      ((congrArg₂ (fun x y : ℤ => x+y) endpointPair8At162 totalAt180).trans (by decide))
  have totalAt144 : pairEndpointPart 0 ⟨4, by decide⟩ 144 552 = 192704299043 :=
    (pairEndpoint_split 0 ⟨4, by decide⟩ 144 18 534).trans
      ((congrArg₂ (fun x y : ℤ => x+y) endpointPair8At144 totalAt162).trans (by decide))
  have totalAt126 : pairEndpointPart 0 ⟨4, by decide⟩ 126 570 = 205784418654 :=
    (pairEndpoint_split 0 ⟨4, by decide⟩ 126 18 552).trans
      ((congrArg₂ (fun x y : ℤ => x+y) endpointPair8At126 totalAt144).trans (by decide))
  have totalAt108 : pairEndpointPart 0 ⟨4, by decide⟩ 108 588 = 211744093684 :=
    (pairEndpoint_split 0 ⟨4, by decide⟩ 108 18 570).trans
      ((congrArg₂ (fun x y : ℤ => x+y) endpointPair8At108 totalAt126).trans (by decide))
  have totalAt90 : pairEndpointPart 0 ⟨4, by decide⟩ 90 606 = 217561315458 :=
    (pairEndpoint_split 0 ⟨4, by decide⟩ 90 18 588).trans
      ((congrArg₂ (fun x y : ℤ => x+y) endpointPair8At90 totalAt108).trans (by decide))
  have totalAt72 : pairEndpointPart 0 ⟨4, by decide⟩ 72 624 = 229082549140 :=
    (pairEndpoint_split 0 ⟨4, by decide⟩ 72 18 606).trans
      ((congrArg₂ (fun x y : ℤ => x+y) endpointPair8At72 totalAt90).trans (by decide))
  have totalAt54 : pairEndpointPart 0 ⟨4, by decide⟩ 54 642 = 239542753635 :=
    (pairEndpoint_split 0 ⟨4, by decide⟩ 54 18 624).trans
      ((congrArg₂ (fun x y : ℤ => x+y) endpointPair8At54 totalAt72).trans (by decide))
  have totalAt36 : pairEndpointPart 0 ⟨4, by decide⟩ 36 660 = 240660965934 :=
    (pairEndpoint_split 0 ⟨4, by decide⟩ 36 18 642).trans
      ((congrArg₂ (fun x y : ℤ => x+y) endpointPair8At36 totalAt54).trans (by decide))
  have totalAt18 : pairEndpointPart 0 ⟨4, by decide⟩ 18 678 = 243158599761 :=
    (pairEndpoint_split 0 ⟨4, by decide⟩ 18 18 660).trans
      ((congrArg₂ (fun x y : ℤ => x+y) endpointPair8At18 totalAt36).trans (by decide))
  have totalAt0 : pairEndpointPart 0 ⟨4, by decide⟩ 0 696 = 247371522372 :=
    (pairEndpoint_split 0 ⟨4, by decide⟩ 0 18 678).trans
      ((congrArg₂ (fun x y : ℤ => x+y) endpointPair8At0 totalAt18).trans (by decide))
  exact (pairEndpoint_whole 0 ⟨4, by decide⟩).symm.trans totalAt0

private theorem checkedCost8 : signedEndpointCost 0 ⟨4, by decide⟩=8893684106910424 := by
  change (1093:ℤ)*((analyticMarkedFor packedPower 8:ℤ)-analyticPairWord 0 ⟨4, by decide⟩)=8893684106910424
  exact (congrArg₂ (fun mark : ℕ => fun refund : ℤ => (1093:ℤ)*((mark:ℤ)-refund))
    endpointMarkTotal8 endpointPairTotal8).trans (by decide)

private theorem endpointMarkTotal1 : analyticMarkedFor packedPower 1=8376331876773 := by
  have totalAt241 : markedEndpointPart 1 241 3 = 47488016251 :=
    endpointMark1At241
  have totalAt237 : markedEndpointPart 1 237 7 = 110968239129 :=
    certifiedMarkedConcat 1 237 4 3
      63480222878 47488016251 110968239129
      endpointMark1At237 totalAt241 (by decide)
  have totalAt233 : markedEndpointPart 1 233 11 = 174439748670 :=
    certifiedMarkedConcat 1 233 4 7
      63471509541 110968239129 174439748670
      endpointMark1At233 totalAt237 (by decide)
  have totalAt231 : markedEndpointPart 1 231 13 = 206126652375 :=
    certifiedMarkedConcat 1 231 2 11
      31686903705 174439748670 206126652375
      endpointMark1At231 totalAt233 (by decide)
  have totalAt229 : markedEndpointPart 1 229 15 = 237952490146 :=
    certifiedMarkedConcat 1 229 2 13
      31825837771 206126652375 237952490146
      endpointMark1At229 totalAt231 (by decide)
  have totalAt227 : markedEndpointPart 1 227 17 = 269903023854 :=
    certifiedMarkedConcat 1 227 2 15
      31950533708 237952490146 269903023854
      endpointMark1At227 totalAt229 (by decide)
  have totalAt225 : markedEndpointPart 1 225 19 = 302016430105 :=
    certifiedMarkedConcat 1 225 2 17
      32113406251 269903023854 302016430105
      endpointMark1At225 totalAt227 (by decide)
  have totalAt223 : markedEndpointPart 1 223 21 = 334195585971 :=
    certifiedMarkedConcat 1 223 2 19
      32179155866 302016430105 334195585971
      endpointMark1At223 totalAt225 (by decide)
  have totalAt221 : markedEndpointPart 1 221 23 = 366501444706 :=
    certifiedMarkedConcat 1 221 2 21
      32305858735 334195585971 366501444706
      endpointMark1At221 totalAt223 (by decide)
  have totalAt219 : markedEndpointPart 1 219 25 = 399199820357 :=
    certifiedMarkedConcat 1 219 2 23
      32698375651 366501444706 399199820357
      endpointMark1At219 totalAt221 (by decide)
  have totalAt217 : markedEndpointPart 1 217 27 = 432776814776 :=
    certifiedMarkedConcat 1 217 2 25
      33576994419 399199820357 432776814776
      endpointMark1At217 totalAt219 (by decide)
  have totalAt215 : markedEndpointPart 1 215 29 = 467311356622 :=
    certifiedMarkedConcat 1 215 2 27
      34534541846 432776814776 467311356622
      endpointMark1At215 totalAt217 (by decide)
  have totalAt213 : markedEndpointPart 1 213 31 = 502933977115 :=
    certifiedMarkedConcat 1 213 2 29
      35622620493 467311356622 502933977115
      endpointMark1At213 totalAt215 (by decide)
  have totalAt211 : markedEndpointPart 1 211 33 = 539709310925 :=
    certifiedMarkedConcat 1 211 2 31
      36775333810 502933977115 539709310925
      endpointMark1At211 totalAt213 (by decide)
  have totalAt209 : markedEndpointPart 1 209 35 = 577654877814 :=
    certifiedMarkedConcat 1 209 2 33
      37945566889 539709310925 577654877814
      endpointMark1At209 totalAt211 (by decide)
  have totalAt207 : markedEndpointPart 1 207 37 = 616746594432 :=
    certifiedMarkedConcat 1 207 2 35
      39091716618 577654877814 616746594432
      endpointMark1At207 totalAt209 (by decide)
  have totalAt205 : markedEndpointPart 1 205 39 = 656958944066 :=
    certifiedMarkedConcat 1 205 2 37
      40212349634 616746594432 656958944066
      endpointMark1At205 totalAt207 (by decide)
  have totalAt203 : markedEndpointPart 1 203 41 = 698120493480 :=
    certifiedMarkedConcat 1 203 2 39
      41161549414 656958944066 698120493480
      endpointMark1At203 totalAt205 (by decide)
  have totalAt201 : markedEndpointPart 1 201 43 = 740156574818 :=
    certifiedMarkedConcat 1 201 2 41
      42036081338 698120493480 740156574818
      endpointMark1At201 totalAt203 (by decide)
  have totalAt199 : markedEndpointPart 1 199 45 = 783089543951 :=
    certifiedMarkedConcat 1 199 2 43
      42932969133 740156574818 783089543951
      endpointMark1At199 totalAt201 (by decide)
  have totalAt197 : markedEndpointPart 1 197 47 = 826902737596 :=
    certifiedMarkedConcat 1 197 2 45
      43813193645 783089543951 826902737596
      endpointMark1At197 totalAt199 (by decide)
  have totalAt195 : markedEndpointPart 1 195 49 = 871724288562 :=
    certifiedMarkedConcat 1 195 2 47
      44821550966 826902737596 871724288562
      endpointMark1At195 totalAt197 (by decide)
  have totalAt193 : markedEndpointPart 1 193 51 = 917606242477 :=
    certifiedMarkedConcat 1 193 2 49
      45881953915 871724288562 917606242477
      endpointMark1At193 totalAt195 (by decide)
  have totalAt191 : markedEndpointPart 1 191 53 = 964548885185 :=
    certifiedMarkedConcat 1 191 2 51
      46942642708 917606242477 964548885185
      endpointMark1At191 totalAt193 (by decide)
  have totalAt189 : markedEndpointPart 1 189 55 = 1012408370997 :=
    certifiedMarkedConcat 1 189 2 53
      47859485812 964548885185 1012408370997
      endpointMark1At189 totalAt191 (by decide)
  have totalAt187 : markedEndpointPart 1 187 57 = 1061142018533 :=
    certifiedMarkedConcat 1 187 2 55
      48733647536 1012408370997 1061142018533
      endpointMark1At187 totalAt189 (by decide)
  have totalAt185 : markedEndpointPart 1 185 59 = 1110818359795 :=
    certifiedMarkedConcat 1 185 2 57
      49676341262 1061142018533 1110818359795
      endpointMark1At185 totalAt187 (by decide)
  have totalAt183 : markedEndpointPart 1 183 61 = 1161527324341 :=
    certifiedMarkedConcat 1 183 2 59
      50708964546 1110818359795 1161527324341
      endpointMark1At183 totalAt185 (by decide)
  have totalAt181 : markedEndpointPart 1 181 63 = 1213256349456 :=
    certifiedMarkedConcat 1 181 2 61
      51729025115 1161527324341 1213256349456
      endpointMark1At181 totalAt183 (by decide)
  have totalAt179 : markedEndpointPart 1 179 65 = 1265971607422 :=
    certifiedMarkedConcat 1 179 2 63
      52715257966 1213256349456 1265971607422
      endpointMark1At179 totalAt181 (by decide)
  have totalAt177 : markedEndpointPart 1 177 67 = 1319799822010 :=
    certifiedMarkedConcat 1 177 2 65
      53828214588 1265971607422 1319799822010
      endpointMark1At177 totalAt179 (by decide)
  have totalAt175 : markedEndpointPart 1 175 69 = 1374623795613 :=
    certifiedMarkedConcat 1 175 2 67
      54823973603 1319799822010 1374623795613
      endpointMark1At175 totalAt177 (by decide)
  have totalAt173 : markedEndpointPart 1 173 71 = 1430536387881 :=
    certifiedMarkedConcat 1 173 2 69
      55912592268 1374623795613 1430536387881
      endpointMark1At173 totalAt175 (by decide)
  have totalAt171 : markedEndpointPart 1 171 73 = 1487526420822 :=
    certifiedMarkedConcat 1 171 2 71
      56990032941 1430536387881 1487526420822
      endpointMark1At171 totalAt173 (by decide)
  have totalAt169 : markedEndpointPart 1 169 75 = 1545568589012 :=
    certifiedMarkedConcat 1 169 2 73
      58042168190 1487526420822 1545568589012
      endpointMark1At169 totalAt171 (by decide)
  have totalAt167 : markedEndpointPart 1 167 77 = 1604788966625 :=
    certifiedMarkedConcat 1 167 2 75
      59220377613 1545568589012 1604788966625
      endpointMark1At167 totalAt169 (by decide)
  have totalAt165 : markedEndpointPart 1 165 79 = 1665078926325 :=
    certifiedMarkedConcat 1 165 2 77
      60289959700 1604788966625 1665078926325
      endpointMark1At165 totalAt167 (by decide)
  have totalAt163 : markedEndpointPart 1 163 81 = 1726601480520 :=
    certifiedMarkedConcat 1 163 2 79
      61522554195 1665078926325 1726601480520
      endpointMark1At163 totalAt165 (by decide)
  have totalAt161 : markedEndpointPart 1 161 83 = 1789215615043 :=
    certifiedMarkedConcat 1 161 2 81
      62614134523 1726601480520 1789215615043
      endpointMark1At161 totalAt163 (by decide)
  have totalAt159 : markedEndpointPart 1 159 85 = 1853119737916 :=
    certifiedMarkedConcat 1 159 2 83
      63904122873 1789215615043 1853119737916
      endpointMark1At159 totalAt161 (by decide)
  have totalAt157 : markedEndpointPart 1 157 87 = 1918142427200 :=
    certifiedMarkedConcat 1 157 2 85
      65022689284 1853119737916 1918142427200
      endpointMark1At157 totalAt159 (by decide)
  have totalAt155 : markedEndpointPart 1 155 89 = 1984336254772 :=
    certifiedMarkedConcat 1 155 2 87
      66193827572 1918142427200 1984336254772
      endpointMark1At155 totalAt157 (by decide)
  have totalAt153 : markedEndpointPart 1 153 91 = 2051860718267 :=
    certifiedMarkedConcat 1 153 2 89
      67524463495 1984336254772 2051860718267
      endpointMark1At153 totalAt155 (by decide)
  have totalAt151 : markedEndpointPart 1 151 93 = 2120587847534 :=
    certifiedMarkedConcat 1 151 2 91
      68727129267 2051860718267 2120587847534
      endpointMark1At151 totalAt153 (by decide)
  have totalAt149 : markedEndpointPart 1 149 95 = 2190634668821 :=
    certifiedMarkedConcat 1 149 2 93
      70046821287 2120587847534 2190634668821
      endpointMark1At149 totalAt151 (by decide)
  have totalAt147 : markedEndpointPart 1 147 97 = 2262003353773 :=
    certifiedMarkedConcat 1 147 2 95
      71368684952 2190634668821 2262003353773
      endpointMark1At147 totalAt149 (by decide)
  have totalAt145 : markedEndpointPart 1 145 99 = 2334563835510 :=
    certifiedMarkedConcat 1 145 2 97
      72560481737 2262003353773 2334563835510
      endpointMark1At145 totalAt147 (by decide)
  have totalAt143 : markedEndpointPart 1 143 101 = 2408328025907 :=
    certifiedMarkedConcat 1 143 2 99
      73764190397 2334563835510 2408328025907
      endpointMark1At143 totalAt145 (by decide)
  have totalAt141 : markedEndpointPart 1 141 103 = 2483055384524 :=
    certifiedMarkedConcat 1 141 2 101
      74727358617 2408328025907 2483055384524
      endpointMark1At141 totalAt143 (by decide)
  have totalAt139 : markedEndpointPart 1 139 105 = 2558938096437 :=
    certifiedMarkedConcat 1 139 2 103
      75882711913 2483055384524 2558938096437
      endpointMark1At139 totalAt141 (by decide)
  have totalAt137 : markedEndpointPart 1 137 107 = 2635677710400 :=
    certifiedMarkedConcat 1 137 2 105
      76739613963 2558938096437 2635677710400
      endpointMark1At137 totalAt139 (by decide)
  have totalAt135 : markedEndpointPart 1 135 109 = 2713632322690 :=
    certifiedMarkedConcat 1 135 2 107
      77954612290 2635677710400 2713632322690
      endpointMark1At135 totalAt137 (by decide)
  have totalAt133 : markedEndpointPart 1 133 111 = 2792520043342 :=
    certifiedMarkedConcat 1 133 2 109
      78887720652 2713632322690 2792520043342
      endpointMark1At133 totalAt135 (by decide)
  have totalAt131 : markedEndpointPart 1 131 113 = 2872748974695 :=
    certifiedMarkedConcat 1 131 2 111
      80228931353 2792520043342 2872748974695
      endpointMark1At131 totalAt133 (by decide)
  have totalAt129 : markedEndpointPart 1 129 115 = 2954145905473 :=
    certifiedMarkedConcat 1 129 2 113
      81396930778 2872748974695 2954145905473
      endpointMark1At129 totalAt131 (by decide)
  have totalAt127 : markedEndpointPart 1 127 117 = 3037088518296 :=
    certifiedMarkedConcat 1 127 2 115
      82942612823 2954145905473 3037088518296
      endpointMark1At127 totalAt129 (by decide)
  have totalAt125 : markedEndpointPart 1 125 119 = 3121565307442 :=
    certifiedMarkedConcat 1 125 2 117
      84476789146 3037088518296 3121565307442
      endpointMark1At125 totalAt127 (by decide)
  have totalAt123 : markedEndpointPart 1 123 121 = 3207676010332 :=
    certifiedMarkedConcat 1 123 2 119
      86110702890 3121565307442 3207676010332
      endpointMark1At123 totalAt125 (by decide)
  have totalAt121 : markedEndpointPart 1 121 123 = 3295648166449 :=
    certifiedMarkedConcat 1 121 2 121
      87972156117 3207676010332 3295648166449
      endpointMark1At121 totalAt123 (by decide)
  have totalAt119 : markedEndpointPart 1 119 125 = 3385381258291 :=
    certifiedMarkedConcat 1 119 2 123
      89733091842 3295648166449 3385381258291
      endpointMark1At119 totalAt121 (by decide)
  have totalAt117 : markedEndpointPart 1 117 127 = 3477189020884 :=
    certifiedMarkedConcat 1 117 2 125
      91807762593 3385381258291 3477189020884
      endpointMark1At117 totalAt119 (by decide)
  have totalAt115 : markedEndpointPart 1 115 129 = 3571007223244 :=
    certifiedMarkedConcat 1 115 2 127
      93818202360 3477189020884 3571007223244
      endpointMark1At115 totalAt117 (by decide)
  have totalAt113 : markedEndpointPart 1 113 131 = 3667122967942 :=
    certifiedMarkedConcat 1 113 2 129
      96115744698 3571007223244 3667122967942
      endpointMark1At113 totalAt115 (by decide)
  have totalAt111 : markedEndpointPart 1 111 133 = 3765580119408 :=
    certifiedMarkedConcat 1 111 2 131
      98457151466 3667122967942 3765580119408
      endpointMark1At111 totalAt113 (by decide)
  have totalAt109 : markedEndpointPart 1 109 135 = 3866496515353 :=
    certifiedMarkedConcat 1 109 2 133
      100916395945 3765580119408 3866496515353
      endpointMark1At109 totalAt111 (by decide)
  have totalAt107 : markedEndpointPart 1 107 137 = 3970075663739 :=
    certifiedMarkedConcat 1 107 2 135
      103579148386 3866496515353 3970075663739
      endpointMark1At107 totalAt109 (by decide)
  have totalAt105 : markedEndpointPart 1 105 139 = 4076314138165 :=
    certifiedMarkedConcat 1 105 2 137
      106238474426 3970075663739 4076314138165
      endpointMark1At105 totalAt107 (by decide)
  have totalAt103 : markedEndpointPart 1 103 141 = 4185479141200 :=
    certifiedMarkedConcat 1 103 2 139
      109165003035 4076314138165 4185479141200
      endpointMark1At103 totalAt105 (by decide)
  have totalAt101 : markedEndpointPart 1 101 143 = 4297655801961 :=
    certifiedMarkedConcat 1 101 2 141
      112176660761 4185479141200 4297655801961
      endpointMark1At101 totalAt103 (by decide)
  have totalAt99 : markedEndpointPart 1 99 145 = 4412989736284 :=
    certifiedMarkedConcat 1 99 2 143
      115333934323 4297655801961 4412989736284
      endpointMark1At99 totalAt101 (by decide)
  have totalAt97 : markedEndpointPart 1 97 147 = 4531645665705 :=
    certifiedMarkedConcat 1 97 2 145
      118655929421 4412989736284 4531645665705
      endpointMark1At97 totalAt99 (by decide)
  have totalAt95 : markedEndpointPart 1 95 149 = 4653803757068 :=
    certifiedMarkedConcat 1 95 2 147
      122158091363 4531645665705 4653803757068
      endpointMark1At95 totalAt97 (by decide)
  have totalAt93 : markedEndpointPart 1 93 151 = 4779632373427 :=
    certifiedMarkedConcat 1 93 2 149
      125828616359 4653803757068 4779632373427
      endpointMark1At93 totalAt95 (by decide)
  have totalAt91 : markedEndpointPart 1 91 153 = 4909291715724 :=
    certifiedMarkedConcat 1 91 2 151
      129659342297 4779632373427 4909291715724
      endpointMark1At91 totalAt93 (by decide)
  have totalAt89 : markedEndpointPart 1 89 155 = 5042975517684 :=
    certifiedMarkedConcat 1 89 2 153
      133683801960 4909291715724 5042975517684
      endpointMark1At89 totalAt91 (by decide)
  have totalAt87 : markedEndpointPart 1 87 157 = 5180929407858 :=
    certifiedMarkedConcat 1 87 2 155
      137953890174 5042975517684 5180929407858
      endpointMark1At87 totalAt89 (by decide)
  have totalAt85 : markedEndpointPart 1 85 159 = 5323313223486 :=
    certifiedMarkedConcat 1 85 2 157
      142383815628 5180929407858 5323313223486
      endpointMark1At85 totalAt87 (by decide)
  have totalAt83 : markedEndpointPart 1 83 161 = 5470395345475 :=
    certifiedMarkedConcat 1 83 2 159
      147082121989 5323313223486 5470395345475
      endpointMark1At83 totalAt85 (by decide)
  have totalAt81 : markedEndpointPart 1 81 163 = 5622484124114 :=
    certifiedMarkedConcat 1 81 2 161
      152088778639 5470395345475 5622484124114
      endpointMark1At81 totalAt83 (by decide)
  have totalAt79 : markedEndpointPart 1 79 165 = 5779881905104 :=
    certifiedMarkedConcat 1 79 2 163
      157397780990 5622484124114 5779881905104
      endpointMark1At79 totalAt81 (by decide)
  have totalAt77 : markedEndpointPart 1 77 167 = 5942868107125 :=
    certifiedMarkedConcat 1 77 2 165
      162986202021 5779881905104 5942868107125
      endpointMark1At77 totalAt79 (by decide)
  have totalAt75 : markedEndpointPart 1 75 169 = 6111761663278 :=
    certifiedMarkedConcat 1 75 2 167
      168893556153 5942868107125 6111761663278
      endpointMark1At75 totalAt77 (by decide)
  have totalAt73 : markedEndpointPart 1 73 171 = 6286892822270 :=
    certifiedMarkedConcat 1 73 2 169
      175131158992 6111761663278 6286892822270
      endpointMark1At73 totalAt75 (by decide)
  have totalAt71 : markedEndpointPart 1 71 173 = 6468613553878 :=
    certifiedMarkedConcat 1 71 2 171
      181720731608 6286892822270 6468613553878
      endpointMark1At71 totalAt73 (by decide)
  have totalAt69 : markedEndpointPart 1 69 175 = 6657303628571 :=
    certifiedMarkedConcat 1 69 2 173
      188690074693 6468613553878 6657303628571
      endpointMark1At69 totalAt71 (by decide)
  have totalAt67 : markedEndpointPart 1 67 177 = 6853375419282 :=
    certifiedMarkedConcat 1 67 2 175
      196071790711 6657303628571 6853375419282
      endpointMark1At67 totalAt69 (by decide)
  have totalAt65 : markedEndpointPart 1 65 179 = 7057278449372 :=
    certifiedMarkedConcat 1 65 2 177
      203903030090 6853375419282 7057278449372
      endpointMark1At65 totalAt67 (by decide)
  have totalAt63 : markedEndpointPart 1 63 181 = 7269504254341 :=
    certifiedMarkedConcat 1 63 2 179
      212225804969 7057278449372 7269504254341
      endpointMark1At63 totalAt65 (by decide)
  have totalAt61 : markedEndpointPart 1 61 183 = 7490591890564 :=
    certifiedMarkedConcat 1 61 2 181
      221087636223 7269504254341 7490591890564
      endpointMark1At61 totalAt63 (by decide)
  have totalAt59 : markedEndpointPart 1 59 185 = 7721134311753 :=
    certifiedMarkedConcat 1 59 2 183
      230542421189 7490591890564 7721134311753
      endpointMark1At59 totalAt61 (by decide)
  have totalAt57 : markedEndpointPart 1 57 187 = 7961785831010 :=
    certifiedMarkedConcat 1 57 2 185
      240651519257 7721134311753 7961785831010
      endpointMark1At57 totalAt59 (by decide)
  have totalAt55 : markedEndpointPart 1 55 189 = 8213270927675 :=
    certifiedMarkedConcat 1 55 2 187
      251485096665 7961785831010 8213270927675
      endpointMark1At55 totalAt57 (by decide)
  have totalAt53 : markedEndpointPart 1 53 191 = 8376331876773 :=
    certifiedMarkedConcat 1 53 2 189
      163060949098 8213270927675 8376331876773
      endpointMark1At53 totalAt55 (by decide)
  exact (markedEndpoint_whole 1).symm.trans totalAt53

private theorem endpointPairTotal1 : analyticPairWord 1 ⟨0, by decide⟩=241146685519 := by
  have totalAt684 : pairEndpointPart 1 ⟨0, by decide⟩ 684 12 = 687255250 :=
    endpointPair1At684
  have totalAt666 : pairEndpointPart 1 ⟨0, by decide⟩ 666 30 = 5573349715 :=
    (pairEndpoint_split 1 ⟨0, by decide⟩ 666 18 12).trans
      ((congrArg₂ (fun x y : ℤ => x+y) endpointPair1At666 totalAt684).trans (by decide))
  have totalAt648 : pairEndpointPart 1 ⟨0, by decide⟩ 648 48 = 8125677384 :=
    (pairEndpoint_split 1 ⟨0, by decide⟩ 648 18 30).trans
      ((congrArg₂ (fun x y : ℤ => x+y) endpointPair1At648 totalAt666).trans (by decide))
  have totalAt630 : pairEndpointPart 1 ⟨0, by decide⟩ 630 66 = 14008028035 :=
    (pairEndpoint_split 1 ⟨0, by decide⟩ 630 18 48).trans
      ((congrArg₂ (fun x y : ℤ => x+y) endpointPair1At630 totalAt648).trans (by decide))
  have totalAt612 : pairEndpointPart 1 ⟨0, by decide⟩ 612 84 = 16594410107 :=
    (pairEndpoint_split 1 ⟨0, by decide⟩ 612 18 66).trans
      ((congrArg₂ (fun x y : ℤ => x+y) endpointPair1At612 totalAt630).trans (by decide))
  have totalAt594 : pairEndpointPart 1 ⟨0, by decide⟩ 594 102 = 22371530475 :=
    (pairEndpoint_split 1 ⟨0, by decide⟩ 594 18 84).trans
      ((congrArg₂ (fun x y : ℤ => x+y) endpointPair1At594 totalAt612).trans (by decide))
  have totalAt576 : pairEndpointPart 1 ⟨0, by decide⟩ 576 120 = 26597035166 :=
    (pairEndpoint_split 1 ⟨0, by decide⟩ 576 18 102).trans
      ((congrArg₂ (fun x y : ℤ => x+y) endpointPair1At576 totalAt594).trans (by decide))
  have totalAt558 : pairEndpointPart 1 ⟨0, by decide⟩ 558 138 = 31380787547 :=
    (pairEndpoint_split 1 ⟨0, by decide⟩ 558 18 120).trans
      ((congrArg₂ (fun x y : ℤ => x+y) endpointPair1At558 totalAt576).trans (by decide))
  have totalAt540 : pairEndpointPart 1 ⟨0, by decide⟩ 540 156 = 38695977214 :=
    (pairEndpoint_split 1 ⟨0, by decide⟩ 540 18 138).trans
      ((congrArg₂ (fun x y : ℤ => x+y) endpointPair1At540 totalAt558).trans (by decide))
  have totalAt522 : pairEndpointPart 1 ⟨0, by decide⟩ 522 174 = 41476779971 :=
    (pairEndpoint_split 1 ⟨0, by decide⟩ 522 18 156).trans
      ((congrArg₂ (fun x y : ℤ => x+y) endpointPair1At522 totalAt540).trans (by decide))
  have totalAt504 : pairEndpointPart 1 ⟨0, by decide⟩ 504 192 = 49399158322 :=
    (pairEndpoint_split 1 ⟨0, by decide⟩ 504 18 174).trans
      ((congrArg₂ (fun x y : ℤ => x+y) endpointPair1At504 totalAt522).trans (by decide))
  have totalAt486 : pairEndpointPart 1 ⟨0, by decide⟩ 486 210 = 54497655894 :=
    (pairEndpoint_split 1 ⟨0, by decide⟩ 486 18 192).trans
      ((congrArg₂ (fun x y : ℤ => x+y) endpointPair1At486 totalAt504).trans (by decide))
  have totalAt468 : pairEndpointPart 1 ⟨0, by decide⟩ 468 228 = 59325514391 :=
    (pairEndpoint_split 1 ⟨0, by decide⟩ 468 18 210).trans
      ((congrArg₂ (fun x y : ℤ => x+y) endpointPair1At468 totalAt486).trans (by decide))
  have totalAt450 : pairEndpointPart 1 ⟨0, by decide⟩ 450 246 = 69541657068 :=
    (pairEndpoint_split 1 ⟨0, by decide⟩ 450 18 228).trans
      ((congrArg₂ (fun x y : ℤ => x+y) endpointPair1At450 totalAt468).trans (by decide))
  have totalAt432 : pairEndpointPart 1 ⟨0, by decide⟩ 432 264 = 72395969410 :=
    (pairEndpoint_split 1 ⟨0, by decide⟩ 432 18 246).trans
      ((congrArg₂ (fun x y : ℤ => x+y) endpointPair1At432 totalAt450).trans (by decide))
  have totalAt414 : pairEndpointPart 1 ⟨0, by decide⟩ 414 282 = 78531252166 :=
    (pairEndpoint_split 1 ⟨0, by decide⟩ 414 18 264).trans
      ((congrArg₂ (fun x y : ℤ => x+y) endpointPair1At414 totalAt432).trans (by decide))
  have totalAt396 : pairEndpointPart 1 ⟨0, by decide⟩ 396 300 = 89480866284 :=
    (pairEndpoint_split 1 ⟨0, by decide⟩ 396 18 282).trans
      ((congrArg₂ (fun x y : ℤ => x+y) endpointPair1At396 totalAt414).trans (by decide))
  have totalAt378 : pairEndpointPart 1 ⟨0, by decide⟩ 378 318 = 91768634394 :=
    (pairEndpoint_split 1 ⟨0, by decide⟩ 378 18 300).trans
      ((congrArg₂ (fun x y : ℤ => x+y) endpointPair1At378 totalAt396).trans (by decide))
  have totalAt360 : pairEndpointPart 1 ⟨0, by decide⟩ 360 336 = 98988600900 :=
    (pairEndpoint_split 1 ⟨0, by decide⟩ 360 18 318).trans
      ((congrArg₂ (fun x y : ℤ => x+y) endpointPair1At360 totalAt378).trans (by decide))
  have totalAt342 : pairEndpointPart 1 ⟨0, by decide⟩ 342 354 = 109472389907 :=
    (pairEndpoint_split 1 ⟨0, by decide⟩ 342 18 336).trans
      ((congrArg₂ (fun x y : ℤ => x+y) endpointPair1At342 totalAt360).trans (by decide))
  have totalAt324 : pairEndpointPart 1 ⟨0, by decide⟩ 324 372 = 112109917026 :=
    (pairEndpoint_split 1 ⟨0, by decide⟩ 324 18 354).trans
      ((congrArg₂ (fun x y : ℤ => x+y) endpointPair1At324 totalAt342).trans (by decide))
  have totalAt306 : pairEndpointPart 1 ⟨0, by decide⟩ 306 390 = 119860813721 :=
    (pairEndpoint_split 1 ⟨0, by decide⟩ 306 18 372).trans
      ((congrArg₂ (fun x y : ℤ => x+y) endpointPair1At306 totalAt324).trans (by decide))
  have totalAt288 : pairEndpointPart 1 ⟨0, by decide⟩ 288 408 = 130936613337 :=
    (pairEndpoint_split 1 ⟨0, by decide⟩ 288 18 390).trans
      ((congrArg₂ (fun x y : ℤ => x+y) endpointPair1At288 totalAt306).trans (by decide))
  have totalAt270 : pairEndpointPart 1 ⟨0, by decide⟩ 270 426 = 133802897272 :=
    (pairEndpoint_split 1 ⟨0, by decide⟩ 270 18 408).trans
      ((congrArg₂ (fun x y : ℤ => x+y) endpointPair1At270 totalAt288).trans (by decide))
  have totalAt252 : pairEndpointPart 1 ⟨0, by decide⟩ 252 444 = 141735528574 :=
    (pairEndpoint_split 1 ⟨0, by decide⟩ 252 18 426).trans
      ((congrArg₂ (fun x y : ℤ => x+y) endpointPair1At252 totalAt270).trans (by decide))
  have totalAt234 : pairEndpointPart 1 ⟨0, by decide⟩ 234 462 = 153956405148 :=
    (pairEndpoint_split 1 ⟨0, by decide⟩ 234 18 444).trans
      ((congrArg₂ (fun x y : ℤ => x+y) endpointPair1At234 totalAt252).trans (by decide))
  have totalAt216 : pairEndpointPart 1 ⟨0, by decide⟩ 216 480 = 156416442780 :=
    (pairEndpoint_split 1 ⟨0, by decide⟩ 216 18 462).trans
      ((congrArg₂ (fun x y : ℤ => x+y) endpointPair1At216 totalAt234).trans (by decide))
  have totalAt198 : pairEndpointPart 1 ⟨0, by decide⟩ 198 498 = 163953338305 :=
    (pairEndpoint_split 1 ⟨0, by decide⟩ 198 18 480).trans
      ((congrArg₂ (fun x y : ℤ => x+y) endpointPair1At198 totalAt216).trans (by decide))
  have totalAt180 : pairEndpointPart 1 ⟨0, by decide⟩ 180 516 = 177687400090 :=
    (pairEndpoint_split 1 ⟨0, by decide⟩ 180 18 498).trans
      ((congrArg₂ (fun x y : ℤ => x+y) endpointPair1At180 totalAt198).trans (by decide))
  have totalAt162 : pairEndpointPart 1 ⟨0, by decide⟩ 162 534 = 180567974710 :=
    (pairEndpoint_split 1 ⟨0, by decide⟩ 162 18 516).trans
      ((congrArg₂ (fun x y : ℤ => x+y) endpointPair1At162 totalAt180).trans (by decide))
  have totalAt144 : pairEndpointPart 1 ⟨0, by decide⟩ 144 552 = 187414585733 :=
    (pairEndpoint_split 1 ⟨0, by decide⟩ 144 18 534).trans
      ((congrArg₂ (fun x y : ℤ => x+y) endpointPair1At144 totalAt162).trans (by decide))
  have totalAt126 : pairEndpointPart 1 ⟨0, by decide⟩ 126 570 = 200333970316 :=
    (pairEndpoint_split 1 ⟨0, by decide⟩ 126 18 552).trans
      ((congrArg₂ (fun x y : ℤ => x+y) endpointPair1At126 totalAt144).trans (by decide))
  have totalAt108 : pairEndpointPart 1 ⟨0, by decide⟩ 108 588 = 206097715811 :=
    (pairEndpoint_split 1 ⟨0, by decide⟩ 108 18 570).trans
      ((congrArg₂ (fun x y : ℤ => x+y) endpointPair1At108 totalAt126).trans (by decide))
  have totalAt90 : pairEndpointPart 1 ⟨0, by decide⟩ 90 606 = 211674849247 :=
    (pairEndpoint_split 1 ⟨0, by decide⟩ 90 18 588).trans
      ((congrArg₂ (fun x y : ℤ => x+y) endpointPair1At90 totalAt108).trans (by decide))
  have totalAt72 : pairEndpointPart 1 ⟨0, by decide⟩ 72 624 = 223046049270 :=
    (pairEndpoint_split 1 ⟨0, by decide⟩ 72 18 606).trans
      ((congrArg₂ (fun x y : ℤ => x+y) endpointPair1At72 totalAt90).trans (by decide))
  have totalAt54 : pairEndpointPart 1 ⟨0, by decide⟩ 54 642 = 233452370604 :=
    (pairEndpoint_split 1 ⟨0, by decide⟩ 54 18 624).trans
      ((congrArg₂ (fun x y : ℤ => x+y) endpointPair1At54 totalAt72).trans (by decide))
  have totalAt36 : pairEndpointPart 1 ⟨0, by decide⟩ 36 660 = 234518080877 :=
    (pairEndpoint_split 1 ⟨0, by decide⟩ 36 18 642).trans
      ((congrArg₂ (fun x y : ℤ => x+y) endpointPair1At36 totalAt54).trans (by decide))
  have totalAt18 : pairEndpointPart 1 ⟨0, by decide⟩ 18 678 = 236963969699 :=
    (pairEndpoint_split 1 ⟨0, by decide⟩ 18 18 660).trans
      ((congrArg₂ (fun x y : ℤ => x+y) endpointPair1At18 totalAt36).trans (by decide))
  have totalAt0 : pairEndpointPart 1 ⟨0, by decide⟩ 0 696 = 241146685519 :=
    (pairEndpoint_split 1 ⟨0, by decide⟩ 0 18 678).trans
      ((congrArg₂ (fun x y : ℤ => x+y) endpointPair1At0 totalAt18).trans (by decide))
  exact (pairEndpoint_whole 1 ⟨0, by decide⟩).symm.trans totalAt0

private theorem checkedCost1 : signedEndpointCost 1 ⟨0, by decide⟩=8859216673275606 := by
  change (1089:ℤ)*((analyticMarkedFor packedPower 1:ℤ)-analyticPairWord 1 ⟨0, by decide⟩)=8859216673275606
  exact (congrArg₂ (fun mark : ℕ => fun refund : ℤ => (1089:ℤ)*((mark:ℤ)-refund))
    endpointMarkTotal1 endpointPairTotal1).trans (by decide)

private theorem endpointMarkTotal7 : analyticMarkedFor packedPower 7=8378738048762 := by
  have totalAt241 : markedEndpointPart 7 241 3 = 46807322234 :=
    endpointMark7At241
  have totalAt237 : markedEndpointPart 7 237 7 = 109203862709 :=
    certifiedMarkedConcat 7 237 4 3
      62396540475 46807322234 109203862709
      endpointMark7At237 totalAt241 (by decide)
  have totalAt233 : markedEndpointPart 7 233 11 = 171742364535 :=
    certifiedMarkedConcat 7 233 4 7
      62538501826 109203862709 171742364535
      endpointMark7At233 totalAt237 (by decide)
  have totalAt231 : markedEndpointPart 7 231 13 = 203082786831 :=
    certifiedMarkedConcat 7 231 2 11
      31340422296 171742364535 203082786831
      endpointMark7At231 totalAt233 (by decide)
  have totalAt229 : markedEndpointPart 7 229 15 = 234521764893 :=
    certifiedMarkedConcat 7 229 2 13
      31438978062 203082786831 234521764893
      endpointMark7At229 totalAt231 (by decide)
  have totalAt227 : markedEndpointPart 7 227 17 = 266065007050 :=
    certifiedMarkedConcat 7 227 2 15
      31543242157 234521764893 266065007050
      endpointMark7At227 totalAt229 (by decide)
  have totalAt225 : markedEndpointPart 7 225 19 = 297742277561 :=
    certifiedMarkedConcat 7 225 2 17
      31677270511 266065007050 297742277561
      endpointMark7At225 totalAt227 (by decide)
  have totalAt223 : markedEndpointPart 7 223 21 = 329575328605 :=
    certifiedMarkedConcat 7 223 2 19
      31833051044 297742277561 329575328605
      endpointMark7At223 totalAt225 (by decide)
  have totalAt221 : markedEndpointPart 7 221 23 = 361680120998 :=
    certifiedMarkedConcat 7 221 2 21
      32104792393 329575328605 361680120998
      endpointMark7At221 totalAt223 (by decide)
  have totalAt219 : markedEndpointPart 7 219 25 = 394356762738 :=
    certifiedMarkedConcat 7 219 2 23
      32676641740 361680120998 394356762738
      endpointMark7At219 totalAt221 (by decide)
  have totalAt217 : markedEndpointPart 7 217 27 = 427912083282 :=
    certifiedMarkedConcat 7 217 2 25
      33555320544 394356762738 427912083282
      endpointMark7At217 totalAt219 (by decide)
  have totalAt215 : markedEndpointPart 7 215 29 = 462500847761 :=
    certifiedMarkedConcat 7 215 2 27
      34588764479 427912083282 462500847761
      endpointMark7At215 totalAt217 (by decide)
  have totalAt213 : markedEndpointPart 7 213 31 = 498203496837 :=
    certifiedMarkedConcat 7 213 2 29
      35702649076 462500847761 498203496837
      endpointMark7At213 totalAt215 (by decide)
  have totalAt211 : markedEndpointPart 7 211 33 = 535060645455 :=
    certifiedMarkedConcat 7 211 2 31
      36857148618 498203496837 535060645455
      endpointMark7At211 totalAt213 (by decide)
  have totalAt209 : markedEndpointPart 7 209 35 = 573084306387 :=
    certifiedMarkedConcat 7 209 2 33
      38023660932 535060645455 573084306387
      endpointMark7At209 totalAt211 (by decide)
  have totalAt207 : markedEndpointPart 7 207 37 = 612260130103 :=
    certifiedMarkedConcat 7 207 2 35
      39175823716 573084306387 612260130103
      endpointMark7At207 totalAt209 (by decide)
  have totalAt205 : markedEndpointPart 7 205 39 = 652506475359 :=
    certifiedMarkedConcat 7 205 2 37
      40246345256 612260130103 652506475359
      endpointMark7At205 totalAt207 (by decide)
  have totalAt203 : markedEndpointPart 7 203 41 = 693706834457 :=
    certifiedMarkedConcat 7 203 2 39
      41200359098 652506475359 693706834457
      endpointMark7At203 totalAt205 (by decide)
  have totalAt201 : markedEndpointPart 7 201 43 = 735877466885 :=
    certifiedMarkedConcat 7 201 2 41
      42170632428 693706834457 735877466885
      endpointMark7At201 totalAt203 (by decide)
  have totalAt199 : markedEndpointPart 7 199 45 = 778902261449 :=
    certifiedMarkedConcat 7 199 2 43
      43024794564 735877466885 778902261449
      endpointMark7At199 totalAt201 (by decide)
  have totalAt197 : markedEndpointPart 7 197 47 = 822837146971 :=
    certifiedMarkedConcat 7 197 2 45
      43934885522 778902261449 822837146971
      endpointMark7At197 totalAt199 (by decide)
  have totalAt195 : markedEndpointPart 7 195 49 = 867775235101 :=
    certifiedMarkedConcat 7 195 2 47
      44938088130 822837146971 867775235101
      endpointMark7At195 totalAt197 (by decide)
  have totalAt193 : markedEndpointPart 7 193 51 = 913752239796 :=
    certifiedMarkedConcat 7 193 2 49
      45977004695 867775235101 913752239796
      endpointMark7At193 totalAt195 (by decide)
  have totalAt191 : markedEndpointPart 7 191 53 = 960771497852 :=
    certifiedMarkedConcat 7 191 2 51
      47019258056 913752239796 960771497852
      endpointMark7At191 totalAt193 (by decide)
  have totalAt189 : markedEndpointPart 7 189 55 = 1008664821604 :=
    certifiedMarkedConcat 7 189 2 53
      47893323752 960771497852 1008664821604
      endpointMark7At189 totalAt191 (by decide)
  have totalAt187 : markedEndpointPart 7 187 57 = 1057548374681 :=
    certifiedMarkedConcat 7 187 2 55
      48883553077 1008664821604 1057548374681
      endpointMark7At187 totalAt189 (by decide)
  have totalAt185 : markedEndpointPart 7 185 59 = 1107328344953 :=
    certifiedMarkedConcat 7 185 2 57
      49779970272 1057548374681 1107328344953
      endpointMark7At185 totalAt187 (by decide)
  have totalAt183 : markedEndpointPart 7 183 61 = 1158142181587 :=
    certifiedMarkedConcat 7 183 2 59
      50813836634 1107328344953 1158142181587
      endpointMark7At183 totalAt185 (by decide)
  have totalAt181 : markedEndpointPart 7 181 63 = 1209982849753 :=
    certifiedMarkedConcat 7 181 2 61
      51840668166 1158142181587 1209982849753
      endpointMark7At181 totalAt183 (by decide)
  have totalAt179 : markedEndpointPart 7 179 65 = 1262758272210 :=
    certifiedMarkedConcat 7 179 2 63
      52775422457 1209982849753 1262758272210
      endpointMark7At179 totalAt181 (by decide)
  have totalAt177 : markedEndpointPart 7 177 67 = 1316705241301 :=
    certifiedMarkedConcat 7 177 2 65
      53946969091 1262758272210 1316705241301
      endpointMark7At177 totalAt179 (by decide)
  have totalAt175 : markedEndpointPart 7 175 69 = 1371600528362 :=
    certifiedMarkedConcat 7 175 2 67
      54895287061 1316705241301 1371600528362
      endpointMark7At175 totalAt177 (by decide)
  have totalAt173 : markedEndpointPart 7 173 71 = 1427585362028 :=
    certifiedMarkedConcat 7 173 2 69
      55984833666 1371600528362 1427585362028
      endpointMark7At173 totalAt175 (by decide)
  have totalAt171 : markedEndpointPart 7 171 73 = 1484657130197 :=
    certifiedMarkedConcat 7 171 2 71
      57071768169 1427585362028 1484657130197
      endpointMark7At171 totalAt173 (by decide)
  have totalAt169 : markedEndpointPart 7 169 75 = 1542727084072 :=
    certifiedMarkedConcat 7 169 2 73
      58069953875 1484657130197 1542727084072
      endpointMark7At169 totalAt171 (by decide)
  have totalAt167 : markedEndpointPart 7 167 77 = 1602038435478 :=
    certifiedMarkedConcat 7 167 2 75
      59311351406 1542727084072 1602038435478
      endpointMark7At167 totalAt169 (by decide)
  have totalAt165 : markedEndpointPart 7 165 79 = 1662369715591 :=
    certifiedMarkedConcat 7 165 2 77
      60331280113 1602038435478 1662369715591
      endpointMark7At165 totalAt167 (by decide)
  have totalAt163 : markedEndpointPart 7 163 81 = 1723991525246 :=
    certifiedMarkedConcat 7 163 2 79
      61621809655 1662369715591 1723991525246
      endpointMark7At163 totalAt165 (by decide)
  have totalAt161 : markedEndpointPart 7 161 83 = 1786659554903 :=
    certifiedMarkedConcat 7 161 2 81
      62668029657 1723991525246 1786659554903
      endpointMark7At161 totalAt163 (by decide)
  have totalAt159 : markedEndpointPart 7 159 85 = 1850670571045 :=
    certifiedMarkedConcat 7 159 2 83
      64011016142 1786659554903 1850670571045
      endpointMark7At159 totalAt161 (by decide)
  have totalAt157 : markedEndpointPart 7 157 87 = 1915758315862 :=
    certifiedMarkedConcat 7 157 2 85
      65087744817 1850670571045 1915758315862
      endpointMark7At157 totalAt159 (by decide)
  have totalAt155 : markedEndpointPart 7 155 89 = 1981963625539 :=
    certifiedMarkedConcat 7 155 2 87
      66205309677 1915758315862 1981963625539
      endpointMark7At155 totalAt157 (by decide)
  have totalAt153 : markedEndpointPart 7 153 91 = 2049563161291 :=
    certifiedMarkedConcat 7 153 2 89
      67599535752 1981963625539 2049563161291
      endpointMark7At153 totalAt155 (by decide)
  have totalAt151 : markedEndpointPart 7 151 93 = 2118316501423 :=
    certifiedMarkedConcat 7 151 2 91
      68753340132 2049563161291 2118316501423
      endpointMark7At151 totalAt153 (by decide)
  have totalAt149 : markedEndpointPart 7 149 95 = 2188392484545 :=
    certifiedMarkedConcat 7 149 2 93
      70075983122 2118316501423 2188392484545
      endpointMark7At149 totalAt151 (by decide)
  have totalAt147 : markedEndpointPart 7 147 97 = 2259800464331 :=
    certifiedMarkedConcat 7 147 2 95
      71407979786 2188392484545 2259800464331
      endpointMark7At147 totalAt149 (by decide)
  have totalAt145 : markedEndpointPart 7 145 99 = 2332382427970 :=
    certifiedMarkedConcat 7 145 2 97
      72581963639 2259800464331 2332382427970
      endpointMark7At145 totalAt147 (by decide)
  have totalAt143 : markedEndpointPart 7 143 101 = 2406240179945 :=
    certifiedMarkedConcat 7 143 2 99
      73857751975 2332382427970 2406240179945
      endpointMark7At143 totalAt145 (by decide)
  have totalAt141 : markedEndpointPart 7 141 103 = 2481055742049 :=
    certifiedMarkedConcat 7 141 2 101
      74815562104 2406240179945 2481055742049
      endpointMark7At141 totalAt143 (by decide)
  have totalAt139 : markedEndpointPart 7 139 105 = 2557050581566 :=
    certifiedMarkedConcat 7 139 2 103
      75994839517 2481055742049 2557050581566
      endpointMark7At139 totalAt141 (by decide)
  have totalAt137 : markedEndpointPart 7 137 107 = 2633870757724 :=
    certifiedMarkedConcat 7 137 2 105
      76820176158 2557050581566 2633870757724
      endpointMark7At137 totalAt139 (by decide)
  have totalAt135 : markedEndpointPart 7 135 109 = 2711930612706 :=
    certifiedMarkedConcat 7 135 2 107
      78059854982 2633870757724 2711930612706
      endpointMark7At135 totalAt137 (by decide)
  have totalAt133 : markedEndpointPart 7 133 111 = 2790894166024 :=
    certifiedMarkedConcat 7 133 2 109
      78963553318 2711930612706 2790894166024
      endpointMark7At133 totalAt135 (by decide)
  have totalAt131 : markedEndpointPart 7 131 113 = 2871226136207 :=
    certifiedMarkedConcat 7 131 2 111
      80331970183 2790894166024 2871226136207
      endpointMark7At131 totalAt133 (by decide)
  have totalAt129 : markedEndpointPart 7 129 115 = 2952701329039 :=
    certifiedMarkedConcat 7 129 2 113
      81475192832 2871226136207 2952701329039
      endpointMark7At129 totalAt131 (by decide)
  have totalAt127 : markedEndpointPart 7 127 117 = 3035747977207 :=
    certifiedMarkedConcat 7 127 2 115
      83046648168 2952701329039 3035747977207
      endpointMark7At127 totalAt129 (by decide)
  have totalAt125 : markedEndpointPart 7 125 119 = 3120328432741 :=
    certifiedMarkedConcat 7 125 2 117
      84580455534 3035747977207 3120328432741
      endpointMark7At125 totalAt127 (by decide)
  have totalAt123 : markedEndpointPart 7 123 121 = 3206544559569 :=
    certifiedMarkedConcat 7 123 2 119
      86216126828 3120328432741 3206544559569
      endpointMark7At123 totalAt125 (by decide)
  have totalAt121 : markedEndpointPart 7 121 123 = 3294640909655 :=
    certifiedMarkedConcat 7 121 2 121
      88096350086 3206544559569 3294640909655
      endpointMark7At121 totalAt123 (by decide)
  have totalAt119 : markedEndpointPart 7 119 125 = 3384481117935 :=
    certifiedMarkedConcat 7 119 2 123
      89840208280 3294640909655 3384481117935
      endpointMark7At119 totalAt121 (by decide)
  have totalAt117 : markedEndpointPart 7 117 127 = 3476413852711 :=
    certifiedMarkedConcat 7 117 2 125
      91932734776 3384481117935 3476413852711
      endpointMark7At117 totalAt119 (by decide)
  have totalAt115 : markedEndpointPart 7 115 129 = 3570341090041 :=
    certifiedMarkedConcat 7 115 2 127
      93927237330 3476413852711 3570341090041
      endpointMark7At115 totalAt117 (by decide)
  have totalAt113 : markedEndpointPart 7 113 131 = 3666582850573 :=
    certifiedMarkedConcat 7 113 2 129
      96241760532 3570341090041 3666582850573
      endpointMark7At113 totalAt115 (by decide)
  have totalAt111 : markedEndpointPart 7 111 133 = 3765166006946 :=
    certifiedMarkedConcat 7 111 2 131
      98583156373 3666582850573 3765166006946
      endpointMark7At111 totalAt113 (by decide)
  have totalAt109 : markedEndpointPart 7 109 135 = 3866209657187 :=
    certifiedMarkedConcat 7 109 2 133
      101043650241 3765166006946 3866209657187
      endpointMark7At109 totalAt111 (by decide)
  have totalAt107 : markedEndpointPart 7 107 137 = 3969928571307 :=
    certifiedMarkedConcat 7 107 2 135
      103718914120 3866209657187 3969928571307
      endpointMark7At107 totalAt109 (by decide)
  have totalAt105 : markedEndpointPart 7 105 139 = 4076295680504 :=
    certifiedMarkedConcat 7 105 2 137
      106367109197 3969928571307 4076295680504
      endpointMark7At105 totalAt107 (by decide)
  have totalAt103 : markedEndpointPart 7 103 141 = 4185601243492 :=
    certifiedMarkedConcat 7 103 2 139
      109305562988 4076295680504 4185601243492
      endpointMark7At103 totalAt105 (by decide)
  have totalAt101 : markedEndpointPart 7 101 143 = 4297918572165 :=
    certifiedMarkedConcat 7 101 2 141
      112317328673 4185601243492 4297918572165
      endpointMark7At101 totalAt103 (by decide)
  have totalAt99 : markedEndpointPart 7 99 145 = 4413394228579 :=
    certifiedMarkedConcat 7 99 2 143
      115475656414 4297918572165 4413394228579
      endpointMark7At99 totalAt101 (by decide)
  have totalAt97 : markedEndpointPart 7 97 147 = 4532192078603 :=
    certifiedMarkedConcat 7 97 2 145
      118797850024 4413394228579 4532192078603
      endpointMark7At97 totalAt99 (by decide)
  have totalAt95 : markedEndpointPart 7 95 149 = 4654464203677 :=
    certifiedMarkedConcat 7 95 2 147
      122272125074 4532192078603 4654464203677
      endpointMark7At95 totalAt97 (by decide)
  have totalAt93 : markedEndpointPart 7 93 151 = 4780405419494 :=
    certifiedMarkedConcat 7 93 2 149
      125941215817 4654464203677 4780405419494
      endpointMark7At93 totalAt95 (by decide)
  have totalAt91 : markedEndpointPart 7 91 153 = 4910144322131 :=
    certifiedMarkedConcat 7 91 2 151
      129738902637 4780405419494 4910144322131
      endpointMark7At91 totalAt93 (by decide)
  have totalAt89 : markedEndpointPart 7 89 155 = 5043916927034 :=
    certifiedMarkedConcat 7 89 2 153
      133772604903 4910144322131 5043916927034
      endpointMark7At89 totalAt91 (by decide)
  have totalAt87 : markedEndpointPart 7 87 157 = 5181921878493 :=
    certifiedMarkedConcat 7 87 2 155
      138004951459 5043916927034 5181921878493
      endpointMark7At87 totalAt89 (by decide)
  have totalAt85 : markedEndpointPart 7 85 159 = 5324372417763 :=
    certifiedMarkedConcat 7 85 2 157
      142450539270 5181921878493 5324372417763
      endpointMark7At85 totalAt87 (by decide)
  have totalAt83 : markedEndpointPart 7 83 161 = 5471539698452 :=
    certifiedMarkedConcat 7 83 2 159
      147167280689 5324372417763 5471539698452
      endpointMark7At83 totalAt85 (by decide)
  have totalAt81 : markedEndpointPart 7 81 163 = 5623707724961 :=
    certifiedMarkedConcat 7 81 2 161
      152168026509 5471539698452 5623707724961
      endpointMark7At81 totalAt83 (by decide)
  have totalAt79 : markedEndpointPart 7 79 165 = 5781178882402 :=
    certifiedMarkedConcat 7 79 2 163
      157471157441 5623707724961 5781178882402
      endpointMark7At79 totalAt81 (by decide)
  have totalAt77 : markedEndpointPart 7 77 167 = 5944249572168 :=
    certifiedMarkedConcat 7 77 2 165
      163070689766 5781178882402 5944249572168
      endpointMark7At77 totalAt79 (by decide)
  have totalAt75 : markedEndpointPart 7 75 169 = 6113231731276 :=
    certifiedMarkedConcat 7 75 2 167
      168982159108 5944249572168 6113231731276
      endpointMark7At75 totalAt77 (by decide)
  have totalAt73 : markedEndpointPart 7 73 171 = 6288452833498 :=
    certifiedMarkedConcat 7 73 2 169
      175221102222 6113231731276 6288452833498
      endpointMark7At73 totalAt75 (by decide)
  have totalAt71 : markedEndpointPart 7 71 173 = 6470263759250 :=
    certifiedMarkedConcat 7 71 2 171
      181810925752 6288452833498 6470263759250
      endpointMark7At71 totalAt73 (by decide)
  have totalAt69 : markedEndpointPart 7 69 175 = 6659043863337 :=
    certifiedMarkedConcat 7 69 2 173
      188780104087 6470263759250 6659043863337
      endpointMark7At69 totalAt71 (by decide)
  have totalAt67 : markedEndpointPart 7 67 177 = 6855205356383 :=
    certifiedMarkedConcat 7 67 2 175
      196161493046 6659043863337 6855205356383
      endpointMark7At67 totalAt69 (by decide)
  have totalAt65 : markedEndpointPart 7 65 179 = 7059197688451 :=
    certifiedMarkedConcat 7 65 2 177
      203992332068 6855205356383 7059197688451
      endpointMark7At65 totalAt67 (by decide)
  have totalAt63 : markedEndpointPart 7 63 181 = 7271512352465 :=
    certifiedMarkedConcat 7 63 2 179
      212314664014 7059197688451 7271512352465
      endpointMark7At63 totalAt65 (by decide)
  have totalAt61 : markedEndpointPart 7 61 183 = 7492688371048 :=
    certifiedMarkedConcat 7 61 2 181
      221176018583 7271512352465 7492688371048
      endpointMark7At61 totalAt63 (by decide)
  have totalAt59 : markedEndpointPart 7 59 185 = 7723318665741 :=
    certifiedMarkedConcat 7 59 2 183
      230630294693 7492688371048 7723318665741
      endpointMark7At59 totalAt61 (by decide)
  have totalAt57 : markedEndpointPart 7 57 187 = 7964057515713 :=
    certifiedMarkedConcat 7 57 2 185
      240738849972 7723318665741 7964057515713
      endpointMark7At57 totalAt59 (by decide)
  have totalAt55 : markedEndpointPart 7 55 189 = 8215629362485 :=
    certifiedMarkedConcat 7 55 2 187
      251571846772 7964057515713 8215629362485
      endpointMark7At55 totalAt57 (by decide)
  have totalAt53 : markedEndpointPart 7 53 191 = 8378738048762 :=
    certifiedMarkedConcat 7 53 2 189
      163108686277 8215629362485 8378738048762
      endpointMark7At53 totalAt55 (by decide)
  exact (markedEndpoint_whole 7).symm.trans totalAt53

private theorem endpointPairTotal7 : analyticPairWord 1 ⟨3, by decide⟩=246981826273 := by
  have totalAt684 : pairEndpointPart 1 ⟨3, by decide⟩ 684 12 = 828924871 :=
    endpointPair7At684
  have totalAt666 : pairEndpointPart 1 ⟨3, by decide⟩ 666 30 = 5885108029 :=
    (pairEndpoint_split 1 ⟨3, by decide⟩ 666 18 12).trans
      ((congrArg₂ (fun x y : ℤ => x+y) endpointPair7At666 totalAt684).trans (by decide))
  have totalAt648 : pairEndpointPart 1 ⟨3, by decide⟩ 648 48 = 8597482723 :=
    (pairEndpoint_split 1 ⟨3, by decide⟩ 648 18 30).trans
      ((congrArg₂ (fun x y : ℤ => x+y) endpointPair7At648 totalAt666).trans (by decide))
  have totalAt630 : pairEndpointPart 1 ⟨3, by decide⟩ 630 66 = 14634231449 :=
    (pairEndpoint_split 1 ⟨3, by decide⟩ 630 18 48).trans
      ((congrArg₂ (fun x y : ℤ => x+y) endpointPair7At630 totalAt648).trans (by decide))
  have totalAt612 : pairEndpointPart 1 ⟨3, by decide⟩ 612 84 = 17409490271 :=
    (pairEndpoint_split 1 ⟨3, by decide⟩ 612 18 66).trans
      ((congrArg₂ (fun x y : ℤ => x+y) endpointPair7At612 totalAt630).trans (by decide))
  have totalAt594 : pairEndpointPart 1 ⟨3, by decide⟩ 594 102 = 23354952898 :=
    (pairEndpoint_split 1 ⟨3, by decide⟩ 594 18 84).trans
      ((congrArg₂ (fun x y : ℤ => x+y) endpointPair7At594 totalAt612).trans (by decide))
  have totalAt576 : pairEndpointPart 1 ⟨3, by decide⟩ 576 120 = 27703551402 :=
    (pairEndpoint_split 1 ⟨3, by decide⟩ 576 18 102).trans
      ((congrArg₂ (fun x y : ℤ => x+y) endpointPair7At576 totalAt594).trans (by decide))
  have totalAt558 : pairEndpointPart 1 ⟨3, by decide⟩ 558 138 = 32679636079 :=
    (pairEndpoint_split 1 ⟨3, by decide⟩ 558 18 120).trans
      ((congrArg₂ (fun x y : ℤ => x+y) endpointPair7At558 totalAt576).trans (by decide))
  have totalAt540 : pairEndpointPart 1 ⟨3, by decide⟩ 540 156 = 40090780302 :=
    (pairEndpoint_split 1 ⟨3, by decide⟩ 540 18 138).trans
      ((congrArg₂ (fun x y : ℤ => x+y) endpointPair7At540 totalAt558).trans (by decide))
  have totalAt522 : pairEndpointPart 1 ⟨3, by decide⟩ 522 174 = 43100085125 :=
    (pairEndpoint_split 1 ⟨3, by decide⟩ 522 18 156).trans
      ((congrArg₂ (fun x y : ℤ => x+y) endpointPair7At522 totalAt540).trans (by decide))
  have totalAt504 : pairEndpointPart 1 ⟨3, by decide⟩ 504 192 = 51147362625 :=
    (pairEndpoint_split 1 ⟨3, by decide⟩ 504 18 174).trans
      ((congrArg₂ (fun x y : ℤ => x+y) endpointPair7At504 totalAt522).trans (by decide))
  have totalAt486 : pairEndpointPart 1 ⟨3, by decide⟩ 486 210 = 56368419956 :=
    (pairEndpoint_split 1 ⟨3, by decide⟩ 486 18 192).trans
      ((congrArg₂ (fun x y : ℤ => x+y) endpointPair7At486 totalAt504).trans (by decide))
  have totalAt468 : pairEndpointPart 1 ⟨3, by decide⟩ 468 228 = 61387163486 :=
    (pairEndpoint_split 1 ⟨3, by decide⟩ 468 18 210).trans
      ((congrArg₂ (fun x y : ℤ => x+y) endpointPair7At468 totalAt486).trans (by decide))
  have totalAt450 : pairEndpointPart 1 ⟨3, by decide⟩ 450 246 = 71703067864 :=
    (pairEndpoint_split 1 ⟨3, by decide⟩ 450 18 228).trans
      ((congrArg₂ (fun x y : ℤ => x+y) endpointPair7At450 totalAt468).trans (by decide))
  have totalAt432 : pairEndpointPart 1 ⟨3, by decide⟩ 432 264 = 74762759703 :=
    (pairEndpoint_split 1 ⟨3, by decide⟩ 432 18 246).trans
      ((congrArg₂ (fun x y : ℤ => x+y) endpointPair7At432 totalAt450).trans (by decide))
  have totalAt414 : pairEndpointPart 1 ⟨3, by decide⟩ 414 282 = 81081554818 :=
    (pairEndpoint_split 1 ⟨3, by decide⟩ 414 18 264).trans
      ((congrArg₂ (fun x y : ℤ => x+y) endpointPair7At414 totalAt432).trans (by decide))
  have totalAt396 : pairEndpointPart 1 ⟨3, by decide⟩ 396 300 = 92106149884 :=
    (pairEndpoint_split 1 ⟨3, by decide⟩ 396 18 282).trans
      ((congrArg₂ (fun x y : ℤ => x+y) endpointPair7At396 totalAt414).trans (by decide))
  have totalAt378 : pairEndpointPart 1 ⟨3, by decide⟩ 378 318 = 94579804354 :=
    (pairEndpoint_split 1 ⟨3, by decide⟩ 378 18 300).trans
      ((congrArg₂ (fun x y : ℤ => x+y) endpointPair7At378 totalAt396).trans (by decide))
  have totalAt360 : pairEndpointPart 1 ⟨3, by decide⟩ 360 336 = 101992755548 :=
    (pairEndpoint_split 1 ⟨3, by decide⟩ 360 18 318).trans
      ((congrArg₂ (fun x y : ℤ => x+y) endpointPair7At360 totalAt378).trans (by decide))
  have totalAt342 : pairEndpointPart 1 ⟨3, by decide⟩ 342 354 = 112564101682 :=
    (pairEndpoint_split 1 ⟨3, by decide⟩ 342 18 336).trans
      ((congrArg₂ (fun x y : ℤ => x+y) endpointPair7At342 totalAt360).trans (by decide))
  have totalAt324 : pairEndpointPart 1 ⟨3, by decide⟩ 324 372 = 115443718714 :=
    (pairEndpoint_split 1 ⟨3, by decide⟩ 324 18 354).trans
      ((congrArg₂ (fun x y : ℤ => x+y) endpointPair7At324 totalAt342).trans (by decide))
  have totalAt306 : pairEndpointPart 1 ⟨3, by decide⟩ 306 390 = 123354519671 :=
    (pairEndpoint_split 1 ⟨3, by decide⟩ 306 18 372).trans
      ((congrArg₂ (fun x y : ℤ => x+y) endpointPair7At306 totalAt324).trans (by decide))
  have totalAt288 : pairEndpointPart 1 ⟨3, by decide⟩ 288 408 = 134518399146 :=
    (pairEndpoint_split 1 ⟨3, by decide⟩ 288 18 390).trans
      ((congrArg₂ (fun x y : ℤ => x+y) endpointPair7At288 totalAt306).trans (by decide))
  have totalAt270 : pairEndpointPart 1 ⟨3, by decide⟩ 270 426 = 137571416258 :=
    (pairEndpoint_split 1 ⟨3, by decide⟩ 270 18 408).trans
      ((congrArg₂ (fun x y : ℤ => x+y) endpointPair7At270 totalAt288).trans (by decide))
  have totalAt252 : pairEndpointPart 1 ⟨3, by decide⟩ 252 444 = 145696601638 :=
    (pairEndpoint_split 1 ⟨3, by decide⟩ 252 18 426).trans
      ((congrArg₂ (fun x y : ℤ => x+y) endpointPair7At252 totalAt270).trans (by decide))
  have totalAt234 : pairEndpointPart 1 ⟨3, by decide⟩ 234 462 = 158011662111 :=
    (pairEndpoint_split 1 ⟨3, by decide⟩ 234 18 444).trans
      ((congrArg₂ (fun x y : ℤ => x+y) endpointPair7At234 totalAt252).trans (by decide))
  have totalAt216 : pairEndpointPart 1 ⟨3, by decide⟩ 216 480 = 160718769963 :=
    (pairEndpoint_split 1 ⟨3, by decide⟩ 216 18 462).trans
      ((congrArg₂ (fun x y : ℤ => x+y) endpointPair7At216 totalAt234).trans (by decide))
  have totalAt198 : pairEndpointPart 1 ⟨3, by decide⟩ 198 498 = 168431008049 :=
    (pairEndpoint_split 1 ⟨3, by decide⟩ 198 18 480).trans
      ((congrArg₂ (fun x y : ℤ => x+y) endpointPair7At198 totalAt216).trans (by decide))
  have totalAt180 : pairEndpointPart 1 ⟨3, by decide⟩ 180 516 = 182260617178 :=
    (pairEndpoint_split 1 ⟨3, by decide⟩ 180 18 498).trans
      ((congrArg₂ (fun x y : ℤ => x+y) endpointPair7At180 totalAt198).trans (by decide))
  have totalAt162 : pairEndpointPart 1 ⟨3, by decide⟩ 162 534 = 185319267519 :=
    (pairEndpoint_split 1 ⟨3, by decide⟩ 162 18 516).trans
      ((congrArg₂ (fun x y : ℤ => x+y) endpointPair7At162 totalAt180).trans (by decide))
  have totalAt144 : pairEndpointPart 1 ⟨3, by decide⟩ 144 552 = 192356805891 :=
    (pairEndpoint_split 1 ⟨3, by decide⟩ 144 18 534).trans
      ((congrArg₂ (fun x y : ℤ => x+y) endpointPair7At144 totalAt162).trans (by decide))
  have totalAt126 : pairEndpointPart 1 ⟨3, by decide⟩ 126 570 = 205433478650 :=
    (pairEndpoint_split 1 ⟨3, by decide⟩ 126 18 552).trans
      ((congrArg₂ (fun x y : ℤ => x+y) endpointPair7At126 totalAt144).trans (by decide))
  have totalAt108 : pairEndpointPart 1 ⟨3, by decide⟩ 108 588 = 211378305339 :=
    (pairEndpoint_split 1 ⟨3, by decide⟩ 108 18 570).trans
      ((congrArg₂ (fun x y : ℤ => x+y) endpointPair7At108 totalAt126).trans (by decide))
  have totalAt90 : pairEndpointPart 1 ⟨3, by decide⟩ 90 606 = 217176278667 :=
    (pairEndpoint_split 1 ⟨3, by decide⟩ 90 18 588).trans
      ((congrArg₂ (fun x y : ℤ => x+y) endpointPair7At90 totalAt108).trans (by decide))
  have totalAt72 : pairEndpointPart 1 ⟨3, by decide⟩ 72 624 = 228693822328 :=
    (pairEndpoint_split 1 ⟨3, by decide⟩ 72 18 606).trans
      ((congrArg₂ (fun x y : ℤ => x+y) endpointPair7At72 totalAt90).trans (by decide))
  have totalAt54 : pairEndpointPart 1 ⟨3, by decide⟩ 54 642 = 239159118915 :=
    (pairEndpoint_split 1 ⟨3, by decide⟩ 54 18 624).trans
      ((congrArg₂ (fun x y : ℤ => x+y) endpointPair7At54 totalAt72).trans (by decide))
  have totalAt36 : pairEndpointPart 1 ⟨3, by decide⟩ 36 660 = 240272967485 :=
    (pairEndpoint_split 1 ⟨3, by decide⟩ 36 18 642).trans
      ((congrArg₂ (fun x y : ℤ => x+y) endpointPair7At36 totalAt54).trans (by decide))
  have totalAt18 : pairEndpointPart 1 ⟨3, by decide⟩ 18 678 = 242767766858 :=
    (pairEndpoint_split 1 ⟨3, by decide⟩ 18 18 660).trans
      ((congrArg₂ (fun x y : ℤ => x+y) endpointPair7At18 totalAt36).trans (by decide))
  have totalAt0 : pairEndpointPart 1 ⟨3, by decide⟩ 0 696 = 246981826273 :=
    (pairEndpoint_split 1 ⟨3, by decide⟩ 0 18 678).trans
      ((congrArg₂ (fun x y : ℤ => x+y) endpointPair7At0 totalAt18).trans (by decide))
  exact (pairEndpoint_whole 1 ⟨3, by decide⟩).symm.trans totalAt0

private theorem checkedCost7 : signedEndpointCost 1 ⟨3, by decide⟩=8879877794957988 := by
  change (1092:ℤ)*((analyticMarkedFor packedPower 7:ℤ)-analyticPairWord 1 ⟨3, by decide⟩)=8879877794957988
  exact (congrArg₂ (fun mark : ℕ => fun refund : ℤ => (1092:ℤ)*((mark:ℤ)-refund))
    endpointMarkTotal7 endpointPairTotal7).trans (by decide)

theorem verified {n : ℕ} (lo : 2^2224 ≤ (n^2+2*n)^4) (hi : (n^2+2*n)^4 < 2^2233) : HoldsAt n :=
  of_four_signed_costs checkedCost0.le checkedCost8.le checkedCost1.le checkedCost7.le lo hi

def intervalStop : ℕ := 1059247724490203800515607270632106721247713682140477412319116651884864085817264763532

set_option exponentiation.threshold 10000000 in
theorem holdsAt_interval {n : ℕ} (lo : 2^278 ≤ n) (hi : n < intervalStop) : HoldsAt n := by
  have monotone {x y : ℕ} (h : x ≤ y) : (x^2+2*x)^4 ≤ (y^2+2*y)^4 :=
    Nat.pow_le_pow_left (Nat.add_le_add (Nat.pow_le_pow_left h 2) (Nat.mul_le_mul_left 2 h)) 4
  have first : 2^2224 ≤ ((2^278:ℕ)^2+2*(2^278:ℕ))^4 := by decide +kernel
  have last : ((1059247724490203800515607270632106721247713682140477412319116651884864085817264763531:ℕ)^2+2*1059247724490203800515607270632106721247713682140477412319116651884864085817264763531)^4 < 2^2233 := by decide +kernel
  have inside : n ≤ 1059247724490203800515607270632106721247713682140477412319116651884864085817264763531 := Nat.le_of_lt_succ hi
  exact verified (first.trans (monotone lo)) ((monotone inside).trans_lt last)

#print axioms verified
#print axioms holdsAt_interval

end OppermannP2.AdaptiveD9CompactBand2224Through2233
