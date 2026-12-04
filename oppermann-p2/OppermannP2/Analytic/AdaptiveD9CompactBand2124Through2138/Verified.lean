import OppermannP2.Analytic.AdaptiveD9CompactBand2124Through2138.EndpointChunks.Mark51
import OppermannP2.Analytic.AdaptiveD9CompactBand2124Through2138.EndpointChunks.Mark67
import OppermannP2.Analytic.AdaptiveD9CompactBand2124Through2138.EndpointChunks.Mark75
import OppermannP2.Analytic.AdaptiveD9CompactBand2124Through2138.EndpointChunks.Mark83
import OppermannP2.Analytic.AdaptiveD9CompactBand2124Through2138.EndpointChunks.Mark91
import OppermannP2.Analytic.AdaptiveD9CompactBand2124Through2138.EndpointChunks.Mark99
import OppermannP2.Analytic.AdaptiveD9CompactBand2124Through2138.EndpointChunks.Mark115
import OppermannP2.Analytic.AdaptiveD9CompactBand2124Through2138.EndpointChunks.Mark131
import OppermannP2.Analytic.AdaptiveD9CompactBand2124Through2138.EndpointChunks.Mark147
import OppermannP2.Analytic.AdaptiveD9CompactBand2124Through2138.EndpointChunks.Mark163
import OppermannP2.Analytic.AdaptiveD9CompactBand2124Through2138.EndpointChunks.Mark179
import OppermannP2.Analytic.AdaptiveD9CompactBand2124Through2138.EndpointChunks.Mark189
import OppermannP2.Analytic.AdaptiveD9CompactBand2124Through2138.EndpointChunks.Mark197
import OppermannP2.Analytic.AdaptiveD9CompactBand2124Through2138.EndpointChunks.Mark205
import OppermannP2.Analytic.AdaptiveD9CompactBand2124Through2138.EndpointChunks.Mark213
import OppermannP2.Analytic.AdaptiveD9CompactBand2124Through2138.EndpointChunks.Mark223
import OppermannP2.Analytic.AdaptiveD9CompactBand2124Through2138.EndpointChunks.Pair0
import OppermannP2.Analytic.AdaptiveD9CompactBand2124Through2138.EndpointChunks.Pair72
import OppermannP2.Analytic.AdaptiveD9CompactBand2124Through2138.EndpointChunks.Pair144
import OppermannP2.Analytic.AdaptiveD9CompactBand2124Through2138.EndpointChunks.Pair216
import OppermannP2.Analytic.AdaptiveD9CompactBand2124Through2138.EndpointChunks.Pair288
import OppermannP2.Analytic.AdaptiveD9CompactBand2124Through2138.EndpointChunks.Pair360
import OppermannP2.Analytic.AdaptiveD9CompactBand2124Through2138.EndpointChunks.Pair432
import OppermannP2.Analytic.AdaptiveD9CompactBand2124Through2138.EndpointChunks.Pair504
import OppermannP2.Analytic.AdaptiveD9CompactBand2124Through2138.EndpointChunks.Pair576
import OppermannP2.Analytic.AdaptiveD9CompactBand2124Through2138.EndpointChunks.Pair648

/-! Generated integer endpoint certificate. -/

namespace OppermannP2.AdaptiveD9CompactBand2124Through2138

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

private theorem endpointMarkTotal0 : analyticMarkedFor packedPower 0=8436832361890 := by
  have totalAt235 : markedEndpointPart 0 235 3 = 50662726601 :=
    endpointMark0At235
  have totalAt231 : markedEndpointPart 0 231 7 = 117899284811 :=
    certifiedMarkedConcat 0 231 4 3
      67236558210 50662726601 117899284811
      endpointMark0At231 totalAt235 (by decide)
  have totalAt227 : markedEndpointPart 0 227 11 = 184932146436 :=
    certifiedMarkedConcat 0 227 4 7
      67032861625 117899284811 184932146436
      endpointMark0At227 totalAt231 (by decide)
  have totalAt223 : markedEndpointPart 0 223 15 = 251958147538 :=
    certifiedMarkedConcat 0 223 4 11
      67026001102 184932146436 251958147538
      endpointMark0At223 totalAt227 (by decide)
  have totalAt219 : markedEndpointPart 0 219 19 = 319216527773 :=
    certifiedMarkedConcat 0 219 4 15
      67258380235 251958147538 319216527773
      endpointMark0At219 totalAt223 (by decide)
  have totalAt217 : markedEndpointPart 0 217 21 = 352977655728 :=
    certifiedMarkedConcat 0 217 2 19
      33761127955 319216527773 352977655728
      endpointMark0At217 totalAt219 (by decide)
  have totalAt215 : markedEndpointPart 0 215 23 = 386847449615 :=
    certifiedMarkedConcat 0 215 2 21
      33869793887 352977655728 386847449615
      endpointMark0At215 totalAt217 (by decide)
  have totalAt213 : markedEndpointPart 0 213 25 = 420864568355 :=
    certifiedMarkedConcat 0 213 2 23
      34017118740 386847449615 420864568355
      endpointMark0At213 totalAt215 (by decide)
  have totalAt211 : markedEndpointPart 0 211 27 = 455107976686 :=
    certifiedMarkedConcat 0 211 2 25
      34243408331 420864568355 455107976686
      endpointMark0At211 totalAt213 (by decide)
  have totalAt209 : markedEndpointPart 0 209 29 = 489806060615 :=
    certifiedMarkedConcat 0 209 2 27
      34698083929 455107976686 489806060615
      endpointMark0At209 totalAt211 (by decide)
  have totalAt207 : markedEndpointPart 0 207 31 = 525326794512 :=
    certifiedMarkedConcat 0 207 2 29
      35520733897 489806060615 525326794512
      endpointMark0At207 totalAt209 (by decide)
  have totalAt205 : markedEndpointPart 0 205 33 = 561915177175 :=
    certifiedMarkedConcat 0 205 2 31
      36588382663 525326794512 561915177175
      endpointMark0At205 totalAt207 (by decide)
  have totalAt203 : markedEndpointPart 0 203 35 = 599721445823 :=
    certifiedMarkedConcat 0 203 2 33
      37806268648 561915177175 599721445823
      endpointMark0At203 totalAt205 (by decide)
  have totalAt201 : markedEndpointPart 0 201 37 = 638766300558 :=
    certifiedMarkedConcat 0 201 2 35
      39044854735 599721445823 638766300558
      endpointMark0At201 totalAt203 (by decide)
  have totalAt199 : markedEndpointPart 0 199 39 = 679018871496 :=
    certifiedMarkedConcat 0 199 2 37
      40252570938 638766300558 679018871496
      endpointMark0At199 totalAt201 (by decide)
  have totalAt197 : markedEndpointPart 0 197 41 = 720428413546 :=
    certifiedMarkedConcat 0 197 2 39
      41409542050 679018871496 720428413546
      endpointMark0At197 totalAt199 (by decide)
  have totalAt195 : markedEndpointPart 0 195 43 = 762976763396 :=
    certifiedMarkedConcat 0 195 2 41
      42548349850 720428413546 762976763396
      endpointMark0At195 totalAt197 (by decide)
  have totalAt193 : markedEndpointPart 0 193 45 = 806625709897 :=
    certifiedMarkedConcat 0 193 2 43
      43648946501 762976763396 806625709897
      endpointMark0At193 totalAt195 (by decide)
  have totalAt191 : markedEndpointPart 0 191 47 = 851373850377 :=
    certifiedMarkedConcat 0 191 2 45
      44748140480 806625709897 851373850377
      endpointMark0At191 totalAt193 (by decide)
  have totalAt189 : markedEndpointPart 0 189 49 = 897210755760 :=
    certifiedMarkedConcat 0 189 2 47
      45836905383 851373850377 897210755760
      endpointMark0At189 totalAt191 (by decide)
  have totalAt187 : markedEndpointPart 0 187 51 = 944231818561 :=
    certifiedMarkedConcat 0 187 2 49
      47021062801 897210755760 944231818561
      endpointMark0At187 totalAt189 (by decide)
  have totalAt185 : markedEndpointPart 0 185 53 = 992335252919 :=
    certifiedMarkedConcat 0 185 2 51
      48103434358 944231818561 992335252919
      endpointMark0At185 totalAt187 (by decide)
  have totalAt183 : markedEndpointPart 0 183 55 = 1041418145696 :=
    certifiedMarkedConcat 0 183 2 53
      49082892777 992335252919 1041418145696
      endpointMark0At183 totalAt185 (by decide)
  have totalAt179 : markedEndpointPart 0 179 59 = 1142874890090 :=
    certifiedMarkedConcat 0 179 4 55
      101456744394 1041418145696 1142874890090
      endpointMark0At179 totalAt183 (by decide)
  have totalAt175 : markedEndpointPart 0 175 63 = 1248758600321 :=
    certifiedMarkedConcat 0 175 4 59
      105883710231 1142874890090 1248758600321
      endpointMark0At175 totalAt179 (by decide)
  have totalAt171 : markedEndpointPart 0 171 67 = 1359167656101 :=
    certifiedMarkedConcat 0 171 4 63
      110409055780 1248758600321 1359167656101
      endpointMark0At171 totalAt175 (by decide)
  have totalAt167 : markedEndpointPart 0 167 71 = 1474201046023 :=
    certifiedMarkedConcat 0 167 4 67
      115033389922 1359167656101 1474201046023
      endpointMark0At167 totalAt171 (by decide)
  have totalAt163 : markedEndpointPart 0 163 75 = 1593965607784 :=
    certifiedMarkedConcat 0 163 4 71
      119764561761 1474201046023 1593965607784
      endpointMark0At163 totalAt167 (by decide)
  have totalAt159 : markedEndpointPart 0 159 79 = 1718572547415 :=
    certifiedMarkedConcat 0 159 4 75
      124606939631 1593965607784 1718572547415
      endpointMark0At159 totalAt163 (by decide)
  have totalAt155 : markedEndpointPart 0 155 83 = 1848205269582 :=
    certifiedMarkedConcat 0 155 4 79
      129632722167 1718572547415 1848205269582
      endpointMark0At155 totalAt159 (by decide)
  have totalAt151 : markedEndpointPart 0 151 87 = 1983007373198 :=
    certifiedMarkedConcat 0 151 4 83
      134802103616 1848205269582 1983007373198
      endpointMark0At151 totalAt155 (by decide)
  have totalAt147 : markedEndpointPart 0 147 91 = 2123183278826 :=
    certifiedMarkedConcat 0 147 4 87
      140175905628 1983007373198 2123183278826
      endpointMark0At147 totalAt151 (by decide)
  have totalAt143 : markedEndpointPart 0 143 95 = 2268935579134 :=
    certifiedMarkedConcat 0 143 4 91
      145752300308 2123183278826 2268935579134
      endpointMark0At143 totalAt147 (by decide)
  have totalAt139 : markedEndpointPart 0 139 99 = 2420306214941 :=
    certifiedMarkedConcat 0 139 4 95
      151370635807 2268935579134 2420306214941
      endpointMark0At139 totalAt143 (by decide)
  have totalAt135 : markedEndpointPart 0 135 103 = 2576439997177 :=
    certifiedMarkedConcat 0 135 4 99
      156133782236 2420306214941 2576439997177
      endpointMark0At135 totalAt139 (by decide)
  have totalAt131 : markedEndpointPart 0 131 107 = 2736985247582 :=
    certifiedMarkedConcat 0 131 4 103
      160545250405 2576439997177 2736985247582
      endpointMark0At131 totalAt135 (by decide)
  have totalAt127 : markedEndpointPart 0 127 111 = 2902192852980 :=
    certifiedMarkedConcat 0 127 4 107
      165207605398 2736985247582 2902192852980
      endpointMark0At127 totalAt131 (by decide)
  have totalAt123 : markedEndpointPart 0 123 115 = 3072646839952 :=
    certifiedMarkedConcat 0 123 4 111
      170453986972 2902192852980 3072646839952
      endpointMark0At123 totalAt127 (by decide)
  have totalAt119 : markedEndpointPart 0 119 119 = 3249344139064 :=
    certifiedMarkedConcat 0 119 4 115
      176697299112 3072646839952 3249344139064
      endpointMark0At119 totalAt123 (by decide)
  have totalAt115 : markedEndpointPart 0 115 123 = 3433309136473 :=
    certifiedMarkedConcat 0 115 4 119
      183964997409 3249344139064 3433309136473
      endpointMark0At115 totalAt119 (by decide)
  have totalAt111 : markedEndpointPart 0 111 127 = 3625582130194 :=
    certifiedMarkedConcat 0 111 4 123
      192272993721 3433309136473 3625582130194
      endpointMark0At111 totalAt115 (by decide)
  have totalAt107 : markedEndpointPart 0 107 131 = 3827224461393 :=
    certifiedMarkedConcat 0 107 4 127
      201642331199 3625582130194 3827224461393
      endpointMark0At107 totalAt111 (by decide)
  have totalAt103 : markedEndpointPart 0 103 135 = 4039366007576 :=
    certifiedMarkedConcat 0 103 4 131
      212141546183 3827224461393 4039366007576
      endpointMark0At103 totalAt107 (by decide)
  have totalAt99 : markedEndpointPart 0 99 139 = 4263195001733 :=
    certifiedMarkedConcat 0 99 4 135
      223828994157 4039366007576 4263195001733
      endpointMark0At99 totalAt103 (by decide)
  have totalAt97 : markedEndpointPart 0 97 141 = 4379890275598 :=
    certifiedMarkedConcat 0 97 2 139
      116695273865 4263195001733 4379890275598
      endpointMark0At97 totalAt99 (by decide)
  have totalAt95 : markedEndpointPart 0 95 143 = 4499997223525 :=
    certifiedMarkedConcat 0 95 2 141
      120106947927 4379890275598 4499997223525
      endpointMark0At95 totalAt97 (by decide)
  have totalAt93 : markedEndpointPart 0 93 145 = 4623694342675 :=
    certifiedMarkedConcat 0 93 2 143
      123697119150 4499997223525 4623694342675
      endpointMark0At93 totalAt95 (by decide)
  have totalAt91 : markedEndpointPart 0 91 147 = 4751178428014 :=
    certifiedMarkedConcat 0 91 2 145
      127484085339 4623694342675 4751178428014
      endpointMark0At91 totalAt93 (by decide)
  have totalAt89 : markedEndpointPart 0 89 149 = 4882635108940 :=
    certifiedMarkedConcat 0 89 2 147
      131456680926 4751178428014 4882635108940
      endpointMark0At89 totalAt91 (by decide)
  have totalAt87 : markedEndpointPart 0 87 151 = 5018286597035 :=
    certifiedMarkedConcat 0 87 2 149
      135651488095 4882635108940 5018286597035
      endpointMark0At87 totalAt89 (by decide)
  have totalAt85 : markedEndpointPart 0 85 153 = 5158346146534 :=
    certifiedMarkedConcat 0 85 2 151
      140059549499 5018286597035 5158346146534
      endpointMark0At85 totalAt87 (by decide)
  have totalAt83 : markedEndpointPart 0 83 155 = 5303055888072 :=
    certifiedMarkedConcat 0 83 2 153
      144709741538 5158346146534 5303055888072
      endpointMark0At83 totalAt85 (by decide)
  have totalAt81 : markedEndpointPart 0 81 157 = 5452674432689 :=
    certifiedMarkedConcat 0 81 2 155
      149618544617 5303055888072 5452674432689
      endpointMark0At81 totalAt83 (by decide)
  have totalAt79 : markedEndpointPart 0 79 159 = 5607480214677 :=
    certifiedMarkedConcat 0 79 2 157
      154805781988 5452674432689 5607480214677
      endpointMark0At79 totalAt81 (by decide)
  have totalAt77 : markedEndpointPart 0 77 161 = 5767788001193 :=
    certifiedMarkedConcat 0 77 2 159
      160307786516 5607480214677 5767788001193
      endpointMark0At77 totalAt79 (by decide)
  have totalAt75 : markedEndpointPart 0 75 163 = 5933939196439 :=
    certifiedMarkedConcat 0 75 2 161
      166151195246 5767788001193 5933939196439
      endpointMark0At75 totalAt77 (by decide)
  have totalAt73 : markedEndpointPart 0 73 165 = 6106299969485 :=
    certifiedMarkedConcat 0 73 2 163
      172360773046 5933939196439 6106299969485
      endpointMark0At73 totalAt75 (by decide)
  have totalAt71 : markedEndpointPart 0 71 167 = 6285240492545 :=
    certifiedMarkedConcat 0 71 2 165
      178940523060 6106299969485 6285240492545
      endpointMark0At71 totalAt73 (by decide)
  have totalAt69 : markedEndpointPart 0 69 169 = 6471142135773 :=
    certifiedMarkedConcat 0 69 2 167
      185901643228 6285240492545 6471142135773
      endpointMark0At69 totalAt71 (by decide)
  have totalAt67 : markedEndpointPart 0 67 171 = 6664420474230 :=
    certifiedMarkedConcat 0 67 2 169
      193278338457 6471142135773 6664420474230
      endpointMark0At67 totalAt69 (by decide)
  have totalAt63 : markedEndpointPart 0 63 175 = 7074951866247 :=
    certifiedMarkedConcat 0 63 4 171
      410531392017 6664420474230 7074951866247
      endpointMark0At63 totalAt67 (by decide)
  have totalAt59 : markedEndpointPart 0 59 179 = 7520973355708 :=
    certifiedMarkedConcat 0 59 4 175
      446021489461 7074951866247 7520973355708
      endpointMark0At59 totalAt63 (by decide)
  have totalAt55 : markedEndpointPart 0 55 183 = 8007492436096 :=
    certifiedMarkedConcat 0 55 4 179
      486519080388 7520973355708 8007492436096
      endpointMark0At55 totalAt59 (by decide)
  have totalAt51 : markedEndpointPart 0 51 187 = 8436832361890 :=
    certifiedMarkedConcat 0 51 4 183
      429339925794 8007492436096 8436832361890
      endpointMark0At51 totalAt55 (by decide)
  exact (markedEndpoint_whole 0).symm.trans totalAt51

private theorem endpointPairTotal0 : analyticPairWord 0 ⟨0, by decide⟩=290365551319 := by
  have totalAt702 : pairEndpointPart 0 ⟨0, by decide⟩ 702 7 = 379705494 :=
    endpointPair0At702
  have totalAt684 : pairEndpointPart 0 ⟨0, by decide⟩ 684 25 = 3105612089 :=
    (pairEndpoint_split 0 ⟨0, by decide⟩ 684 18 7).trans
      ((congrArg₂ (fun x y : ℤ => x+y) endpointPair0At684 totalAt702).trans (by decide))
  have totalAt666 : pairEndpointPart 0 ⟨0, by decide⟩ 666 43 = 6957565676 :=
    (pairEndpoint_split 0 ⟨0, by decide⟩ 666 18 25).trans
      ((congrArg₂ (fun x y : ℤ => x+y) endpointPair0At666 totalAt684).trans (by decide))
  have totalAt648 : pairEndpointPart 0 ⟨0, by decide⟩ 648 61 = 9807220335 :=
    (pairEndpoint_split 0 ⟨0, by decide⟩ 648 18 43).trans
      ((congrArg₂ (fun x y : ℤ => x+y) endpointPair0At648 totalAt666).trans (by decide))
  have totalAt630 : pairEndpointPart 0 ⟨0, by decide⟩ 630 79 = 13347134610 :=
    (pairEndpoint_split 0 ⟨0, by decide⟩ 630 18 61).trans
      ((congrArg₂ (fun x y : ℤ => x+y) endpointPair0At630 totalAt648).trans (by decide))
  have totalAt612 : pairEndpointPart 0 ⟨0, by decide⟩ 612 97 = 19206378305 :=
    (pairEndpoint_split 0 ⟨0, by decide⟩ 612 18 79).trans
      ((congrArg₂ (fun x y : ℤ => x+y) endpointPair0At612 totalAt630).trans (by decide))
  have totalAt594 : pairEndpointPart 0 ⟨0, by decide⟩ 594 115 = 22016437309 :=
    (pairEndpoint_split 0 ⟨0, by decide⟩ 594 18 97).trans
      ((congrArg₂ (fun x y : ℤ => x+y) endpointPair0At594 totalAt612).trans (by decide))
  have totalAt576 : pairEndpointPart 0 ⟨0, by decide⟩ 576 133 = 28976542507 :=
    (pairEndpoint_split 0 ⟨0, by decide⟩ 576 18 115).trans
      ((congrArg₂ (fun x y : ℤ => x+y) endpointPair0At576 totalAt594).trans (by decide))
  have totalAt558 : pairEndpointPart 0 ⟨0, by decide⟩ 558 151 = 32010381103 :=
    (pairEndpoint_split 0 ⟨0, by decide⟩ 558 18 133).trans
      ((congrArg₂ (fun x y : ℤ => x+y) endpointPair0At558 totalAt576).trans (by decide))
  have totalAt540 : pairEndpointPart 0 ⟨0, by decide⟩ 540 169 = 40463431851 :=
    (pairEndpoint_split 0 ⟨0, by decide⟩ 540 18 151).trans
      ((congrArg₂ (fun x y : ℤ => x+y) endpointPair0At540 totalAt558).trans (by decide))
  have totalAt522 : pairEndpointPart 0 ⟨0, by decide⟩ 522 187 = 43360734408 :=
    (pairEndpoint_split 0 ⟨0, by decide⟩ 522 18 169).trans
      ((congrArg₂ (fun x y : ℤ => x+y) endpointPair0At522 totalAt540).trans (by decide))
  have totalAt504 : pairEndpointPart 0 ⟨0, by decide⟩ 504 205 = 52289214671 :=
    (pairEndpoint_split 0 ⟨0, by decide⟩ 504 18 187).trans
      ((congrArg₂ (fun x y : ℤ => x+y) endpointPair0At504 totalAt522).trans (by decide))
  have totalAt486 : pairEndpointPart 0 ⟨0, by decide⟩ 486 223 = 56221345855 :=
    (pairEndpoint_split 0 ⟨0, by decide⟩ 486 18 205).trans
      ((congrArg₂ (fun x y : ℤ => x+y) endpointPair0At486 totalAt504).trans (by decide))
  have totalAt468 : pairEndpointPart 0 ⟨0, by decide⟩ 468 241 = 63468513574 :=
    (pairEndpoint_split 0 ⟨0, by decide⟩ 468 18 223).trans
      ((congrArg₂ (fun x y : ℤ => x+y) endpointPair0At468 totalAt486).trans (by decide))
  have totalAt450 : pairEndpointPart 0 ⟨0, by decide⟩ 450 259 = 71748063058 :=
    (pairEndpoint_split 0 ⟨0, by decide⟩ 450 18 241).trans
      ((congrArg₂ (fun x y : ℤ => x+y) endpointPair0At450 totalAt468).trans (by decide))
  have totalAt432 : pairEndpointPart 0 ⟨0, by decide⟩ 432 277 = 76207919772 :=
    (pairEndpoint_split 0 ⟨0, by decide⟩ 432 18 259).trans
      ((congrArg₂ (fun x y : ℤ => x+y) endpointPair0At432 totalAt450).trans (by decide))
  have totalAt414 : pairEndpointPart 0 ⟨0, by decide⟩ 414 295 = 87133789229 :=
    (pairEndpoint_split 0 ⟨0, by decide⟩ 414 18 277).trans
      ((congrArg₂ (fun x y : ℤ => x+y) endpointPair0At414 totalAt432).trans (by decide))
  have totalAt396 : pairEndpointPart 0 ⟨0, by decide⟩ 396 313 = 92878005850 :=
    (pairEndpoint_split 0 ⟨0, by decide⟩ 396 18 295).trans
      ((congrArg₂ (fun x y : ℤ => x+y) endpointPair0At396 totalAt414).trans (by decide))
  have totalAt378 : pairEndpointPart 0 ⟨0, by decide⟩ 378 331 = 99487443465 :=
    (pairEndpoint_split 0 ⟨0, by decide⟩ 378 18 313).trans
      ((congrArg₂ (fun x y : ℤ => x+y) endpointPair0At378 totalAt396).trans (by decide))
  have totalAt360 : pairEndpointPart 0 ⟨0, by decide⟩ 360 349 = 113225896782 :=
    (pairEndpoint_split 0 ⟨0, by decide⟩ 360 18 331).trans
      ((congrArg₂ (fun x y : ℤ => x+y) endpointPair0At360 totalAt378).trans (by decide))
  have totalAt342 : pairEndpointPart 0 ⟨0, by decide⟩ 342 367 = 117139219809 :=
    (pairEndpoint_split 0 ⟨0, by decide⟩ 342 18 349).trans
      ((congrArg₂ (fun x y : ℤ => x+y) endpointPair0At342 totalAt360).trans (by decide))
  have totalAt324 : pairEndpointPart 0 ⟨0, by decide⟩ 324 385 = 124655961491 :=
    (pairEndpoint_split 0 ⟨0, by decide⟩ 324 18 367).trans
      ((congrArg₂ (fun x y : ℤ => x+y) endpointPair0At324 totalAt342).trans (by decide))
  have totalAt306 : pairEndpointPart 0 ⟨0, by decide⟩ 306 403 = 139563038988 :=
    (pairEndpoint_split 0 ⟨0, by decide⟩ 306 18 385).trans
      ((congrArg₂ (fun x y : ℤ => x+y) endpointPair0At306 totalAt324).trans (by decide))
  have totalAt288 : pairEndpointPart 0 ⟨0, by decide⟩ 288 421 = 144668111329 :=
    (pairEndpoint_split 0 ⟨0, by decide⟩ 288 18 403).trans
      ((congrArg₂ (fun x y : ℤ => x+y) endpointPair0At288 totalAt306).trans (by decide))
  have totalAt270 : pairEndpointPart 0 ⟨0, by decide⟩ 270 439 = 152061727868 :=
    (pairEndpoint_split 0 ⟨0, by decide⟩ 270 18 421).trans
      ((congrArg₂ (fun x y : ℤ => x+y) endpointPair0At270 totalAt288).trans (by decide))
  have totalAt252 : pairEndpointPart 0 ⟨0, by decide⟩ 252 457 = 166757779485 :=
    (pairEndpoint_split 0 ⟨0, by decide⟩ 252 18 439).trans
      ((congrArg₂ (fun x y : ℤ => x+y) endpointPair0At252 totalAt270).trans (by decide))
  have totalAt234 : pairEndpointPart 0 ⟨0, by decide⟩ 234 475 = 175702500483 :=
    (pairEndpoint_split 0 ⟨0, by decide⟩ 234 18 457).trans
      ((congrArg₂ (fun x y : ℤ => x+y) endpointPair0At234 totalAt252).trans (by decide))
  have totalAt216 : pairEndpointPart 0 ⟨0, by decide⟩ 216 493 = 181638709867 :=
    (pairEndpoint_split 0 ⟨0, by decide⟩ 216 18 475).trans
      ((congrArg₂ (fun x y : ℤ => x+y) endpointPair0At216 totalAt234).trans (by decide))
  have totalAt198 : pairEndpointPart 0 ⟨0, by decide⟩ 198 511 = 194317586810 :=
    (pairEndpoint_split 0 ⟨0, by decide⟩ 198 18 493).trans
      ((congrArg₂ (fun x y : ℤ => x+y) endpointPair0At198 totalAt216).trans (by decide))
  have totalAt180 : pairEndpointPart 0 ⟨0, by decide⟩ 180 529 = 207894131084 :=
    (pairEndpoint_split 0 ⟨0, by decide⟩ 180 18 511).trans
      ((congrArg₂ (fun x y : ℤ => x+y) endpointPair0At180 totalAt198).trans (by decide))
  have totalAt162 : pairEndpointPart 0 ⟨0, by decide⟩ 162 547 = 212455693080 :=
    (pairEndpoint_split 0 ⟨0, by decide⟩ 162 18 529).trans
      ((congrArg₂ (fun x y : ℤ => x+y) endpointPair0At162 totalAt180).trans (by decide))
  have totalAt144 : pairEndpointPart 0 ⟨0, by decide⟩ 144 565 = 223322122791 :=
    (pairEndpoint_split 0 ⟨0, by decide⟩ 144 18 547).trans
      ((congrArg₂ (fun x y : ℤ => x+y) endpointPair0At144 totalAt162).trans (by decide))
  have totalAt126 : pairEndpointPart 0 ⟨0, by decide⟩ 126 583 = 242539238245 :=
    (pairEndpoint_split 0 ⟨0, by decide⟩ 126 18 565).trans
      ((congrArg₂ (fun x y : ℤ => x+y) endpointPair0At126 totalAt144).trans (by decide))
  have totalAt108 : pairEndpointPart 0 ⟨0, by decide⟩ 108 601 = 245132339514 :=
    (pairEndpoint_split 0 ⟨0, by decide⟩ 108 18 583).trans
      ((congrArg₂ (fun x y : ℤ => x+y) endpointPair0At108 totalAt126).trans (by decide))
  have totalAt90 : pairEndpointPart 0 ⟨0, by decide⟩ 90 619 = 253640178392 :=
    (pairEndpoint_split 0 ⟨0, by decide⟩ 90 18 601).trans
      ((congrArg₂ (fun x y : ℤ => x+y) endpointPair0At90 totalAt108).trans (by decide))
  have totalAt72 : pairEndpointPart 0 ⟨0, by decide⟩ 72 637 = 269627334891 :=
    (pairEndpoint_split 0 ⟨0, by decide⟩ 72 18 619).trans
      ((congrArg₂ (fun x y : ℤ => x+y) endpointPair0At72 totalAt90).trans (by decide))
  have totalAt54 : pairEndpointPart 0 ⟨0, by decide⟩ 54 655 = 279992835580 :=
    (pairEndpoint_split 0 ⟨0, by decide⟩ 54 18 637).trans
      ((congrArg₂ (fun x y : ℤ => x+y) endpointPair0At54 totalAt72).trans (by decide))
  have totalAt36 : pairEndpointPart 0 ⟨0, by decide⟩ 36 673 = 281537894133 :=
    (pairEndpoint_split 0 ⟨0, by decide⟩ 36 18 655).trans
      ((congrArg₂ (fun x y : ℤ => x+y) endpointPair0At36 totalAt54).trans (by decide))
  have totalAt18 : pairEndpointPart 0 ⟨0, by decide⟩ 18 691 = 284798513871 :=
    (pairEndpoint_split 0 ⟨0, by decide⟩ 18 18 673).trans
      ((congrArg₂ (fun x y : ℤ => x+y) endpointPair0At18 totalAt36).trans (by decide))
  have totalAt0 : pairEndpointPart 0 ⟨0, by decide⟩ 0 709 = 290365551319 :=
    (pairEndpoint_split 0 ⟨0, by decide⟩ 0 18 691).trans
      ((congrArg₂ (fun x y : ℤ => x+y) endpointPair0At0 totalAt18).trans (by decide))
  exact (pairEndpoint_whole 0 ⟨0, by decide⟩).symm.trans totalAt0

private theorem checkedCost0 : signedEndpointCost 0 ⟨0, by decide⟩=8464179016183269 := by
  change (1039:ℤ)*((analyticMarkedFor packedPower 0:ℤ)-analyticPairWord 0 ⟨0, by decide⟩)=8464179016183269
  exact (congrArg₂ (fun mark : ℕ => fun refund : ℤ => (1039:ℤ)*((mark:ℤ)-refund))
    endpointMarkTotal0 endpointPairTotal0).trans (by decide)

private theorem endpointMarkTotal12 : analyticMarkedFor packedPower 12=8449141845678 := by
  have totalAt235 : markedEndpointPart 12 235 3 = 51433473120 :=
    endpointMark12At235
  have totalAt231 : markedEndpointPart 12 231 7 = 119021419971 :=
    certifiedMarkedConcat 12 231 4 3
      67587946851 51433473120 119021419971
      endpointMark12At231 totalAt235 (by decide)
  have totalAt227 : markedEndpointPart 12 227 11 = 186503861193 :=
    certifiedMarkedConcat 12 227 4 7
      67482441222 119021419971 186503861193
      endpointMark12At227 totalAt231 (by decide)
  have totalAt223 : markedEndpointPart 12 223 15 = 253801645089 :=
    certifiedMarkedConcat 12 223 4 11
      67297783896 186503861193 253801645089
      endpointMark12At223 totalAt227 (by decide)
  have totalAt219 : markedEndpointPart 12 219 19 = 321360699530 :=
    certifiedMarkedConcat 12 219 4 15
      67559054441 253801645089 321360699530
      endpointMark12At219 totalAt223 (by decide)
  have totalAt217 : markedEndpointPart 12 217 21 = 355325439826 :=
    certifiedMarkedConcat 12 217 2 19
      33964740296 321360699530 355325439826
      endpointMark12At217 totalAt219 (by decide)
  have totalAt215 : markedEndpointPart 12 215 23 = 389350243977 :=
    certifiedMarkedConcat 12 215 2 21
      34024804151 355325439826 389350243977
      endpointMark12At215 totalAt217 (by decide)
  have totalAt213 : markedEndpointPart 12 213 25 = 423464865214 :=
    certifiedMarkedConcat 12 213 2 23
      34114621237 389350243977 423464865214
      endpointMark12At213 totalAt215 (by decide)
  have totalAt211 : markedEndpointPart 12 211 27 = 457848322932 :=
    certifiedMarkedConcat 12 211 2 25
      34383457718 423464865214 457848322932
      endpointMark12At211 totalAt213 (by decide)
  have totalAt209 : markedEndpointPart 12 209 29 = 492730498107 :=
    certifiedMarkedConcat 12 209 2 27
      34882175175 457848322932 492730498107
      endpointMark12At209 totalAt211 (by decide)
  have totalAt207 : markedEndpointPart 12 207 31 = 528610642097 :=
    certifiedMarkedConcat 12 207 2 29
      35880143990 492730498107 528610642097
      endpointMark12At207 totalAt209 (by decide)
  have totalAt205 : markedEndpointPart 12 205 33 = 565582099914 :=
    certifiedMarkedConcat 12 205 2 31
      36971457817 528610642097 565582099914
      endpointMark12At205 totalAt207 (by decide)
  have totalAt203 : markedEndpointPart 12 203 35 = 603810753755 :=
    certifiedMarkedConcat 12 203 2 33
      38228653841 565582099914 603810753755
      endpointMark12At203 totalAt205 (by decide)
  have totalAt201 : markedEndpointPart 12 201 37 = 643299542752 :=
    certifiedMarkedConcat 12 201 2 35
      39488788997 603810753755 643299542752
      endpointMark12At201 totalAt203 (by decide)
  have totalAt199 : markedEndpointPart 12 199 39 = 683920467394 :=
    certifiedMarkedConcat 12 199 2 37
      40620924642 643299542752 683920467394
      endpointMark12At199 totalAt201 (by decide)
  have totalAt197 : markedEndpointPart 12 197 41 = 725644267599 :=
    certifiedMarkedConcat 12 197 2 39
      41723800205 683920467394 725644267599
      endpointMark12At197 totalAt199 (by decide)
  have totalAt195 : markedEndpointPart 12 195 43 = 768469448656 :=
    certifiedMarkedConcat 12 195 2 41
      42825181057 725644267599 768469448656
      endpointMark12At195 totalAt197 (by decide)
  have totalAt193 : markedEndpointPart 12 193 45 = 812377033068 :=
    certifiedMarkedConcat 12 193 2 43
      43907584412 768469448656 812377033068
      endpointMark12At193 totalAt195 (by decide)
  have totalAt191 : markedEndpointPart 12 191 47 = 857372745042 :=
    certifiedMarkedConcat 12 191 2 45
      44995711974 812377033068 857372745042
      endpointMark12At191 totalAt193 (by decide)
  have totalAt189 : markedEndpointPart 12 189 49 = 903452324154 :=
    certifiedMarkedConcat 12 189 2 47
      46079579112 857372745042 903452324154
      endpointMark12At189 totalAt191 (by decide)
  have totalAt187 : markedEndpointPart 12 187 51 = 950537203589 :=
    certifiedMarkedConcat 12 187 2 49
      47084879435 903452324154 950537203589
      endpointMark12At187 totalAt189 (by decide)
  have totalAt185 : markedEndpointPart 12 185 53 = 998838839599 :=
    certifiedMarkedConcat 12 185 2 51
      48301636010 950537203589 998838839599
      endpointMark12At185 totalAt187 (by decide)
  have totalAt183 : markedEndpointPart 12 183 55 = 1048053240959 :=
    certifiedMarkedConcat 12 183 2 53
      49214401360 998838839599 1048053240959
      endpointMark12At183 totalAt185 (by decide)
  have totalAt179 : markedEndpointPart 12 179 59 = 1149796310763 :=
    certifiedMarkedConcat 12 179 4 55
      101743069804 1048053240959 1149796310763
      endpointMark12At179 totalAt183 (by decide)
  have totalAt175 : markedEndpointPart 12 175 63 = 1256012008032 :=
    certifiedMarkedConcat 12 175 4 59
      106215697269 1149796310763 1256012008032
      endpointMark12At175 totalAt179 (by decide)
  have totalAt171 : markedEndpointPart 12 171 67 = 1366659364891 :=
    certifiedMarkedConcat 12 171 4 63
      110647356859 1256012008032 1366659364891
      endpointMark12At171 totalAt175 (by decide)
  have totalAt167 : markedEndpointPart 12 167 71 = 1481835762016 :=
    certifiedMarkedConcat 12 167 4 67
      115176397125 1366659364891 1481835762016
      endpointMark12At167 totalAt171 (by decide)
  have totalAt163 : markedEndpointPart 12 163 75 = 1601654165799 :=
    certifiedMarkedConcat 12 163 4 71
      119818403783 1481835762016 1601654165799
      endpointMark12At163 totalAt167 (by decide)
  have totalAt159 : markedEndpointPart 12 159 79 = 1726378851111 :=
    certifiedMarkedConcat 12 159 4 75
      124724685312 1601654165799 1726378851111
      endpointMark12At159 totalAt163 (by decide)
  have totalAt155 : markedEndpointPart 12 155 83 = 1856037184734 :=
    certifiedMarkedConcat 12 155 4 79
      129658333623 1726378851111 1856037184734
      endpointMark12At155 totalAt159 (by decide)
  have totalAt151 : markedEndpointPart 12 151 87 = 1990930137280 :=
    certifiedMarkedConcat 12 151 4 83
      134892952546 1856037184734 1990930137280
      endpointMark12At151 totalAt155 (by decide)
  have totalAt147 : markedEndpointPart 12 147 91 = 2131109585181 :=
    certifiedMarkedConcat 12 147 4 87
      140179447901 1990930137280 2131109585181
      endpointMark12At147 totalAt151 (by decide)
  have totalAt143 : markedEndpointPart 12 143 95 = 2276783295211 :=
    certifiedMarkedConcat 12 143 4 91
      145673710030 2131109585181 2276783295211
      endpointMark12At143 totalAt147 (by decide)
  have totalAt139 : markedEndpointPart 12 139 99 = 2428100074877 :=
    certifiedMarkedConcat 12 139 4 95
      151316779666 2276783295211 2428100074877
      endpointMark12At139 totalAt143 (by decide)
  have totalAt135 : markedEndpointPart 12 135 103 = 2583767904116 :=
    certifiedMarkedConcat 12 135 4 99
      155667829239 2428100074877 2583767904116
      endpointMark12At135 totalAt139 (by decide)
  have totalAt131 : markedEndpointPart 12 131 107 = 2743939292451 :=
    certifiedMarkedConcat 12 131 4 103
      160171388335 2583767904116 2743939292451
      endpointMark12At131 totalAt135 (by decide)
  have totalAt127 : markedEndpointPart 12 127 111 = 2908744744431 :=
    certifiedMarkedConcat 12 127 4 107
      164805451980 2743939292451 2908744744431
      endpointMark12At127 totalAt131 (by decide)
  have totalAt123 : markedEndpointPart 12 123 115 = 3078843321038 :=
    certifiedMarkedConcat 12 123 4 111
      170098576607 2908744744431 3078843321038
      endpointMark12At123 totalAt127 (by decide)
  have totalAt119 : markedEndpointPart 12 119 119 = 3255362928211 :=
    certifiedMarkedConcat 12 119 4 115
      176519607173 3078843321038 3255362928211
      endpointMark12At119 totalAt123 (by decide)
  have totalAt115 : markedEndpointPart 12 115 123 = 3439299753239 :=
    certifiedMarkedConcat 12 115 4 119
      183936825028 3255362928211 3439299753239
      endpointMark12At115 totalAt119 (by decide)
  have totalAt111 : markedEndpointPart 12 111 127 = 3631585228704 :=
    certifiedMarkedConcat 12 111 4 123
      192285475465 3439299753239 3631585228704
      endpointMark12At111 totalAt115 (by decide)
  have totalAt107 : markedEndpointPart 12 107 131 = 3833357967016 :=
    certifiedMarkedConcat 12 107 4 127
      201772738312 3631585228704 3833357967016
      endpointMark12At107 totalAt111 (by decide)
  have totalAt103 : markedEndpointPart 12 103 135 = 4045660517963 :=
    certifiedMarkedConcat 12 103 4 131
      212302550947 3833357967016 4045660517963
      endpointMark12At103 totalAt107 (by decide)
  have totalAt99 : markedEndpointPart 12 99 139 = 4269746011609 :=
    certifiedMarkedConcat 12 99 4 135
      224085493646 4045660517963 4269746011609
      endpointMark12At99 totalAt103 (by decide)
  have totalAt97 : markedEndpointPart 12 97 141 = 4386632872228 :=
    certifiedMarkedConcat 12 97 2 139
      116886860619 4269746011609 4386632872228
      endpointMark12At97 totalAt99 (by decide)
  have totalAt95 : markedEndpointPart 12 95 143 = 4506884526307 :=
    certifiedMarkedConcat 12 95 2 141
      120251654079 4386632872228 4506884526307
      endpointMark12At95 totalAt97 (by decide)
  have totalAt93 : markedEndpointPart 12 93 145 = 4630781930415 :=
    certifiedMarkedConcat 12 93 2 143
      123897404108 4506884526307 4630781930415
      endpointMark12At93 totalAt95 (by decide)
  have totalAt91 : markedEndpointPart 12 91 147 = 4758422102288 :=
    certifiedMarkedConcat 12 91 2 145
      127640171873 4630781930415 4758422102288
      endpointMark12At91 totalAt93 (by decide)
  have totalAt89 : markedEndpointPart 12 89 149 = 4890087508391 :=
    certifiedMarkedConcat 12 89 2 147
      131665406103 4758422102288 4890087508391
      endpointMark12At89 totalAt91 (by decide)
  have totalAt87 : markedEndpointPart 12 87 151 = 5025949954119 :=
    certifiedMarkedConcat 12 87 2 149
      135862445728 4890087508391 5025949954119
      endpointMark12At87 totalAt89 (by decide)
  have totalAt85 : markedEndpointPart 12 85 153 = 5166226345952 :=
    certifiedMarkedConcat 12 85 2 151
      140276391833 5025949954119 5166226345952
      endpointMark12At85 totalAt87 (by decide)
  have totalAt83 : markedEndpointPart 12 83 155 = 5311191506155 :=
    certifiedMarkedConcat 12 83 2 153
      144965160203 5166226345952 5311191506155
      endpointMark12At83 totalAt85 (by decide)
  have totalAt81 : markedEndpointPart 12 81 157 = 5461030076101 :=
    certifiedMarkedConcat 12 81 2 155
      149838569946 5311191506155 5461030076101
      endpointMark12At81 totalAt83 (by decide)
  have totalAt79 : markedEndpointPart 12 79 159 = 5616079995558 :=
    certifiedMarkedConcat 12 79 2 157
      155049919457 5461030076101 5616079995558
      endpointMark12At79 totalAt81 (by decide)
  have totalAt77 : markedEndpointPart 12 77 161 = 5776632648779 :=
    certifiedMarkedConcat 12 77 2 159
      160552653221 5616079995558 5776632648779
      endpointMark12At77 totalAt79 (by decide)
  have totalAt75 : markedEndpointPart 12 75 163 = 5943068473933 :=
    certifiedMarkedConcat 12 75 2 161
      166435825154 5776632648779 5943068473933
      endpointMark12At75 totalAt77 (by decide)
  have totalAt73 : markedEndpointPart 12 73 165 = 6115729338371 :=
    certifiedMarkedConcat 12 73 2 163
      172660864438 5943068473933 6115729338371
      endpointMark12At73 totalAt75 (by decide)
  have totalAt71 : markedEndpointPart 12 71 167 = 6294941171990 :=
    certifiedMarkedConcat 12 71 2 165
      179211833619 6115729338371 6294941171990
      endpointMark12At71 totalAt73 (by decide)
  have totalAt69 : markedEndpointPart 12 69 169 = 6481116481245 :=
    certifiedMarkedConcat 12 69 2 167
      186175309255 6294941171990 6481116481245
      endpointMark12At69 totalAt71 (by decide)
  have totalAt67 : markedEndpointPart 12 67 171 = 6674668924411 :=
    certifiedMarkedConcat 12 67 2 169
      193552443166 6481116481245 6674668924411
      endpointMark12At67 totalAt69 (by decide)
  have totalAt63 : markedEndpointPart 12 63 175 = 7085747372630 :=
    certifiedMarkedConcat 12 63 4 171
      411078448219 6674668924411 7085747372630
      endpointMark12At63 totalAt67 (by decide)
  have totalAt59 : markedEndpointPart 12 59 179 = 7532313172611 :=
    certifiedMarkedConcat 12 59 4 175
      446565799981 7085747372630 7532313172611
      endpointMark12At59 totalAt63 (by decide)
  have totalAt55 : markedEndpointPart 12 55 183 = 8019373280127 :=
    certifiedMarkedConcat 12 55 4 179
      487060107516 7532313172611 8019373280127
      endpointMark12At55 totalAt59 (by decide)
  have totalAt51 : markedEndpointPart 12 51 187 = 8449141845678 :=
    certifiedMarkedConcat 12 51 4 183
      429768565551 8019373280127 8449141845678
      endpointMark12At51 totalAt55 (by decide)
  exact (markedEndpoint_whole 12).symm.trans totalAt51

private theorem endpointPairTotal12 : analyticPairWord 0 ⟨6, by decide⟩=298676733193 := by
  have totalAt702 : pairEndpointPart 0 ⟨6, by decide⟩ 702 7 = 451329342 :=
    endpointPair12At702
  have totalAt684 : pairEndpointPart 0 ⟨6, by decide⟩ 684 25 = 3392111402 :=
    (pairEndpoint_split 0 ⟨6, by decide⟩ 684 18 7).trans
      ((congrArg₂ (fun x y : ℤ => x+y) endpointPair12At684 totalAt702).trans (by decide))
  have totalAt666 : pairEndpointPart 0 ⟨6, by decide⟩ 666 43 = 7508985554 :=
    (pairEndpoint_split 0 ⟨6, by decide⟩ 666 18 25).trans
      ((congrArg₂ (fun x y : ℤ => x+y) endpointPair12At666 totalAt684).trans (by decide))
  have totalAt648 : pairEndpointPart 0 ⟨6, by decide⟩ 648 61 = 10549010836 :=
    (pairEndpoint_split 0 ⟨6, by decide⟩ 648 18 43).trans
      ((congrArg₂ (fun x y : ℤ => x+y) endpointPair12At648 totalAt666).trans (by decide))
  have totalAt630 : pairEndpointPart 0 ⟨6, by decide⟩ 630 79 = 14324441930 :=
    (pairEndpoint_split 0 ⟨6, by decide⟩ 630 18 61).trans
      ((congrArg₂ (fun x y : ℤ => x+y) endpointPair12At630 totalAt648).trans (by decide))
  have totalAt612 : pairEndpointPart 0 ⟨6, by decide⟩ 612 97 = 20456952526 :=
    (pairEndpoint_split 0 ⟨6, by decide⟩ 612 18 79).trans
      ((congrArg₂ (fun x y : ℤ => x+y) endpointPair12At612 totalAt630).trans (by decide))
  have totalAt594 : pairEndpointPart 0 ⟨6, by decide⟩ 594 115 = 23470612588 :=
    (pairEndpoint_split 0 ⟨6, by decide⟩ 594 18 97).trans
      ((congrArg₂ (fun x y : ℤ => x+y) endpointPair12At594 totalAt612).trans (by decide))
  have totalAt576 : pairEndpointPart 0 ⟨6, by decide⟩ 576 133 = 30644803175 :=
    (pairEndpoint_split 0 ⟨6, by decide⟩ 576 18 115).trans
      ((congrArg₂ (fun x y : ℤ => x+y) endpointPair12At576 totalAt594).trans (by decide))
  have totalAt558 : pairEndpointPart 0 ⟨6, by decide⟩ 558 151 = 33936953034 :=
    (pairEndpoint_split 0 ⟨6, by decide⟩ 558 18 133).trans
      ((congrArg₂ (fun x y : ℤ => x+y) endpointPair12At558 totalAt576).trans (by decide))
  have totalAt540 : pairEndpointPart 0 ⟨6, by decide⟩ 540 169 = 42654927723 :=
    (pairEndpoint_split 0 ⟨6, by decide⟩ 540 18 151).trans
      ((congrArg₂ (fun x y : ℤ => x+y) endpointPair12At540 totalAt558).trans (by decide))
  have totalAt522 : pairEndpointPart 0 ⟨6, by decide⟩ 522 187 = 45763535308 :=
    (pairEndpoint_split 0 ⟨6, by decide⟩ 522 18 169).trans
      ((congrArg₂ (fun x y : ℤ => x+y) endpointPair12At522 totalAt540).trans (by decide))
  have totalAt504 : pairEndpointPart 0 ⟨6, by decide⟩ 504 205 = 54904792948 :=
    (pairEndpoint_split 0 ⟨6, by decide⟩ 504 18 187).trans
      ((congrArg₂ (fun x y : ℤ => x+y) endpointPair12At504 totalAt522).trans (by decide))
  have totalAt486 : pairEndpointPart 0 ⟨6, by decide⟩ 486 223 = 59073234625 :=
    (pairEndpoint_split 0 ⟨6, by decide⟩ 486 18 205).trans
      ((congrArg₂ (fun x y : ℤ => x+y) endpointPair12At486 totalAt504).trans (by decide))
  have totalAt468 : pairEndpointPart 0 ⟨6, by decide⟩ 468 241 = 66594171266 :=
    (pairEndpoint_split 0 ⟨6, by decide⟩ 468 18 223).trans
      ((congrArg₂ (fun x y : ℤ => x+y) endpointPair12At468 totalAt486).trans (by decide))
  have totalAt450 : pairEndpointPart 0 ⟨6, by decide⟩ 450 259 = 75105037118 :=
    (pairEndpoint_split 0 ⟨6, by decide⟩ 450 18 241).trans
      ((congrArg₂ (fun x y : ℤ => x+y) endpointPair12At450 totalAt468).trans (by decide))
  have totalAt432 : pairEndpointPart 0 ⟨6, by decide⟩ 432 277 = 79760268452 :=
    (pairEndpoint_split 0 ⟨6, by decide⟩ 432 18 259).trans
      ((congrArg₂ (fun x y : ℤ => x+y) endpointPair12At432 totalAt450).trans (by decide))
  have totalAt414 : pairEndpointPart 0 ⟨6, by decide⟩ 414 295 = 90903995107 :=
    (pairEndpoint_split 0 ⟨6, by decide⟩ 414 18 277).trans
      ((congrArg₂ (fun x y : ℤ => x+y) endpointPair12At414 totalAt432).trans (by decide))
  have totalAt396 : pairEndpointPart 0 ⟨6, by decide⟩ 396 313 = 96857243985 :=
    (pairEndpoint_split 0 ⟨6, by decide⟩ 396 18 295).trans
      ((congrArg₂ (fun x y : ℤ => x+y) endpointPair12At396 totalAt414).trans (by decide))
  have totalAt378 : pairEndpointPart 0 ⟨6, by decide⟩ 378 331 = 103736949951 :=
    (pairEndpoint_split 0 ⟨6, by decide⟩ 378 18 313).trans
      ((congrArg₂ (fun x y : ℤ => x+y) endpointPair12At378 totalAt396).trans (by decide))
  have totalAt360 : pairEndpointPart 0 ⟨6, by decide⟩ 360 349 = 117684915876 :=
    (pairEndpoint_split 0 ⟨6, by decide⟩ 360 18 331).trans
      ((congrArg₂ (fun x y : ℤ => x+y) endpointPair12At360 totalAt378).trans (by decide))
  have totalAt342 : pairEndpointPart 0 ⟨6, by decide⟩ 342 367 = 121827267221 :=
    (pairEndpoint_split 0 ⟨6, by decide⟩ 342 18 349).trans
      ((congrArg₂ (fun x y : ℤ => x+y) endpointPair12At342 totalAt360).trans (by decide))
  have totalAt324 : pairEndpointPart 0 ⟨6, by decide⟩ 324 385 = 129550953392 :=
    (pairEndpoint_split 0 ⟨6, by decide⟩ 324 18 367).trans
      ((congrArg₂ (fun x y : ℤ => x+y) endpointPair12At324 totalAt342).trans (by decide))
  have totalAt306 : pairEndpointPart 0 ⟨6, by decide⟩ 306 403 = 144647853002 :=
    (pairEndpoint_split 0 ⟨6, by decide⟩ 306 18 385).trans
      ((congrArg₂ (fun x y : ℤ => x+y) endpointPair12At306 totalAt324).trans (by decide))
  have totalAt288 : pairEndpointPart 0 ⟨6, by decide⟩ 288 421 = 149977670603 :=
    (pairEndpoint_split 0 ⟨6, by decide⟩ 288 18 403).trans
      ((congrArg₂ (fun x y : ℤ => x+y) endpointPair12At288 totalAt306).trans (by decide))
  have totalAt270 : pairEndpointPart 0 ⟨6, by decide⟩ 270 439 = 157643554888 :=
    (pairEndpoint_split 0 ⟨6, by decide⟩ 270 18 421).trans
      ((congrArg₂ (fun x y : ℤ => x+y) endpointPair12At270 totalAt288).trans (by decide))
  have totalAt252 : pairEndpointPart 0 ⟨6, by decide⟩ 252 457 = 172565540614 :=
    (pairEndpoint_split 0 ⟨6, by decide⟩ 252 18 439).trans
      ((congrArg₂ (fun x y : ℤ => x+y) endpointPair12At252 totalAt270).trans (by decide))
  have totalAt234 : pairEndpointPart 0 ⟨6, by decide⟩ 234 475 = 181727550888 :=
    (pairEndpoint_split 0 ⟨6, by decide⟩ 234 18 457).trans
      ((congrArg₂ (fun x y : ℤ => x+y) endpointPair12At234 totalAt252).trans (by decide))
  have totalAt216 : pairEndpointPart 0 ⟨6, by decide⟩ 216 493 = 187865911476 :=
    (pairEndpoint_split 0 ⟨6, by decide⟩ 216 18 475).trans
      ((congrArg₂ (fun x y : ℤ => x+y) endpointPair12At216 totalAt234).trans (by decide))
  have totalAt198 : pairEndpointPart 0 ⟨6, by decide⟩ 198 511 = 200766378856 :=
    (pairEndpoint_split 0 ⟨6, by decide⟩ 198 18 493).trans
      ((congrArg₂ (fun x y : ℤ => x+y) endpointPair12At198 totalAt216).trans (by decide))
  have totalAt180 : pairEndpointPart 0 ⟨6, by decide⟩ 180 529 = 214521545695 :=
    (pairEndpoint_split 0 ⟨6, by decide⟩ 180 18 511).trans
      ((congrArg₂ (fun x y : ℤ => x+y) endpointPair12At180 totalAt198).trans (by decide))
  have totalAt162 : pairEndpointPart 0 ⟨6, by decide⟩ 162 547 = 219346909300 :=
    (pairEndpoint_split 0 ⟨6, by decide⟩ 162 18 529).trans
      ((congrArg₂ (fun x y : ℤ => x+y) endpointPair12At162 totalAt180).trans (by decide))
  have totalAt144 : pairEndpointPart 0 ⟨6, by decide⟩ 144 565 = 230476313969 :=
    (pairEndpoint_split 0 ⟨6, by decide⟩ 144 18 547).trans
      ((congrArg₂ (fun x y : ℤ => x+y) endpointPair12At144 totalAt162).trans (by decide))
  have totalAt126 : pairEndpointPart 0 ⟨6, by decide⟩ 126 583 = 249860938870 :=
    (pairEndpoint_split 0 ⟨6, by decide⟩ 126 18 565).trans
      ((congrArg₂ (fun x y : ℤ => x+y) endpointPair12At126 totalAt144).trans (by decide))
  have totalAt108 : pairEndpointPart 0 ⟨6, by decide⟩ 108 601 = 252735807398 :=
    (pairEndpoint_split 0 ⟨6, by decide⟩ 108 18 583).trans
      ((congrArg₂ (fun x y : ℤ => x+y) endpointPair12At108 totalAt126).trans (by decide))
  have totalAt90 : pairEndpointPart 0 ⟨6, by decide⟩ 90 619 = 261455427054 :=
    (pairEndpoint_split 0 ⟨6, by decide⟩ 90 18 601).trans
      ((congrArg₂ (fun x y : ℤ => x+y) endpointPair12At90 totalAt108).trans (by decide))
  have totalAt72 : pairEndpointPart 0 ⟨6, by decide⟩ 72 637 = 277671434198 :=
    (pairEndpoint_split 0 ⟨6, by decide⟩ 72 18 619).trans
      ((congrArg₂ (fun x y : ℤ => x+y) endpointPair12At72 totalAt90).trans (by decide))
  have totalAt54 : pairEndpointPart 0 ⟨6, by decide⟩ 54 655 = 288127632179 :=
    (pairEndpoint_split 0 ⟨6, by decide⟩ 54 18 637).trans
      ((congrArg₂ (fun x y : ℤ => x+y) endpointPair12At54 totalAt72).trans (by decide))
  have totalAt36 : pairEndpointPart 0 ⟨6, by decide⟩ 36 673 = 289741368830 :=
    (pairEndpoint_split 0 ⟨6, by decide⟩ 36 18 655).trans
      ((congrArg₂ (fun x y : ℤ => x+y) endpointPair12At36 totalAt54).trans (by decide))
  have totalAt18 : pairEndpointPart 0 ⟨6, by decide⟩ 18 691 = 293067623683 :=
    (pairEndpoint_split 0 ⟨6, by decide⟩ 18 18 673).trans
      ((congrArg₂ (fun x y : ℤ => x+y) endpointPair12At18 totalAt36).trans (by decide))
  have totalAt0 : pairEndpointPart 0 ⟨6, by decide⟩ 0 709 = 298676733193 :=
    (pairEndpoint_split 0 ⟨6, by decide⟩ 0 18 691).trans
      ((congrArg₂ (fun x y : ℤ => x+y) endpointPair12At0 totalAt18).trans (by decide))
  exact (pairEndpoint_whole 0 ⟨6, by decide⟩).symm.trans totalAt0

private theorem checkedCost12 : signedEndpointCost 0 ⟨6, by decide⟩=8517236042546825 := by
  change (1045:ℤ)*((analyticMarkedFor packedPower 12:ℤ)-analyticPairWord 0 ⟨6, by decide⟩)=8517236042546825
  exact (congrArg₂ (fun mark : ℕ => fun refund : ℤ => (1045:ℤ)*((mark:ℤ)-refund))
    endpointMarkTotal12 endpointPairTotal12).trans (by decide)

private theorem endpointMarkTotal1 : analyticMarkedFor packedPower 1=8431121029969 := by
  have totalAt235 : markedEndpointPart 1 235 3 = 50393523392 :=
    endpointMark1At235
  have totalAt231 : markedEndpointPart 1 231 7 = 117260225776 :=
    certifiedMarkedConcat 1 231 4 3
      66866702384 50393523392 117260225776
      endpointMark1At231 totalAt235 (by decide)
  have totalAt227 : markedEndpointPart 1 227 11 = 183994963707 :=
    certifiedMarkedConcat 1 227 4 7
      66734737931 117260225776 183994963707
      endpointMark1At227 totalAt231 (by decide)
  have totalAt223 : markedEndpointPart 1 223 15 = 250745860571 :=
    certifiedMarkedConcat 1 223 4 11
      66750896864 183994963707 250745860571
      endpointMark1At223 totalAt227 (by decide)
  have totalAt219 : markedEndpointPart 1 219 19 = 317767668306 :=
    certifiedMarkedConcat 1 219 4 15
      67021807735 250745860571 317767668306
      endpointMark1At219 totalAt223 (by decide)
  have totalAt217 : markedEndpointPart 1 217 21 = 351428014546 :=
    certifiedMarkedConcat 1 217 2 19
      33660346240 317767668306 351428014546
      endpointMark1At217 totalAt219 (by decide)
  have totalAt215 : markedEndpointPart 1 215 23 = 385197310023 :=
    certifiedMarkedConcat 1 215 2 21
      33769295477 351428014546 385197310023
      endpointMark1At215 totalAt217 (by decide)
  have totalAt213 : markedEndpointPart 1 213 25 = 419112499515 :=
    certifiedMarkedConcat 1 213 2 23
      33915189492 385197310023 419112499515
      endpointMark1At213 totalAt215 (by decide)
  have totalAt211 : markedEndpointPart 1 211 27 = 453264659402 :=
    certifiedMarkedConcat 1 211 2 25
      34152159887 419112499515 453264659402
      endpointMark1At211 totalAt213 (by decide)
  have totalAt209 : markedEndpointPart 1 209 29 = 487882349589 :=
    certifiedMarkedConcat 1 209 2 27
      34617690187 453264659402 487882349589
      endpointMark1At209 totalAt211 (by decide)
  have totalAt207 : markedEndpointPart 1 207 31 = 523348140401 :=
    certifiedMarkedConcat 1 207 2 29
      35465790812 487882349589 523348140401
      endpointMark1At207 totalAt209 (by decide)
  have totalAt205 : markedEndpointPart 1 205 33 = 559887443031 :=
    certifiedMarkedConcat 1 205 2 31
      36539302630 523348140401 559887443031
      endpointMark1At205 totalAt207 (by decide)
  have totalAt203 : markedEndpointPart 1 203 35 = 597650980259 :=
    certifiedMarkedConcat 1 203 2 33
      37763537228 559887443031 597650980259
      endpointMark1At203 totalAt205 (by decide)
  have totalAt201 : markedEndpointPart 1 201 37 = 636656617190 :=
    certifiedMarkedConcat 1 201 2 35
      39005636931 597650980259 636656617190
      endpointMark1At201 totalAt203 (by decide)
  have totalAt199 : markedEndpointPart 1 199 39 = 676862069645 :=
    certifiedMarkedConcat 1 199 2 37
      40205452455 636656617190 676862069645
      endpointMark1At199 totalAt201 (by decide)
  have totalAt197 : markedEndpointPart 1 197 41 = 718219107966 :=
    certifiedMarkedConcat 1 197 2 39
      41357038321 676862069645 718219107966
      endpointMark1At197 totalAt199 (by decide)
  have totalAt195 : markedEndpointPart 1 195 43 = 760711550745 :=
    certifiedMarkedConcat 1 195 2 41
      42492442779 718219107966 760711550745
      endpointMark1At195 totalAt197 (by decide)
  have totalAt193 : markedEndpointPart 1 193 45 = 804303682140 :=
    certifiedMarkedConcat 1 193 2 43
      43592131395 760711550745 804303682140
      endpointMark1At193 totalAt195 (by decide)
  have totalAt191 : markedEndpointPart 1 191 47 = 848994826101 :=
    certifiedMarkedConcat 1 191 2 45
      44691143961 804303682140 848994826101
      endpointMark1At191 totalAt193 (by decide)
  have totalAt189 : markedEndpointPart 1 189 49 = 894775543850 :=
    certifiedMarkedConcat 1 189 2 47
      45780717749 848994826101 894775543850
      endpointMark1At189 totalAt191 (by decide)
  have totalAt187 : markedEndpointPart 1 187 51 = 941720457287 :=
    certifiedMarkedConcat 1 187 2 49
      46944913437 894775543850 941720457287
      endpointMark1At187 totalAt189 (by decide)
  have totalAt185 : markedEndpointPart 1 185 53 = 989765015081 :=
    certifiedMarkedConcat 1 185 2 51
      48044557794 941720457287 989765015081
      endpointMark1At185 totalAt187 (by decide)
  have totalAt183 : markedEndpointPart 1 183 55 = 1038781982273 :=
    certifiedMarkedConcat 1 183 2 53
      49016967192 989765015081 1038781982273
      endpointMark1At183 totalAt185 (by decide)
  have totalAt179 : markedEndpointPart 1 179 59 = 1140113155942 :=
    certifiedMarkedConcat 1 179 4 55
      101331173669 1038781982273 1140113155942
      endpointMark1At179 totalAt183 (by decide)
  have totalAt175 : markedEndpointPart 1 175 63 = 1245881248383 :=
    certifiedMarkedConcat 1 175 4 59
      105768092441 1140113155942 1245881248383
      endpointMark1At175 totalAt179 (by decide)
  have totalAt171 : markedEndpointPart 1 171 67 = 1356167705803 :=
    certifiedMarkedConcat 1 171 4 63
      110286457420 1245881248383 1356167705803
      endpointMark1At171 totalAt175 (by decide)
  have totalAt167 : markedEndpointPart 1 167 71 = 1471071090913 :=
    certifiedMarkedConcat 1 167 4 67
      114903385110 1356167705803 1471071090913
      endpointMark1At167 totalAt171 (by decide)
  have totalAt163 : markedEndpointPart 1 163 75 = 1590698795198 :=
    certifiedMarkedConcat 1 163 4 71
      119627704285 1471071090913 1590698795198
      endpointMark1At163 totalAt167 (by decide)
  have totalAt159 : markedEndpointPart 1 159 79 = 1715180133639 :=
    certifiedMarkedConcat 1 159 4 75
      124481338441 1590698795198 1715180133639
      endpointMark1At159 totalAt163 (by decide)
  have totalAt155 : markedEndpointPart 1 155 83 = 1844679671787 :=
    certifiedMarkedConcat 1 155 4 79
      129499538148 1715180133639 1844679671787
      endpointMark1At155 totalAt159 (by decide)
  have totalAt151 : markedEndpointPart 1 151 87 = 1979359660697 :=
    certifiedMarkedConcat 1 151 4 83
      134679988910 1844679671787 1979359660697
      endpointMark1At151 totalAt155 (by decide)
  have totalAt147 : markedEndpointPart 1 147 91 = 2119406089079 :=
    certifiedMarkedConcat 1 147 4 87
      140046428382 1979359660697 2119406089079
      endpointMark1At147 totalAt151 (by decide)
  have totalAt143 : markedEndpointPart 1 143 95 = 2265022059560 :=
    certifiedMarkedConcat 1 143 4 91
      145615970481 2119406089079 2265022059560
      endpointMark1At143 totalAt147 (by decide)
  have totalAt139 : markedEndpointPart 1 139 99 = 2416262227066 :=
    certifiedMarkedConcat 1 139 4 95
      151240167506 2265022059560 2416262227066
      endpointMark1At139 totalAt143 (by decide)
  have totalAt135 : markedEndpointPart 1 135 103 = 2572219645532 :=
    certifiedMarkedConcat 1 135 4 99
      155957418466 2416262227066 2572219645532
      endpointMark1At135 totalAt139 (by decide)
  have totalAt131 : markedEndpointPart 1 131 107 = 2732603439335 :=
    certifiedMarkedConcat 1 131 4 103
      160383793803 2572219645532 2732603439335
      endpointMark1At131 totalAt135 (by decide)
  have totalAt127 : markedEndpointPart 1 127 111 = 2897649748933 :=
    certifiedMarkedConcat 1 127 4 107
      165046309598 2732603439335 2897649748933
      endpointMark1At127 totalAt131 (by decide)
  have totalAt123 : markedEndpointPart 1 123 115 = 3067951267517 :=
    certifiedMarkedConcat 1 123 4 111
      170301518584 2897649748933 3067951267517
      endpointMark1At123 totalAt127 (by decide)
  have totalAt119 : markedEndpointPart 1 119 119 = 3244520204499 :=
    certifiedMarkedConcat 1 119 4 115
      176568936982 3067951267517 3244520204499
      endpointMark1At119 totalAt123 (by decide)
  have totalAt115 : markedEndpointPart 1 115 123 = 3428377277144 :=
    certifiedMarkedConcat 1 115 4 119
      183857072645 3244520204499 3428377277144
      endpointMark1At115 totalAt119 (by decide)
  have totalAt111 : markedEndpointPart 1 111 127 = 3620549354607 :=
    certifiedMarkedConcat 1 111 4 123
      192172077463 3428377277144 3620549354607
      endpointMark1At111 totalAt115 (by decide)
  have totalAt107 : markedEndpointPart 1 107 131 = 3822106617286 :=
    certifiedMarkedConcat 1 107 4 127
      201557262679 3620549354607 3822106617286
      endpointMark1At107 totalAt111 (by decide)
  have totalAt103 : markedEndpointPart 1 103 135 = 4034168056517 :=
    certifiedMarkedConcat 1 103 4 131
      212061439231 3822106617286 4034168056517
      endpointMark1At103 totalAt107 (by decide)
  have totalAt99 : markedEndpointPart 1 99 139 = 4257929453108 :=
    certifiedMarkedConcat 1 99 4 135
      223761396591 4034168056517 4257929453108
      endpointMark1At99 totalAt103 (by decide)
  have totalAt97 : markedEndpointPart 1 97 141 = 4374598891714 :=
    certifiedMarkedConcat 1 97 2 139
      116669438606 4257929453108 4374598891714
      endpointMark1At97 totalAt99 (by decide)
  have totalAt95 : markedEndpointPart 1 95 143 = 4494674543671 :=
    certifiedMarkedConcat 1 95 2 141
      120075651957 4374598891714 4494674543671
      endpointMark1At95 totalAt97 (by decide)
  have totalAt93 : markedEndpointPart 1 93 145 = 4618347240237 :=
    certifiedMarkedConcat 1 93 2 143
      123672696566 4494674543671 4618347240237
      endpointMark1At93 totalAt95 (by decide)
  have totalAt91 : markedEndpointPart 1 91 147 = 4745801721536 :=
    certifiedMarkedConcat 1 91 2 145
      127454481299 4618347240237 4745801721536
      endpointMark1At91 totalAt93 (by decide)
  have totalAt89 : markedEndpointPart 1 89 149 = 4877235293024 :=
    certifiedMarkedConcat 1 89 2 147
      131433571488 4745801721536 4877235293024
      endpointMark1At89 totalAt91 (by decide)
  have totalAt87 : markedEndpointPart 1 87 151 = 5012864068648 :=
    certifiedMarkedConcat 1 87 2 149
      135628775624 4877235293024 5012864068648
      endpointMark1At87 totalAt89 (by decide)
  have totalAt85 : markedEndpointPart 1 85 153 = 5152901728515 :=
    certifiedMarkedConcat 1 85 2 151
      140037659867 5012864068648 5152901728515
      endpointMark1At85 totalAt87 (by decide)
  have totalAt83 : markedEndpointPart 1 83 155 = 5297594349595 :=
    certifiedMarkedConcat 1 83 2 153
      144692621080 5152901728515 5297594349595
      endpointMark1At83 totalAt85 (by decide)
  have totalAt81 : markedEndpointPart 1 81 157 = 5447191565283 :=
    certifiedMarkedConcat 1 81 2 155
      149597215688 5297594349595 5447191565283
      endpointMark1At81 totalAt83 (by decide)
  have totalAt79 : markedEndpointPart 1 79 159 = 5601979023100 :=
    certifiedMarkedConcat 1 79 2 157
      154787457817 5447191565283 5601979023100
      endpointMark1At79 totalAt81 (by decide)
  have totalAt77 : markedEndpointPart 1 77 161 = 5762268304159 :=
    certifiedMarkedConcat 1 77 2 159
      160289281059 5601979023100 5762268304159
      endpointMark1At77 totalAt79 (by decide)
  have totalAt75 : markedEndpointPart 1 75 163 = 5928405711621 :=
    certifiedMarkedConcat 1 75 2 161
      166137407462 5762268304159 5928405711621
      endpointMark1At75 totalAt77 (by decide)
  have totalAt73 : markedEndpointPart 1 73 165 = 6100754542350 :=
    certifiedMarkedConcat 1 73 2 163
      172348830729 5928405711621 6100754542350
      endpointMark1At73 totalAt75 (by decide)
  have totalAt71 : markedEndpointPart 1 71 167 = 6279679408952 :=
    certifiedMarkedConcat 1 71 2 165
      178924866602 6100754542350 6279679408952
      endpointMark1At71 totalAt73 (by decide)
  have totalAt69 : markedEndpointPart 1 69 169 = 6465565692010 :=
    certifiedMarkedConcat 1 69 2 167
      185886283058 6279679408952 6465565692010
      endpointMark1At69 totalAt71 (by decide)
  have totalAt67 : markedEndpointPart 1 67 171 = 6658828740566 :=
    certifiedMarkedConcat 1 67 2 169
      193263048556 6465565692010 6658828740566
      endpointMark1At67 totalAt69 (by decide)
  have totalAt63 : markedEndpointPart 1 63 175 = 7069329468896 :=
    certifiedMarkedConcat 1 63 4 171
      410500728330 6658828740566 7069329468896
      endpointMark1At63 totalAt67 (by decide)
  have totalAt59 : markedEndpointPart 1 59 179 = 7515320033058 :=
    certifiedMarkedConcat 1 59 4 175
      445990564162 7069329468896 7515320033058
      endpointMark1At59 totalAt63 (by decide)
  have totalAt55 : markedEndpointPart 1 55 183 = 8001807852902 :=
    certifiedMarkedConcat 1 55 4 179
      486487819844 7515320033058 8001807852902
      endpointMark1At55 totalAt59 (by decide)
  have totalAt51 : markedEndpointPart 1 51 187 = 8431121029969 :=
    certifiedMarkedConcat 1 51 4 183
      429313177067 8001807852902 8431121029969
      endpointMark1At51 totalAt55 (by decide)
  exact (markedEndpoint_whole 1).symm.trans totalAt51

private theorem endpointPairTotal1 : analyticPairWord 1 ⟨0, by decide⟩=290530017388 := by
  have totalAt702 : pairEndpointPart 1 ⟨0, by decide⟩ 702 7 = 389303121 :=
    endpointPair1At702
  have totalAt684 : pairEndpointPart 1 ⟨0, by decide⟩ 684 25 = 3145912540 :=
    (pairEndpoint_split 1 ⟨0, by decide⟩ 684 18 7).trans
      ((congrArg₂ (fun x y : ℤ => x+y) endpointPair1At684 totalAt702).trans (by decide))
  have totalAt666 : pairEndpointPart 1 ⟨0, by decide⟩ 666 43 = 7036283437 :=
    (pairEndpoint_split 1 ⟨0, by decide⟩ 666 18 25).trans
      ((congrArg₂ (fun x y : ℤ => x+y) endpointPair1At666 totalAt684).trans (by decide))
  have totalAt648 : pairEndpointPart 1 ⟨0, by decide⟩ 648 61 = 9913667807 :=
    (pairEndpoint_split 1 ⟨0, by decide⟩ 648 18 43).trans
      ((congrArg₂ (fun x y : ℤ => x+y) endpointPair1At648 totalAt666).trans (by decide))
  have totalAt630 : pairEndpointPart 1 ⟨0, by decide⟩ 630 79 = 13487846791 :=
    (pairEndpoint_split 1 ⟨0, by decide⟩ 630 18 61).trans
      ((congrArg₂ (fun x y : ℤ => x+y) endpointPair1At630 totalAt648).trans (by decide))
  have totalAt612 : pairEndpointPart 1 ⟨0, by decide⟩ 612 97 = 19388919027 :=
    (pairEndpoint_split 1 ⟨0, by decide⟩ 612 18 79).trans
      ((congrArg₂ (fun x y : ℤ => x+y) endpointPair1At612 totalAt630).trans (by decide))
  have totalAt594 : pairEndpointPart 1 ⟨0, by decide⟩ 594 115 = 22228337942 :=
    (pairEndpoint_split 1 ⟨0, by decide⟩ 594 18 97).trans
      ((congrArg₂ (fun x y : ℤ => x+y) endpointPair1At594 totalAt612).trans (by decide))
  have totalAt576 : pairEndpointPart 1 ⟨0, by decide⟩ 576 133 = 29223916217 :=
    (pairEndpoint_split 1 ⟨0, by decide⟩ 576 18 115).trans
      ((congrArg₂ (fun x y : ℤ => x+y) endpointPair1At576 totalAt594).trans (by decide))
  have totalAt558 : pairEndpointPart 1 ⟨0, by decide⟩ 558 151 = 32294410431 :=
    (pairEndpoint_split 1 ⟨0, by decide⟩ 558 18 133).trans
      ((congrArg₂ (fun x y : ℤ => x+y) endpointPair1At558 totalAt576).trans (by decide))
  have totalAt540 : pairEndpointPart 1 ⟨0, by decide⟩ 540 169 = 40791130090 :=
    (pairEndpoint_split 1 ⟨0, by decide⟩ 540 18 151).trans
      ((congrArg₂ (fun x y : ℤ => x+y) endpointPair1At540 totalAt558).trans (by decide))
  have totalAt522 : pairEndpointPart 1 ⟨0, by decide⟩ 522 187 = 43718948673 :=
    (pairEndpoint_split 1 ⟨0, by decide⟩ 522 18 169).trans
      ((congrArg₂ (fun x y : ℤ => x+y) endpointPair1At522 totalAt540).trans (by decide))
  have totalAt504 : pairEndpointPart 1 ⟨0, by decide⟩ 504 205 = 52685021474 :=
    (pairEndpoint_split 1 ⟨0, by decide⟩ 504 18 187).trans
      ((congrArg₂ (fun x y : ℤ => x+y) endpointPair1At504 totalAt522).trans (by decide))
  have totalAt486 : pairEndpointPart 1 ⟨0, by decide⟩ 486 223 = 56651931550 :=
    (pairEndpoint_split 1 ⟨0, by decide⟩ 486 18 205).trans
      ((congrArg₂ (fun x y : ℤ => x+y) endpointPair1At486 totalAt504).trans (by decide))
  have totalAt468 : pairEndpointPart 1 ⟨0, by decide⟩ 468 241 = 63942670803 :=
    (pairEndpoint_split 1 ⟨0, by decide⟩ 468 18 223).trans
      ((congrArg₂ (fun x y : ℤ => x+y) endpointPair1At468 totalAt486).trans (by decide))
  have totalAt450 : pairEndpointPart 1 ⟨0, by decide⟩ 450 259 = 72261257427 :=
    (pairEndpoint_split 1 ⟨0, by decide⟩ 450 18 241).trans
      ((congrArg₂ (fun x y : ℤ => x+y) endpointPair1At450 totalAt468).trans (by decide))
  have totalAt432 : pairEndpointPart 1 ⟨0, by decide⟩ 432 277 = 76751503564 :=
    (pairEndpoint_split 1 ⟨0, by decide⟩ 432 18 259).trans
      ((congrArg₂ (fun x y : ℤ => x+y) endpointPair1At432 totalAt450).trans (by decide))
  have totalAt414 : pairEndpointPart 1 ⟨0, by decide⟩ 414 295 = 87717875248 :=
    (pairEndpoint_split 1 ⟨0, by decide⟩ 414 18 277).trans
      ((congrArg₂ (fun x y : ℤ => x+y) endpointPair1At414 totalAt432).trans (by decide))
  have totalAt396 : pairEndpointPart 1 ⟨0, by decide⟩ 396 313 = 93495391106 :=
    (pairEndpoint_split 1 ⟨0, by decide⟩ 396 18 295).trans
      ((congrArg₂ (fun x y : ℤ => x+y) endpointPair1At396 totalAt414).trans (by decide))
  have totalAt378 : pairEndpointPart 1 ⟨0, by decide⟩ 378 331 = 100147303322 :=
    (pairEndpoint_split 1 ⟨0, by decide⟩ 378 18 313).trans
      ((congrArg₂ (fun x y : ℤ => x+y) endpointPair1At378 totalAt396).trans (by decide))
  have totalAt360 : pairEndpointPart 1 ⟨0, by decide⟩ 360 349 = 113928248471 :=
    (pairEndpoint_split 1 ⟨0, by decide⟩ 360 18 331).trans
      ((congrArg₂ (fun x y : ℤ => x+y) endpointPair1At360 totalAt378).trans (by decide))
  have totalAt342 : pairEndpointPart 1 ⟨0, by decide⟩ 342 367 = 117875454300 :=
    (pairEndpoint_split 1 ⟨0, by decide⟩ 342 18 349).trans
      ((congrArg₂ (fun x y : ℤ => x+y) endpointPair1At342 totalAt360).trans (by decide))
  have totalAt324 : pairEndpointPart 1 ⟨0, by decide⟩ 324 385 = 125427635995 :=
    (pairEndpoint_split 1 ⟨0, by decide⟩ 324 18 367).trans
      ((congrArg₂ (fun x y : ℤ => x+y) endpointPair1At324 totalAt342).trans (by decide))
  have totalAt306 : pairEndpointPart 1 ⟨0, by decide⟩ 306 403 = 140375978650 :=
    (pairEndpoint_split 1 ⟨0, by decide⟩ 306 18 385).trans
      ((congrArg₂ (fun x y : ℤ => x+y) endpointPair1At306 totalAt324).trans (by decide))
  have totalAt288 : pairEndpointPart 1 ⟨0, by decide⟩ 288 421 = 145515709731 :=
    (pairEndpoint_split 1 ⟨0, by decide⟩ 288 18 403).trans
      ((congrArg₂ (fun x y : ℤ => x+y) endpointPair1At288 totalAt306).trans (by decide))
  have totalAt270 : pairEndpointPart 1 ⟨0, by decide⟩ 270 439 = 152953022382 :=
    (pairEndpoint_split 1 ⟨0, by decide⟩ 270 18 421).trans
      ((congrArg₂ (fun x y : ℤ => x+y) endpointPair1At270 totalAt288).trans (by decide))
  have totalAt252 : pairEndpointPart 1 ⟨0, by decide⟩ 252 457 = 167694803732 :=
    (pairEndpoint_split 1 ⟨0, by decide⟩ 252 18 439).trans
      ((congrArg₂ (fun x y : ℤ => x+y) endpointPair1At252 totalAt270).trans (by decide))
  have totalAt234 : pairEndpointPart 1 ⟨0, by decide⟩ 234 475 = 175441683948 :=
    (pairEndpoint_split 1 ⟨0, by decide⟩ 234 18 457).trans
      ((congrArg₂ (fun x y : ℤ => x+y) endpointPair1At234 totalAt252).trans (by decide))
  have totalAt216 : pairEndpointPart 1 ⟨0, by decide⟩ 216 493 = 181410994425 :=
    (pairEndpoint_split 1 ⟨0, by decide⟩ 216 18 475).trans
      ((congrArg₂ (fun x y : ℤ => x+y) endpointPair1At216 totalAt234).trans (by decide))
  have totalAt198 : pairEndpointPart 1 ⟨0, by decide⟩ 198 511 = 194132954112 :=
    (pairEndpoint_split 1 ⟨0, by decide⟩ 198 18 493).trans
      ((congrArg₂ (fun x y : ℤ => x+y) endpointPair1At198 totalAt216).trans (by decide))
  have totalAt180 : pairEndpointPart 1 ⟨0, by decide⟩ 180 529 = 207747605920 :=
    (pairEndpoint_split 1 ⟨0, by decide⟩ 180 18 511).trans
      ((congrArg₂ (fun x y : ℤ => x+y) endpointPair1At180 totalAt198).trans (by decide))
  have totalAt162 : pairEndpointPart 1 ⟨0, by decide⟩ 162 547 = 212348560503 :=
    (pairEndpoint_split 1 ⟨0, by decide⟩ 162 18 529).trans
      ((congrArg₂ (fun x y : ℤ => x+y) endpointPair1At162 totalAt180).trans (by decide))
  have totalAt144 : pairEndpointPart 1 ⟨0, by decide⟩ 144 565 = 223261459849 :=
    (pairEndpoint_split 1 ⟨0, by decide⟩ 144 18 547).trans
      ((congrArg₂ (fun x y : ℤ => x+y) endpointPair1At144 totalAt162).trans (by decide))
  have totalAt126 : pairEndpointPart 1 ⟨0, by decide⟩ 126 583 = 242521690081 :=
    (pairEndpoint_split 1 ⟨0, by decide⟩ 126 18 565).trans
      ((congrArg₂ (fun x y : ℤ => x+y) endpointPair1At126 totalAt144).trans (by decide))
  have totalAt108 : pairEndpointPart 1 ⟨0, by decide⟩ 108 601 = 245154028807 :=
    (pairEndpoint_split 1 ⟨0, by decide⟩ 108 18 583).trans
      ((congrArg₂ (fun x y : ℤ => x+y) endpointPair1At108 totalAt126).trans (by decide))
  have totalAt90 : pairEndpointPart 1 ⟨0, by decide⟩ 90 619 = 253699230959 :=
    (pairEndpoint_split 1 ⟨0, by decide⟩ 90 18 601).trans
      ((congrArg₂ (fun x y : ℤ => x+y) endpointPair1At90 totalAt108).trans (by decide))
  have totalAt72 : pairEndpointPart 1 ⟨0, by decide⟩ 72 637 = 269734059802 :=
    (pairEndpoint_split 1 ⟨0, by decide⟩ 72 18 619).trans
      ((congrArg₂ (fun x y : ℤ => x+y) endpointPair1At72 totalAt90).trans (by decide))
  have totalAt54 : pairEndpointPart 1 ⟨0, by decide⟩ 54 655 = 280122768595 :=
    (pairEndpoint_split 1 ⟨0, by decide⟩ 54 18 637).trans
      ((congrArg₂ (fun x y : ℤ => x+y) endpointPair1At54 totalAt72).trans (by decide))
  have totalAt36 : pairEndpointPart 1 ⟨0, by decide⟩ 36 673 = 281678515031 :=
    (pairEndpoint_split 1 ⟨0, by decide⟩ 36 18 655).trans
      ((congrArg₂ (fun x y : ℤ => x+y) endpointPair1At36 totalAt54).trans (by decide))
  have totalAt18 : pairEndpointPart 1 ⟨0, by decide⟩ 18 691 = 284951352421 :=
    (pairEndpoint_split 1 ⟨0, by decide⟩ 18 18 673).trans
      ((congrArg₂ (fun x y : ℤ => x+y) endpointPair1At18 totalAt36).trans (by decide))
  have totalAt0 : pairEndpointPart 1 ⟨0, by decide⟩ 0 709 = 290530017388 :=
    (pairEndpoint_split 1 ⟨0, by decide⟩ 0 18 691).trans
      ((congrArg₂ (fun x y : ℤ => x+y) endpointPair1At0 totalAt18).trans (by decide))
  exact (pairEndpoint_whole 1 ⟨0, by decide⟩).symm.trans totalAt0

private theorem checkedCost1 : signedEndpointCost 1 ⟨0, by decide⟩=8458074062071659 := by
  change (1039:ℤ)*((analyticMarkedFor packedPower 1:ℤ)-analyticPairWord 1 ⟨0, by decide⟩)=8458074062071659
  exact (congrArg₂ (fun mark : ℕ => fun refund : ℤ => (1039:ℤ)*((mark:ℤ)-refund))
    endpointMarkTotal1 endpointPairTotal1).trans (by decide)

private theorem endpointMarkTotal13 : analyticMarkedFor packedPower 13=8446851822951 := by
  have totalAt235 : markedEndpointPart 13 235 3 = 51335704081 :=
    endpointMark13At235
  have totalAt231 : markedEndpointPart 13 231 7 = 118787347924 :=
    certifiedMarkedConcat 13 231 4 3
      67451643843 51335704081 118787347924
      endpointMark13At231 totalAt235 (by decide)
  have totalAt227 : markedEndpointPart 13 227 11 = 186160127641 :=
    certifiedMarkedConcat 13 227 4 7
      67372779717 118787347924 186160127641
      endpointMark13At227 totalAt231 (by decide)
  have totalAt223 : markedEndpointPart 13 223 15 = 253357121311 :=
    certifiedMarkedConcat 13 223 4 11
      67196993670 186160127641 253357121311
      endpointMark13At223 totalAt227 (by decide)
  have totalAt219 : markedEndpointPart 13 219 19 = 320829824958 :=
    certifiedMarkedConcat 13 219 4 15
      67472703647 253357121311 320829824958
      endpointMark13At219 totalAt223 (by decide)
  have totalAt217 : markedEndpointPart 13 217 21 = 354757878983 :=
    certifiedMarkedConcat 13 217 2 19
      33928054025 320829824958 354757878983
      endpointMark13At217 totalAt219 (by decide)
  have totalAt215 : markedEndpointPart 13 215 23 = 388746144569 :=
    certifiedMarkedConcat 13 215 2 21
      33988265586 354757878983 388746144569
      endpointMark13At215 totalAt217 (by decide)
  have totalAt213 : markedEndpointPart 13 213 25 = 422823669452 :=
    certifiedMarkedConcat 13 213 2 23
      34077524883 388746144569 422823669452
      endpointMark13At213 totalAt215 (by decide)
  have totalAt211 : markedEndpointPart 13 211 27 = 457173546238 :=
    certifiedMarkedConcat 13 211 2 25
      34349876786 422823669452 457173546238
      endpointMark13At211 totalAt213 (by decide)
  have totalAt209 : markedEndpointPart 13 209 29 = 492024639411 :=
    certifiedMarkedConcat 13 209 2 27
      34851093173 457173546238 492024639411
      endpointMark13At209 totalAt211 (by decide)
  have totalAt207 : markedEndpointPart 13 207 31 = 527882040084 :=
    certifiedMarkedConcat 13 207 2 29
      35857400673 492024639411 527882040084
      endpointMark13At207 totalAt209 (by decide)
  have totalAt205 : markedEndpointPart 13 205 33 = 564831752631 :=
    certifiedMarkedConcat 13 205 2 31
      36949712547 527882040084 564831752631
      endpointMark13At205 totalAt207 (by decide)
  have totalAt203 : markedEndpointPart 13 203 35 = 603040875312 :=
    certifiedMarkedConcat 13 203 2 33
      38209122681 564831752631 603040875312
      endpointMark13At203 totalAt205 (by decide)
  have totalAt201 : markedEndpointPart 13 201 37 = 642511845694 :=
    certifiedMarkedConcat 13 201 2 35
      39470970382 603040875312 642511845694
      endpointMark13At201 totalAt203 (by decide)
  have totalAt199 : markedEndpointPart 13 199 39 = 683111768799 :=
    certifiedMarkedConcat 13 199 2 37
      40599923105 642511845694 683111768799
      endpointMark13At199 totalAt201 (by decide)
  have totalAt197 : markedEndpointPart 13 197 41 = 724812567289 :=
    certifiedMarkedConcat 13 197 2 39
      41700798490 683111768799 724812567289
      endpointMark13At197 totalAt199 (by decide)
  have totalAt195 : markedEndpointPart 13 195 43 = 767613589613 :=
    certifiedMarkedConcat 13 195 2 41
      42801022324 724812567289 767613589613
      endpointMark13At195 totalAt197 (by decide)
  have totalAt193 : markedEndpointPart 13 193 45 = 811496737715 :=
    certifiedMarkedConcat 13 193 2 43
      43883148102 767613589613 811496737715
      endpointMark13At193 totalAt195 (by decide)
  have totalAt191 : markedEndpointPart 13 191 47 = 856468138590 :=
    certifiedMarkedConcat 13 191 2 45
      44971400875 811496737715 856468138590
      endpointMark13At191 totalAt193 (by decide)
  have totalAt189 : markedEndpointPart 13 189 49 = 902523666040 :=
    certifiedMarkedConcat 13 189 2 47
      46055527450 856468138590 902523666040
      endpointMark13At189 totalAt191 (by decide)
  have totalAt187 : markedEndpointPart 13 187 51 = 949575812246 :=
    certifiedMarkedConcat 13 187 2 49
      47052146206 902523666040 949575812246
      endpointMark13At187 totalAt189 (by decide)
  have totalAt185 : markedEndpointPart 13 185 53 = 997852024160 :=
    certifiedMarkedConcat 13 185 2 51
      48276211914 949575812246 997852024160
      endpointMark13At185 totalAt187 (by decide)
  have totalAt183 : markedEndpointPart 13 183 55 = 1047038555799 :=
    certifiedMarkedConcat 13 183 2 53
      49186531639 997852024160 1047038555799
      endpointMark13At183 totalAt185 (by decide)
  have totalAt179 : markedEndpointPart 13 179 59 = 1148728579586 :=
    certifiedMarkedConcat 13 179 4 55
      101690023787 1047038555799 1148728579586
      endpointMark13At179 totalAt183 (by decide)
  have totalAt175 : markedEndpointPart 13 175 63 = 1254895462021 :=
    certifiedMarkedConcat 13 175 4 59
      106166882435 1148728579586 1254895462021
      endpointMark13At175 totalAt179 (by decide)
  have totalAt171 : markedEndpointPart 13 171 67 = 1365491115589 :=
    certifiedMarkedConcat 13 171 4 63
      110595653568 1254895462021 1365491115589
      endpointMark13At171 totalAt175 (by decide)
  have totalAt167 : markedEndpointPart 13 167 71 = 1480612737183 :=
    certifiedMarkedConcat 13 167 4 67
      115121621594 1365491115589 1480612737183
      endpointMark13At167 totalAt171 (by decide)
  have totalAt163 : markedEndpointPart 13 163 75 = 1600373495945 :=
    certifiedMarkedConcat 13 163 4 71
      119760758762 1480612737183 1600373495945
      endpointMark13At163 totalAt167 (by decide)
  have totalAt159 : markedEndpointPart 13 159 79 = 1725045337007 :=
    certifiedMarkedConcat 13 159 4 75
      124671841062 1600373495945 1725045337007
      endpointMark13At159 totalAt163 (by decide)
  have totalAt155 : markedEndpointPart 13 155 83 = 1854647632080 :=
    certifiedMarkedConcat 13 155 4 79
      129602295073 1725045337007 1854647632080
      endpointMark13At155 totalAt159 (by decide)
  have totalAt151 : markedEndpointPart 13 151 87 = 1989489264075 :=
    certifiedMarkedConcat 13 151 4 83
      134841631995 1854647632080 1989489264075
      endpointMark13At151 totalAt155 (by decide)
  have totalAt147 : markedEndpointPart 13 147 91 = 2129614334616 :=
    certifiedMarkedConcat 13 147 4 87
      140125070541 1989489264075 2129614334616
      endpointMark13At147 totalAt151 (by decide)
  have totalAt143 : markedEndpointPart 13 143 95 = 2275230789682 :=
    certifiedMarkedConcat 13 143 4 91
      145616455066 2129614334616 2275230789682
      endpointMark13At143 totalAt147 (by decide)
  have totalAt139 : markedEndpointPart 13 139 99 = 2426492913333 :=
    certifiedMarkedConcat 13 139 4 95
      151262123651 2275230789682 2426492913333
      endpointMark13At139 totalAt143 (by decide)
  have totalAt135 : markedEndpointPart 13 135 103 = 2582086974150 :=
    certifiedMarkedConcat 13 135 4 99
      155594060817 2426492913333 2582086974150
      endpointMark13At135 totalAt139 (by decide)
  have totalAt131 : markedEndpointPart 13 131 107 = 2742190969354 :=
    certifiedMarkedConcat 13 131 4 103
      160103995204 2582086974150 2742190969354
      endpointMark13At131 totalAt135 (by decide)
  have totalAt127 : markedEndpointPart 13 127 111 = 2906929281147 :=
    certifiedMarkedConcat 13 127 4 107
      164738311793 2742190969354 2906929281147
      endpointMark13At127 totalAt131 (by decide)
  have totalAt123 : markedEndpointPart 13 123 115 = 3076964554301 :=
    certifiedMarkedConcat 13 123 4 111
      170035273154 2906929281147 3076964554301
      endpointMark13At123 totalAt127 (by decide)
  have totalAt119 : markedEndpointPart 13 119 119 = 3253430986341 :=
    certifiedMarkedConcat 13 119 4 115
      176466432040 3076964554301 3253430986341
      endpointMark13At119 totalAt123 (by decide)
  have totalAt115 : markedEndpointPart 13 115 123 = 3437323006376 :=
    certifiedMarkedConcat 13 115 4 119
      183892020035 3253430986341 3437323006376
      endpointMark13At115 totalAt119 (by decide)
  have totalAt111 : markedEndpointPart 13 111 127 = 3629566350523 :=
    certifiedMarkedConcat 13 111 4 123
      192243344147 3437323006376 3629566350523
      endpointMark13At111 totalAt115 (by decide)
  have totalAt107 : markedEndpointPart 13 107 131 = 3831303479341 :=
    certifiedMarkedConcat 13 107 4 127
      201737128818 3629566350523 3831303479341
      endpointMark13At107 totalAt111 (by decide)
  have totalAt103 : markedEndpointPart 13 103 135 = 4043572492878 :=
    certifiedMarkedConcat 13 103 4 131
      212269013537 3831303479341 4043572492878
      endpointMark13At103 totalAt107 (by decide)
  have totalAt99 : markedEndpointPart 13 99 139 = 4267629730637 :=
    certifiedMarkedConcat 13 99 4 135
      224057237759 4043572492878 4267629730637
      endpointMark13At99 totalAt103 (by decide)
  have totalAt97 : markedEndpointPart 13 97 141 = 4384505797850 :=
    certifiedMarkedConcat 13 97 2 139
      116876067213 4267629730637 4384505797850
      endpointMark13At97 totalAt99 (by decide)
  have totalAt95 : markedEndpointPart 13 95 143 = 4504744384806 :=
    certifiedMarkedConcat 13 95 2 141
      120238586956 4384505797850 4504744384806
      endpointMark13At95 totalAt97 (by decide)
  have totalAt93 : markedEndpointPart 13 93 145 = 4628631601260 :=
    certifiedMarkedConcat 13 93 2 143
      123887216454 4504744384806 4628631601260
      endpointMark13At93 totalAt95 (by decide)
  have totalAt91 : markedEndpointPart 13 91 147 = 4756259434649 :=
    certifiedMarkedConcat 13 91 2 145
      127627833389 4628631601260 4756259434649
      endpointMark13At91 totalAt93 (by decide)
  have totalAt89 : markedEndpointPart 13 89 149 = 4887915218098 :=
    certifiedMarkedConcat 13 89 2 147
      131655783449 4756259434649 4887915218098
      endpointMark13At89 totalAt91 (by decide)
  have totalAt87 : markedEndpointPart 13 87 151 = 5023768211252 :=
    certifiedMarkedConcat 13 87 2 149
      135852993154 4887915218098 5023768211252
      endpointMark13At87 totalAt89 (by decide)
  have totalAt85 : markedEndpointPart 13 85 153 = 5164035505452 :=
    certifiedMarkedConcat 13 85 2 151
      140267294200 5023768211252 5164035505452
      endpointMark13At85 totalAt87 (by decide)
  have totalAt83 : markedEndpointPart 13 83 155 = 5308993552125 :=
    certifiedMarkedConcat 13 83 2 153
      144958046673 5164035505452 5308993552125
      endpointMark13At83 totalAt85 (by decide)
  have totalAt81 : markedEndpointPart 13 81 157 = 5458823290404 :=
    certifiedMarkedConcat 13 81 2 155
      149829738279 5308993552125 5458823290404
      endpointMark13At81 totalAt83 (by decide)
  have totalAt79 : markedEndpointPart 13 79 159 = 5613865633707 :=
    certifiedMarkedConcat 13 79 2 157
      155042343303 5458823290404 5613865633707
      endpointMark13At79 totalAt81 (by decide)
  have totalAt77 : markedEndpointPart 13 77 161 = 5774411002517 :=
    certifiedMarkedConcat 13 77 2 159
      160545368810 5613865633707 5774411002517
      endpointMark13At77 totalAt79 (by decide)
  have totalAt75 : markedEndpointPart 13 75 163 = 5940841649590 :=
    certifiedMarkedConcat 13 75 2 161
      166430647073 5774411002517 5940841649590
      endpointMark13At75 totalAt77 (by decide)
  have totalAt73 : markedEndpointPart 13 73 165 = 6113498167438 :=
    certifiedMarkedConcat 13 73 2 163
      172656517848 5940841649590 6113498167438
      endpointMark13At73 totalAt75 (by decide)
  have totalAt71 : markedEndpointPart 13 71 167 = 6292704396801 :=
    certifiedMarkedConcat 13 71 2 165
      179206229363 6113498167438 6292704396801
      endpointMark13At71 totalAt73 (by decide)
  have totalAt69 : markedEndpointPart 13 69 169 = 6478874242918 :=
    certifiedMarkedConcat 13 69 2 167
      186169846117 6292704396801 6478874242918
      endpointMark13At69 totalAt71 (by decide)
  have totalAt67 : markedEndpointPart 13 67 171 = 6672421261884 :=
    certifiedMarkedConcat 13 67 2 169
      193547018966 6478874242918 6672421261884
      endpointMark13At67 totalAt69 (by decide)
  have totalAt63 : markedEndpointPart 13 63 175 = 7083488842901 :=
    certifiedMarkedConcat 13 63 4 171
      411067581017 6672421261884 7083488842901
      endpointMark13At63 totalAt67 (by decide)
  have totalAt59 : markedEndpointPart 13 59 179 = 7530043690670 :=
    certifiedMarkedConcat 13 59 4 175
      446554847769 7083488842901 7530043690670
      endpointMark13At59 totalAt63 (by decide)
  have totalAt55 : markedEndpointPart 13 55 183 = 8017092728127 :=
    certifiedMarkedConcat 13 55 4 179
      487049037457 7530043690670 8017092728127
      endpointMark13At55 totalAt59 (by decide)
  have totalAt51 : markedEndpointPart 13 51 187 = 8446851822951 :=
    certifiedMarkedConcat 13 51 4 183
      429759094824 8017092728127 8446851822951
      endpointMark13At51 totalAt55 (by decide)
  exact (markedEndpoint_whole 13).symm.trans totalAt51

private theorem endpointPairTotal13 : analyticPairWord 1 ⟨6, by decide⟩=298283886362 := by
  have totalAt702 : pairEndpointPart 1 ⟨6, by decide⟩ 702 7 = 455382696 :=
    endpointPair13At702
  have totalAt684 : pairEndpointPart 1 ⟨6, by decide⟩ 684 25 = 3410782955 :=
    (pairEndpoint_split 1 ⟨6, by decide⟩ 684 18 7).trans
      ((congrArg₂ (fun x y : ℤ => x+y) endpointPair13At684 totalAt702).trans (by decide))
  have totalAt666 : pairEndpointPart 1 ⟨6, by decide⟩ 666 43 = 7546407189 :=
    (pairEndpoint_split 1 ⟨6, by decide⟩ 666 18 25).trans
      ((congrArg₂ (fun x y : ℤ => x+y) endpointPair13At666 totalAt684).trans (by decide))
  have totalAt648 : pairEndpointPart 1 ⟨6, by decide⟩ 648 61 = 10600185174 :=
    (pairEndpoint_split 1 ⟨6, by decide⟩ 648 18 43).trans
      ((congrArg₂ (fun x y : ℤ => x+y) endpointPair13At648 totalAt666).trans (by decide))
  have totalAt630 : pairEndpointPart 1 ⟨6, by decide⟩ 630 79 = 14392461093 :=
    (pairEndpoint_split 1 ⟨6, by decide⟩ 630 18 61).trans
      ((congrArg₂ (fun x y : ℤ => x+y) endpointPair13At630 totalAt648).trans (by decide))
  have totalAt612 : pairEndpointPart 1 ⟨6, by decide⟩ 612 97 = 20547203093 :=
    (pairEndpoint_split 1 ⟨6, by decide⟩ 612 18 79).trans
      ((congrArg₂ (fun x y : ℤ => x+y) endpointPair13At612 totalAt630).trans (by decide))
  have totalAt594 : pairEndpointPart 1 ⟨6, by decide⟩ 594 115 = 23575226670 :=
    (pairEndpoint_split 1 ⟨6, by decide⟩ 594 18 97).trans
      ((congrArg₂ (fun x y : ℤ => x+y) endpointPair13At594 totalAt612).trans (by decide))
  have totalAt576 : pairEndpointPart 1 ⟨6, by decide⟩ 576 133 = 30770373204 :=
    (pairEndpoint_split 1 ⟨6, by decide⟩ 576 18 115).trans
      ((congrArg₂ (fun x y : ℤ => x+y) endpointPair13At576 totalAt594).trans (by decide))
  have totalAt558 : pairEndpointPart 1 ⟨6, by decide⟩ 558 151 = 34079960524 :=
    (pairEndpoint_split 1 ⟨6, by decide⟩ 558 18 133).trans
      ((congrArg₂ (fun x y : ℤ => x+y) endpointPair13At558 totalAt576).trans (by decide))
  have totalAt540 : pairEndpointPart 1 ⟨6, by decide⟩ 540 169 = 42823485934 :=
    (pairEndpoint_split 1 ⟨6, by decide⟩ 540 18 151).trans
      ((congrArg₂ (fun x y : ℤ => x+y) endpointPair13At540 totalAt558).trans (by decide))
  have totalAt522 : pairEndpointPart 1 ⟨6, by decide⟩ 522 187 = 45947137719 :=
    (pairEndpoint_split 1 ⟨6, by decide⟩ 522 18 169).trans
      ((congrArg₂ (fun x y : ℤ => x+y) endpointPair13At522 totalAt540).trans (by decide))
  have totalAt504 : pairEndpointPart 1 ⟨6, by decide⟩ 504 205 = 55112319315 :=
    (pairEndpoint_split 1 ⟨6, by decide⟩ 504 18 187).trans
      ((congrArg₂ (fun x y : ℤ => x+y) endpointPair13At504 totalAt522).trans (by decide))
  have totalAt486 : pairEndpointPart 1 ⟨6, by decide⟩ 486 223 = 59298319188 :=
    (pairEndpoint_split 1 ⟨6, by decide⟩ 486 18 205).trans
      ((congrArg₂ (fun x y : ℤ => x+y) endpointPair13At486 totalAt504).trans (by decide))
  have totalAt468 : pairEndpointPart 1 ⟨6, by decide⟩ 468 241 = 66843885191 :=
    (pairEndpoint_split 1 ⟨6, by decide⟩ 468 18 223).trans
      ((congrArg₂ (fun x y : ℤ => x+y) endpointPair13At468 totalAt486).trans (by decide))
  have totalAt450 : pairEndpointPart 1 ⟨6, by decide⟩ 450 259 = 75378147638 :=
    (pairEndpoint_split 1 ⟨6, by decide⟩ 450 18 241).trans
      ((congrArg₂ (fun x y : ℤ => x+y) endpointPair13At450 totalAt468).trans (by decide))
  have totalAt432 : pairEndpointPart 1 ⟨6, by decide⟩ 432 277 = 80050289846 :=
    (pairEndpoint_split 1 ⟨6, by decide⟩ 432 18 259).trans
      ((congrArg₂ (fun x y : ℤ => x+y) endpointPair13At432 totalAt450).trans (by decide))
  have totalAt414 : pairEndpointPart 1 ⟨6, by decide⟩ 414 295 = 91221094770 :=
    (pairEndpoint_split 1 ⟨6, by decide⟩ 414 18 277).trans
      ((congrArg₂ (fun x y : ℤ => x+y) endpointPair13At414 totalAt432).trans (by decide))
  have totalAt396 : pairEndpointPart 1 ⟨6, by decide⟩ 396 313 = 97193127941 :=
    (pairEndpoint_split 1 ⟨6, by decide⟩ 396 18 295).trans
      ((congrArg₂ (fun x y : ℤ => x+y) endpointPair13At396 totalAt414).trans (by decide))
  have totalAt378 : pairEndpointPart 1 ⟨6, by decide⟩ 378 331 = 104096628383 :=
    (pairEndpoint_split 1 ⟨6, by decide⟩ 378 18 313).trans
      ((congrArg₂ (fun x y : ℤ => x+y) endpointPair13At378 totalAt396).trans (by decide))
  have totalAt360 : pairEndpointPart 1 ⟨6, by decide⟩ 360 349 = 118075013014 :=
    (pairEndpoint_split 1 ⟨6, by decide⟩ 360 18 331).trans
      ((congrArg₂ (fun x y : ℤ => x+y) endpointPair13At360 totalAt378).trans (by decide))
  have totalAt342 : pairEndpointPart 1 ⟨6, by decide⟩ 342 367 = 122234635073 :=
    (pairEndpoint_split 1 ⟨6, by decide⟩ 342 18 349).trans
      ((congrArg₂ (fun x y : ℤ => x+y) endpointPair13At342 totalAt360).trans (by decide))
  have totalAt324 : pairEndpointPart 1 ⟨6, by decide⟩ 324 385 = 129980544898 :=
    (pairEndpoint_split 1 ⟨6, by decide⟩ 324 18 367).trans
      ((congrArg₂ (fun x y : ℤ => x+y) endpointPair13At324 totalAt342).trans (by decide))
  have totalAt306 : pairEndpointPart 1 ⟨6, by decide⟩ 306 403 = 145108558142 :=
    (pairEndpoint_split 1 ⟨6, by decide⟩ 306 18 385).trans
      ((congrArg₂ (fun x y : ℤ => x+y) endpointPair13At306 totalAt324).trans (by decide))
  have totalAt288 : pairEndpointPart 1 ⟨6, by decide⟩ 288 421 = 150457112371 :=
    (pairEndpoint_split 1 ⟨6, by decide⟩ 288 18 403).trans
      ((congrArg₂ (fun x y : ℤ => x+y) endpointPair13At288 totalAt306).trans (by decide))
  have totalAt270 : pairEndpointPart 1 ⟨6, by decide⟩ 270 439 = 158148280118 :=
    (pairEndpoint_split 1 ⟨6, by decide⟩ 270 18 421).trans
      ((congrArg₂ (fun x y : ℤ => x+y) endpointPair13At270 totalAt288).trans (by decide))
  have totalAt252 : pairEndpointPart 1 ⟨6, by decide⟩ 252 457 = 173103017033 :=
    (pairEndpoint_split 1 ⟨6, by decide⟩ 252 18 439).trans
      ((congrArg₂ (fun x y : ℤ => x+y) endpointPair13At252 totalAt270).trans (by decide))
  have totalAt234 : pairEndpointPart 1 ⟨6, by decide⟩ 234 475 = 181048337211 :=
    (pairEndpoint_split 1 ⟨6, by decide⟩ 234 18 457).trans
      ((congrArg₂ (fun x y : ℤ => x+y) endpointPair13At234 totalAt252).trans (by decide))
  have totalAt216 : pairEndpointPart 1 ⟨6, by decide⟩ 216 493 = 187206629896 :=
    (pairEndpoint_split 1 ⟨6, by decide⟩ 216 18 475).trans
      ((congrArg₂ (fun x y : ℤ => x+y) endpointPair13At216 totalAt234).trans (by decide))
  have totalAt198 : pairEndpointPart 1 ⟨6, by decide⟩ 198 511 = 200137294514 :=
    (pairEndpoint_split 1 ⟨6, by decide⟩ 198 18 493).trans
      ((congrArg₂ (fun x y : ℤ => x+y) endpointPair13At198 totalAt216).trans (by decide))
  have totalAt180 : pairEndpointPart 1 ⟨6, by decide⟩ 180 529 = 213920591218 :=
    (pairEndpoint_split 1 ⟨6, by decide⟩ 180 18 511).trans
      ((congrArg₂ (fun x y : ℤ => x+y) endpointPair13At180 totalAt198).trans (by decide))
  have totalAt162 : pairEndpointPart 1 ⟨6, by decide⟩ 162 547 = 218766780928 :=
    (pairEndpoint_split 1 ⟨6, by decide⟩ 162 18 529).trans
      ((congrArg₂ (fun x y : ℤ => x+y) endpointPair13At162 totalAt180).trans (by decide))
  have totalAt144 : pairEndpointPart 1 ⟨6, by decide⟩ 144 565 = 229926163117 :=
    (pairEndpoint_split 1 ⟨6, by decide⟩ 144 18 547).trans
      ((congrArg₂ (fun x y : ℤ => x+y) endpointPair13At144 totalAt162).trans (by decide))
  have totalAt126 : pairEndpointPart 1 ⟨6, by decide⟩ 126 583 = 249346650956 :=
    (pairEndpoint_split 1 ⟨6, by decide⟩ 126 18 565).trans
      ((congrArg₂ (fun x y : ℤ => x+y) endpointPair13At126 totalAt144).trans (by decide))
  have totalAt108 : pairEndpointPart 1 ⟨6, by decide⟩ 108 601 = 252239934635 :=
    (pairEndpoint_split 1 ⟨6, by decide⟩ 108 18 583).trans
      ((congrArg₂ (fun x y : ℤ => x+y) endpointPair13At108 totalAt126).trans (by decide))
  have totalAt90 : pairEndpointPart 1 ⟨6, by decide⟩ 90 619 = 260984041071 :=
    (pairEndpoint_split 1 ⟨6, by decide⟩ 90 18 601).trans
      ((congrArg₂ (fun x y : ℤ => x+y) endpointPair13At90 totalAt108).trans (by decide))
  have totalAt72 : pairEndpointPart 1 ⟨6, by decide⟩ 72 637 = 277235162458 :=
    (pairEndpoint_split 1 ⟨6, by decide⟩ 72 18 619).trans
      ((congrArg₂ (fun x y : ℤ => x+y) endpointPair13At72 totalAt90).trans (by decide))
  have totalAt54 : pairEndpointPart 1 ⟨6, by decide⟩ 54 655 = 287710511266 :=
    (pairEndpoint_split 1 ⟨6, by decide⟩ 54 18 637).trans
      ((congrArg₂ (fun x y : ℤ => x+y) endpointPair13At54 totalAt72).trans (by decide))
  have totalAt36 : pairEndpointPart 1 ⟨6, by decide⟩ 36 673 = 289330269454 :=
    (pairEndpoint_split 1 ⟨6, by decide⟩ 36 18 655).trans
      ((congrArg₂ (fun x y : ℤ => x+y) endpointPair13At36 totalAt54).trans (by decide))
  have totalAt18 : pairEndpointPart 1 ⟨6, by decide⟩ 18 691 = 292664803368 :=
    (pairEndpoint_split 1 ⟨6, by decide⟩ 18 18 673).trans
      ((congrArg₂ (fun x y : ℤ => x+y) endpointPair13At18 totalAt36).trans (by decide))
  have totalAt0 : pairEndpointPart 1 ⟨6, by decide⟩ 0 709 = 298283886362 :=
    (pairEndpoint_split 1 ⟨6, by decide⟩ 0 18 691).trans
      ((congrArg₂ (fun x y : ℤ => x+y) endpointPair13At0 totalAt18).trans (by decide))
  exact (pairEndpoint_whole 1 ⟨6, by decide⟩).symm.trans totalAt0

private theorem checkedCost13 : signedEndpointCost 1 ⟨6, by decide⟩=8515253493735505 := by
  change (1045:ℤ)*((analyticMarkedFor packedPower 13:ℤ)-analyticPairWord 1 ⟨6, by decide⟩)=8515253493735505
  exact (congrArg₂ (fun mark : ℕ => fun refund : ℤ => (1045:ℤ)*((mark:ℤ)-refund))
    endpointMarkTotal13 endpointPairTotal13).trans (by decide)

theorem verified {n : ℕ} (lo : 2^2124 ≤ (n^2+2*n)^4) (hi : (n^2+2*n)^4 < 2^2138) : HoldsAt n :=
  of_four_signed_costs checkedCost0.le checkedCost12.le checkedCost1.le checkedCost13.le lo hi

def intervalStop : ℕ := 282011190030431070418154499541845609954024056087661982235754040865232760973229028

set_option exponentiation.threshold 10000000 in
theorem holdsAt_interval {n : ℕ} (lo : 83842428423643266680372430380011139386887610850553074751305578087174916897264939 ≤ n) (hi : n < intervalStop) : HoldsAt n := by
  have monotone {x y : ℕ} (h : x ≤ y) : (x^2+2*x)^4 ≤ (y^2+2*y)^4 :=
    Nat.pow_le_pow_left (Nat.add_le_add (Nat.pow_le_pow_left h 2) (Nat.mul_le_mul_left 2 h)) 4
  have first : 2^2124 ≤ ((83842428423643266680372430380011139386887610850553074751305578087174916897264939:ℕ)^2+2*(83842428423643266680372430380011139386887610850553074751305578087174916897264939:ℕ))^4 := by decide +kernel
  have last : ((282011190030431070418154499541845609954024056087661982235754040865232760973229027:ℕ)^2+2*282011190030431070418154499541845609954024056087661982235754040865232760973229027)^4 < 2^2138 := by decide +kernel
  have inside : n ≤ 282011190030431070418154499541845609954024056087661982235754040865232760973229027 := Nat.le_of_lt_succ hi
  exact verified (first.trans (monotone lo)) ((monotone inside).trans_lt last)

#print axioms verified
#print axioms holdsAt_interval

end OppermannP2.AdaptiveD9CompactBand2124Through2138
