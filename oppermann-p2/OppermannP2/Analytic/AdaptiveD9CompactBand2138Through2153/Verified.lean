import OppermannP2.Analytic.AdaptiveD9CompactBand2138Through2153.EndpointChunks.Mark52
import OppermannP2.Analytic.AdaptiveD9CompactBand2138Through2153.EndpointChunks.Mark66
import OppermannP2.Analytic.AdaptiveD9CompactBand2138Through2153.EndpointChunks.Mark74
import OppermannP2.Analytic.AdaptiveD9CompactBand2138Through2153.EndpointChunks.Mark82
import OppermannP2.Analytic.AdaptiveD9CompactBand2138Through2153.EndpointChunks.Mark90
import OppermannP2.Analytic.AdaptiveD9CompactBand2138Through2153.EndpointChunks.Mark98
import OppermannP2.Analytic.AdaptiveD9CompactBand2138Through2153.EndpointChunks.Mark106
import OppermannP2.Analytic.AdaptiveD9CompactBand2138Through2153.EndpointChunks.Mark116
import OppermannP2.Analytic.AdaptiveD9CompactBand2138Through2153.EndpointChunks.Mark132
import OppermannP2.Analytic.AdaptiveD9CompactBand2138Through2153.EndpointChunks.Mark148
import OppermannP2.Analytic.AdaptiveD9CompactBand2138Through2153.EndpointChunks.Mark164
import OppermannP2.Analytic.AdaptiveD9CompactBand2138Through2153.EndpointChunks.Mark178
import OppermannP2.Analytic.AdaptiveD9CompactBand2138Through2153.EndpointChunks.Mark186
import OppermannP2.Analytic.AdaptiveD9CompactBand2138Through2153.EndpointChunks.Mark194
import OppermannP2.Analytic.AdaptiveD9CompactBand2138Through2153.EndpointChunks.Mark202
import OppermannP2.Analytic.AdaptiveD9CompactBand2138Through2153.EndpointChunks.Mark210
import OppermannP2.Analytic.AdaptiveD9CompactBand2138Through2153.EndpointChunks.Mark218
import OppermannP2.Analytic.AdaptiveD9CompactBand2138Through2153.EndpointChunks.Mark228
import OppermannP2.Analytic.AdaptiveD9CompactBand2138Through2153.EndpointChunks.Pair0
import OppermannP2.Analytic.AdaptiveD9CompactBand2138Through2153.EndpointChunks.Pair72
import OppermannP2.Analytic.AdaptiveD9CompactBand2138Through2153.EndpointChunks.Pair144
import OppermannP2.Analytic.AdaptiveD9CompactBand2138Through2153.EndpointChunks.Pair216
import OppermannP2.Analytic.AdaptiveD9CompactBand2138Through2153.EndpointChunks.Pair288
import OppermannP2.Analytic.AdaptiveD9CompactBand2138Through2153.EndpointChunks.Pair360
import OppermannP2.Analytic.AdaptiveD9CompactBand2138Through2153.EndpointChunks.Pair432
import OppermannP2.Analytic.AdaptiveD9CompactBand2138Through2153.EndpointChunks.Pair504
import OppermannP2.Analytic.AdaptiveD9CompactBand2138Through2153.EndpointChunks.Pair576
import OppermannP2.Analytic.AdaptiveD9CompactBand2138Through2153.EndpointChunks.Pair648

/-! Generated integer endpoint certificate. -/

namespace OppermannP2.AdaptiveD9CompactBand2138Through2153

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

private theorem endpointMarkTotal0 : analyticMarkedFor packedPower 0=8430616208559 := by
  have totalAt236 : markedEndpointPart 0 236 3 = 50172784835 :=
    endpointMark0At236
  have totalAt232 : markedEndpointPart 0 232 7 = 116733663964 :=
    certifiedMarkedConcat 0 232 4 3
      66560879129 50172784835 116733663964
      endpointMark0At232 totalAt236 (by decide)
  have totalAt228 : markedEndpointPart 0 228 11 = 183133156652 :=
    certifiedMarkedConcat 0 228 4 7
      66399492688 116733663964 183133156652
      endpointMark0At228 totalAt232 (by decide)
  have totalAt224 : markedEndpointPart 0 224 15 = 249559090175 :=
    certifiedMarkedConcat 0 224 4 11
      66425933523 183133156652 249559090175
      endpointMark0At224 totalAt228 (by decide)
  have totalAt222 : markedEndpointPart 0 222 17 = 282842301342 :=
    certifiedMarkedConcat 0 222 2 15
      33283211167 249559090175 282842301342
      endpointMark0At222 totalAt224 (by decide)
  have totalAt220 : markedEndpointPart 0 220 19 = 316209503920 :=
    certifiedMarkedConcat 0 220 2 17
      33367202578 282842301342 316209503920
      endpointMark0At220 totalAt222 (by decide)
  have totalAt218 : markedEndpointPart 0 218 21 = 349686363364 :=
    certifiedMarkedConcat 0 218 2 19
      33476859444 316209503920 349686363364
      endpointMark0At218 totalAt220 (by decide)
  have totalAt216 : markedEndpointPart 0 216 23 = 383287840969 :=
    certifiedMarkedConcat 0 216 2 21
      33601477605 349686363364 383287840969
      endpointMark0At216 totalAt218 (by decide)
  have totalAt214 : markedEndpointPart 0 214 25 = 417035813615 :=
    certifiedMarkedConcat 0 214 2 23
      33747972646 383287840969 417035813615
      endpointMark0At214 totalAt216 (by decide)
  have totalAt212 : markedEndpointPart 0 212 27 = 451038470693 :=
    certifiedMarkedConcat 0 212 2 25
      34002657078 417035813615 451038470693
      endpointMark0At212 totalAt214 (by decide)
  have totalAt210 : markedEndpointPart 0 210 29 = 485558569307 :=
    certifiedMarkedConcat 0 210 2 27
      34520098614 451038470693 485558569307
      endpointMark0At210 totalAt212 (by decide)
  have totalAt208 : markedEndpointPart 0 208 31 = 520955586020 :=
    certifiedMarkedConcat 0 208 2 29
      35397016713 485558569307 520955586020
      endpointMark0At208 totalAt210 (by decide)
  have totalAt206 : markedEndpointPart 0 206 33 = 557449524917 :=
    certifiedMarkedConcat 0 206 2 31
      36493938897 520955586020 557449524917
      endpointMark0At206 totalAt208 (by decide)
  have totalAt204 : markedEndpointPart 0 204 35 = 595161359631 :=
    certifiedMarkedConcat 0 204 2 33
      37711834714 557449524917 595161359631
      endpointMark0At204 totalAt206 (by decide)
  have totalAt202 : markedEndpointPart 0 202 37 = 634078150457 :=
    certifiedMarkedConcat 0 202 2 35
      38916790826 595161359631 634078150457
      endpointMark0At202 totalAt204 (by decide)
  have totalAt200 : markedEndpointPart 0 200 39 = 674189677177 :=
    certifiedMarkedConcat 0 200 2 37
      40111526720 634078150457 674189677177
      endpointMark0At200 totalAt202 (by decide)
  have totalAt198 : markedEndpointPart 0 198 41 = 715429058206 :=
    certifiedMarkedConcat 0 198 2 39
      41239381029 674189677177 715429058206
      endpointMark0At198 totalAt200 (by decide)
  have totalAt196 : markedEndpointPart 0 196 43 = 757767539633 :=
    certifiedMarkedConcat 0 196 2 41
      42338481427 715429058206 757767539633
      endpointMark0At196 totalAt198 (by decide)
  have totalAt194 : markedEndpointPart 0 194 45 = 801200878635 :=
    certifiedMarkedConcat 0 194 2 43
      43433339002 757767539633 801200878635
      endpointMark0At194 totalAt196 (by decide)
  have totalAt192 : markedEndpointPart 0 192 47 = 845722005184 :=
    certifiedMarkedConcat 0 192 2 45
      44521126549 801200878635 845722005184
      endpointMark0At192 totalAt194 (by decide)
  have totalAt190 : markedEndpointPart 0 190 49 = 891308690194 :=
    certifiedMarkedConcat 0 190 2 47
      45586685010 845722005184 891308690194
      endpointMark0At190 totalAt192 (by decide)
  have totalAt188 : markedEndpointPart 0 188 51 = 938026871626 :=
    certifiedMarkedConcat 0 188 2 49
      46718181432 891308690194 938026871626
      endpointMark0At188 totalAt190 (by decide)
  have totalAt186 : markedEndpointPart 0 186 53 = 985856891319 :=
    certifiedMarkedConcat 0 186 2 51
      47830019693 938026871626 985856891319
      endpointMark0At186 totalAt188 (by decide)
  have totalAt184 : markedEndpointPart 0 184 55 = 1034640134528 :=
    certifiedMarkedConcat 0 184 2 53
      48783243209 985856891319 1034640134528
      endpointMark0At184 totalAt186 (by decide)
  have totalAt182 : markedEndpointPart 0 182 57 = 1084481435305 :=
    certifiedMarkedConcat 0 182 2 55
      49841300777 1034640134528 1084481435305
      endpointMark0At182 totalAt184 (by decide)
  have totalAt180 : markedEndpointPart 0 180 59 = 1135412014432 :=
    certifiedMarkedConcat 0 180 2 57
      50930579127 1084481435305 1135412014432
      endpointMark0At180 totalAt182 (by decide)
  have totalAt178 : markedEndpointPart 0 178 61 = 1187449204058 :=
    certifiedMarkedConcat 0 178 2 59
      52037189626 1135412014432 1187449204058
      endpointMark0At178 totalAt180 (by decide)
  have totalAt176 : markedEndpointPart 0 176 63 = 1240569350602 :=
    certifiedMarkedConcat 0 176 2 61
      53120146544 1187449204058 1240569350602
      endpointMark0At176 totalAt178 (by decide)
  have totalAt172 : markedEndpointPart 0 172 67 = 1350194272213 :=
    certifiedMarkedConcat 0 172 4 63
      109624921611 1240569350602 1350194272213
      endpointMark0At172 totalAt176 (by decide)
  have totalAt168 : markedEndpointPart 0 168 71 = 1464375658012 :=
    certifiedMarkedConcat 0 168 4 67
      114181385799 1350194272213 1464375658012
      endpointMark0At168 totalAt172 (by decide)
  have totalAt164 : markedEndpointPart 0 164 75 = 1583221507682 :=
    certifiedMarkedConcat 0 164 4 71
      118845849670 1464375658012 1583221507682
      endpointMark0At164 totalAt168 (by decide)
  have totalAt160 : markedEndpointPart 0 160 79 = 1706831959849 :=
    certifiedMarkedConcat 0 160 4 75
      123610452167 1583221507682 1706831959849
      endpointMark0At160 totalAt164 (by decide)
  have totalAt156 : markedEndpointPart 0 156 83 = 1835371377591 :=
    certifiedMarkedConcat 0 156 4 79
      128539417742 1706831959849 1835371377591
      endpointMark0At156 totalAt160 (by decide)
  have totalAt152 : markedEndpointPart 0 152 87 = 1969025632361 :=
    certifiedMarkedConcat 0 152 4 83
      133654254770 1835371377591 1969025632361
      endpointMark0At152 totalAt156 (by decide)
  have totalAt148 : markedEndpointPart 0 148 91 = 2107971232234 :=
    certifiedMarkedConcat 0 148 4 87
      138945599873 1969025632361 2107971232234
      endpointMark0At148 totalAt152 (by decide)
  have totalAt144 : markedEndpointPart 0 144 95 = 2252409164854 :=
    certifiedMarkedConcat 0 144 4 91
      144437932620 2107971232234 2252409164854
      endpointMark0At144 totalAt148 (by decide)
  have totalAt140 : markedEndpointPart 0 140 99 = 2402375254283 :=
    certifiedMarkedConcat 0 140 4 95
      149966089429 2252409164854 2402375254283
      endpointMark0At140 totalAt144 (by decide)
  have totalAt136 : markedEndpointPart 0 136 103 = 2557029264933 :=
    certifiedMarkedConcat 0 136 4 99
      154654010650 2402375254283 2557029264933
      endpointMark0At136 totalAt140 (by decide)
  have totalAt132 : markedEndpointPart 0 132 107 = 2716035897032 :=
    certifiedMarkedConcat 0 132 4 103
      159006632099 2557029264933 2716035897032
      endpointMark0At132 totalAt136 (by decide)
  have totalAt128 : markedEndpointPart 0 128 111 = 2879621894870 :=
    certifiedMarkedConcat 0 128 4 107
      163585997838 2716035897032 2879621894870
      endpointMark0At128 totalAt132 (by decide)
  have totalAt124 : markedEndpointPart 0 124 115 = 3048387101145 :=
    certifiedMarkedConcat 0 124 4 111
      168765206275 2879621894870 3048387101145
      endpointMark0At124 totalAt128 (by decide)
  have totalAt120 : markedEndpointPart 0 120 119 = 3223298066936 :=
    certifiedMarkedConcat 0 120 4 115
      174910965791 3048387101145 3223298066936
      endpointMark0At120 totalAt124 (by decide)
  have totalAt116 : markedEndpointPart 0 116 123 = 3405355679804 :=
    certifiedMarkedConcat 0 116 4 119
      182057612868 3223298066936 3405355679804
      endpointMark0At116 totalAt120 (by decide)
  have totalAt112 : markedEndpointPart 0 112 127 = 3595572998174 :=
    certifiedMarkedConcat 0 112 4 123
      190217318370 3405355679804 3595572998174
      endpointMark0At112 totalAt116 (by decide)
  have totalAt110 : markedEndpointPart 0 110 129 = 3694070456473 :=
    certifiedMarkedConcat 0 110 2 127
      98497458299 3595572998174 3694070456473
      endpointMark0At110 totalAt112 (by decide)
  have totalAt108 : markedEndpointPart 0 108 131 = 3794998015444 :=
    certifiedMarkedConcat 0 108 2 129
      100927558971 3694070456473 3794998015444
      endpointMark0At108 totalAt110 (by decide)
  have totalAt106 : markedEndpointPart 0 106 133 = 3898511162167 :=
    certifiedMarkedConcat 0 106 2 131
      103513146723 3794998015444 3898511162167
      endpointMark0At106 totalAt108 (by decide)
  have totalAt104 : markedEndpointPart 0 104 135 = 4004727623687 :=
    certifiedMarkedConcat 0 104 2 133
      106216461520 3898511162167 4004727623687
      endpointMark0At104 totalAt106 (by decide)
  have totalAt102 : markedEndpointPart 0 102 137 = 4113815644202 :=
    certifiedMarkedConcat 0 102 2 135
      109088020515 4004727623687 4113815644202
      endpointMark0At102 totalAt104 (by decide)
  have totalAt100 : markedEndpointPart 0 100 139 = 4225913509842 :=
    certifiedMarkedConcat 0 100 2 137
      112097865640 4113815644202 4225913509842
      endpointMark0At100 totalAt102 (by decide)
  have totalAt98 : markedEndpointPart 0 98 141 = 4341187546205 :=
    certifiedMarkedConcat 0 98 2 139
      115274036363 4225913509842 4341187546205
      endpointMark0At98 totalAt100 (by decide)
  have totalAt96 : markedEndpointPart 0 96 143 = 4459806315068 :=
    certifiedMarkedConcat 0 96 2 141
      118618768863 4341187546205 4459806315068
      endpointMark0At96 totalAt98 (by decide)
  have totalAt94 : markedEndpointPart 0 94 145 = 4581936139029 :=
    certifiedMarkedConcat 0 94 2 143
      122129823961 4459806315068 4581936139029
      endpointMark0At94 totalAt96 (by decide)
  have totalAt92 : markedEndpointPart 0 92 147 = 4707770092077 :=
    certifiedMarkedConcat 0 92 2 145
      125833953048 4581936139029 4707770092077
      endpointMark0At92 totalAt94 (by decide)
  have totalAt90 : markedEndpointPart 0 90 149 = 4837490532423 :=
    certifiedMarkedConcat 0 90 2 147
      129720440346 4707770092077 4837490532423
      endpointMark0At90 totalAt92 (by decide)
  have totalAt88 : markedEndpointPart 0 88 151 = 4971311677223 :=
    certifiedMarkedConcat 0 88 2 149
      133821144800 4837490532423 4971311677223
      endpointMark0At88 totalAt90 (by decide)
  have totalAt86 : markedEndpointPart 0 86 153 = 5109439318858 :=
    certifiedMarkedConcat 0 86 2 151
      138127641635 4971311677223 5109439318858
      endpointMark0At86 totalAt88 (by decide)
  have totalAt84 : markedEndpointPart 0 84 155 = 5252105371337 :=
    certifiedMarkedConcat 0 84 2 153
      142666052479 5109439318858 5252105371337
      endpointMark0At84 totalAt86 (by decide)
  have totalAt82 : markedEndpointPart 0 82 157 = 5399562008102 :=
    certifiedMarkedConcat 0 82 2 155
      147456636765 5252105371337 5399562008102
      endpointMark0At82 totalAt84 (by decide)
  have totalAt80 : markedEndpointPart 0 80 159 = 5552072664266 :=
    certifiedMarkedConcat 0 80 2 157
      152510656164 5399562008102 5552072664266
      endpointMark0At80 totalAt82 (by decide)
  have totalAt78 : markedEndpointPart 0 78 161 = 5709937064586 :=
    certifiedMarkedConcat 0 78 2 159
      157864400320 5552072664266 5709937064586
      endpointMark0At78 totalAt80 (by decide)
  have totalAt76 : markedEndpointPart 0 76 163 = 5873489051592 :=
    certifiedMarkedConcat 0 76 2 161
      163551987006 5709937064586 5873489051592
      endpointMark0At76 totalAt78 (by decide)
  have totalAt74 : markedEndpointPart 0 74 165 = 6043082665136 :=
    certifiedMarkedConcat 0 74 2 163
      169593613544 5873489051592 6043082665136
      endpointMark0At74 totalAt76 (by decide)
  have totalAt72 : markedEndpointPart 0 72 167 = 6219070862096 :=
    certifiedMarkedConcat 0 72 2 165
      175988196960 6043082665136 6219070862096
      endpointMark0At72 totalAt74 (by decide)
  have totalAt70 : markedEndpointPart 0 70 169 = 6401826572555 :=
    certifiedMarkedConcat 0 70 2 167
      182755710459 6219070862096 6401826572555
      endpointMark0At70 totalAt72 (by decide)
  have totalAt68 : markedEndpointPart 0 68 171 = 6591748528011 :=
    certifiedMarkedConcat 0 68 2 169
      189921955456 6401826572555 6591748528011
      endpointMark0At68 totalAt70 (by decide)
  have totalAt66 : markedEndpointPart 0 66 173 = 6789268430190 :=
    certifiedMarkedConcat 0 66 2 171
      197519902179 6591748528011 6789268430190
      endpointMark0At66 totalAt68 (by decide)
  have totalAt64 : markedEndpointPart 0 64 175 = 6994856751806 :=
    certifiedMarkedConcat 0 64 2 173
      205588321616 6789268430190 6994856751806
      endpointMark0At64 totalAt66 (by decide)
  have totalAt60 : markedEndpointPart 0 60 179 = 7432348668421 :=
    certifiedMarkedConcat 0 60 4 175
      437491916615 6994856751806 7432348668421
      endpointMark0At60 totalAt64 (by decide)
  have totalAt56 : markedEndpointPart 0 56 183 = 7908992169139 :=
    certifiedMarkedConcat 0 56 4 179
      476643500718 7432348668421 7908992169139
      endpointMark0At56 totalAt60 (by decide)
  have totalAt52 : markedEndpointPart 0 52 187 = 8430616208559 :=
    certifiedMarkedConcat 0 52 4 183
      521624039420 7908992169139 8430616208559
      endpointMark0At52 totalAt56 (by decide)
  exact (markedEndpoint_whole 0).symm.trans totalAt52

private theorem endpointPairTotal0 : analyticPairWord 0 ⟨0, by decide⟩=287401813680 := by
  have totalAt648 : pairEndpointPart 0 ⟨0, by decide⟩ 648 17 = 2153612557 :=
    endpointPair0At648
  have totalAt630 : pairEndpointPart 0 ⟨0, by decide⟩ 630 35 = 4688188076 :=
    (pairEndpoint_split 0 ⟨0, by decide⟩ 630 18 17).trans
      ((congrArg₂ (fun x y : ℤ => x+y) endpointPair0At630 totalAt648).trans (by decide))
  have totalAt612 : pairEndpointPart 0 ⟨0, by decide⟩ 612 53 = 8356851042 :=
    (pairEndpoint_split 0 ⟨0, by decide⟩ 612 18 35).trans
      ((congrArg₂ (fun x y : ℤ => x+y) endpointPair0At612 totalAt630).trans (by decide))
  have totalAt594 : pairEndpointPart 0 ⟨0, by decide⟩ 594 71 = 12863759109 :=
    (pairEndpoint_split 0 ⟨0, by decide⟩ 594 18 53).trans
      ((congrArg₂ (fun x y : ℤ => x+y) endpointPair0At594 totalAt612).trans (by decide))
  have totalAt576 : pairEndpointPart 0 ⟨0, by decide⟩ 576 89 = 15758434098 :=
    (pairEndpoint_split 0 ⟨0, by decide⟩ 576 18 71).trans
      ((congrArg₂ (fun x y : ℤ => x+y) endpointPair0At576 totalAt594).trans (by decide))
  have totalAt558 : pairEndpointPart 0 ⟨0, by decide⟩ 558 107 = 22195672325 :=
    (pairEndpoint_split 0 ⟨0, by decide⟩ 558 18 89).trans
      ((congrArg₂ (fun x y : ℤ => x+y) endpointPair0At558 totalAt576).trans (by decide))
  have totalAt540 : pairEndpointPart 0 ⟨0, by decide⟩ 540 125 = 24930228332 :=
    (pairEndpoint_split 0 ⟨0, by decide⟩ 540 18 107).trans
      ((congrArg₂ (fun x y : ℤ => x+y) endpointPair0At540 totalAt558).trans (by decide))
  have totalAt522 : pairEndpointPart 0 ⟨0, by decide⟩ 522 143 = 32273600939 :=
    (pairEndpoint_split 0 ⟨0, by decide⟩ 522 18 125).trans
      ((congrArg₂ (fun x y : ℤ => x+y) endpointPair0At522 totalAt540).trans (by decide))
  have totalAt504 : pairEndpointPart 0 ⟨0, by decide⟩ 504 161 = 35156790024 :=
    (pairEndpoint_split 0 ⟨0, by decide⟩ 504 18 143).trans
      ((congrArg₂ (fun x y : ℤ => x+y) endpointPair0At504 totalAt522).trans (by decide))
  have totalAt486 : pairEndpointPart 0 ⟨0, by decide⟩ 486 179 = 43954444397 :=
    (pairEndpoint_split 0 ⟨0, by decide⟩ 486 18 161).trans
      ((congrArg₂ (fun x y : ℤ => x+y) endpointPair0At486 totalAt504).trans (by decide))
  have totalAt468 : pairEndpointPart 0 ⟨0, by decide⟩ 468 197 = 46862410777 :=
    (pairEndpoint_split 0 ⟨0, by decide⟩ 468 18 179).trans
      ((congrArg₂ (fun x y : ℤ => x+y) endpointPair0At468 totalAt486).trans (by decide))
  have totalAt450 : pairEndpointPart 0 ⟨0, by decide⟩ 450 215 = 54725678910 :=
    (pairEndpoint_split 0 ⟨0, by decide⟩ 450 18 197).trans
      ((congrArg₂ (fun x y : ℤ => x+y) endpointPair0At450 totalAt468).trans (by decide))
  have totalAt432 : pairEndpointPart 0 ⟨0, by decide⟩ 432 233 = 60533693743 :=
    (pairEndpoint_split 0 ⟨0, by decide⟩ 432 18 215).trans
      ((congrArg₂ (fun x y : ℤ => x+y) endpointPair0At432 totalAt450).trans (by decide))
  have totalAt414 : pairEndpointPart 0 ⟨0, by decide⟩ 414 251 = 66186044395 :=
    (pairEndpoint_split 0 ⟨0, by decide⟩ 414 18 233).trans
      ((congrArg₂ (fun x y : ℤ => x+y) endpointPair0At414 totalAt432).trans (by decide))
  have totalAt396 : pairEndpointPart 0 ⟨0, by decide⟩ 396 269 = 77664977146 :=
    (pairEndpoint_split 0 ⟨0, by decide⟩ 396 18 251).trans
      ((congrArg₂ (fun x y : ℤ => x+y) endpointPair0At396 totalAt414).trans (by decide))
  have totalAt378 : pairEndpointPart 0 ⟨0, by decide⟩ 378 287 = 80486565435 :=
    (pairEndpoint_split 0 ⟨0, by decide⟩ 378 18 269).trans
      ((congrArg₂ (fun x y : ℤ => x+y) endpointPair0At378 totalAt396).trans (by decide))
  have totalAt360 : pairEndpointPart 0 ⟨0, by decide⟩ 360 305 = 89095439122 :=
    (pairEndpoint_split 0 ⟨0, by decide⟩ 360 18 287).trans
      ((congrArg₂ (fun x y : ℤ => x+y) endpointPair0At360 totalAt378).trans (by decide))
  have totalAt342 : pairEndpointPart 0 ⟨0, by decide⟩ 342 323 = 99147198223 :=
    (pairEndpoint_split 0 ⟨0, by decide⟩ 342 18 305).trans
      ((congrArg₂ (fun x y : ℤ => x+y) endpointPair0At342 totalAt360).trans (by decide))
  have totalAt324 : pairEndpointPart 0 ⟨0, by decide⟩ 324 341 = 103318034982 :=
    (pairEndpoint_split 0 ⟨0, by decide⟩ 324 18 323).trans
      ((congrArg₂ (fun x y : ℤ => x+y) endpointPair0At324 totalAt342).trans (by decide))
  have totalAt306 : pairEndpointPart 0 ⟨0, by decide⟩ 306 359 = 113654779160 :=
    (pairEndpoint_split 0 ⟨0, by decide⟩ 306 18 341).trans
      ((congrArg₂ (fun x y : ℤ => x+y) endpointPair0At306 totalAt324).trans (by decide))
  have totalAt288 : pairEndpointPart 0 ⟨0, by decide⟩ 288 377 = 124156972497 :=
    (pairEndpoint_split 0 ⟨0, by decide⟩ 288 18 359).trans
      ((congrArg₂ (fun x y : ℤ => x+y) endpointPair0At288 totalAt306).trans (by decide))
  have totalAt270 : pairEndpointPart 0 ⟨0, by decide⟩ 270 395 = 128839651780 :=
    (pairEndpoint_split 0 ⟨0, by decide⟩ 270 18 377).trans
      ((congrArg₂ (fun x y : ℤ => x+y) endpointPair0At270 totalAt288).trans (by decide))
  have totalAt252 : pairEndpointPart 0 ⟨0, by decide⟩ 252 413 = 139801776449 :=
    (pairEndpoint_split 0 ⟨0, by decide⟩ 252 18 395).trans
      ((congrArg₂ (fun x y : ℤ => x+y) endpointPair0At252 totalAt270).trans (by decide))
  have totalAt234 : pairEndpointPart 0 ⟨0, by decide⟩ 234 431 = 152810265978 :=
    (pairEndpoint_split 0 ⟨0, by decide⟩ 234 18 413).trans
      ((congrArg₂ (fun x y : ℤ => x+y) endpointPair0At234 totalAt252).trans (by decide))
  have totalAt216 : pairEndpointPart 0 ⟨0, by decide⟩ 216 449 = 156773441771 :=
    (pairEndpoint_split 0 ⟨0, by decide⟩ 216 18 431).trans
      ((congrArg₂ (fun x y : ℤ => x+y) endpointPair0At216 totalAt234).trans (by decide))
  have totalAt198 : pairEndpointPart 0 ⟨0, by decide⟩ 198 467 = 166786747685 :=
    (pairEndpoint_split 0 ⟨0, by decide⟩ 198 18 449).trans
      ((congrArg₂ (fun x y : ℤ => x+y) endpointPair0At198 totalAt216).trans (by decide))
  have totalAt180 : pairEndpointPart 0 ⟨0, by decide⟩ 180 485 = 183469674047 :=
    (pairEndpoint_split 0 ⟨0, by decide⟩ 180 18 467).trans
      ((congrArg₂ (fun x y : ℤ => x+y) endpointPair0At180 totalAt198).trans (by decide))
  have totalAt162 : pairEndpointPart 0 ⟨0, by decide⟩ 162 503 = 186445230041 :=
    (pairEndpoint_split 0 ⟨0, by decide⟩ 162 18 485).trans
      ((congrArg₂ (fun x y : ℤ => x+y) endpointPair0At162 totalAt180).trans (by decide))
  have totalAt144 : pairEndpointPart 0 ⟨0, by decide⟩ 144 521 = 195232917662 :=
    (pairEndpoint_split 0 ⟨0, by decide⟩ 144 18 503).trans
      ((congrArg₂ (fun x y : ℤ => x+y) endpointPair0At144 totalAt162).trans (by decide))
  have totalAt126 : pairEndpointPart 0 ⟨0, by decide⟩ 126 539 = 211552830926 :=
    (pairEndpoint_split 0 ⟨0, by decide⟩ 126 18 521).trans
      ((congrArg₂ (fun x y : ℤ => x+y) endpointPair0At126 totalAt144).trans (by decide))
  have totalAt108 : pairEndpointPart 0 ⟨0, by decide⟩ 108 557 = 217893788389 :=
    (pairEndpoint_split 0 ⟨0, by decide⟩ 108 18 539).trans
      ((congrArg₂ (fun x y : ℤ => x+y) endpointPair0At108 totalAt126).trans (by decide))
  have totalAt90 : pairEndpointPart 0 ⟨0, by decide⟩ 90 575 = 224845566115 :=
    (pairEndpoint_split 0 ⟨0, by decide⟩ 90 18 557).trans
      ((congrArg₂ (fun x y : ℤ => x+y) endpointPair0At90 totalAt108).trans (by decide))
  have totalAt72 : pairEndpointPart 0 ⟨0, by decide⟩ 72 593 = 238667298061 :=
    (pairEndpoint_split 0 ⟨0, by decide⟩ 72 18 575).trans
      ((congrArg₂ (fun x y : ℤ => x+y) endpointPair0At72 totalAt90).trans (by decide))
  have totalAt54 : pairEndpointPart 0 ⟨0, by decide⟩ 54 611 = 251845261869 :=
    (pairEndpoint_split 0 ⟨0, by decide⟩ 54 18 593).trans
      ((congrArg₂ (fun x y : ℤ => x+y) endpointPair0At54 totalAt72).trans (by decide))
  have totalAt36 : pairEndpointPart 0 ⟨0, by decide⟩ 36 629 = 256781375653 :=
    (pairEndpoint_split 0 ⟨0, by decide⟩ 36 18 611).trans
      ((congrArg₂ (fun x y : ℤ => x+y) endpointPair0At36 totalAt54).trans (by decide))
  have totalAt18 : pairEndpointPart 0 ⟨0, by decide⟩ 18 647 = 267984492055 :=
    (pairEndpoint_split 0 ⟨0, by decide⟩ 18 18 629).trans
      ((congrArg₂ (fun x y : ℤ => x+y) endpointPair0At18 totalAt36).trans (by decide))
  have totalAt0 : pairEndpointPart 0 ⟨0, by decide⟩ 0 665 = 287401813680 :=
    (pairEndpoint_split 0 ⟨0, by decide⟩ 0 18 647).trans
      ((congrArg₂ (fun x y : ℤ => x+y) endpointPair0At0 totalAt18).trans (by decide))
  exact (pairEndpoint_whole 0 ⟨0, by decide⟩).symm.trans totalAt0

private theorem checkedCost0 : signedEndpointCost 0 ⟨0, by decide⟩=8517802257043434 := by
  change (1046:ℤ)*((analyticMarkedFor packedPower 0:ℤ)-analyticPairWord 0 ⟨0, by decide⟩)=8517802257043434
  exact (congrArg₂ (fun mark : ℕ => fun refund : ℤ => (1046:ℤ)*((mark:ℤ)-refund))
    endpointMarkTotal0 endpointPairTotal0).trans (by decide)

private theorem endpointMarkTotal14 : analyticMarkedFor packedPower 14=8447587306727 := by
  have totalAt236 : markedEndpointPart 14 236 3 = 50608822820 :=
    endpointMark14At236
  have totalAt232 : markedEndpointPart 14 232 7 = 118135445270 :=
    certifiedMarkedConcat 14 232 4 3
      67526622450 50608822820 118135445270
      endpointMark14At232 totalAt236 (by decide)
  have totalAt228 : markedEndpointPart 14 228 11 = 184915008068 :=
    certifiedMarkedConcat 14 228 4 7
      66779562798 118135445270 184915008068
      endpointMark14At228 totalAt232 (by decide)
  have totalAt224 : markedEndpointPart 14 224 15 = 252111767565 :=
    certifiedMarkedConcat 14 224 4 11
      67196759497 184915008068 252111767565
      endpointMark14At224 totalAt228 (by decide)
  have totalAt222 : markedEndpointPart 14 222 17 = 285652935559 :=
    certifiedMarkedConcat 14 222 2 15
      33541167994 252111767565 285652935559
      endpointMark14At222 totalAt224 (by decide)
  have totalAt220 : markedEndpointPart 14 220 19 = 319201200927 :=
    certifiedMarkedConcat 14 220 2 17
      33548265368 285652935559 319201200927
      endpointMark14At220 totalAt222 (by decide)
  have totalAt218 : markedEndpointPart 14 218 21 = 352789819966 :=
    certifiedMarkedConcat 14 218 2 19
      33588619039 319201200927 352789819966
      endpointMark14At218 totalAt220 (by decide)
  have totalAt216 : markedEndpointPart 14 216 23 = 386593027670 :=
    certifiedMarkedConcat 14 216 2 21
      33803207704 352789819966 386593027670
      endpointMark14At216 totalAt218 (by decide)
  have totalAt214 : markedEndpointPart 14 214 25 = 420623943946 :=
    certifiedMarkedConcat 14 214 2 23
      34030916276 386593027670 420623943946
      endpointMark14At214 totalAt216 (by decide)
  have totalAt212 : markedEndpointPart 14 212 27 = 454798755160 :=
    certifiedMarkedConcat 14 212 2 25
      34174811214 420623943946 454798755160
      endpointMark14At212 totalAt214 (by decide)
  have totalAt210 : markedEndpointPart 14 210 29 = 489619319419 :=
    certifiedMarkedConcat 14 210 2 27
      34820564259 454798755160 489619319419
      endpointMark14At210 totalAt212 (by decide)
  have totalAt208 : markedEndpointPart 14 208 31 = 525458464788 :=
    certifiedMarkedConcat 14 208 2 29
      35839145369 489619319419 525458464788
      endpointMark14At208 totalAt210 (by decide)
  have totalAt206 : markedEndpointPart 14 206 33 = 562508091276 :=
    certifiedMarkedConcat 14 206 2 31
      37049626488 525458464788 562508091276
      endpointMark14At206 totalAt208 (by decide)
  have totalAt204 : markedEndpointPart 14 204 35 = 600680197328 :=
    certifiedMarkedConcat 14 204 2 33
      38172106052 562508091276 600680197328
      endpointMark14At204 totalAt206 (by decide)
  have totalAt202 : markedEndpointPart 14 202 37 = 640090284977 :=
    certifiedMarkedConcat 14 202 2 35
      39410087649 600680197328 640090284977
      endpointMark14At202 totalAt204 (by decide)
  have totalAt200 : markedEndpointPart 14 200 39 = 680602406707 :=
    certifiedMarkedConcat 14 200 2 37
      40512121730 640090284977 680602406707
      endpointMark14At200 totalAt202 (by decide)
  have totalAt198 : markedEndpointPart 14 198 41 = 722195636257 :=
    certifiedMarkedConcat 14 198 2 39
      41593229550 680602406707 722195636257
      endpointMark14At198 totalAt200 (by decide)
  have totalAt196 : markedEndpointPart 14 196 43 = 764990622640 :=
    certifiedMarkedConcat 14 196 2 41
      42794986383 722195636257 764990622640
      endpointMark14At196 totalAt198 (by decide)
  have totalAt194 : markedEndpointPart 14 194 45 = 808723497227 :=
    certifiedMarkedConcat 14 194 2 43
      43732874587 764990622640 808723497227
      endpointMark14At194 totalAt196 (by decide)
  have totalAt192 : markedEndpointPart 14 192 47 = 853524718594 :=
    certifiedMarkedConcat 14 192 2 45
      44801221367 808723497227 853524718594
      endpointMark14At192 totalAt194 (by decide)
  have totalAt190 : markedEndpointPart 14 190 49 = 899393235847 :=
    certifiedMarkedConcat 14 190 2 47
      45868517253 853524718594 899393235847
      endpointMark14At190 totalAt192 (by decide)
  have totalAt188 : markedEndpointPart 14 188 51 = 946356336440 :=
    certifiedMarkedConcat 14 188 2 49
      46963100593 899393235847 946356336440
      endpointMark14At188 totalAt190 (by decide)
  have totalAt186 : markedEndpointPart 14 186 53 = 994413172133 :=
    certifiedMarkedConcat 14 186 2 51
      48056835693 946356336440 994413172133
      endpointMark14At186 totalAt188 (by decide)
  have totalAt184 : markedEndpointPart 14 184 55 = 1043354392664 :=
    certifiedMarkedConcat 14 184 2 53
      48941220531 994413172133 1043354392664
      endpointMark14At184 totalAt186 (by decide)
  have totalAt182 : markedEndpointPart 14 182 57 = 1093518064804 :=
    certifiedMarkedConcat 14 182 2 55
      50163672140 1043354392664 1093518064804
      endpointMark14At182 totalAt184 (by decide)
  have totalAt180 : markedEndpointPart 14 180 59 = 1144633583183 :=
    certifiedMarkedConcat 14 180 2 57
      51115518379 1093518064804 1144633583183
      endpointMark14At180 totalAt182 (by decide)
  have totalAt178 : markedEndpointPart 14 178 61 = 1196859598737 :=
    certifiedMarkedConcat 14 178 2 59
      52226015554 1144633583183 1196859598737
      endpointMark14At178 totalAt180 (by decide)
  have totalAt176 : markedEndpointPart 14 176 63 = 1250189464056 :=
    certifiedMarkedConcat 14 176 2 61
      53329865319 1196859598737 1250189464056
      endpointMark14At176 totalAt178 (by decide)
  have totalAt172 : markedEndpointPart 14 172 67 = 1360102603158 :=
    certifiedMarkedConcat 14 172 4 63
      109913139102 1250189464056 1360102603158
      endpointMark14At172 totalAt176 (by decide)
  have totalAt168 : markedEndpointPart 14 168 71 = 1474469147240 :=
    certifiedMarkedConcat 14 168 4 67
      114366544082 1360102603158 1474469147240
      endpointMark14At168 totalAt172 (by decide)
  have totalAt164 : markedEndpointPart 14 164 75 = 1593399964540 :=
    certifiedMarkedConcat 14 164 4 71
      118930817300 1474469147240 1593399964540
      endpointMark14At164 totalAt168 (by decide)
  have totalAt160 : markedEndpointPart 14 160 79 = 1717167542220 :=
    certifiedMarkedConcat 14 160 4 75
      123767577680 1593399964540 1717167542220
      endpointMark14At160 totalAt164 (by decide)
  have totalAt156 : markedEndpointPart 14 156 83 = 1845929893532 :=
    certifiedMarkedConcat 14 156 4 79
      128762351312 1717167542220 1845929893532
      endpointMark14At156 totalAt160 (by decide)
  have totalAt152 : markedEndpointPart 14 152 87 = 1979706479567 :=
    certifiedMarkedConcat 14 152 4 83
      133776586035 1845929893532 1979706479567
      endpointMark14At152 totalAt156 (by decide)
  have totalAt148 : markedEndpointPart 14 148 91 = 2118680017391 :=
    certifiedMarkedConcat 14 148 4 87
      138973537824 1979706479567 2118680017391
      endpointMark14At148 totalAt152 (by decide)
  have totalAt144 : markedEndpointPart 14 144 95 = 2263053559765 :=
    certifiedMarkedConcat 14 144 4 91
      144373542374 2118680017391 2263053559765
      endpointMark14At144 totalAt148 (by decide)
  have totalAt140 : markedEndpointPart 14 140 99 = 2412981795518 :=
    certifiedMarkedConcat 14 140 4 95
      149928235753 2263053559765 2412981795518
      endpointMark14At140 totalAt144 (by decide)
  have totalAt136 : markedEndpointPart 14 136 103 = 2567313119027 :=
    certifiedMarkedConcat 14 136 4 99
      154331323509 2412981795518 2567313119027
      endpointMark14At136 totalAt140 (by decide)
  have totalAt132 : markedEndpointPart 14 132 107 = 2725920443950 :=
    certifiedMarkedConcat 14 132 4 103
      158607324923 2567313119027 2725920443950
      endpointMark14At132 totalAt136 (by decide)
  have totalAt128 : markedEndpointPart 14 128 111 = 2889084447977 :=
    certifiedMarkedConcat 14 128 4 107
      163164004027 2725920443950 2889084447977
      endpointMark14At128 totalAt132 (by decide)
  have totalAt124 : markedEndpointPart 14 124 115 = 3057485814603 :=
    certifiedMarkedConcat 14 124 4 111
      168401366626 2889084447977 3057485814603
      endpointMark14At124 totalAt128 (by decide)
  have totalAt120 : markedEndpointPart 14 120 119 = 3232234083758 :=
    certifiedMarkedConcat 14 120 4 115
      174748269155 3057485814603 3232234083758
      endpointMark14At120 totalAt124 (by decide)
  have totalAt116 : markedEndpointPart 14 116 123 = 3414293768935 :=
    certifiedMarkedConcat 14 116 4 119
      182059685177 3232234083758 3414293768935
      endpointMark14At116 totalAt120 (by decide)
  have totalAt112 : markedEndpointPart 14 112 127 = 3604649125026 :=
    certifiedMarkedConcat 14 112 4 123
      190355356091 3414293768935 3604649125026
      endpointMark14At112 totalAt116 (by decide)
  have totalAt110 : markedEndpointPart 14 110 129 = 3703185242523 :=
    certifiedMarkedConcat 14 110 2 127
      98536117497 3604649125026 3703185242523
      endpointMark14At110 totalAt112 (by decide)
  have totalAt108 : markedEndpointPart 14 108 131 = 3804246326994 :=
    certifiedMarkedConcat 14 108 2 129
      101061084471 3703185242523 3804246326994
      endpointMark14At108 totalAt110 (by decide)
  have totalAt106 : markedEndpointPart 14 106 133 = 3907817185021 :=
    certifiedMarkedConcat 14 106 2 131
      103570858027 3804246326994 3907817185021
      endpointMark14At106 totalAt108 (by decide)
  have totalAt104 : markedEndpointPart 14 104 135 = 4014181005119 :=
    certifiedMarkedConcat 14 104 2 133
      106363820098 3907817185021 4014181005119
      endpointMark14At104 totalAt106 (by decide)
  have totalAt102 : markedEndpointPart 14 102 137 = 4123419748242 :=
    certifiedMarkedConcat 14 102 2 135
      109238743123 4014181005119 4123419748242
      endpointMark14At102 totalAt104 (by decide)
  have totalAt100 : markedEndpointPart 14 100 139 = 4235678391518 :=
    certifiedMarkedConcat 14 100 2 137
      112258643276 4123419748242 4235678391518
      endpointMark14At100 totalAt102 (by decide)
  have totalAt98 : markedEndpointPart 14 98 141 = 4351178975598 :=
    certifiedMarkedConcat 14 98 2 139
      115500584080 4235678391518 4351178975598
      endpointMark14At98 totalAt100 (by decide)
  have totalAt96 : markedEndpointPart 14 96 143 = 4469971521440 :=
    certifiedMarkedConcat 14 96 2 141
      118792545842 4351178975598 4469971521440
      endpointMark14At96 totalAt98 (by decide)
  have totalAt94 : markedEndpointPart 14 94 145 = 4592337431110 :=
    certifiedMarkedConcat 14 94 2 143
      122365909670 4469971521440 4592337431110
      endpointMark14At94 totalAt96 (by decide)
  have totalAt92 : markedEndpointPart 14 92 147 = 4718409777970 :=
    certifiedMarkedConcat 14 92 2 145
      126072346860 4592337431110 4718409777970
      endpointMark14At92 totalAt94 (by decide)
  have totalAt90 : markedEndpointPart 14 90 149 = 4848375617841 :=
    certifiedMarkedConcat 14 90 2 147
      129965839871 4718409777970 4848375617841
      endpointMark14At90 totalAt92 (by decide)
  have totalAt88 : markedEndpointPart 14 88 151 = 4982444470701 :=
    certifiedMarkedConcat 14 88 2 149
      134068852860 4848375617841 4982444470701
      endpointMark14At88 totalAt90 (by decide)
  have totalAt86 : markedEndpointPart 14 86 153 = 5120826522814 :=
    certifiedMarkedConcat 14 86 2 151
      138382052113 4982444470701 5120826522814
      endpointMark14At86 totalAt88 (by decide)
  have totalAt84 : markedEndpointPart 14 84 155 = 5263790308779 :=
    certifiedMarkedConcat 14 84 2 153
      142963785965 5120826522814 5263790308779
      endpointMark14At84 totalAt86 (by decide)
  have totalAt82 : markedEndpointPart 14 82 157 = 5411506794300 :=
    certifiedMarkedConcat 14 82 2 155
      147716485521 5263790308779 5411506794300
      endpointMark14At82 totalAt84 (by decide)
  have totalAt80 : markedEndpointPart 14 80 159 = 5564307592088 :=
    certifiedMarkedConcat 14 80 2 157
      152800797788 5411506794300 5564307592088
      endpointMark14At80 totalAt82 (by decide)
  have totalAt78 : markedEndpointPart 14 78 161 = 5722471028409 :=
    certifiedMarkedConcat 14 78 2 159
      158163436321 5564307592088 5722471028409
      endpointMark14At78 totalAt80 (by decide)
  have totalAt76 : markedEndpointPart 14 76 163 = 5886368919648 :=
    certifiedMarkedConcat 14 76 2 161
      163897891239 5722471028409 5886368919648
      endpointMark14At76 totalAt78 (by decide)
  have totalAt74 : markedEndpointPart 14 74 165 = 6056293938078 :=
    certifiedMarkedConcat 14 74 2 163
      169925018430 5886368919648 6056293938078
      endpointMark14At74 totalAt76 (by decide)
  have totalAt72 : markedEndpointPart 14 72 167 = 6232622398265 :=
    certifiedMarkedConcat 14 72 2 165
      176328460187 6056293938078 6232622398265
      endpointMark14At72 totalAt74 (by decide)
  have totalAt70 : markedEndpointPart 14 70 169 = 6415721424862 :=
    certifiedMarkedConcat 14 70 2 167
      183099026597 6232622398265 6415721424862
      endpointMark14At70 totalAt72 (by decide)
  have totalAt68 : markedEndpointPart 14 68 171 = 6605987427988 :=
    certifiedMarkedConcat 14 68 2 169
      190266003126 6415721424862 6605987427988
      endpointMark14At68 totalAt70 (by decide)
  have totalAt66 : markedEndpointPart 14 66 173 = 6803851218719 :=
    certifiedMarkedConcat 14 66 2 171
      197863790731 6605987427988 6803851218719
      endpointMark14At66 totalAt68 (by decide)
  have totalAt64 : markedEndpointPart 14 64 175 = 7009782929854 :=
    certifiedMarkedConcat 14 64 2 173
      205931711135 6803851218719 7009782929854
      endpointMark14At64 totalAt66 (by decide)
  have totalAt60 : markedEndpointPart 14 60 179 = 7447959634655 :=
    certifiedMarkedConcat 14 60 4 175
      438176704801 7009782929854 7447959634655
      endpointMark14At60 totalAt64 (by decide)
  have totalAt56 : markedEndpointPart 14 56 183 = 7925284896239 :=
    certifiedMarkedConcat 14 56 4 179
      477325261584 7447959634655 7925284896239
      endpointMark14At56 totalAt60 (by decide)
  have totalAt52 : markedEndpointPart 14 52 187 = 8447587306727 :=
    certifiedMarkedConcat 14 52 4 183
      522302410488 7925284896239 8447587306727
      endpointMark14At52 totalAt56 (by decide)
  exact (markedEndpoint_whole 14).symm.trans totalAt52

private theorem endpointPairTotal14 : analyticPairWord 0 ⟨7, by decide⟩=296329709024 := by
  have totalAt648 : pairEndpointPart 0 ⟨7, by decide⟩ 648 17 = 2380840590 :=
    endpointPair14At648
  have totalAt630 : pairEndpointPart 0 ⟨7, by decide⟩ 630 35 = 5192486985 :=
    (pairEndpoint_split 0 ⟨7, by decide⟩ 630 18 17).trans
      ((congrArg₂ (fun x y : ℤ => x+y) endpointPair14At630 totalAt648).trans (by decide))
  have totalAt612 : pairEndpointPart 0 ⟨7, by decide⟩ 612 53 = 9110094155 :=
    (pairEndpoint_split 0 ⟨7, by decide⟩ 612 18 35).trans
      ((congrArg₂ (fun x y : ℤ => x+y) endpointPair14At612 totalAt630).trans (by decide))
  have totalAt594 : pairEndpointPart 0 ⟨7, by decide⟩ 594 71 = 13866861054 :=
    (pairEndpoint_split 0 ⟨7, by decide⟩ 594 18 53).trans
      ((congrArg₂ (fun x y : ℤ => x+y) endpointPair14At594 totalAt612).trans (by decide))
  have totalAt576 : pairEndpointPart 0 ⟨7, by decide⟩ 576 89 = 17049429860 :=
    (pairEndpoint_split 0 ⟨7, by decide⟩ 576 18 71).trans
      ((congrArg₂ (fun x y : ℤ => x+y) endpointPair14At576 totalAt594).trans (by decide))
  have totalAt558 : pairEndpointPart 0 ⟨7, by decide⟩ 558 107 = 23717710072 :=
    (pairEndpoint_split 0 ⟨7, by decide⟩ 558 18 89).trans
      ((congrArg₂ (fun x y : ℤ => x+y) endpointPair14At558 totalAt576).trans (by decide))
  have totalAt540 : pairEndpointPart 0 ⟨7, by decide⟩ 540 125 = 26690520611 :=
    (pairEndpoint_split 0 ⟨7, by decide⟩ 540 18 107).trans
      ((congrArg₂ (fun x y : ℤ => x+y) endpointPair14At540 totalAt558).trans (by decide))
  have totalAt522 : pairEndpointPart 0 ⟨7, by decide⟩ 522 143 = 34296580771 :=
    (pairEndpoint_split 0 ⟨7, by decide⟩ 522 18 125).trans
      ((congrArg₂ (fun x y : ℤ => x+y) endpointPair14At522 totalAt540).trans (by decide))
  have totalAt504 : pairEndpointPart 0 ⟨7, by decide⟩ 504 161 = 37467748907 :=
    (pairEndpoint_split 0 ⟨7, by decide⟩ 504 18 143).trans
      ((congrArg₂ (fun x y : ℤ => x+y) endpointPair14At504 totalAt522).trans (by decide))
  have totalAt486 : pairEndpointPart 0 ⟨7, by decide⟩ 486 179 = 46474373988 :=
    (pairEndpoint_split 0 ⟨7, by decide⟩ 486 18 161).trans
      ((congrArg₂ (fun x y : ℤ => x+y) endpointPair14At486 totalAt504).trans (by decide))
  have totalAt468 : pairEndpointPart 0 ⟨7, by decide⟩ 468 197 = 49610824680 :=
    (pairEndpoint_split 0 ⟨7, by decide⟩ 468 18 179).trans
      ((congrArg₂ (fun x y : ℤ => x+y) endpointPair14At468 totalAt486).trans (by decide))
  have totalAt450 : pairEndpointPart 0 ⟨7, by decide⟩ 450 215 = 57735633157 :=
    (pairEndpoint_split 0 ⟨7, by decide⟩ 450 18 197).trans
      ((congrArg₂ (fun x y : ℤ => x+y) endpointPair14At450 totalAt468).trans (by decide))
  have totalAt432 : pairEndpointPart 0 ⟨7, by decide⟩ 432 233 = 63809099878 :=
    (pairEndpoint_split 0 ⟨7, by decide⟩ 432 18 215).trans
      ((congrArg₂ (fun x y : ℤ => x+y) endpointPair14At432 totalAt450).trans (by decide))
  have totalAt414 : pairEndpointPart 0 ⟨7, by decide⟩ 414 251 = 69712360640 :=
    (pairEndpoint_split 0 ⟨7, by decide⟩ 414 18 233).trans
      ((congrArg₂ (fun x y : ℤ => x+y) endpointPair14At414 totalAt432).trans (by decide))
  have totalAt396 : pairEndpointPart 0 ⟨7, by decide⟩ 396 269 = 81373169874 :=
    (pairEndpoint_split 0 ⟨7, by decide⟩ 396 18 251).trans
      ((congrArg₂ (fun x y : ℤ => x+y) endpointPair14At396 totalAt414).trans (by decide))
  have totalAt378 : pairEndpointPart 0 ⟨7, by decide⟩ 378 287 = 84432188009 :=
    (pairEndpoint_split 0 ⟨7, by decide⟩ 378 18 269).trans
      ((congrArg₂ (fun x y : ℤ => x+y) endpointPair14At378 totalAt396).trans (by decide))
  have totalAt360 : pairEndpointPart 0 ⟨7, by decide⟩ 360 305 = 93304223082 :=
    (pairEndpoint_split 0 ⟨7, by decide⟩ 360 18 287).trans
      ((congrArg₂ (fun x y : ℤ => x+y) endpointPair14At360 totalAt378).trans (by decide))
  have totalAt342 : pairEndpointPart 0 ⟨7, by decide⟩ 342 323 = 103576924342 :=
    (pairEndpoint_split 0 ⟨7, by decide⟩ 342 18 305).trans
      ((congrArg₂ (fun x y : ℤ => x+y) endpointPair14At342 totalAt360).trans (by decide))
  have totalAt324 : pairEndpointPart 0 ⟨7, by decide⟩ 324 341 = 108040669012 :=
    (pairEndpoint_split 0 ⟨7, by decide⟩ 324 18 323).trans
      ((congrArg₂ (fun x y : ℤ => x+y) endpointPair14At324 totalAt342).trans (by decide))
  have totalAt306 : pairEndpointPart 0 ⟨7, by decide⟩ 306 359 = 118586324306 :=
    (pairEndpoint_split 0 ⟨7, by decide⟩ 306 18 341).trans
      ((congrArg₂ (fun x y : ℤ => x+y) endpointPair14At306 totalAt324).trans (by decide))
  have totalAt288 : pairEndpointPart 0 ⟨7, by decide⟩ 288 377 = 129257593354 :=
    (pairEndpoint_split 0 ⟨7, by decide⟩ 288 18 359).trans
      ((congrArg₂ (fun x y : ℤ => x+y) endpointPair14At288 totalAt306).trans (by decide))
  have totalAt270 : pairEndpointPart 0 ⟨7, by decide⟩ 270 395 = 134187352503 :=
    (pairEndpoint_split 0 ⟨7, by decide⟩ 270 18 377).trans
      ((congrArg₂ (fun x y : ℤ => x+y) endpointPair14At270 totalAt288).trans (by decide))
  have totalAt252 : pairEndpointPart 0 ⟨7, by decide⟩ 252 413 = 145419795896 :=
    (pairEndpoint_split 0 ⟨7, by decide⟩ 252 18 395).trans
      ((congrArg₂ (fun x y : ℤ => x+y) endpointPair14At252 totalAt270).trans (by decide))
  have totalAt234 : pairEndpointPart 0 ⟨7, by decide⟩ 234 431 = 158620411530 :=
    (pairEndpoint_split 0 ⟨7, by decide⟩ 234 18 413).trans
      ((congrArg₂ (fun x y : ℤ => x+y) endpointPair14At234 totalAt252).trans (by decide))
  have totalAt216 : pairEndpointPart 0 ⟨7, by decide⟩ 216 449 = 162888221462 :=
    (pairEndpoint_split 0 ⟨7, by decide⟩ 216 18 431).trans
      ((congrArg₂ (fun x y : ℤ => x+y) endpointPair14At216 totalAt234).trans (by decide))
  have totalAt198 : pairEndpointPart 0 ⟨7, by decide⟩ 198 467 = 173119687064 :=
    (pairEndpoint_split 0 ⟨7, by decide⟩ 198 18 449).trans
      ((congrArg₂ (fun x y : ℤ => x+y) endpointPair14At198 totalAt216).trans (by decide))
  have totalAt180 : pairEndpointPart 0 ⟨7, by decide⟩ 180 485 = 189967617534 :=
    (pairEndpoint_split 0 ⟨7, by decide⟩ 180 18 467).trans
      ((congrArg₂ (fun x y : ℤ => x+y) endpointPair14At180 totalAt198).trans (by decide))
  have totalAt162 : pairEndpointPart 0 ⟨7, by decide⟩ 162 503 = 193182557293 :=
    (pairEndpoint_split 0 ⟨7, by decide⟩ 162 18 485).trans
      ((congrArg₂ (fun x y : ℤ => x+y) endpointPair14At162 totalAt180).trans (by decide))
  have totalAt144 : pairEndpointPart 0 ⟨7, by decide⟩ 144 521 = 202233801993 :=
    (pairEndpoint_split 0 ⟨7, by decide⟩ 144 18 503).trans
      ((congrArg₂ (fun x y : ℤ => x+y) endpointPair14At144 totalAt162).trans (by decide))
  have totalAt126 : pairEndpointPart 0 ⟨7, by decide⟩ 126 539 = 218791160082 :=
    (pairEndpoint_split 0 ⟨7, by decide⟩ 126 18 521).trans
      ((congrArg₂ (fun x y : ℤ => x+y) endpointPair14At126 totalAt144).trans (by decide))
  have totalAt108 : pairEndpointPart 0 ⟨7, by decide⟩ 108 557 = 225403427745 :=
    (pairEndpoint_split 0 ⟨7, by decide⟩ 108 18 539).trans
      ((congrArg₂ (fun x y : ℤ => x+y) endpointPair14At108 totalAt126).trans (by decide))
  have totalAt90 : pairEndpointPart 0 ⟨7, by decide⟩ 90 575 = 232628542326 :=
    (pairEndpoint_split 0 ⟨7, by decide⟩ 90 18 557).trans
      ((congrArg₂ (fun x y : ℤ => x+y) endpointPair14At90 totalAt108).trans (by decide))
  have totalAt72 : pairEndpointPart 0 ⟨7, by decide⟩ 72 593 = 246670857244 :=
    (pairEndpoint_split 0 ⟨7, by decide⟩ 72 18 575).trans
      ((congrArg₂ (fun x y : ℤ => x+y) endpointPair14At72 totalAt90).trans (by decide))
  have totalAt54 : pairEndpointPart 0 ⟨7, by decide⟩ 54 611 = 260027910512 :=
    (pairEndpoint_split 0 ⟨7, by decide⟩ 54 18 593).trans
      ((congrArg₂ (fun x y : ℤ => x+y) endpointPair14At54 totalAt72).trans (by decide))
  have totalAt36 : pairEndpointPart 0 ⟨7, by decide⟩ 36 629 = 265214656727 :=
    (pairEndpoint_split 0 ⟨7, by decide⟩ 36 18 611).trans
      ((congrArg₂ (fun x y : ℤ => x+y) endpointPair14At36 totalAt54).trans (by decide))
  have totalAt18 : pairEndpointPart 0 ⟨7, by decide⟩ 18 647 = 276689325314 :=
    (pairEndpoint_split 0 ⟨7, by decide⟩ 18 18 629).trans
      ((congrArg₂ (fun x y : ℤ => x+y) endpointPair14At18 totalAt36).trans (by decide))
  have totalAt0 : pairEndpointPart 0 ⟨7, by decide⟩ 0 665 = 296329709024 :=
    (pairEndpoint_split 0 ⟨7, by decide⟩ 0 18 647).trans
      ((congrArg₂ (fun x y : ℤ => x+y) endpointPair14At0 totalAt18).trans (by decide))
  exact (pairEndpoint_whole 0 ⟨7, by decide⟩).symm.trans totalAt0

private theorem checkedCost14 : signedEndpointCost 0 ⟨7, by decide⟩=8583274250381259 := by
  change (1053:ℤ)*((analyticMarkedFor packedPower 14:ℤ)-analyticPairWord 0 ⟨7, by decide⟩)=8583274250381259
  exact (congrArg₂ (fun mark : ℕ => fun refund : ℤ => (1053:ℤ)*((mark:ℤ)-refund))
    endpointMarkTotal14 endpointPairTotal14).trans (by decide)

private theorem endpointMarkTotal1 : analyticMarkedFor packedPower 1=8424978807113 := by
  have totalAt236 : markedEndpointPart 1 236 3 = 49852375906 :=
    endpointMark1At236
  have totalAt232 : markedEndpointPart 1 232 7 = 116098787925 :=
    certifiedMarkedConcat 1 232 4 3
      66246412019 49852375906 116098787925
      endpointMark1At232 totalAt236 (by decide)
  have totalAt228 : markedEndpointPart 1 228 11 = 182177542002 :=
    certifiedMarkedConcat 1 228 4 7
      66078754077 116098787925 182177542002
      endpointMark1At228 totalAt232 (by decide)
  have totalAt224 : markedEndpointPart 1 224 15 = 248371964128 :=
    certifiedMarkedConcat 1 224 4 11
      66194422126 182177542002 248371964128
      endpointMark1At224 totalAt228 (by decide)
  have totalAt222 : markedEndpointPart 1 222 17 = 281538758386 :=
    certifiedMarkedConcat 1 222 2 15
      33166794258 248371964128 281538758386
      endpointMark1At222 totalAt224 (by decide)
  have totalAt220 : markedEndpointPart 1 220 19 = 314788644709 :=
    certifiedMarkedConcat 1 220 2 17
      33249886323 281538758386 314788644709
      endpointMark1At220 totalAt222 (by decide)
  have totalAt218 : markedEndpointPart 1 218 21 = 348147318484 :=
    certifiedMarkedConcat 1 218 2 19
      33358673775 314788644709 348147318484
      endpointMark1At218 totalAt220 (by decide)
  have totalAt216 : markedEndpointPart 1 216 23 = 381647293022 :=
    certifiedMarkedConcat 1 216 2 21
      33499974538 348147318484 381647293022
      endpointMark1At216 totalAt218 (by decide)
  have totalAt214 : markedEndpointPart 1 214 25 = 415308960049 :=
    certifiedMarkedConcat 1 214 2 23
      33661667027 381647293022 415308960049
      endpointMark1At214 totalAt216 (by decide)
  have totalAt212 : markedEndpointPart 1 212 27 = 449218461964 :=
    certifiedMarkedConcat 1 212 2 25
      33909501915 415308960049 449218461964
      endpointMark1At212 totalAt214 (by decide)
  have totalAt210 : markedEndpointPart 1 210 29 = 483665452263 :=
    certifiedMarkedConcat 1 210 2 27
      34446990299 449218461964 483665452263
      endpointMark1At210 totalAt212 (by decide)
  have totalAt208 : markedEndpointPart 1 208 31 = 519009179958 :=
    certifiedMarkedConcat 1 208 2 29
      35343727695 483665452263 519009179958
      endpointMark1At208 totalAt210 (by decide)
  have totalAt206 : markedEndpointPart 1 206 33 = 555464621875 :=
    certifiedMarkedConcat 1 206 2 31
      36455441917 519009179958 555464621875
      endpointMark1At206 totalAt208 (by decide)
  have totalAt204 : markedEndpointPart 1 204 35 = 593129767739 :=
    certifiedMarkedConcat 1 204 2 33
      37665145864 555464621875 593129767739
      endpointMark1At204 totalAt206 (by decide)
  have totalAt202 : markedEndpointPart 1 202 37 = 632004316954 :=
    certifiedMarkedConcat 1 202 2 35
      38874549215 593129767739 632004316954
      endpointMark1At202 totalAt204 (by decide)
  have totalAt200 : markedEndpointPart 1 200 39 = 672064471827 :=
    certifiedMarkedConcat 1 200 2 37
      40060154873 632004316954 672064471827
      endpointMark1At200 totalAt202 (by decide)
  have totalAt198 : markedEndpointPart 1 198 41 = 713248581803 :=
    certifiedMarkedConcat 1 198 2 39
      41184109976 672064471827 713248581803
      endpointMark1At198 totalAt200 (by decide)
  have totalAt196 : markedEndpointPart 1 196 43 = 755543798515 :=
    certifiedMarkedConcat 1 196 2 41
      42295216712 713248581803 755543798515
      endpointMark1At196 totalAt198 (by decide)
  have totalAt194 : markedEndpointPart 1 194 45 = 798918330726 :=
    certifiedMarkedConcat 1 194 2 43
      43374532211 755543798515 798918330726
      endpointMark1At194 totalAt196 (by decide)
  have totalAt192 : markedEndpointPart 1 192 47 = 843379711362 :=
    certifiedMarkedConcat 1 192 2 45
      44461380636 798918330726 843379711362
      endpointMark1At192 totalAt194 (by decide)
  have totalAt190 : markedEndpointPart 1 190 49 = 888908236444 :=
    certifiedMarkedConcat 1 190 2 47
      45528525082 843379711362 888908236444
      endpointMark1At190 totalAt192 (by decide)
  have totalAt188 : markedEndpointPart 1 188 51 = 935565621424 :=
    certifiedMarkedConcat 1 188 2 49
      46657384980 888908236444 935565621424
      endpointMark1At188 totalAt190 (by decide)
  have totalAt186 : markedEndpointPart 1 186 53 = 983334311120 :=
    certifiedMarkedConcat 1 186 2 51
      47768689696 935565621424 983334311120
      endpointMark1At186 totalAt188 (by decide)
  have totalAt184 : markedEndpointPart 1 184 55 = 1032049481771 :=
    certifiedMarkedConcat 1 184 2 53
      48715170651 983334311120 1032049481771
      endpointMark1At184 totalAt186 (by decide)
  have totalAt182 : markedEndpointPart 1 182 57 = 1081841838346 :=
    certifiedMarkedConcat 1 182 2 55
      49792356575 1032049481771 1081841838346
      endpointMark1At182 totalAt184 (by decide)
  have totalAt180 : markedEndpointPart 1 180 59 = 1132709733501 :=
    certifiedMarkedConcat 1 180 2 57
      50867895155 1081841838346 1132709733501
      endpointMark1At180 totalAt182 (by decide)
  have totalAt178 : markedEndpointPart 1 178 61 = 1184685764663 :=
    certifiedMarkedConcat 1 178 2 59
      51976031162 1132709733501 1184685764663
      endpointMark1At178 totalAt180 (by decide)
  have totalAt176 : markedEndpointPart 1 176 63 = 1237748196471 :=
    certifiedMarkedConcat 1 176 2 61
      53062431808 1184685764663 1237748196471
      endpointMark1At176 totalAt178 (by decide)
  have totalAt172 : markedEndpointPart 1 172 67 = 1347246570235 :=
    certifiedMarkedConcat 1 172 4 63
      109498373764 1237748196471 1347246570235
      endpointMark1At172 totalAt176 (by decide)
  have totalAt168 : markedEndpointPart 1 168 71 = 1461294330720 :=
    certifiedMarkedConcat 1 168 4 67
      114047760485 1347246570235 1461294330720
      endpointMark1At168 totalAt172 (by decide)
  have totalAt164 : markedEndpointPart 1 164 75 = 1579999528014 :=
    certifiedMarkedConcat 1 164 4 71
      118705197294 1461294330720 1579999528014
      endpointMark1At164 totalAt168 (by decide)
  have totalAt160 : markedEndpointPart 1 160 79 = 1703480997710 :=
    certifiedMarkedConcat 1 160 4 75
      123481469696 1579999528014 1703480997710
      endpointMark1At160 totalAt164 (by decide)
  have totalAt156 : markedEndpointPart 1 156 83 = 1831902204229 :=
    certifiedMarkedConcat 1 156 4 79
      128421206519 1703480997710 1831902204229
      endpointMark1At156 totalAt160 (by decide)
  have totalAt152 : markedEndpointPart 1 152 87 = 1965430622591 :=
    certifiedMarkedConcat 1 152 4 83
      133528418362 1831902204229 1965430622591
      endpointMark1At152 totalAt156 (by decide)
  have totalAt148 : markedEndpointPart 1 148 91 = 2104243322540 :=
    certifiedMarkedConcat 1 148 4 87
      138812699949 1965430622591 2104243322540
      endpointMark1At148 totalAt152 (by decide)
  have totalAt144 : markedEndpointPart 1 144 95 = 2248541316196 :=
    certifiedMarkedConcat 1 144 4 91
      144297993656 2104243322540 2248541316196
      endpointMark1At144 totalAt148 (by decide)
  have totalAt140 : markedEndpointPart 1 140 99 = 2398373503525 :=
    certifiedMarkedConcat 1 140 4 95
      149832187329 2248541316196 2398373503525
      endpointMark1At140 totalAt144 (by decide)
  have totalAt136 : markedEndpointPart 1 136 103 = 2552866020183 :=
    certifiedMarkedConcat 1 136 4 99
      154492516658 2398373503525 2552866020183
      endpointMark1At136 totalAt140 (by decide)
  have totalAt132 : markedEndpointPart 1 132 107 = 2711706647473 :=
    certifiedMarkedConcat 1 132 4 103
      158840627290 2552866020183 2711706647473
      endpointMark1At132 totalAt136 (by decide)
  have totalAt128 : markedEndpointPart 1 128 111 = 2875128055667 :=
    certifiedMarkedConcat 1 128 4 107
      163421408194 2711706647473 2875128055667
      endpointMark1At128 totalAt132 (by decide)
  have totalAt124 : markedEndpointPart 1 124 115 = 3043738920787 :=
    certifiedMarkedConcat 1 124 4 111
      168610865120 2875128055667 3043738920787
      endpointMark1At124 totalAt128 (by decide)
  have totalAt120 : markedEndpointPart 1 120 119 = 3218520658108 :=
    certifiedMarkedConcat 1 120 4 115
      174781737321 3043738920787 3218520658108
      endpointMark1At120 totalAt124 (by decide)
  have totalAt116 : markedEndpointPart 1 116 123 = 3400469470965 :=
    certifiedMarkedConcat 1 116 4 119
      181948812857 3218520658108 3400469470965
      endpointMark1At116 totalAt120 (by decide)
  have totalAt112 : markedEndpointPart 1 112 127 = 3590594776160 :=
    certifiedMarkedConcat 1 112 4 123
      190125305195 3400469470965 3590594776160
      endpointMark1At112 totalAt116 (by decide)
  have totalAt110 : markedEndpointPart 1 110 129 = 3689043487787 :=
    certifiedMarkedConcat 1 110 2 127
      98448711627 3590594776160 3689043487787
      endpointMark1At110 totalAt112 (by decide)
  have totalAt108 : markedEndpointPart 1 108 131 = 3789933071640 :=
    certifiedMarkedConcat 1 108 2 129
      100889583853 3689043487787 3789933071640
      endpointMark1At108 totalAt110 (by decide)
  have totalAt106 : markedEndpointPart 1 106 133 = 3893400214392 :=
    certifiedMarkedConcat 1 106 2 131
      103467142752 3789933071640 3893400214392
      endpointMark1At106 totalAt108 (by decide)
  have totalAt104 : markedEndpointPart 1 104 135 = 3999580821147 :=
    certifiedMarkedConcat 1 104 2 133
      106180606755 3893400214392 3999580821147
      endpointMark1At104 totalAt106 (by decide)
  have totalAt102 : markedEndpointPart 1 102 137 = 4108633604436 :=
    certifiedMarkedConcat 1 102 2 135
      109052783289 3999580821147 4108633604436
      endpointMark1At102 totalAt104 (by decide)
  have totalAt100 : markedEndpointPart 1 100 139 = 4220697580922 :=
    certifiedMarkedConcat 1 100 2 137
      112063976486 4108633604436 4220697580922
      endpointMark1At100 totalAt102 (by decide)
  have totalAt98 : markedEndpointPart 1 98 141 = 4335945179997 :=
    certifiedMarkedConcat 1 98 2 139
      115247599075 4220697580922 4335945179997
      endpointMark1At98 totalAt100 (by decide)
  have totalAt96 : markedEndpointPart 1 96 143 = 4454531890681 :=
    certifiedMarkedConcat 1 96 2 141
      118586710684 4335945179997 4454531890681
      endpointMark1At96 totalAt98 (by decide)
  have totalAt94 : markedEndpointPart 1 94 145 = 4576636698790 :=
    certifiedMarkedConcat 1 94 2 143
      122104808109 4454531890681 4576636698790
      endpointMark1At94 totalAt96 (by decide)
  have totalAt92 : markedEndpointPart 1 92 147 = 4702446042877 :=
    certifiedMarkedConcat 1 92 2 145
      125809344087 4576636698790 4702446042877
      endpointMark1At92 totalAt94 (by decide)
  have totalAt90 : markedEndpointPart 1 90 149 = 4832142796981 :=
    certifiedMarkedConcat 1 90 2 147
      129696754104 4702446042877 4832142796981
      endpointMark1At90 totalAt92 (by decide)
  have totalAt88 : markedEndpointPart 1 88 151 = 4965940634932 :=
    certifiedMarkedConcat 1 88 2 149
      133797837951 4832142796981 4965940634932
      endpointMark1At88 totalAt90 (by decide)
  have totalAt86 : markedEndpointPart 1 86 153 = 5104045832239 :=
    certifiedMarkedConcat 1 86 2 151
      138105197307 4965940634932 5104045832239
      endpointMark1At86 totalAt88 (by decide)
  have totalAt84 : markedEndpointPart 1 84 155 = 5246694330858 :=
    certifiedMarkedConcat 1 84 2 153
      142648498619 5104045832239 5246694330858
      endpointMark1At84 totalAt86 (by decide)
  have totalAt82 : markedEndpointPart 1 82 157 = 5394129301867 :=
    certifiedMarkedConcat 1 82 2 155
      147434971009 5246694330858 5394129301867
      endpointMark1At82 totalAt84 (by decide)
  have totalAt80 : markedEndpointPart 1 80 159 = 5546621759396 :=
    certifiedMarkedConcat 1 80 2 157
      152492457529 5394129301867 5546621759396
      endpointMark1At80 totalAt82 (by decide)
  have totalAt78 : markedEndpointPart 1 78 161 = 5704468744707 :=
    certifiedMarkedConcat 1 78 2 159
      157846985311 5546621759396 5704468744707
      endpointMark1At78 totalAt80 (by decide)
  have totalAt76 : markedEndpointPart 1 76 163 = 5868008405917 :=
    certifiedMarkedConcat 1 76 2 161
      163539661210 5704468744707 5868008405917
      endpointMark1At76 totalAt78 (by decide)
  have totalAt74 : markedEndpointPart 1 74 165 = 6037587840365 :=
    certifiedMarkedConcat 1 74 2 163
      169579434448 5868008405917 6037587840365
      endpointMark1At74 totalAt76 (by decide)
  have totalAt72 : markedEndpointPart 1 72 167 = 6213562825597 :=
    certifiedMarkedConcat 1 72 2 165
      175974985232 6037587840365 6213562825597
      endpointMark1At72 totalAt74 (by decide)
  have totalAt70 : markedEndpointPart 1 70 169 = 6396305670141 :=
    certifiedMarkedConcat 1 70 2 167
      182742844544 6213562825597 6396305670141
      endpointMark1At70 totalAt72 (by decide)
  have totalAt68 : markedEndpointPart 1 68 171 = 6586214857265 :=
    certifiedMarkedConcat 1 68 2 169
      189909187124 6396305670141 6586214857265
      endpointMark1At68 totalAt70 (by decide)
  have totalAt66 : markedEndpointPart 1 66 173 = 6783721991704 :=
    certifiedMarkedConcat 1 66 2 171
      197507134439 6586214857265 6783721991704
      endpointMark1At66 totalAt68 (by decide)
  have totalAt64 : markedEndpointPart 1 64 175 = 6989297510388 :=
    certifiedMarkedConcat 1 64 2 173
      205575518684 6783721991704 6989297510388
      endpointMark1At64 totalAt66 (by decide)
  have totalAt60 : markedEndpointPart 1 60 179 = 7426763656897 :=
    certifiedMarkedConcat 1 60 4 175
      437466146509 6989297510388 7426763656897
      endpointMark1At60 totalAt64 (by decide)
  have totalAt56 : markedEndpointPart 1 56 183 = 7903381120978 :=
    certifiedMarkedConcat 1 56 4 179
      476617464081 7426763656897 7903381120978
      endpointMark1At56 totalAt60 (by decide)
  have totalAt52 : markedEndpointPart 1 52 187 = 8424978807113 :=
    certifiedMarkedConcat 1 52 4 183
      521597686135 7903381120978 8424978807113
      endpointMark1At52 totalAt56 (by decide)
  exact (markedEndpoint_whole 1).symm.trans totalAt52

private theorem endpointPairTotal1 : analyticPairWord 1 ⟨0, by decide⟩=287471792427 := by
  have totalAt648 : pairEndpointPart 1 ⟨0, by decide⟩ 648 17 = 2182752009 :=
    endpointPair1At648
  have totalAt630 : pairEndpointPart 1 ⟨0, by decide⟩ 630 35 = 4752776179 :=
    (pairEndpoint_split 1 ⟨0, by decide⟩ 630 18 17).trans
      ((congrArg₂ (fun x y : ℤ => x+y) endpointPair1At630 totalAt648).trans (by decide))
  have totalAt612 : pairEndpointPart 1 ⟨0, by decide⟩ 612 53 = 8454807553 :=
    (pairEndpoint_split 1 ⟨0, by decide⟩ 612 18 35).trans
      ((congrArg₂ (fun x y : ℤ => x+y) endpointPair1At612 totalAt630).trans (by decide))
  have totalAt594 : pairEndpointPart 1 ⟨0, by decide⟩ 594 71 = 12996154091 :=
    (pairEndpoint_split 1 ⟨0, by decide⟩ 594 18 53).trans
      ((congrArg₂ (fun x y : ℤ => x+y) endpointPair1At594 totalAt612).trans (by decide))
  have totalAt576 : pairEndpointPart 1 ⟨0, by decide⟩ 576 89 = 15927948793 :=
    (pairEndpoint_split 1 ⟨0, by decide⟩ 576 18 71).trans
      ((congrArg₂ (fun x y : ℤ => x+y) endpointPair1At576 totalAt594).trans (by decide))
  have totalAt558 : pairEndpointPart 1 ⟨0, by decide⟩ 558 107 = 22399511035 :=
    (pairEndpoint_split 1 ⟨0, by decide⟩ 558 18 89).trans
      ((congrArg₂ (fun x y : ℤ => x+y) endpointPair1At558 totalAt576).trans (by decide))
  have totalAt540 : pairEndpointPart 1 ⟨0, by decide⟩ 540 125 = 25165200751 :=
    (pairEndpoint_split 1 ⟨0, by decide⟩ 540 18 107).trans
      ((congrArg₂ (fun x y : ℤ => x+y) endpointPair1At540 totalAt558).trans (by decide))
  have totalAt522 : pairEndpointPart 1 ⟨0, by decide⟩ 522 143 = 32547602588 :=
    (pairEndpoint_split 1 ⟨0, by decide⟩ 522 18 125).trans
      ((congrArg₂ (fun x y : ℤ => x+y) endpointPair1At522 totalAt540).trans (by decide))
  have totalAt504 : pairEndpointPart 1 ⟨0, by decide⟩ 504 161 = 35467932821 :=
    (pairEndpoint_split 1 ⟨0, by decide⟩ 504 18 143).trans
      ((congrArg₂ (fun x y : ℤ => x+y) endpointPair1At504 totalAt522).trans (by decide))
  have totalAt486 : pairEndpointPart 1 ⟨0, by decide⟩ 486 179 = 44299894820 :=
    (pairEndpoint_split 1 ⟨0, by decide⟩ 486 18 161).trans
      ((congrArg₂ (fun x y : ℤ => x+y) endpointPair1At486 totalAt504).trans (by decide))
  have totalAt468 : pairEndpointPart 1 ⟨0, by decide⟩ 468 197 = 47238037683 :=
    (pairEndpoint_split 1 ⟨0, by decide⟩ 468 18 179).trans
      ((congrArg₂ (fun x y : ℤ => x+y) endpointPair1At468 totalAt486).trans (by decide))
  have totalAt450 : pairEndpointPart 1 ⟨0, by decide⟩ 450 215 = 55140834631 :=
    (pairEndpoint_split 1 ⟨0, by decide⟩ 450 18 197).trans
      ((congrArg₂ (fun x y : ℤ => x+y) endpointPair1At450 totalAt468).trans (by decide))
  have totalAt432 : pairEndpointPart 1 ⟨0, by decide⟩ 432 233 = 60986427043 :=
    (pairEndpoint_split 1 ⟨0, by decide⟩ 432 18 215).trans
      ((congrArg₂ (fun x y : ℤ => x+y) endpointPair1At432 totalAt450).trans (by decide))
  have totalAt414 : pairEndpointPart 1 ⟨0, by decide⟩ 414 251 = 66674684434 :=
    (pairEndpoint_split 1 ⟨0, by decide⟩ 414 18 233).trans
      ((congrArg₂ (fun x y : ℤ => x+y) endpointPair1At414 totalAt432).trans (by decide))
  have totalAt396 : pairEndpointPart 1 ⟨0, by decide⟩ 396 269 = 78187583883 :=
    (pairEndpoint_split 1 ⟨0, by decide⟩ 396 18 251).trans
      ((congrArg₂ (fun x y : ℤ => x+y) endpointPair1At396 totalAt414).trans (by decide))
  have totalAt378 : pairEndpointPart 1 ⟨0, by decide⟩ 378 287 = 81040359562 :=
    (pairEndpoint_split 1 ⟨0, by decide⟩ 378 18 269).trans
      ((congrArg₂ (fun x y : ℤ => x+y) endpointPair1At378 totalAt396).trans (by decide))
  have totalAt360 : pairEndpointPart 1 ⟨0, by decide⟩ 360 305 = 89689804627 :=
    (pairEndpoint_split 1 ⟨0, by decide⟩ 360 18 287).trans
      ((congrArg₂ (fun x y : ℤ => x+y) endpointPair1At360 totalAt378).trans (by decide))
  have totalAt342 : pairEndpointPart 1 ⟨0, by decide⟩ 342 323 = 99778463325 :=
    (pairEndpoint_split 1 ⟨0, by decide⟩ 342 18 305).trans
      ((congrArg₂ (fun x y : ℤ => x+y) endpointPair1At342 totalAt360).trans (by decide))
  have totalAt324 : pairEndpointPart 1 ⟨0, by decide⟩ 324 341 = 103988527712 :=
    (pairEndpoint_split 1 ⟨0, by decide⟩ 324 18 323).trans
      ((congrArg₂ (fun x y : ℤ => x+y) endpointPair1At324 totalAt342).trans (by decide))
  have totalAt306 : pairEndpointPart 1 ⟨0, by decide⟩ 306 359 = 114361325518 :=
    (pairEndpoint_split 1 ⟨0, by decide⟩ 306 18 341).trans
      ((congrArg₂ (fun x y : ℤ => x+y) endpointPair1At306 totalAt324).trans (by decide))
  have totalAt288 : pairEndpointPart 1 ⟨0, by decide⟩ 288 377 = 124894803923 :=
    (pairEndpoint_split 1 ⟨0, by decide⟩ 288 18 359).trans
      ((congrArg₂ (fun x y : ℤ => x+y) endpointPair1At288 totalAt306).trans (by decide))
  have totalAt270 : pairEndpointPart 1 ⟨0, by decide⟩ 270 395 = 129611926786 :=
    (pairEndpoint_split 1 ⟨0, by decide⟩ 270 18 377).trans
      ((congrArg₂ (fun x y : ℤ => x+y) endpointPair1At270 totalAt288).trans (by decide))
  have totalAt252 : pairEndpointPart 1 ⟨0, by decide⟩ 252 413 = 140618023361 :=
    (pairEndpoint_split 1 ⟨0, by decide⟩ 252 18 395).trans
      ((congrArg₂ (fun x y : ℤ => x+y) endpointPair1At252 totalAt270).trans (by decide))
  have totalAt234 : pairEndpointPart 1 ⟨0, by decide⟩ 234 431 = 153663167609 :=
    (pairEndpoint_split 1 ⟨0, by decide⟩ 234 18 413).trans
      ((congrArg₂ (fun x y : ℤ => x+y) endpointPair1At234 totalAt252).trans (by decide))
  have totalAt216 : pairEndpointPart 1 ⟨0, by decide⟩ 216 449 = 157666778555 :=
    (pairEndpoint_split 1 ⟨0, by decide⟩ 216 18 431).trans
      ((congrArg₂ (fun x y : ℤ => x+y) endpointPair1At216 totalAt234).trans (by decide))
  have totalAt198 : pairEndpointPart 1 ⟨0, by decide⟩ 198 467 = 167716957885 :=
    (pairEndpoint_split 1 ⟨0, by decide⟩ 198 18 449).trans
      ((congrArg₂ (fun x y : ℤ => x+y) endpointPair1At198 totalAt216).trans (by decide))
  have totalAt180 : pairEndpointPart 1 ⟨0, by decide⟩ 180 485 = 184437360641 :=
    (pairEndpoint_split 1 ⟨0, by decide⟩ 180 18 467).trans
      ((congrArg₂ (fun x y : ℤ => x+y) endpointPair1At180 totalAt198).trans (by decide))
  have totalAt162 : pairEndpointPart 1 ⟨0, by decide⟩ 162 503 = 187444545403 :=
    (pairEndpoint_split 1 ⟨0, by decide⟩ 162 18 485).trans
      ((congrArg₂ (fun x y : ℤ => x+y) endpointPair1At162 totalAt180).trans (by decide))
  have totalAt144 : pairEndpointPart 1 ⟨0, by decide⟩ 144 521 = 196273176862 :=
    (pairEndpoint_split 1 ⟨0, by decide⟩ 144 18 503).trans
      ((congrArg₂ (fun x y : ℤ => x+y) endpointPair1At144 totalAt162).trans (by decide))
  have totalAt126 : pairEndpointPart 1 ⟨0, by decide⟩ 126 539 = 212638834061 :=
    (pairEndpoint_split 1 ⟨0, by decide⟩ 126 18 521).trans
      ((congrArg₂ (fun x y : ℤ => x+y) endpointPair1At126 totalAt144).trans (by decide))
  have totalAt108 : pairEndpointPart 1 ⟨0, by decide⟩ 108 557 = 219018684737 :=
    (pairEndpoint_split 1 ⟨0, by decide⟩ 108 18 539).trans
      ((congrArg₂ (fun x y : ℤ => x+y) endpointPair1At108 totalAt126).trans (by decide))
  have totalAt90 : pairEndpointPart 1 ⟨0, by decide⟩ 90 575 = 226010590333 :=
    (pairEndpoint_split 1 ⟨0, by decide⟩ 90 18 557).trans
      ((congrArg₂ (fun x y : ℤ => x+y) endpointPair1At90 totalAt108).trans (by decide))
  have totalAt72 : pairEndpointPart 1 ⟨0, by decide⟩ 72 593 = 239873562287 :=
    (pairEndpoint_split 1 ⟨0, by decide⟩ 72 18 575).trans
      ((congrArg₂ (fun x y : ℤ => x+y) endpointPair1At72 totalAt90).trans (by decide))
  have totalAt54 : pairEndpointPart 1 ⟨0, by decide⟩ 54 611 = 251788146683 :=
    (pairEndpoint_split 1 ⟨0, by decide⟩ 54 18 593).trans
      ((congrArg₂ (fun x y : ℤ => x+y) endpointPair1At54 totalAt72).trans (by decide))
  have totalAt36 : pairEndpointPart 1 ⟨0, by decide⟩ 36 629 = 256759499046 :=
    (pairEndpoint_split 1 ⟨0, by decide⟩ 36 18 611).trans
      ((congrArg₂ (fun x y : ℤ => x+y) endpointPair1At36 totalAt54).trans (by decide))
  have totalAt18 : pairEndpointPart 1 ⟨0, by decide⟩ 18 647 = 268007156744 :=
    (pairEndpoint_split 1 ⟨0, by decide⟩ 18 18 629).trans
      ((congrArg₂ (fun x y : ℤ => x+y) endpointPair1At18 totalAt36).trans (by decide))
  have totalAt0 : pairEndpointPart 1 ⟨0, by decide⟩ 0 665 = 287471792427 :=
    (pairEndpoint_split 1 ⟨0, by decide⟩ 0 18 647).trans
      ((congrArg₂ (fun x y : ℤ => x+y) endpointPair1At0 totalAt18).trans (by decide))
  exact (pairEndpoint_whole 1 ⟨0, by decide⟩).symm.trans totalAt0

private theorem checkedCost1 : signedEndpointCost 1 ⟨0, by decide⟩=8511832337361556 := by
  change (1046:ℤ)*((analyticMarkedFor packedPower 1:ℤ)-analyticPairWord 1 ⟨0, by decide⟩)=8511832337361556
  exact (congrArg₂ (fun mark : ℕ => fun refund : ℤ => (1046:ℤ)*((mark:ℤ)-refund))
    endpointMarkTotal1 endpointPairTotal1).trans (by decide)

private theorem endpointMarkTotal13 : analyticMarkedFor packedPower 13=8440180397422 := by
  have totalAt236 : markedEndpointPart 13 236 3 = 50272483128 :=
    endpointMark13At236
  have totalAt232 : markedEndpointPart 13 232 7 = 117391000125 :=
    certifiedMarkedConcat 13 232 4 3
      67118516997 50272483128 117391000125
      endpointMark13At232 totalAt236 (by decide)
  have totalAt228 : markedEndpointPart 13 228 11 = 183839156292 :=
    certifiedMarkedConcat 13 228 4 7
      66448156167 117391000125 183839156292
      endpointMark13At228 totalAt232 (by decide)
  have totalAt224 : markedEndpointPart 13 224 15 = 250725761159 :=
    certifiedMarkedConcat 13 224 4 11
      66886604867 183839156292 250725761159
      endpointMark13At224 totalAt228 (by decide)
  have totalAt222 : markedEndpointPart 13 222 17 = 284129256566 :=
    certifiedMarkedConcat 13 222 2 15
      33403495407 250725761159 284129256566
      endpointMark13At222 totalAt224 (by decide)
  have totalAt220 : markedEndpointPart 13 220 19 = 317549918622 :=
    certifiedMarkedConcat 13 220 2 17
      33420662056 284129256566 317549918622
      endpointMark13At220 totalAt222 (by decide)
  have totalAt218 : markedEndpointPart 13 218 21 = 351019956587 :=
    certifiedMarkedConcat 13 218 2 19
      33470037965 317549918622 351019956587
      endpointMark13At218 totalAt220 (by decide)
  have totalAt216 : markedEndpointPart 13 216 23 = 384706247140 :=
    certifiedMarkedConcat 13 216 2 21
      33686290553 351019956587 384706247140
      endpointMark13At216 totalAt218 (by decide)
  have totalAt214 : markedEndpointPart 13 214 25 = 418621848140 :=
    certifiedMarkedConcat 13 214 2 23
      33915601000 384706247140 418621848140
      endpointMark13At214 totalAt216 (by decide)
  have totalAt212 : markedEndpointPart 13 212 27 = 452690808816 :=
    certifiedMarkedConcat 13 212 2 25
      34068960676 418621848140 452690808816
      endpointMark13At212 totalAt214 (by decide)
  have totalAt210 : markedEndpointPart 13 210 29 = 487404236407 :=
    certifiedMarkedConcat 13 210 2 27
      34713427591 452690808816 487404236407
      endpointMark13At210 totalAt212 (by decide)
  have totalAt208 : markedEndpointPart 13 208 31 = 523133022361 :=
    certifiedMarkedConcat 13 208 2 29
      35728785954 487404236407 523133022361
      endpointMark13At208 totalAt210 (by decide)
  have totalAt206 : markedEndpointPart 13 206 33 = 560069024934 :=
    certifiedMarkedConcat 13 206 2 31
      36936002573 523133022361 560069024934
      endpointMark13At206 totalAt208 (by decide)
  have totalAt204 : markedEndpointPart 13 204 35 = 598133432144 :=
    certifiedMarkedConcat 13 204 2 33
      38064407210 560069024934 598133432144
      endpointMark13At204 totalAt206 (by decide)
  have totalAt202 : markedEndpointPart 13 202 37 = 637435219079 :=
    certifiedMarkedConcat 13 202 2 35
      39301786935 598133432144 637435219079
      endpointMark13At202 totalAt204 (by decide)
  have totalAt200 : markedEndpointPart 13 200 39 = 677844173167 :=
    certifiedMarkedConcat 13 200 2 37
      40408954088 637435219079 677844173167
      endpointMark13At200 totalAt202 (by decide)
  have totalAt198 : markedEndpointPart 13 198 41 = 719337448557 :=
    certifiedMarkedConcat 13 198 2 39
      41493275390 677844173167 719337448557
      endpointMark13At198 totalAt200 (by decide)
  have totalAt196 : markedEndpointPart 13 196 43 = 762028793366 :=
    certifiedMarkedConcat 13 196 2 41
      42691344809 719337448557 762028793366
      endpointMark13At196 totalAt198 (by decide)
  have totalAt194 : markedEndpointPart 13 194 45 = 805666386487 :=
    certifiedMarkedConcat 13 194 2 43
      43637593121 762028793366 805666386487
      endpointMark13At194 totalAt196 (by decide)
  have totalAt192 : markedEndpointPart 13 192 47 = 850374298684 :=
    certifiedMarkedConcat 13 192 2 45
      44707912197 805666386487 850374298684
      endpointMark13At192 totalAt194 (by decide)
  have totalAt190 : markedEndpointPart 13 190 49 = 896150644522 :=
    certifiedMarkedConcat 13 190 2 47
      45776345838 850374298684 896150644522
      endpointMark13At190 totalAt192 (by decide)
  have totalAt188 : markedEndpointPart 13 188 51 = 943024383307 :=
    certifiedMarkedConcat 13 188 2 49
      46873738785 896150644522 943024383307
      endpointMark13At188 totalAt190 (by decide)
  have totalAt186 : markedEndpointPart 13 186 53 = 990993854705 :=
    certifiedMarkedConcat 13 186 2 51
      47969471398 943024383307 990993854705
      endpointMark13At186 totalAt188 (by decide)
  have totalAt184 : markedEndpointPart 13 184 55 = 1039851713214 :=
    certifiedMarkedConcat 13 184 2 53
      48857858509 990993854705 1039851713214
      endpointMark13At184 totalAt186 (by decide)
  have totalAt182 : markedEndpointPart 13 182 57 = 1089925782312 :=
    certifiedMarkedConcat 13 182 2 55
      50074069098 1039851713214 1089925782312
      endpointMark13At182 totalAt184 (by decide)
  have totalAt180 : markedEndpointPart 13 180 59 = 1140958897588 :=
    certifiedMarkedConcat 13 180 2 57
      51033115276 1089925782312 1140958897588
      endpointMark13At180 totalAt182 (by decide)
  have totalAt178 : markedEndpointPart 13 178 61 = 1193103325792 :=
    certifiedMarkedConcat 13 178 2 59
      52144428204 1140958897588 1193103325792
      endpointMark13At178 totalAt180 (by decide)
  have totalAt176 : markedEndpointPart 13 176 63 = 1246351703971 :=
    certifiedMarkedConcat 13 176 2 61
      53248378179 1193103325792 1246351703971
      endpointMark13At176 totalAt178 (by decide)
  have totalAt172 : markedEndpointPart 13 172 67 = 1356110531314 :=
    certifiedMarkedConcat 13 172 4 63
      109758827343 1246351703971 1356110531314
      endpointMark13At172 totalAt176 (by decide)
  have totalAt168 : markedEndpointPart 13 168 71 = 1470331012969 :=
    certifiedMarkedConcat 13 168 4 67
      114220481655 1356110531314 1470331012969
      endpointMark13At168 totalAt172 (by decide)
  have totalAt164 : markedEndpointPart 13 164 75 = 1589123668496 :=
    certifiedMarkedConcat 13 164 4 71
      118792655527 1470331012969 1589123668496
      endpointMark13At164 totalAt168 (by decide)
  have totalAt160 : markedEndpointPart 13 160 79 = 1712753258313 :=
    certifiedMarkedConcat 13 160 4 75
      123629589817 1589123668496 1712753258313
      endpointMark13At160 totalAt164 (by decide)
  have totalAt156 : markedEndpointPart 13 156 83 = 1841377905316 :=
    certifiedMarkedConcat 13 156 4 79
      128624647003 1712753258313 1841377905316
      endpointMark13At156 totalAt160 (by decide)
  have totalAt152 : markedEndpointPart 13 152 87 = 1975024215546 :=
    certifiedMarkedConcat 13 152 4 83
      133646310230 1841377905316 1975024215546
      endpointMark13At152 totalAt156 (by decide)
  have totalAt148 : markedEndpointPart 13 148 91 = 2113874512617 :=
    certifiedMarkedConcat 13 148 4 87
      138850297071 1975024215546 2113874512617
      endpointMark13At148 totalAt152 (by decide)
  have totalAt144 : markedEndpointPart 13 144 95 = 2258131593247 :=
    certifiedMarkedConcat 13 144 4 91
      144257080630 2113874512617 2258131593247
      endpointMark13At144 totalAt148 (by decide)
  have totalAt140 : markedEndpointPart 13 140 99 = 2407944987549 :=
    certifiedMarkedConcat 13 140 4 95
      149813394302 2258131593247 2407944987549
      endpointMark13At140 totalAt144 (by decide)
  have totalAt136 : markedEndpointPart 13 136 103 = 2562177217643 :=
    certifiedMarkedConcat 13 136 4 99
      154232230094 2407944987549 2562177217643
      endpointMark13At136 totalAt140 (by decide)
  have totalAt132 : markedEndpointPart 13 132 107 = 2720692329712 :=
    certifiedMarkedConcat 13 132 4 103
      158515112069 2562177217643 2720692329712
      endpointMark13At132 totalAt136 (by decide)
  have totalAt128 : markedEndpointPart 13 128 111 = 2883768576555 :=
    certifiedMarkedConcat 13 128 4 107
      163076246843 2720692329712 2883768576555
      endpointMark13At128 totalAt132 (by decide)
  have totalAt124 : markedEndpointPart 13 124 115 = 3052082953175 :=
    certifiedMarkedConcat 13 124 4 111
      168314376620 2883768576555 3052082953175
      endpointMark13At124 totalAt128 (by decide)
  have totalAt120 : markedEndpointPart 13 120 119 = 3226738134892 :=
    certifiedMarkedConcat 13 120 4 115
      174655181717 3052082953175 3226738134892
      endpointMark13At120 totalAt124 (by decide)
  have totalAt116 : markedEndpointPart 13 116 123 = 3408699671258 :=
    certifiedMarkedConcat 13 116 4 119
      181961536366 3226738134892 3408699671258
      endpointMark13At116 totalAt120 (by decide)
  have totalAt112 : markedEndpointPart 13 112 127 = 3598952669914 :=
    certifiedMarkedConcat 13 112 4 123
      190252998656 3408699671258 3598952669914
      endpointMark13At112 totalAt116 (by decide)
  have totalAt110 : markedEndpointPart 13 110 129 = 3697439461156 :=
    certifiedMarkedConcat 13 110 2 127
      98486791242 3598952669914 3697439461156
      endpointMark13At110 totalAt112 (by decide)
  have totalAt108 : markedEndpointPart 13 108 131 = 3798447430382 :=
    certifiedMarkedConcat 13 108 2 129
      101007969226 3697439461156 3798447430382
      endpointMark13At108 totalAt110 (by decide)
  have totalAt106 : markedEndpointPart 13 106 133 = 3901968730476 :=
    certifiedMarkedConcat 13 106 2 131
      103521300094 3798447430382 3901968730476
      endpointMark13At106 totalAt108 (by decide)
  have totalAt104 : markedEndpointPart 13 104 135 = 4008279382825 :=
    certifiedMarkedConcat 13 104 2 133
      106310652349 3901968730476 4008279382825
      endpointMark13At104 totalAt106 (by decide)
  have totalAt102 : markedEndpointPart 13 102 137 = 4117465040303 :=
    certifiedMarkedConcat 13 102 2 135
      109185657478 4008279382825 4117465040303
      endpointMark13At102 totalAt104 (by decide)
  have totalAt100 : markedEndpointPart 13 100 139 = 4229670383648 :=
    certifiedMarkedConcat 13 100 2 137
      112205343345 4117465040303 4229670383648
      endpointMark13At100 totalAt102 (by decide)
  have totalAt98 : markedEndpointPart 13 98 141 = 4345115025933 :=
    certifiedMarkedConcat 13 98 2 139
      115444642285 4229670383648 4345115025933
      endpointMark13At98 totalAt100 (by decide)
  have totalAt96 : markedEndpointPart 13 96 143 = 4463854078757 :=
    certifiedMarkedConcat 13 96 2 141
      118739052824 4345115025933 4463854078757
      endpointMark13At96 totalAt98 (by decide)
  have totalAt94 : markedEndpointPart 13 94 145 = 4586163974284 :=
    certifiedMarkedConcat 13 94 2 143
      122309895527 4463854078757 4586163974284
      endpointMark13At94 totalAt96 (by decide)
  have totalAt92 : markedEndpointPart 13 92 147 = 4712180348513 :=
    certifiedMarkedConcat 13 92 2 145
      126016374229 4586163974284 4712180348513
      endpointMark13At92 totalAt94 (by decide)
  have totalAt90 : markedEndpointPart 13 90 149 = 4842090051136 :=
    certifiedMarkedConcat 13 90 2 147
      129909702623 4712180348513 4842090051136
      endpointMark13At90 totalAt92 (by decide)
  have totalAt88 : markedEndpointPart 13 88 151 = 4976102783731 :=
    certifiedMarkedConcat 13 88 2 149
      134012732595 4842090051136 4976102783731
      endpointMark13At88 totalAt90 (by decide)
  have totalAt86 : markedEndpointPart 13 86 153 = 5114428538729 :=
    certifiedMarkedConcat 13 86 2 151
      138325754998 4976102783731 5114428538729
      endpointMark13At86 totalAt88 (by decide)
  have totalAt84 : markedEndpointPart 13 84 155 = 5257334268736 :=
    certifiedMarkedConcat 13 84 2 153
      142905730007 5114428538729 5257334268736
      endpointMark13At84 totalAt86 (by decide)
  have totalAt82 : markedEndpointPart 13 82 157 = 5404994396906 :=
    certifiedMarkedConcat 13 82 2 155
      147660128170 5257334268736 5404994396906
      endpointMark13At82 totalAt84 (by decide)
  have totalAt80 : markedEndpointPart 13 80 159 = 5557737626058 :=
    certifiedMarkedConcat 13 80 2 157
      152743229152 5404994396906 5557737626058
      endpointMark13At80 totalAt82 (by decide)
  have totalAt78 : markedEndpointPart 13 78 161 = 5715843022081 :=
    certifiedMarkedConcat 13 78 2 159
      158105396023 5557737626058 5715843022081
      endpointMark13At78 totalAt80 (by decide)
  have totalAt76 : markedEndpointPart 13 76 163 = 5879680840763 :=
    certifiedMarkedConcat 13 76 2 161
      163837818682 5715843022081 5879680840763
      endpointMark13At76 totalAt78 (by decide)
  have totalAt74 : markedEndpointPart 13 74 165 = 6049546280598 :=
    certifiedMarkedConcat 13 74 2 163
      169865439835 5879680840763 6049546280598
      endpointMark13At74 totalAt76 (by decide)
  have totalAt72 : markedEndpointPart 13 72 167 = 6225814788110 :=
    certifiedMarkedConcat 13 72 2 165
      176268507512 6049546280598 6225814788110
      endpointMark13At72 totalAt74 (by decide)
  have totalAt70 : markedEndpointPart 13 70 169 = 6408853745950 :=
    certifiedMarkedConcat 13 70 2 167
      183038957840 6225814788110 6408853745950
      endpointMark13At70 totalAt72 (by decide)
  have totalAt68 : markedEndpointPart 13 68 171 = 6599059668557 :=
    certifiedMarkedConcat 13 68 2 169
      190205922607 6408853745950 6599059668557
      endpointMark13At68 totalAt70 (by decide)
  have totalAt66 : markedEndpointPart 13 66 173 = 6796863404432 :=
    certifiedMarkedConcat 13 66 2 171
      197803735875 6599059668557 6796863404432
      endpointMark13At66 totalAt68 (by decide)
  have totalAt64 : markedEndpointPart 13 64 175 = 7002735101488 :=
    certifiedMarkedConcat 13 64 2 173
      205871697056 6796863404432 7002735101488
      endpointMark13At64 totalAt66 (by decide)
  have totalAt60 : markedEndpointPart 13 60 179 = 7440791915974 :=
    certifiedMarkedConcat 13 60 4 175
      438056814486 7002735101488 7440791915974
      endpointMark13At60 totalAt64 (by decide)
  have totalAt56 : markedEndpointPart 13 56 183 = 7917997480762 :=
    certifiedMarkedConcat 13 56 4 179
      477205564788 7440791915974 7917997480762
      endpointMark13At56 totalAt60 (by decide)
  have totalAt52 : markedEndpointPart 13 52 187 = 8440180397422 :=
    certifiedMarkedConcat 13 52 4 183
      522182916660 7917997480762 8440180397422
      endpointMark13At52 totalAt56 (by decide)
  exact (markedEndpoint_whole 13).symm.trans totalAt52

private theorem endpointPairTotal13 : analyticPairWord 1 ⟨6, by decide⟩=295030623572 := by
  have totalAt648 : pairEndpointPart 1 ⟨6, by decide⟩ 648 17 = 2374947336 :=
    endpointPair13At648
  have totalAt630 : pairEndpointPart 1 ⟨6, by decide⟩ 630 35 = 5179286095 :=
    (pairEndpoint_split 1 ⟨6, by decide⟩ 630 18 17).trans
      ((congrArg₂ (fun x y : ℤ => x+y) endpointPair13At630 totalAt648).trans (by decide))
  have totalAt612 : pairEndpointPart 1 ⟨6, by decide⟩ 612 53 = 9091952809 :=
    (pairEndpoint_split 1 ⟨6, by decide⟩ 612 18 35).trans
      ((congrArg₂ (fun x y : ℤ => x+y) endpointPair13At612 totalAt630).trans (by decide))
  have totalAt594 : pairEndpointPart 1 ⟨6, by decide⟩ 594 71 = 13844769173 :=
    (pairEndpoint_split 1 ⟨6, by decide⟩ 594 18 53).trans
      ((congrArg₂ (fun x y : ℤ => x+y) endpointPair13At594 totalAt612).trans (by decide))
  have totalAt576 : pairEndpointPart 1 ⟨6, by decide⟩ 576 89 = 17020054954 :=
    (pairEndpoint_split 1 ⟨6, by decide⟩ 576 18 71).trans
      ((congrArg₂ (fun x y : ℤ => x+y) endpointPair13At576 totalAt594).trans (by decide))
  have totalAt558 : pairEndpointPart 1 ⟨6, by decide⟩ 558 107 = 23687280731 :=
    (pairEndpoint_split 1 ⟨6, by decide⟩ 558 18 89).trans
      ((congrArg₂ (fun x y : ℤ => x+y) endpointPair13At558 totalAt576).trans (by decide))
  have totalAt540 : pairEndpointPart 1 ⟨6, by decide⟩ 540 125 = 26654543280 :=
    (pairEndpoint_split 1 ⟨6, by decide⟩ 540 18 107).trans
      ((congrArg₂ (fun x y : ℤ => x+y) endpointPair13At540 totalAt558).trans (by decide))
  have totalAt522 : pairEndpointPart 1 ⟨6, by decide⟩ 522 143 = 34259378598 :=
    (pairEndpoint_split 1 ⟨6, by decide⟩ 522 18 125).trans
      ((congrArg₂ (fun x y : ℤ => x+y) endpointPair13At522 totalAt540).trans (by decide))
  have totalAt504 : pairEndpointPart 1 ⟨6, by decide⟩ 504 161 = 37423337501 :=
    (pairEndpoint_split 1 ⟨6, by decide⟩ 504 18 143).trans
      ((congrArg₂ (fun x y : ℤ => x+y) endpointPair13At504 totalAt522).trans (by decide))
  have totalAt486 : pairEndpointPart 1 ⟨6, by decide⟩ 486 179 = 46432440435 :=
    (pairEndpoint_split 1 ⟨6, by decide⟩ 486 18 161).trans
      ((congrArg₂ (fun x y : ℤ => x+y) endpointPair13At486 totalAt504).trans (by decide))
  have totalAt468 : pairEndpointPart 1 ⟨6, by decide⟩ 468 197 = 49563904887 :=
    (pairEndpoint_split 1 ⟨6, by decide⟩ 468 18 179).trans
      ((congrArg₂ (fun x y : ℤ => x+y) endpointPair13At468 totalAt486).trans (by decide))
  have totalAt450 : pairEndpointPart 1 ⟨6, by decide⟩ 450 215 = 57688241306 :=
    (pairEndpoint_split 1 ⟨6, by decide⟩ 450 18 197).trans
      ((congrArg₂ (fun x y : ℤ => x+y) endpointPair13At450 totalAt468).trans (by decide))
  have totalAt432 : pairEndpointPart 1 ⟨6, by decide⟩ 432 233 = 63758546745 :=
    (pairEndpoint_split 1 ⟨6, by decide⟩ 432 18 215).trans
      ((congrArg₂ (fun x y : ℤ => x+y) endpointPair13At432 totalAt450).trans (by decide))
  have totalAt414 : pairEndpointPart 1 ⟨6, by decide⟩ 414 251 = 69659281746 :=
    (pairEndpoint_split 1 ⟨6, by decide⟩ 414 18 233).trans
      ((congrArg₂ (fun x y : ℤ => x+y) endpointPair13At414 totalAt432).trans (by decide))
  have totalAt396 : pairEndpointPart 1 ⟨6, by decide⟩ 396 269 = 81326526530 :=
    (pairEndpoint_split 1 ⟨6, by decide⟩ 396 18 251).trans
      ((congrArg₂ (fun x y : ℤ => x+y) endpointPair13At396 totalAt414).trans (by decide))
  have totalAt378 : pairEndpointPart 1 ⟨6, by decide⟩ 378 287 = 84380210165 :=
    (pairEndpoint_split 1 ⟨6, by decide⟩ 378 18 269).trans
      ((congrArg₂ (fun x y : ℤ => x+y) endpointPair13At378 totalAt396).trans (by decide))
  have totalAt360 : pairEndpointPart 1 ⟨6, by decide⟩ 360 305 = 93252628338 :=
    (pairEndpoint_split 1 ⟨6, by decide⟩ 360 18 287).trans
      ((congrArg₂ (fun x y : ℤ => x+y) endpointPair13At360 totalAt378).trans (by decide))
  have totalAt342 : pairEndpointPart 1 ⟨6, by decide⟩ 342 323 = 103528573810 :=
    (pairEndpoint_split 1 ⟨6, by decide⟩ 342 18 305).trans
      ((congrArg₂ (fun x y : ℤ => x+y) endpointPair13At342 totalAt360).trans (by decide))
  have totalAt324 : pairEndpointPart 1 ⟨6, by decide⟩ 324 341 = 107986561291 :=
    (pairEndpoint_split 1 ⟨6, by decide⟩ 324 18 323).trans
      ((congrArg₂ (fun x y : ℤ => x+y) endpointPair13At324 totalAt342).trans (by decide))
  have totalAt306 : pairEndpointPart 1 ⟨6, by decide⟩ 306 359 = 118536573229 :=
    (pairEndpoint_split 1 ⟨6, by decide⟩ 306 18 341).trans
      ((congrArg₂ (fun x y : ℤ => x+y) endpointPair13At306 totalAt324).trans (by decide))
  have totalAt288 : pairEndpointPart 1 ⟨6, by decide⟩ 288 377 = 129213493336 :=
    (pairEndpoint_split 1 ⟨6, by decide⟩ 288 18 359).trans
      ((congrArg₂ (fun x y : ℤ => x+y) endpointPair13At288 totalAt306).trans (by decide))
  have totalAt270 : pairEndpointPart 1 ⟨6, by decide⟩ 270 395 = 134139848890 :=
    (pairEndpoint_split 1 ⟨6, by decide⟩ 270 18 377).trans
      ((congrArg₂ (fun x y : ℤ => x+y) endpointPair13At270 totalAt288).trans (by decide))
  have totalAt252 : pairEndpointPart 1 ⟨6, by decide⟩ 252 413 = 145375091466 :=
    (pairEndpoint_split 1 ⟨6, by decide⟩ 252 18 395).trans
      ((congrArg₂ (fun x y : ℤ => x+y) endpointPair13At252 totalAt270).trans (by decide))
  have totalAt234 : pairEndpointPart 1 ⟨6, by decide⟩ 234 431 = 158583261957 :=
    (pairEndpoint_split 1 ⟨6, by decide⟩ 234 18 413).trans
      ((congrArg₂ (fun x y : ℤ => x+y) endpointPair13At234 totalAt252).trans (by decide))
  have totalAt216 : pairEndpointPart 1 ⟨6, by decide⟩ 216 449 = 162844691316 :=
    (pairEndpoint_split 1 ⟨6, by decide⟩ 216 18 431).trans
      ((congrArg₂ (fun x y : ℤ => x+y) endpointPair13At216 totalAt234).trans (by decide))
  have totalAt198 : pairEndpointPart 1 ⟨6, by decide⟩ 198 467 = 173079930224 :=
    (pairEndpoint_split 1 ⟨6, by decide⟩ 198 18 449).trans
      ((congrArg₂ (fun x y : ℤ => x+y) endpointPair13At198 totalAt216).trans (by decide))
  have totalAt180 : pairEndpointPart 1 ⟨6, by decide⟩ 180 485 = 189940632880 :=
    (pairEndpoint_split 1 ⟨6, by decide⟩ 180 18 467).trans
      ((congrArg₂ (fun x y : ℤ => x+y) endpointPair13At180 totalAt198).trans (by decide))
  have totalAt162 : pairEndpointPart 1 ⟨6, by decide⟩ 162 503 = 193150447696 :=
    (pairEndpoint_split 1 ⟨6, by decide⟩ 162 18 485).trans
      ((congrArg₂ (fun x y : ℤ => x+y) endpointPair13At162 totalAt180).trans (by decide))
  have totalAt144 : pairEndpointPart 1 ⟨6, by decide⟩ 144 521 = 202202474713 :=
    (pairEndpoint_split 1 ⟨6, by decide⟩ 144 18 503).trans
      ((congrArg₂ (fun x y : ℤ => x+y) endpointPair13At144 totalAt162).trans (by decide))
  have totalAt126 : pairEndpointPart 1 ⟨6, by decide⟩ 126 539 = 218769693090 :=
    (pairEndpoint_split 1 ⟨6, by decide⟩ 126 18 521).trans
      ((congrArg₂ (fun x y : ℤ => x+y) endpointPair13At126 totalAt144).trans (by decide))
  have totalAt108 : pairEndpointPart 1 ⟨6, by decide⟩ 108 557 = 225379213228 :=
    (pairEndpoint_split 1 ⟨6, by decide⟩ 108 18 539).trans
      ((congrArg₂ (fun x y : ℤ => x+y) endpointPair13At108 totalAt126).trans (by decide))
  have totalAt90 : pairEndpointPart 1 ⟨6, by decide⟩ 90 575 = 232602722576 :=
    (pairEndpoint_split 1 ⟨6, by decide⟩ 90 18 557).trans
      ((congrArg₂ (fun x y : ℤ => x+y) endpointPair13At90 totalAt108).trans (by decide))
  have totalAt72 : pairEndpointPart 1 ⟨6, by decide⟩ 72 593 = 246652970131 :=
    (pairEndpoint_split 1 ⟨6, by decide⟩ 72 18 575).trans
      ((congrArg₂ (fun x y : ℤ => x+y) endpointPair13At72 totalAt90).trans (by decide))
  have totalAt54 : pairEndpointPart 1 ⟨6, by decide⟩ 54 611 = 258714836857 :=
    (pairEndpoint_split 1 ⟨6, by decide⟩ 54 18 593).trans
      ((congrArg₂ (fun x y : ℤ => x+y) endpointPair13At54 totalAt72).trans (by decide))
  have totalAt36 : pairEndpointPart 1 ⟨6, by decide⟩ 36 629 = 263898504760 :=
    (pairEndpoint_split 1 ⟨6, by decide⟩ 36 18 611).trans
      ((congrArg₂ (fun x y : ℤ => x+y) endpointPair13At36 totalAt54).trans (by decide))
  have totalAt18 : pairEndpointPart 1 ⟨6, by decide⟩ 18 647 = 275376456364 :=
    (pairEndpoint_split 1 ⟨6, by decide⟩ 18 18 629).trans
      ((congrArg₂ (fun x y : ℤ => x+y) endpointPair13At18 totalAt36).trans (by decide))
  have totalAt0 : pairEndpointPart 1 ⟨6, by decide⟩ 0 665 = 295030623572 :=
    (pairEndpoint_split 1 ⟨6, by decide⟩ 0 18 647).trans
      ((congrArg₂ (fun x y : ℤ => x+y) endpointPair13At0 totalAt18).trans (by decide))
  exact (pairEndpoint_whole 1 ⟨6, by decide⟩).symm.trans totalAt0

private theorem checkedCost13 : signedEndpointCost 1 ⟨6, by decide⟩=8568697562090200 := by
  change (1052:ℤ)*((analyticMarkedFor packedPower 13:ℤ)-analyticPairWord 1 ⟨6, by decide⟩)=8568697562090200
  exact (congrArg₂ (fun mark : ℕ => fun refund : ℤ => (1052:ℤ)*((mark:ℤ)-refund))
    endpointMarkTotal13 endpointPairTotal13).trans (by decide)

theorem verified {n : ℕ} (lo : 2^2138 ≤ (n^2+2*n)^4) (hi : (n^2+2*n)^4 < 2^2153) : HoldsAt n :=
  of_four_signed_costs checkedCost0.le checkedCost14.le checkedCost1.le checkedCost13.le lo hi

def intervalStop : ℕ := 1034421605947464648941022725226666719968470392715309972967887355356312583805922620

set_option exponentiation.threshold 10000000 in
theorem holdsAt_interval {n : ℕ} (lo : 282011190030431070418154499541845609954024056087661982235754040865232760973229028 ≤ n) (hi : n < intervalStop) : HoldsAt n := by
  have monotone {x y : ℕ} (h : x ≤ y) : (x^2+2*x)^4 ≤ (y^2+2*y)^4 :=
    Nat.pow_le_pow_left (Nat.add_le_add (Nat.pow_le_pow_left h 2) (Nat.mul_le_mul_left 2 h)) 4
  have first : 2^2138 ≤ ((282011190030431070418154499541845609954024056087661982235754040865232760973229028:ℕ)^2+2*(282011190030431070418154499541845609954024056087661982235754040865232760973229028:ℕ))^4 := by decide +kernel
  have last : ((1034421605947464648941022725226666719968470392715309972967887355356312583805922619:ℕ)^2+2*1034421605947464648941022725226666719968470392715309972967887355356312583805922619)^4 < 2^2153 := by decide +kernel
  have inside : n ≤ 1034421605947464648941022725226666719968470392715309972967887355356312583805922619 := Nat.le_of_lt_succ hi
  exact verified (first.trans (monotone lo)) ((monotone inside).trans_lt last)

#print axioms verified
#print axioms holdsAt_interval

end OppermannP2.AdaptiveD9CompactBand2138Through2153
