import OppermannP2.Analytic.AdaptiveD9CompactBand2110Through2124.EndpointChunks.Mark51
import OppermannP2.Analytic.AdaptiveD9CompactBand2110Through2124.EndpointChunks.Mark67
import OppermannP2.Analytic.AdaptiveD9CompactBand2110Through2124.EndpointChunks.Mark75
import OppermannP2.Analytic.AdaptiveD9CompactBand2110Through2124.EndpointChunks.Mark81
import OppermannP2.Analytic.AdaptiveD9CompactBand2110Through2124.EndpointChunks.Mark89
import OppermannP2.Analytic.AdaptiveD9CompactBand2110Through2124.EndpointChunks.Mark97
import OppermannP2.Analytic.AdaptiveD9CompactBand2110Through2124.EndpointChunks.Mark103
import OppermannP2.Analytic.AdaptiveD9CompactBand2110Through2124.EndpointChunks.Mark119
import OppermannP2.Analytic.AdaptiveD9CompactBand2110Through2124.EndpointChunks.Mark135
import OppermannP2.Analytic.AdaptiveD9CompactBand2110Through2124.EndpointChunks.Mark151
import OppermannP2.Analytic.AdaptiveD9CompactBand2110Through2124.EndpointChunks.Mark167
import OppermannP2.Analytic.AdaptiveD9CompactBand2110Through2124.EndpointChunks.Mark183
import OppermannP2.Analytic.AdaptiveD9CompactBand2110Through2124.EndpointChunks.Mark191
import OppermannP2.Analytic.AdaptiveD9CompactBand2110Through2124.EndpointChunks.Mark199
import OppermannP2.Analytic.AdaptiveD9CompactBand2110Through2124.EndpointChunks.Mark207
import OppermannP2.Analytic.AdaptiveD9CompactBand2110Through2124.EndpointChunks.Mark215
import OppermannP2.Analytic.AdaptiveD9CompactBand2110Through2124.EndpointChunks.Mark231
import OppermannP2.Analytic.AdaptiveD9CompactBand2110Through2124.EndpointChunks.Pair0
import OppermannP2.Analytic.AdaptiveD9CompactBand2110Through2124.EndpointChunks.Pair72
import OppermannP2.Analytic.AdaptiveD9CompactBand2110Through2124.EndpointChunks.Pair144
import OppermannP2.Analytic.AdaptiveD9CompactBand2110Through2124.EndpointChunks.Pair216
import OppermannP2.Analytic.AdaptiveD9CompactBand2110Through2124.EndpointChunks.Pair288
import OppermannP2.Analytic.AdaptiveD9CompactBand2110Through2124.EndpointChunks.Pair360
import OppermannP2.Analytic.AdaptiveD9CompactBand2110Through2124.EndpointChunks.Pair432
import OppermannP2.Analytic.AdaptiveD9CompactBand2110Through2124.EndpointChunks.Pair504
import OppermannP2.Analytic.AdaptiveD9CompactBand2110Through2124.EndpointChunks.Pair576
import OppermannP2.Analytic.AdaptiveD9CompactBand2110Through2124.EndpointChunks.Pair648

/-! Generated integer endpoint certificate. -/

namespace OppermannP2.AdaptiveD9CompactBand2110Through2124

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

private theorem endpointMarkTotal0 : analyticMarkedFor packedPower 0=8443233329119 := by
  have totalAt235 : markedEndpointPart 0 235 2 = 34121218941 :=
    endpointMark0At235
  have totalAt231 : markedEndpointPart 0 231 6 = 102146269005 :=
    certifiedMarkedConcat 0 231 4 2
      68025050064 34121218941 102146269005
      endpointMark0At231 totalAt235 (by decide)
  have totalAt227 : markedEndpointPart 0 227 10 = 169849893124 :=
    certifiedMarkedConcat 0 227 4 6
      67703624119 102146269005 169849893124
      endpointMark0At227 totalAt231 (by decide)
  have totalAt223 : markedEndpointPart 0 223 14 = 237508328183 :=
    certifiedMarkedConcat 0 223 4 10
      67658435059 169849893124 237508328183
      endpointMark0At223 totalAt227 (by decide)
  have totalAt219 : markedEndpointPart 0 219 18 = 305279348122 :=
    certifiedMarkedConcat 0 219 4 14
      67771019939 237508328183 305279348122
      endpointMark0At219 totalAt223 (by decide)
  have totalAt215 : markedEndpointPart 0 215 22 = 373381167739 :=
    certifiedMarkedConcat 0 215 4 18
      68101819617 305279348122 373381167739
      endpointMark0At215 totalAt219 (by decide)
  have totalAt213 : markedEndpointPart 0 213 24 = 407622833488 :=
    certifiedMarkedConcat 0 213 2 22
      34241665749 373381167739 407622833488
      endpointMark0At213 totalAt215 (by decide)
  have totalAt211 : markedEndpointPart 0 211 26 = 442016723713 :=
    certifiedMarkedConcat 0 211 2 24
      34393890225 407622833488 442016723713
      endpointMark0At211 totalAt213 (by decide)
  have totalAt209 : markedEndpointPart 0 209 28 = 476678975923 :=
    certifiedMarkedConcat 0 209 2 26
      34662252210 442016723713 476678975923
      endpointMark0At209 totalAt211 (by decide)
  have totalAt207 : markedEndpointPart 0 207 30 = 511900569784 :=
    certifiedMarkedConcat 0 207 2 28
      35221593861 476678975923 511900569784
      endpointMark0At207 totalAt209 (by decide)
  have totalAt205 : markedEndpointPart 0 205 32 = 548041729358 :=
    certifiedMarkedConcat 0 205 2 30
      36141159574 511900569784 548041729358
      endpointMark0At205 totalAt207 (by decide)
  have totalAt203 : markedEndpointPart 0 203 34 = 585327491176 :=
    certifiedMarkedConcat 0 203 2 32
      37285761818 548041729358 585327491176
      endpointMark0At203 totalAt205 (by decide)
  have totalAt201 : markedEndpointPart 0 201 36 = 623865936385 :=
    certifiedMarkedConcat 0 201 2 34
      38538445209 585327491176 623865936385
      endpointMark0At201 totalAt203 (by decide)
  have totalAt199 : markedEndpointPart 0 199 38 = 663655113728 :=
    certifiedMarkedConcat 0 199 2 36
      39789177343 623865936385 663655113728
      endpointMark0At199 totalAt201 (by decide)
  have totalAt197 : markedEndpointPart 0 197 40 = 704656111956 :=
    certifiedMarkedConcat 0 197 2 38
      41000998228 663655113728 704656111956
      endpointMark0At197 totalAt199 (by decide)
  have totalAt195 : markedEndpointPart 0 195 42 = 746844395581 :=
    certifiedMarkedConcat 0 195 2 40
      42188283625 704656111956 746844395581
      endpointMark0At195 totalAt197 (by decide)
  have totalAt193 : markedEndpointPart 0 193 44 = 790144540161 :=
    certifiedMarkedConcat 0 193 2 42
      43300144580 746844395581 790144540161
      endpointMark0At193 totalAt195 (by decide)
  have totalAt191 : markedEndpointPart 0 191 46 = 834590996161 :=
    certifiedMarkedConcat 0 191 2 44
      44446456000 790144540161 834590996161
      endpointMark0At191 totalAt193 (by decide)
  have totalAt189 : markedEndpointPart 0 189 48 = 880146968637 :=
    certifiedMarkedConcat 0 189 2 46
      45555972476 834590996161 880146968637
      endpointMark0At189 totalAt191 (by decide)
  have totalAt187 : markedEndpointPart 0 187 50 = 926813265293 :=
    certifiedMarkedConcat 0 187 2 48
      46666296656 880146968637 926813265293
      endpointMark0At187 totalAt189 (by decide)
  have totalAt185 : markedEndpointPart 0 185 52 = 974640190962 :=
    certifiedMarkedConcat 0 185 2 50
      47826925669 926813265293 974640190962
      endpointMark0At185 totalAt187 (by decide)
  have totalAt183 : markedEndpointPart 0 183 54 = 1023530921509 :=
    certifiedMarkedConcat 0 183 2 52
      48890730547 974640190962 1023530921509
      endpointMark0At183 totalAt185 (by decide)
  have totalAt179 : markedEndpointPart 0 179 58 = 1124542695290 :=
    certifiedMarkedConcat 0 179 4 54
      101011773781 1023530921509 1124542695290
      endpointMark0At179 totalAt183 (by decide)
  have totalAt175 : markedEndpointPart 0 175 62 = 1230048600584 :=
    certifiedMarkedConcat 0 175 4 58
      105505905294 1124542695290 1230048600584
      endpointMark0At175 totalAt179 (by decide)
  have totalAt171 : markedEndpointPart 0 171 66 = 1340123151433 :=
    certifiedMarkedConcat 0 171 4 62
      110074550849 1230048600584 1340123151433
      endpointMark0At171 totalAt175 (by decide)
  have totalAt167 : markedEndpointPart 0 167 70 = 1454831496397 :=
    certifiedMarkedConcat 0 167 4 66
      114708344964 1340123151433 1454831496397
      endpointMark0At167 totalAt171 (by decide)
  have totalAt163 : markedEndpointPart 0 163 74 = 1574302596093 :=
    certifiedMarkedConcat 0 163 4 70
      119471099696 1454831496397 1574302596093
      endpointMark0At163 totalAt167 (by decide)
  have totalAt159 : markedEndpointPart 0 159 78 = 1698687798231 :=
    certifiedMarkedConcat 0 159 4 74
      124385202138 1574302596093 1698687798231
      endpointMark0At159 totalAt163 (by decide)
  have totalAt155 : markedEndpointPart 0 155 82 = 1828126957168 :=
    certifiedMarkedConcat 0 155 4 78
      129439158937 1698687798231 1828126957168
      endpointMark0At155 totalAt159 (by decide)
  have totalAt151 : markedEndpointPart 0 151 86 = 1962781801132 :=
    certifiedMarkedConcat 0 151 4 82
      134654843964 1828126957168 1962781801132
      endpointMark0At151 totalAt155 (by decide)
  have totalAt147 : markedEndpointPart 0 147 90 = 2102840405386 :=
    certifiedMarkedConcat 0 147 4 86
      140058604254 1962781801132 2102840405386
      endpointMark0At147 totalAt151 (by decide)
  have totalAt143 : markedEndpointPart 0 143 94 = 2248485216138 :=
    certifiedMarkedConcat 0 143 4 90
      145644810752 2102840405386 2248485216138
      endpointMark0At143 totalAt147 (by decide)
  have totalAt139 : markedEndpointPart 0 139 98 = 2399933018356 :=
    certifiedMarkedConcat 0 139 4 94
      151447802218 2248485216138 2399933018356
      endpointMark0At139 totalAt143 (by decide)
  have totalAt135 : markedEndpointPart 0 135 102 = 2556437347212 :=
    certifiedMarkedConcat 0 135 4 98
      156504328856 2399933018356 2556437347212
      endpointMark0At135 totalAt139 (by decide)
  have totalAt131 : markedEndpointPart 0 131 106 = 2717425340481 :=
    certifiedMarkedConcat 0 131 4 102
      160987993269 2556437347212 2717425340481
      endpointMark0At131 totalAt135 (by decide)
  have totalAt127 : markedEndpointPart 0 127 110 = 2883075314438 :=
    certifiedMarkedConcat 0 127 4 106
      165649973957 2717425340481 2883075314438
      endpointMark0At127 totalAt131 (by decide)
  have totalAt123 : markedEndpointPart 0 123 114 = 3053835270332 :=
    certifiedMarkedConcat 0 123 4 110
      170759955894 2883075314438 3053835270332
      endpointMark0At123 totalAt127 (by decide)
  have totalAt119 : markedEndpointPart 0 119 118 = 3230677933438 :=
    certifiedMarkedConcat 0 119 4 114
      176842663106 3053835270332 3230677933438
      endpointMark0At119 totalAt123 (by decide)
  have totalAt115 : markedEndpointPart 0 115 122 = 3414640810944 :=
    certifiedMarkedConcat 0 115 4 118
      183962877506 3230677933438 3414640810944
      endpointMark0At115 totalAt119 (by decide)
  have totalAt111 : markedEndpointPart 0 111 126 = 3606782849015 :=
    certifiedMarkedConcat 0 111 4 122
      192142038071 3414640810944 3606782849015
      endpointMark0At111 totalAt115 (by decide)
  have totalAt107 : markedEndpointPart 0 107 130 = 3808199627880 :=
    certifiedMarkedConcat 0 107 4 126
      201416778865 3606782849015 3808199627880
      endpointMark0At107 totalAt111 (by decide)
  have totalAt103 : markedEndpointPart 0 103 134 = 4020022996935 :=
    certifiedMarkedConcat 0 103 4 130
      211823369055 3808199627880 4020022996935
      endpointMark0At103 totalAt107 (by decide)
  have totalAt101 : markedEndpointPart 0 101 136 = 4130215021925 :=
    certifiedMarkedConcat 0 101 2 134
      110192024990 4020022996935 4130215021925
      endpointMark0At101 totalAt103 (by decide)
  have totalAt99 : markedEndpointPart 0 99 138 = 4243460034620 :=
    certifiedMarkedConcat 0 99 2 136
      113245012695 4130215021925 4243460034620
      endpointMark0At99 totalAt101 (by decide)
  have totalAt97 : markedEndpointPart 0 97 140 = 4359928222159 :=
    certifiedMarkedConcat 0 97 2 138
      116468187539 4243460034620 4359928222159
      endpointMark0At97 totalAt99 (by decide)
  have totalAt95 : markedEndpointPart 0 95 142 = 4479799259565 :=
    certifiedMarkedConcat 0 95 2 140
      119871037406 4359928222159 4479799259565
      endpointMark0At95 totalAt97 (by decide)
  have totalAt93 : markedEndpointPart 0 93 144 = 4603240378494 :=
    certifiedMarkedConcat 0 93 2 142
      123441118929 4479799259565 4603240378494
      endpointMark0At93 totalAt95 (by decide)
  have totalAt91 : markedEndpointPart 0 91 146 = 4730454357156 :=
    certifiedMarkedConcat 0 91 2 144
      127213978662 4603240378494 4730454357156
      endpointMark0At91 totalAt93 (by decide)
  have totalAt89 : markedEndpointPart 0 89 148 = 4861629791748 :=
    certifiedMarkedConcat 0 89 2 146
      131175434592 4730454357156 4861629791748
      endpointMark0At89 totalAt91 (by decide)
  have totalAt87 : markedEndpointPart 0 87 150 = 4996984915352 :=
    certifiedMarkedConcat 0 87 2 148
      135355123604 4861629791748 4996984915352
      endpointMark0At87 totalAt89 (by decide)
  have totalAt85 : markedEndpointPart 0 85 152 = 5136741116572 :=
    certifiedMarkedConcat 0 85 2 150
      139756201220 4996984915352 5136741116572
      endpointMark0At85 totalAt87 (by decide)
  have totalAt83 : markedEndpointPart 0 83 154 = 5281133306035 :=
    certifiedMarkedConcat 0 83 2 152
      144392189463 5136741116572 5281133306035
      endpointMark0At83 totalAt85 (by decide)
  have totalAt81 : markedEndpointPart 0 81 156 = 5430423431233 :=
    certifiedMarkedConcat 0 81 2 154
      149290125198 5281133306035 5430423431233
      endpointMark0At81 totalAt83 (by decide)
  have totalAt79 : markedEndpointPart 0 79 158 = 5584887979758 :=
    certifiedMarkedConcat 0 79 2 156
      154464548525 5430423431233 5584887979758
      endpointMark0At79 totalAt81 (by decide)
  have totalAt77 : markedEndpointPart 0 77 160 = 5744834453217 :=
    certifiedMarkedConcat 0 77 2 158
      159946473459 5584887979758 5744834453217
      endpointMark0At77 totalAt79 (by decide)
  have totalAt75 : markedEndpointPart 0 75 162 = 5910610358585 :=
    certifiedMarkedConcat 0 75 2 160
      165775905368 5744834453217 5910610358585
      endpointMark0At75 totalAt77 (by decide)
  have totalAt73 : markedEndpointPart 0 73 164 = 6082586418493 :=
    certifiedMarkedConcat 0 73 2 162
      171976059908 5910610358585 6082586418493
      endpointMark0At73 totalAt75 (by decide)
  have totalAt71 : markedEndpointPart 0 71 166 = 6261132276588 :=
    certifiedMarkedConcat 0 71 2 164
      178545858095 6082586418493 6261132276588
      endpointMark0At71 totalAt73 (by decide)
  have totalAt69 : markedEndpointPart 0 69 168 = 6446637293560 :=
    certifiedMarkedConcat 0 69 2 166
      185505016972 6261132276588 6446637293560
      endpointMark0At69 totalAt71 (by decide)
  have totalAt67 : markedEndpointPart 0 67 170 = 6639517866261 :=
    certifiedMarkedConcat 0 67 2 168
      192880572701 6446637293560 6639517866261
      endpointMark0At67 totalAt69 (by decide)
  have totalAt63 : markedEndpointPart 0 63 174 = 7049251543181 :=
    certifiedMarkedConcat 0 63 4 170
      409733676920 6639517866261 7049251543181
      endpointMark0At63 totalAt67 (by decide)
  have totalAt59 : markedEndpointPart 0 59 178 = 7494473169902 :=
    certifiedMarkedConcat 0 59 4 174
      445221626721 7049251543181 7494473169902
      endpointMark0At59 totalAt63 (by decide)
  have totalAt55 : markedEndpointPart 0 55 182 = 7980190764496 :=
    certifiedMarkedConcat 0 55 4 178
      485717594594 7494473169902 7980190764496
      endpointMark0At55 totalAt59 (by decide)
  have totalAt51 : markedEndpointPart 0 51 186 = 8443233329119 :=
    certifiedMarkedConcat 0 51 4 182
      463042564623 7980190764496 8443233329119
      endpointMark0At51 totalAt55 (by decide)
  exact (markedEndpoint_whole 0).symm.trans totalAt51

private theorem endpointPairTotal0 : analyticPairWord 0 ⟨0, by decide⟩=294082816272 := by
  have totalAt684 : pairEndpointPart 0 ⟨0, by decide⟩ 684 5 = 146726184 :=
    endpointPair0At684
  have totalAt666 : pairEndpointPart 0 ⟨0, by decide⟩ 666 23 = 2590108250 :=
    (pairEndpoint_split 0 ⟨0, by decide⟩ 666 18 5).trans
      ((congrArg₂ (fun x y : ℤ => x+y) endpointPair0At666 totalAt684).trans (by decide))
  have totalAt648 : pairEndpointPart 0 ⟨0, by decide⟩ 648 41 = 5958859484 :=
    (pairEndpoint_split 0 ⟨0, by decide⟩ 648 18 23).trans
      ((congrArg₂ (fun x y : ℤ => x+y) endpointPair0At648 totalAt666).trans (by decide))
  have totalAt630 : pairEndpointPart 0 ⟨0, by decide⟩ 630 59 = 8956049782 :=
    (pairEndpoint_split 0 ⟨0, by decide⟩ 630 18 41).trans
      ((congrArg₂ (fun x y : ℤ => x+y) endpointPair0At630 totalAt648).trans (by decide))
  have totalAt612 : pairEndpointPart 0 ⟨0, by decide⟩ 612 77 = 12145964706 :=
    (pairEndpoint_split 0 ⟨0, by decide⟩ 612 18 59).trans
      ((congrArg₂ (fun x y : ℤ => x+y) endpointPair0At612 totalAt630).trans (by decide))
  have totalAt594 : pairEndpointPart 0 ⟨0, by decide⟩ 594 95 = 17414169196 :=
    (pairEndpoint_split 0 ⟨0, by decide⟩ 594 18 77).trans
      ((congrArg₂ (fun x y : ℤ => x+y) endpointPair0At594 totalAt612).trans (by decide))
  have totalAt576 : pairEndpointPart 0 ⟨0, by decide⟩ 576 113 = 20724999252 :=
    (pairEndpoint_split 0 ⟨0, by decide⟩ 576 18 95).trans
      ((congrArg₂ (fun x y : ℤ => x+y) endpointPair0At576 totalAt594).trans (by decide))
  have totalAt558 : pairEndpointPart 0 ⟨0, by decide⟩ 558 131 = 26155838775 :=
    (pairEndpoint_split 0 ⟨0, by decide⟩ 558 18 113).trans
      ((congrArg₂ (fun x y : ℤ => x+y) endpointPair0At558 totalAt576).trans (by decide))
  have totalAt540 : pairEndpointPart 0 ⟨0, by decide⟩ 540 149 = 30903404547 :=
    (pairEndpoint_split 0 ⟨0, by decide⟩ 540 18 131).trans
      ((congrArg₂ (fun x y : ℤ => x+y) endpointPair0At540 totalAt558).trans (by decide))
  have totalAt522 : pairEndpointPart 0 ⟨0, by decide⟩ 522 167 = 36822946935 :=
    (pairEndpoint_split 0 ⟨0, by decide⟩ 522 18 149).trans
      ((congrArg₂ (fun x y : ℤ => x+y) endpointPair0At522 totalAt540).trans (by decide))
  have totalAt504 : pairEndpointPart 0 ⟨0, by decide⟩ 504 185 = 41734209895 :=
    (pairEndpoint_split 0 ⟨0, by decide⟩ 504 18 167).trans
      ((congrArg₂ (fun x y : ℤ => x+y) endpointPair0At504 totalAt522).trans (by decide))
  have totalAt486 : pairEndpointPart 0 ⟨0, by decide⟩ 486 203 = 49655548139 :=
    (pairEndpoint_split 0 ⟨0, by decide⟩ 486 18 185).trans
      ((congrArg₂ (fun x y : ℤ => x+y) endpointPair0At486 totalAt504).trans (by decide))
  have totalAt468 : pairEndpointPart 0 ⟨0, by decide⟩ 468 221 = 53800389541 :=
    (pairEndpoint_split 0 ⟨0, by decide⟩ 468 18 203).trans
      ((congrArg₂ (fun x y : ℤ => x+y) endpointPair0At468 totalAt486).trans (by decide))
  have totalAt450 : pairEndpointPart 0 ⟨0, by decide⟩ 450 239 = 64510632337 :=
    (pairEndpoint_split 0 ⟨0, by decide⟩ 450 18 221).trans
      ((congrArg₂ (fun x y : ℤ => x+y) endpointPair0At450 totalAt468).trans (by decide))
  have totalAt432 : pairEndpointPart 0 ⟨0, by decide⟩ 432 257 = 67556113414 :=
    (pairEndpoint_split 0 ⟨0, by decide⟩ 432 18 239).trans
      ((congrArg₂ (fun x y : ℤ => x+y) endpointPair0At432 totalAt450).trans (by decide))
  have totalAt414 : pairEndpointPart 0 ⟨0, by decide⟩ 414 275 = 75639531102 :=
    (pairEndpoint_split 0 ⟨0, by decide⟩ 414 18 257).trans
      ((congrArg₂ (fun x y : ℤ => x+y) endpointPair0At414 totalAt432).trans (by decide))
  have totalAt396 : pairEndpointPart 0 ⟨0, by decide⟩ 396 293 = 84753385735 :=
    (pairEndpoint_split 0 ⟨0, by decide⟩ 396 18 275).trans
      ((congrArg₂ (fun x y : ℤ => x+y) endpointPair0At396 totalAt414).trans (by decide))
  have totalAt378 : pairEndpointPart 0 ⟨0, by decide⟩ 378 311 = 89597056265 :=
    (pairEndpoint_split 0 ⟨0, by decide⟩ 378 18 293).trans
      ((congrArg₂ (fun x y : ℤ => x+y) endpointPair0At378 totalAt396).trans (by decide))
  have totalAt360 : pairEndpointPart 0 ⟨0, by decide⟩ 360 329 = 101129195026 :=
    (pairEndpoint_split 0 ⟨0, by decide⟩ 360 18 311).trans
      ((congrArg₂ (fun x y : ℤ => x+y) endpointPair0At360 totalAt378).trans (by decide))
  have totalAt342 : pairEndpointPart 0 ⟨0, by decide⟩ 342 347 = 107949090666 :=
    (pairEndpoint_split 0 ⟨0, by decide⟩ 342 18 329).trans
      ((congrArg₂ (fun x y : ℤ => x+y) endpointPair0At342 totalAt360).trans (by decide))
  have totalAt324 : pairEndpointPart 0 ⟨0, by decide⟩ 324 365 = 114316624409 :=
    (pairEndpoint_split 0 ⟨0, by decide⟩ 324 18 347).trans
      ((congrArg₂ (fun x y : ℤ => x+y) endpointPair0At324 totalAt342).trans (by decide))
  have totalAt306 : pairEndpointPart 0 ⟨0, by decide⟩ 306 383 = 127872265683 :=
    (pairEndpoint_split 0 ⟨0, by decide⟩ 306 18 365).trans
      ((congrArg₂ (fun x y : ℤ => x+y) endpointPair0At306 totalAt324).trans (by decide))
  have totalAt288 : pairEndpointPart 0 ⟨0, by decide⟩ 288 401 = 134617533931 :=
    (pairEndpoint_split 0 ⟨0, by decide⟩ 288 18 383).trans
      ((congrArg₂ (fun x y : ℤ => x+y) endpointPair0At288 totalAt306).trans (by decide))
  have totalAt270 : pairEndpointPart 0 ⟨0, by decide⟩ 270 419 = 141565567194 :=
    (pairEndpoint_split 0 ⟨0, by decide⟩ 270 18 401).trans
      ((congrArg₂ (fun x y : ℤ => x+y) endpointPair0At270 totalAt288).trans (by decide))
  have totalAt252 : pairEndpointPart 0 ⟨0, by decide⟩ 252 437 = 155828546568 :=
    (pairEndpoint_split 0 ⟨0, by decide⟩ 252 18 419).trans
      ((congrArg₂ (fun x y : ℤ => x+y) endpointPair0At252 totalAt270).trans (by decide))
  have totalAt234 : pairEndpointPart 0 ⟨0, by decide⟩ 234 455 = 164764423732 :=
    (pairEndpoint_split 0 ⟨0, by decide⟩ 234 18 437).trans
      ((congrArg₂ (fun x y : ℤ => x+y) endpointPair0At234 totalAt252).trans (by decide))
  have totalAt216 : pairEndpointPart 0 ⟨0, by decide⟩ 216 473 = 170906044882 :=
    (pairEndpoint_split 0 ⟨0, by decide⟩ 216 18 455).trans
      ((congrArg₂ (fun x y : ℤ => x+y) endpointPair0At216 totalAt234).trans (by decide))
  have totalAt198 : pairEndpointPart 0 ⟨0, by decide⟩ 198 491 = 184010738321 :=
    (pairEndpoint_split 0 ⟨0, by decide⟩ 198 18 473).trans
      ((congrArg₂ (fun x y : ℤ => x+y) endpointPair0At198 totalAt216).trans (by decide))
  have totalAt180 : pairEndpointPart 0 ⟨0, by decide⟩ 180 509 = 198106876342 :=
    (pairEndpoint_split 0 ⟨0, by decide⟩ 180 18 491).trans
      ((congrArg₂ (fun x y : ℤ => x+y) endpointPair0At180 totalAt198).trans (by decide))
  have totalAt162 : pairEndpointPart 0 ⟨0, by decide⟩ 162 527 = 202839526171 :=
    (pairEndpoint_split 0 ⟨0, by decide⟩ 162 18 509).trans
      ((congrArg₂ (fun x y : ℤ => x+y) endpointPair0At162 totalAt180).trans (by decide))
  have totalAt144 : pairEndpointPart 0 ⟨0, by decide⟩ 144 545 = 214068953434 :=
    (pairEndpoint_split 0 ⟨0, by decide⟩ 144 18 527).trans
      ((congrArg₂ (fun x y : ℤ => x+y) endpointPair0At144 totalAt162).trans (by decide))
  have totalAt126 : pairEndpointPart 0 ⟨0, by decide⟩ 126 563 = 233980932818 :=
    (pairEndpoint_split 0 ⟨0, by decide⟩ 126 18 545).trans
      ((congrArg₂ (fun x y : ℤ => x+y) endpointPair0At126 totalAt144).trans (by decide))
  have totalAt108 : pairEndpointPart 0 ⟨0, by decide⟩ 108 581 = 236711271630 :=
    (pairEndpoint_split 0 ⟨0, by decide⟩ 108 18 563).trans
      ((congrArg₂ (fun x y : ℤ => x+y) endpointPair0At108 totalAt126).trans (by decide))
  have totalAt90 : pairEndpointPart 0 ⟨0, by decide⟩ 90 599 = 245486075333 :=
    (pairEndpoint_split 0 ⟨0, by decide⟩ 90 18 581).trans
      ((congrArg₂ (fun x y : ℤ => x+y) endpointPair0At90 totalAt108).trans (by decide))
  have totalAt72 : pairEndpointPart 0 ⟨0, by decide⟩ 72 617 = 262008086700 :=
    (pairEndpoint_split 0 ⟨0, by decide⟩ 72 18 599).trans
      ((congrArg₂ (fun x y : ℤ => x+y) endpointPair0At72 totalAt90).trans (by decide))
  have totalAt54 : pairEndpointPart 0 ⟨0, by decide⟩ 54 635 = 272987673923 :=
    (pairEndpoint_split 0 ⟨0, by decide⟩ 54 18 617).trans
      ((congrArg₂ (fun x y : ℤ => x+y) endpointPair0At54 totalAt72).trans (by decide))
  have totalAt36 : pairEndpointPart 0 ⟨0, by decide⟩ 36 653 = 276135102521 :=
    (pairEndpoint_split 0 ⟨0, by decide⟩ 36 18 635).trans
      ((congrArg₂ (fun x y : ℤ => x+y) endpointPair0At36 totalAt54).trans (by decide))
  have totalAt18 : pairEndpointPart 0 ⟨0, by decide⟩ 18 671 = 282760549355 :=
    (pairEndpoint_split 0 ⟨0, by decide⟩ 18 18 653).trans
      ((congrArg₂ (fun x y : ℤ => x+y) endpointPair0At18 totalAt36).trans (by decide))
  have totalAt0 : pairEndpointPart 0 ⟨0, by decide⟩ 0 689 = 294082816272 :=
    (pairEndpoint_split 0 ⟨0, by decide⟩ 0 18 671).trans
      ((congrArg₂ (fun x y : ℤ => x+y) endpointPair0At0 totalAt18).trans (by decide))
  exact (pairEndpoint_whole 0 ⟨0, by decide⟩).symm.trans totalAt0

private theorem checkedCost0 : signedEndpointCost 0 ⟨0, by decide⟩=8409923329258104 := by
  change (1032:ℤ)*((analyticMarkedFor packedPower 0:ℤ)-analyticPairWord 0 ⟨0, by decide⟩)=8409923329258104
  exact (congrArg₂ (fun mark : ℕ => fun refund : ℤ => (1032:ℤ)*((mark:ℤ)-refund))
    endpointMarkTotal0 endpointPairTotal0).trans (by decide)

private theorem endpointMarkTotal12 : analyticMarkedFor packedPower 12=8455327927055 := by
  have totalAt235 : markedEndpointPart 12 235 2 = 34561961898 :=
    endpointMark12At235
  have totalAt231 : markedEndpointPart 12 231 6 = 103226823473 :=
    certifiedMarkedConcat 12 231 4 2
      68664861575 34561961898 103226823473
      endpointMark12At231 totalAt235 (by decide)
  have totalAt227 : markedEndpointPart 12 227 10 = 171425798103 :=
    certifiedMarkedConcat 12 227 4 6
      68198974630 103226823473 171425798103
      endpointMark12At227 totalAt231 (by decide)
  have totalAt223 : markedEndpointPart 12 223 14 = 239313711826 :=
    certifiedMarkedConcat 12 223 4 10
      67887913723 171425798103 239313711826
      endpointMark12At223 totalAt227 (by decide)
  have totalAt219 : markedEndpointPart 12 219 18 = 307534003667 :=
    certifiedMarkedConcat 12 219 4 14
      68220291841 239313711826 307534003667
      endpointMark12At219 totalAt223 (by decide)
  have totalAt215 : markedEndpointPart 12 215 22 = 375815779573 :=
    certifiedMarkedConcat 12 215 4 18
      68281775906 307534003667 375815779573
      endpointMark12At215 totalAt219 (by decide)
  have totalAt213 : markedEndpointPart 12 213 24 = 410057696398 :=
    certifiedMarkedConcat 12 213 2 22
      34241916825 375815779573 410057696398
      endpointMark12At213 totalAt215 (by decide)
  have totalAt211 : markedEndpointPart 12 211 26 = 444669997006 :=
    certifiedMarkedConcat 12 211 2 24
      34612300608 410057696398 444669997006
      endpointMark12At211 totalAt213 (by decide)
  have totalAt209 : markedEndpointPart 12 209 28 = 479568487439 :=
    certifiedMarkedConcat 12 209 2 26
      34898490433 444669997006 479568487439
      endpointMark12At209 totalAt211 (by decide)
  have totalAt207 : markedEndpointPart 12 207 30 = 515012492758 :=
    certifiedMarkedConcat 12 207 2 28
      35444005319 479568487439 515012492758
      endpointMark12At207 totalAt209 (by decide)
  have totalAt205 : markedEndpointPart 12 205 32 = 551617504433 :=
    certifiedMarkedConcat 12 205 2 30
      36605011675 515012492758 551617504433
      endpointMark12At205 totalAt207 (by decide)
  have totalAt203 : markedEndpointPart 12 203 34 = 589350464058 :=
    certifiedMarkedConcat 12 203 2 32
      37732959625 551617504433 589350464058
      endpointMark12At203 totalAt205 (by decide)
  have totalAt201 : markedEndpointPart 12 201 36 = 628369110276 :=
    certifiedMarkedConcat 12 201 2 34
      39018646218 589350464058 628369110276
      endpointMark12At201 totalAt203 (by decide)
  have totalAt199 : markedEndpointPart 12 199 38 = 668543674639 :=
    certifiedMarkedConcat 12 199 2 36
      40174564363 628369110276 668543674639
      endpointMark12At199 totalAt201 (by decide)
  have totalAt197 : markedEndpointPart 12 197 40 = 709980140845 :=
    certifiedMarkedConcat 12 197 2 38
      41436466206 668543674639 709980140845
      endpointMark12At197 totalAt199 (by decide)
  have totalAt195 : markedEndpointPart 12 195 42 = 752420803974 :=
    certifiedMarkedConcat 12 195 2 40
      42440663129 709980140845 752420803974
      endpointMark12At195 totalAt197 (by decide)
  have totalAt193 : markedEndpointPart 12 193 44 = 796082806338 :=
    certifiedMarkedConcat 12 193 2 42
      43662002364 752420803974 796082806338
      endpointMark12At193 totalAt195 (by decide)
  have totalAt191 : markedEndpointPart 12 191 46 = 840732112308 :=
    certifiedMarkedConcat 12 191 2 44
      44649305970 796082806338 840732112308
      endpointMark12At191 totalAt193 (by decide)
  have totalAt189 : markedEndpointPart 12 189 48 = 886483086881 :=
    certifiedMarkedConcat 12 189 2 46
      45750974573 840732112308 886483086881
      endpointMark12At189 totalAt191 (by decide)
  have totalAt187 : markedEndpointPart 12 187 50 = 933337910337 :=
    certifiedMarkedConcat 12 187 2 48
      46854823456 886483086881 933337910337
      endpointMark12At187 totalAt189 (by decide)
  have totalAt185 : markedEndpointPart 12 185 52 = 981327556541 :=
    certifiedMarkedConcat 12 185 2 50
      47989646204 933337910337 981327556541
      endpointMark12At185 totalAt187 (by decide)
  have totalAt183 : markedEndpointPart 12 183 54 = 1030403951598 :=
    certifiedMarkedConcat 12 183 2 52
      49076395057 981327556541 1030403951598
      endpointMark12At183 totalAt185 (by decide)
  have totalAt179 : markedEndpointPart 12 179 58 = 1131726874436 :=
    certifiedMarkedConcat 12 179 4 54
      101322922838 1030403951598 1131726874436
      endpointMark12At179 totalAt183 (by decide)
  have totalAt175 : markedEndpointPart 12 175 62 = 1237441670531 :=
    certifiedMarkedConcat 12 175 4 58
      105714796095 1131726874436 1237441670531
      endpointMark12At175 totalAt179 (by decide)
  have totalAt171 : markedEndpointPart 12 171 66 = 1347626980770 :=
    certifiedMarkedConcat 12 171 4 62
      110185310239 1237441670531 1347626980770
      endpointMark12At171 totalAt175 (by decide)
  have totalAt167 : markedEndpointPart 12 167 70 = 1462505969543 :=
    certifiedMarkedConcat 12 167 4 66
      114878988773 1347626980770 1462505969543
      endpointMark12At167 totalAt171 (by decide)
  have totalAt163 : markedEndpointPart 12 163 74 = 1582203584418 :=
    certifiedMarkedConcat 12 163 4 70
      119697614875 1462505969543 1582203584418
      endpointMark12At163 totalAt167 (by decide)
  have totalAt159 : markedEndpointPart 12 159 78 = 1706718141514 :=
    certifiedMarkedConcat 12 159 4 74
      124514557096 1582203584418 1706718141514
      endpointMark12At159 totalAt163 (by decide)
  have totalAt155 : markedEndpointPart 12 155 82 = 1836195159323 :=
    certifiedMarkedConcat 12 155 4 78
      129477017809 1706718141514 1836195159323
      endpointMark12At155 totalAt159 (by decide)
  have totalAt151 : markedEndpointPart 12 151 86 = 1970799618696 :=
    certifiedMarkedConcat 12 151 4 82
      134604459373 1836195159323 1970799618696
      endpointMark12At151 totalAt155 (by decide)
  have totalAt147 : markedEndpointPart 12 147 90 = 2110716590995 :=
    certifiedMarkedConcat 12 147 4 86
      139916972299 1970799618696 2110716590995
      endpointMark12At147 totalAt151 (by decide)
  have totalAt143 : markedEndpointPart 12 143 94 = 2256299162249 :=
    certifiedMarkedConcat 12 143 4 90
      145582571254 2110716590995 2256299162249
      endpointMark12At143 totalAt147 (by decide)
  have totalAt139 : markedEndpointPart 12 139 98 = 2407625474849 :=
    certifiedMarkedConcat 12 139 4 94
      151326312600 2256299162249 2407625474849
      endpointMark12At139 totalAt143 (by decide)
  have totalAt135 : markedEndpointPart 12 135 102 = 2563750643173 :=
    certifiedMarkedConcat 12 135 4 98
      156125168324 2407625474849 2563750643173
      endpointMark12At135 totalAt139 (by decide)
  have totalAt131 : markedEndpointPart 12 131 106 = 2724261030642 :=
    certifiedMarkedConcat 12 131 4 102
      160510387469 2563750643173 2724261030642
      endpointMark12At131 totalAt135 (by decide)
  have totalAt127 : markedEndpointPart 12 127 110 = 2889400371851 :=
    certifiedMarkedConcat 12 127 4 106
      165139341209 2724261030642 2889400371851
      endpointMark12At127 totalAt131 (by decide)
  have totalAt123 : markedEndpointPart 12 123 114 = 3059831664535 :=
    certifiedMarkedConcat 12 123 4 110
      170431292684 2889400371851 3059831664535
      endpointMark12At123 totalAt127 (by decide)
  have totalAt119 : markedEndpointPart 12 119 118 = 3236397992174 :=
    certifiedMarkedConcat 12 119 4 114
      176566327639 3059831664535 3236397992174
      endpointMark12At119 totalAt123 (by decide)
  have totalAt115 : markedEndpointPart 12 115 122 = 3420249287747 :=
    certifiedMarkedConcat 12 115 4 118
      183851295573 3236397992174 3420249287747
      endpointMark12At115 totalAt119 (by decide)
  have totalAt111 : markedEndpointPart 12 111 126 = 3612416707416 :=
    certifiedMarkedConcat 12 111 4 122
      192167419669 3420249287747 3612416707416
      endpointMark12At111 totalAt115 (by decide)
  have totalAt107 : markedEndpointPart 12 107 130 = 3813893621474 :=
    certifiedMarkedConcat 12 107 4 126
      201476914058 3612416707416 3813893621474
      endpointMark12At107 totalAt111 (by decide)
  have totalAt103 : markedEndpointPart 12 103 134 = 4025890349198 :=
    certifiedMarkedConcat 12 103 4 130
      211996727724 3813893621474 4025890349198
      endpointMark12At103 totalAt107 (by decide)
  have totalAt101 : markedEndpointPart 12 101 136 = 4136179076068 :=
    certifiedMarkedConcat 12 101 2 134
      110288726870 4025890349198 4136179076068
      endpointMark12At101 totalAt103 (by decide)
  have totalAt99 : markedEndpointPart 12 99 138 = 4249531715508 :=
    certifiedMarkedConcat 12 99 2 136
      113352639440 4136179076068 4249531715508
      endpointMark12At99 totalAt101 (by decide)
  have totalAt97 : markedEndpointPart 12 97 140 = 4366173514242 :=
    certifiedMarkedConcat 12 97 2 138
      116641798734 4249531715508 4366173514242
      endpointMark12At97 totalAt99 (by decide)
  have totalAt95 : markedEndpointPart 12 95 142 = 4486166531535 :=
    certifiedMarkedConcat 12 95 2 140
      119993017293 4366173514242 4486166531535
      endpointMark12At95 totalAt97 (by decide)
  have totalAt93 : markedEndpointPart 12 93 144 = 4609791735639 :=
    certifiedMarkedConcat 12 93 2 142
      123625204104 4486166531535 4609791735639
      endpointMark12At93 totalAt95 (by decide)
  have totalAt91 : markedEndpointPart 12 91 146 = 4737192351515 :=
    certifiedMarkedConcat 12 91 2 144
      127400615876 4609791735639 4737192351515
      endpointMark12At91 totalAt93 (by decide)
  have totalAt89 : markedEndpointPart 12 89 148 = 4868561688052 :=
    certifiedMarkedConcat 12 89 2 146
      131369336537 4737192351515 4868561688052
      endpointMark12At89 totalAt91 (by decide)
  have totalAt87 : markedEndpointPart 12 87 150 = 5004156159534 :=
    certifiedMarkedConcat 12 87 2 148
      135594471482 4868561688052 5004156159534
      endpointMark12At87 totalAt89 (by decide)
  have totalAt85 : markedEndpointPart 12 85 152 = 5144115557318 :=
    certifiedMarkedConcat 12 85 2 150
      139959397784 5004156159534 5144115557318
      endpointMark12At85 totalAt87 (by decide)
  have totalAt83 : markedEndpointPart 12 83 154 = 5288753844861 :=
    certifiedMarkedConcat 12 83 2 152
      144638287543 5144115557318 5288753844861
      endpointMark12At83 totalAt85 (by decide)
  have totalAt81 : markedEndpointPart 12 81 156 = 5438289043271 :=
    certifiedMarkedConcat 12 81 2 154
      149535198410 5288753844861 5438289043271
      endpointMark12At81 totalAt83 (by decide)
  have totalAt79 : markedEndpointPart 12 79 158 = 5592992341858 :=
    certifiedMarkedConcat 12 79 2 156
      154703298587 5438289043271 5592992341858
      endpointMark12At79 totalAt81 (by decide)
  have totalAt77 : markedEndpointPart 12 77 160 = 5753188111901 :=
    certifiedMarkedConcat 12 77 2 158
      160195770043 5592992341858 5753188111901
      endpointMark12At77 totalAt79 (by decide)
  have totalAt75 : markedEndpointPart 12 75 162 = 5919260539441 :=
    certifiedMarkedConcat 12 75 2 160
      166072427540 5753188111901 5919260539441
      endpointMark12At75 totalAt77 (by decide)
  have totalAt73 : markedEndpointPart 12 73 164 = 6091520356321 :=
    certifiedMarkedConcat 12 73 2 162
      172259816880 5919260539441 6091520356321
      endpointMark12At73 totalAt75 (by decide)
  have totalAt71 : markedEndpointPart 12 71 166 = 6270358924545 :=
    certifiedMarkedConcat 12 71 2 164
      178838568224 6091520356321 6270358924545
      endpointMark12At71 totalAt73 (by decide)
  have totalAt69 : markedEndpointPart 12 69 168 = 6456159758061 :=
    certifiedMarkedConcat 12 69 2 166
      185800833516 6270358924545 6456159758061
      endpointMark12At69 totalAt71 (by decide)
  have totalAt67 : markedEndpointPart 12 67 170 = 6649336909226 :=
    certifiedMarkedConcat 12 67 2 168
      193177151165 6456159758061 6649336909226
      endpointMark12At67 totalAt69 (by decide)
  have totalAt63 : markedEndpointPart 12 63 174 = 7059662996715 :=
    certifiedMarkedConcat 12 63 4 170
      410326087489 6649336909226 7059662996715
      endpointMark12At63 totalAt67 (by decide)
  have totalAt59 : markedEndpointPart 12 59 178 = 7505474619996 :=
    certifiedMarkedConcat 12 59 4 174
      445811623281 7059662996715 7505474619996
      endpointMark12At59 totalAt63 (by decide)
  have totalAt55 : markedEndpointPart 12 55 182 = 7991779253272 :=
    certifiedMarkedConcat 12 55 4 178
      486304633276 7505474619996 7991779253272
      endpointMark12At55 totalAt59 (by decide)
  have totalAt51 : markedEndpointPart 12 51 186 = 8455327927055 :=
    certifiedMarkedConcat 12 51 4 182
      463548673783 7991779253272 8455327927055
      endpointMark12At51 totalAt55 (by decide)
  exact (markedEndpoint_whole 12).symm.trans totalAt51

private theorem endpointPairTotal12 : analyticPairWord 0 ⟨6, by decide⟩=302648437823 := by
  have totalAt684 : pairEndpointPart 0 ⟨6, by decide⟩ 684 5 = 231261624 :=
    endpointPair12At684
  have totalAt666 : pairEndpointPart 0 ⟨6, by decide⟩ 666 23 = 2924128051 :=
    (pairEndpoint_split 0 ⟨6, by decide⟩ 666 18 5).trans
      ((congrArg₂ (fun x y : ℤ => x+y) endpointPair12At666 totalAt684).trans (by decide))
  have totalAt648 : pairEndpointPart 0 ⟨6, by decide⟩ 648 41 = 6531157227 :=
    (pairEndpoint_split 0 ⟨6, by decide⟩ 648 18 23).trans
      ((congrArg₂ (fun x y : ℤ => x+y) endpointPair12At648 totalAt666).trans (by decide))
  have totalAt630 : pairEndpointPart 0 ⟨6, by decide⟩ 630 59 = 9801651058 :=
    (pairEndpoint_split 0 ⟨6, by decide⟩ 630 18 41).trans
      ((congrArg₂ (fun x y : ℤ => x+y) endpointPair12At630 totalAt648).trans (by decide))
  have totalAt612 : pairEndpointPart 0 ⟨6, by decide⟩ 612 77 = 13230870258 :=
    (pairEndpoint_split 0 ⟨6, by decide⟩ 612 18 59).trans
      ((congrArg₂ (fun x y : ℤ => x+y) endpointPair12At612 totalAt630).trans (by decide))
  have totalAt594 : pairEndpointPart 0 ⟨6, by decide⟩ 594 95 = 18748195960 :=
    (pairEndpoint_split 0 ⟨6, by decide⟩ 594 18 77).trans
      ((congrArg₂ (fun x y : ℤ => x+y) endpointPair12At594 totalAt612).trans (by decide))
  have totalAt576 : pairEndpointPart 0 ⟨6, by decide⟩ 576 113 = 22337332377 :=
    (pairEndpoint_split 0 ⟨6, by decide⟩ 576 18 95).trans
      ((congrArg₂ (fun x y : ℤ => x+y) endpointPair12At576 totalAt594).trans (by decide))
  have totalAt558 : pairEndpointPart 0 ⟨6, by decide⟩ 558 131 = 27986726106 :=
    (pairEndpoint_split 0 ⟨6, by decide⟩ 558 18 113).trans
      ((congrArg₂ (fun x y : ℤ => x+y) endpointPair12At558 totalAt576).trans (by decide))
  have totalAt540 : pairEndpointPart 0 ⟨6, by decide⟩ 540 149 = 32965631287 :=
    (pairEndpoint_split 0 ⟨6, by decide⟩ 540 18 131).trans
      ((congrArg₂ (fun x y : ℤ => x+y) endpointPair12At540 totalAt558).trans (by decide))
  have totalAt522 : pairEndpointPart 0 ⟨6, by decide⟩ 522 167 = 39156068545 :=
    (pairEndpoint_split 0 ⟨6, by decide⟩ 522 18 149).trans
      ((congrArg₂ (fun x y : ℤ => x+y) endpointPair12At522 totalAt540).trans (by decide))
  have totalAt504 : pairEndpointPart 0 ⟨6, by decide⟩ 504 185 = 44338816929 :=
    (pairEndpoint_split 0 ⟨6, by decide⟩ 504 18 167).trans
      ((congrArg₂ (fun x y : ℤ => x+y) endpointPair12At504 totalAt522).trans (by decide))
  have totalAt486 : pairEndpointPart 0 ⟨6, by decide⟩ 486 203 = 52459409547 :=
    (pairEndpoint_split 0 ⟨6, by decide⟩ 486 18 185).trans
      ((congrArg₂ (fun x y : ℤ => x+y) endpointPair12At486 totalAt504).trans (by decide))
  have totalAt468 : pairEndpointPart 0 ⟨6, by decide⟩ 468 221 = 56831824891 :=
    (pairEndpoint_split 0 ⟨6, by decide⟩ 468 18 203).trans
      ((congrArg₂ (fun x y : ℤ => x+y) endpointPair12At468 totalAt486).trans (by decide))
  have totalAt450 : pairEndpointPart 0 ⟨6, by decide⟩ 450 239 = 67786796356 :=
    (pairEndpoint_split 0 ⟨6, by decide⟩ 450 18 221).trans
      ((congrArg₂ (fun x y : ℤ => x+y) endpointPair12At450 totalAt468).trans (by decide))
  have totalAt432 : pairEndpointPart 0 ⟨6, by decide⟩ 432 257 = 71111671627 :=
    (pairEndpoint_split 0 ⟨6, by decide⟩ 432 18 239).trans
      ((congrArg₂ (fun x y : ℤ => x+y) endpointPair12At432 totalAt450).trans (by decide))
  have totalAt414 : pairEndpointPart 0 ⟨6, by decide⟩ 414 275 = 79417827439 :=
    (pairEndpoint_split 0 ⟨6, by decide⟩ 414 18 257).trans
      ((congrArg₂ (fun x y : ℤ => x+y) endpointPair12At414 totalAt432).trans (by decide))
  have totalAt396 : pairEndpointPart 0 ⟨6, by decide⟩ 396 293 = 88722423229 :=
    (pairEndpoint_split 0 ⟨6, by decide⟩ 396 18 275).trans
      ((congrArg₂ (fun x y : ℤ => x+y) endpointPair12At396 totalAt414).trans (by decide))
  have totalAt378 : pairEndpointPart 0 ⟨6, by decide⟩ 378 311 = 93796117620 :=
    (pairEndpoint_split 0 ⟨6, by decide⟩ 378 18 293).trans
      ((congrArg₂ (fun x y : ℤ => x+y) endpointPair12At378 totalAt396).trans (by decide))
  have totalAt360 : pairEndpointPart 0 ⟨6, by decide⟩ 360 329 = 105580520455 :=
    (pairEndpoint_split 0 ⟨6, by decide⟩ 360 18 311).trans
      ((congrArg₂ (fun x y : ℤ => x+y) endpointPair12At360 totalAt378).trans (by decide))
  have totalAt342 : pairEndpointPart 0 ⟨6, by decide⟩ 342 347 = 112641915075 :=
    (pairEndpoint_split 0 ⟨6, by decide⟩ 342 18 329).trans
      ((congrArg₂ (fun x y : ℤ => x+y) endpointPair12At342 totalAt360).trans (by decide))
  have totalAt324 : pairEndpointPart 0 ⟨6, by decide⟩ 324 365 = 119269075367 :=
    (pairEndpoint_split 0 ⟨6, by decide⟩ 324 18 347).trans
      ((congrArg₂ (fun x y : ℤ => x+y) endpointPair12At324 totalAt342).trans (by decide))
  have totalAt306 : pairEndpointPart 0 ⟨6, by decide⟩ 306 383 = 133021063015 :=
    (pairEndpoint_split 0 ⟨6, by decide⟩ 306 18 365).trans
      ((congrArg₂ (fun x y : ℤ => x+y) endpointPair12At306 totalAt324).trans (by decide))
  have totalAt288 : pairEndpointPart 0 ⟨6, by decide⟩ 288 401 = 139948702937 :=
    (pairEndpoint_split 0 ⟨6, by decide⟩ 288 18 383).trans
      ((congrArg₂ (fun x y : ℤ => x+y) endpointPair12At288 totalAt306).trans (by decide))
  have totalAt270 : pairEndpointPart 0 ⟨6, by decide⟩ 270 419 = 147134473735 :=
    (pairEndpoint_split 0 ⟨6, by decide⟩ 270 18 401).trans
      ((congrArg₂ (fun x y : ℤ => x+y) endpointPair12At270 totalAt288).trans (by decide))
  have totalAt252 : pairEndpointPart 0 ⟨6, by decide⟩ 252 437 = 161648759707 :=
    (pairEndpoint_split 0 ⟨6, by decide⟩ 252 18 419).trans
      ((congrArg₂ (fun x y : ℤ => x+y) endpointPair12At252 totalAt270).trans (by decide))
  have totalAt234 : pairEndpointPart 0 ⟨6, by decide⟩ 234 455 = 170803366460 :=
    (pairEndpoint_split 0 ⟨6, by decide⟩ 234 18 437).trans
      ((congrArg₂ (fun x y : ℤ => x+y) endpointPair12At234 totalAt252).trans (by decide))
  have totalAt216 : pairEndpointPart 0 ⟨6, by decide⟩ 216 473 = 177215526843 :=
    (pairEndpoint_split 0 ⟨6, by decide⟩ 216 18 455).trans
      ((congrArg₂ (fun x y : ℤ => x+y) endpointPair12At216 totalAt234).trans (by decide))
  have totalAt198 : pairEndpointPart 0 ⟨6, by decide⟩ 198 491 = 190520257276 :=
    (pairEndpoint_split 0 ⟨6, by decide⟩ 198 18 473).trans
      ((congrArg₂ (fun x y : ℤ => x+y) endpointPair12At198 totalAt216).trans (by decide))
  have totalAt180 : pairEndpointPart 0 ⟨6, by decide⟩ 180 509 = 204778461061 :=
    (pairEndpoint_split 0 ⟨6, by decide⟩ 180 18 491).trans
      ((congrArg₂ (fun x y : ℤ => x+y) endpointPair12At180 totalAt198).trans (by decide))
  have totalAt162 : pairEndpointPart 0 ⟨6, by decide⟩ 162 527 = 209741759396 :=
    (pairEndpoint_split 0 ⟨6, by decide⟩ 162 18 509).trans
      ((congrArg₂ (fun x y : ℤ => x+y) endpointPair12At162 totalAt180).trans (by decide))
  have totalAt144 : pairEndpointPart 0 ⟨6, by decide⟩ 144 545 = 221221305497 :=
    (pairEndpoint_split 0 ⟨6, by decide⟩ 144 18 527).trans
      ((congrArg₂ (fun x y : ℤ => x+y) endpointPair12At144 totalAt162).trans (by decide))
  have totalAt126 : pairEndpointPart 0 ⟨6, by decide⟩ 126 563 = 241328075470 :=
    (pairEndpoint_split 0 ⟨6, by decide⟩ 126 18 545).trans
      ((congrArg₂ (fun x y : ℤ => x+y) endpointPair12At126 totalAt144).trans (by decide))
  have totalAt108 : pairEndpointPart 0 ⟨6, by decide⟩ 108 581 = 244361600399 :=
    (pairEndpoint_split 0 ⟨6, by decide⟩ 108 18 563).trans
      ((congrArg₂ (fun x y : ℤ => x+y) endpointPair12At108 totalAt126).trans (by decide))
  have totalAt90 : pairEndpointPart 0 ⟨6, by decide⟩ 90 599 = 253380356779 :=
    (pairEndpoint_split 0 ⟨6, by decide⟩ 90 18 581).trans
      ((congrArg₂ (fun x y : ℤ => x+y) endpointPair12At90 totalAt108).trans (by decide))
  have totalAt72 : pairEndpointPart 0 ⟨6, by decide⟩ 72 617 = 270110577132 :=
    (pairEndpoint_split 0 ⟨6, by decide⟩ 72 18 599).trans
      ((congrArg₂ (fun x y : ℤ => x+y) endpointPair12At72 totalAt90).trans (by decide))
  have totalAt54 : pairEndpointPart 0 ⟨6, by decide⟩ 54 635 = 281204811951 :=
    (pairEndpoint_split 0 ⟨6, by decide⟩ 54 18 617).trans
      ((congrArg₂ (fun x y : ℤ => x+y) endpointPair12At54 totalAt72).trans (by decide))
  have totalAt36 : pairEndpointPart 0 ⟨6, by decide⟩ 36 653 = 284471886382 :=
    (pairEndpoint_split 0 ⟨6, by decide⟩ 36 18 635).trans
      ((congrArg₂ (fun x y : ℤ => x+y) endpointPair12At36 totalAt54).trans (by decide))
  have totalAt18 : pairEndpointPart 0 ⟨6, by decide⟩ 18 671 = 291225635945 :=
    (pairEndpoint_split 0 ⟨6, by decide⟩ 18 18 653).trans
      ((congrArg₂ (fun x y : ℤ => x+y) endpointPair12At18 totalAt36).trans (by decide))
  have totalAt0 : pairEndpointPart 0 ⟨6, by decide⟩ 0 689 = 302648437823 :=
    (pairEndpoint_split 0 ⟨6, by decide⟩ 0 18 671).trans
      ((congrArg₂ (fun x y : ℤ => x+y) endpointPair12At0 totalAt18).trans (by decide))
  exact (pairEndpoint_whole 0 ⟨6, by decide⟩).symm.trans totalAt0

private theorem checkedCost12 : signedEndpointCost 0 ⟨6, by decide⟩=8462481309822816 := by
  change (1038:ℤ)*((analyticMarkedFor packedPower 12:ℤ)-analyticPairWord 0 ⟨6, by decide⟩)=8462481309822816
  exact (congrArg₂ (fun mark : ℕ => fun refund : ℤ => (1038:ℤ)*((mark:ℤ)-refund))
    endpointMarkTotal12 endpointPairTotal12).trans (by decide)

private theorem endpointMarkTotal1 : analyticMarkedFor packedPower 1=8437345210399 := by
  have totalAt235 : markedEndpointPart 1 235 2 = 33914924032 :=
    endpointMark1At235
  have totalAt231 : markedEndpointPart 1 231 6 = 101568677741 :=
    certifiedMarkedConcat 1 231 4 2
      67653753709 33914924032 101568677741
      endpointMark1At231 totalAt235 (by decide)
  have totalAt227 : markedEndpointPart 1 227 10 = 168952757215 :=
    certifiedMarkedConcat 1 227 4 6
      67384079474 101568677741 168952757215
      endpointMark1At227 totalAt231 (by decide)
  have totalAt223 : markedEndpointPart 1 223 14 = 236309849193 :=
    certifiedMarkedConcat 1 223 4 10
      67357091978 168952757215 236309849193
      endpointMark1At223 totalAt227 (by decide)
  have totalAt219 : markedEndpointPart 1 219 18 = 303846006560 :=
    certifiedMarkedConcat 1 219 4 14
      67536157367 236309849193 303846006560
      endpointMark1At219 totalAt223 (by decide)
  have totalAt215 : markedEndpointPart 1 215 22 = 371710542974 :=
    certifiedMarkedConcat 1 215 4 18
      67864536414 303846006560 371710542974
      endpointMark1At215 totalAt219 (by decide)
  have totalAt213 : markedEndpointPart 1 213 24 = 405832068083 :=
    certifiedMarkedConcat 1 213 2 22
      34121525109 371710542974 405832068083
      endpointMark1At213 totalAt215 (by decide)
  have totalAt211 : markedEndpointPart 1 211 26 = 440138819256 :=
    certifiedMarkedConcat 1 211 2 24
      34306751173 405832068083 440138819256
      endpointMark1At211 totalAt213 (by decide)
  have totalAt209 : markedEndpointPart 1 209 28 = 474721517544 :=
    certifiedMarkedConcat 1 209 2 26
      34582698288 440138819256 474721517544
      endpointMark1At209 totalAt211 (by decide)
  have totalAt207 : markedEndpointPart 1 207 30 = 509867250029 :=
    certifiedMarkedConcat 1 207 2 28
      35145732485 474721517544 509867250029
      endpointMark1At207 totalAt209 (by decide)
  have totalAt205 : markedEndpointPart 1 205 32 = 545965264225 :=
    certifiedMarkedConcat 1 205 2 30
      36098014196 509867250029 545965264225
      endpointMark1At205 totalAt207 (by decide)
  have totalAt203 : markedEndpointPart 1 203 34 = 583208472124 :=
    certifiedMarkedConcat 1 203 2 32
      37243207899 545965264225 583208472124
      endpointMark1At203 totalAt205 (by decide)
  have totalAt201 : markedEndpointPart 1 201 36 = 621709794395 :=
    certifiedMarkedConcat 1 201 2 34
      38501322271 583208472124 621709794395
      endpointMark1At201 totalAt203 (by decide)
  have totalAt199 : markedEndpointPart 1 199 38 = 661451802435 :=
    certifiedMarkedConcat 1 199 2 36
      39742008040 621709794395 661451802435
      endpointMark1At199 totalAt201 (by decide)
  have totalAt197 : markedEndpointPart 1 197 40 = 702412393868 :=
    certifiedMarkedConcat 1 197 2 38
      40960591433 661451802435 702412393868
      endpointMark1At197 totalAt199 (by decide)
  have totalAt195 : markedEndpointPart 1 195 42 = 744539716377 :=
    certifiedMarkedConcat 1 195 2 40
      42127322509 702412393868 744539716377
      endpointMark1At195 totalAt197 (by decide)
  have totalAt193 : markedEndpointPart 1 193 44 = 787792814288 :=
    certifiedMarkedConcat 1 193 2 42
      43253097911 744539716377 787792814288
      endpointMark1At193 totalAt195 (by decide)
  have totalAt191 : markedEndpointPart 1 191 46 = 832174601667 :=
    certifiedMarkedConcat 1 191 2 44
      44381787379 787792814288 832174601667
      endpointMark1At191 totalAt193 (by decide)
  have totalAt189 : markedEndpointPart 1 189 48 = 877666068759 :=
    certifiedMarkedConcat 1 189 2 46
      45491467092 832174601667 877666068759
      endpointMark1At189 totalAt191 (by decide)
  have totalAt187 : markedEndpointPart 1 187 50 = 924268530249 :=
    certifiedMarkedConcat 1 187 2 48
      46602461490 877666068759 924268530249
      endpointMark1At187 totalAt189 (by decide)
  have totalAt185 : markedEndpointPart 1 185 52 = 972029908201 :=
    certifiedMarkedConcat 1 185 2 50
      47761377952 924268530249 972029908201
      endpointMark1At185 totalAt187 (by decide)
  have totalAt183 : markedEndpointPart 1 183 54 = 1020858957763 :=
    certifiedMarkedConcat 1 183 2 52
      48829049562 972029908201 1020858957763
      endpointMark1At183 totalAt185 (by decide)
  have totalAt179 : markedEndpointPart 1 179 58 = 1121743341343 :=
    certifiedMarkedConcat 1 179 4 54
      100884383580 1020858957763 1121743341343
      endpointMark1At179 totalAt183 (by decide)
  have totalAt175 : markedEndpointPart 1 175 62 = 1227114226541 :=
    certifiedMarkedConcat 1 175 4 58
      105370885198 1121743341343 1227114226541
      endpointMark1At175 totalAt179 (by decide)
  have totalAt171 : markedEndpointPart 1 171 66 = 1337046389782 :=
    certifiedMarkedConcat 1 171 4 62
      109932163241 1227114226541 1337046389782
      endpointMark1At171 totalAt175 (by decide)
  have totalAt167 : markedEndpointPart 1 167 70 = 1451623739211 :=
    certifiedMarkedConcat 1 167 4 66
      114577349429 1337046389782 1451623739211
      endpointMark1At167 totalAt171 (by decide)
  have totalAt163 : markedEndpointPart 1 163 74 = 1570974570220 :=
    certifiedMarkedConcat 1 163 4 70
      119350831009 1451623739211 1570974570220
      endpointMark1At163 totalAt167 (by decide)
  have totalAt159 : markedEndpointPart 1 159 78 = 1695231540465 :=
    certifiedMarkedConcat 1 159 4 74
      124256970245 1570974570220 1695231540465
      endpointMark1At159 totalAt163 (by decide)
  have totalAt155 : markedEndpointPart 1 155 82 = 1824535004271 :=
    certifiedMarkedConcat 1 155 4 78
      129303463806 1695231540465 1824535004271
      endpointMark1At155 totalAt159 (by decide)
  have totalAt151 : markedEndpointPart 1 151 86 = 1959046941357 :=
    certifiedMarkedConcat 1 151 4 82
      134511937086 1824535004271 1959046941357
      endpointMark1At151 totalAt155 (by decide)
  have totalAt147 : markedEndpointPart 1 147 90 = 2098954849228 :=
    certifiedMarkedConcat 1 147 4 86
      139907907871 1959046941357 2098954849228
      endpointMark1At147 totalAt151 (by decide)
  have totalAt143 : markedEndpointPart 1 143 94 = 2244461688546 :=
    certifiedMarkedConcat 1 143 4 90
      145506839318 2098954849228 2244461688546
      endpointMark1At143 totalAt147 (by decide)
  have totalAt139 : markedEndpointPart 1 139 98 = 2395767499469 :=
    certifiedMarkedConcat 1 139 4 94
      151305810923 2244461688546 2395767499469
      endpointMark1At139 totalAt143 (by decide)
  have totalAt135 : markedEndpointPart 1 135 102 = 2552103313123 :=
    certifiedMarkedConcat 1 135 4 98
      156335813654 2395767499469 2552103313123
      endpointMark1At135 totalAt139 (by decide)
  have totalAt131 : markedEndpointPart 1 131 106 = 2712914987782 :=
    certifiedMarkedConcat 1 131 4 102
      160811674659 2552103313123 2712914987782
      endpointMark1At131 totalAt135 (by decide)
  have totalAt127 : markedEndpointPart 1 127 110 = 2878388410311 :=
    certifiedMarkedConcat 1 127 4 106
      165473422529 2712914987782 2878388410311
      endpointMark1At127 totalAt131 (by decide)
  have totalAt123 : markedEndpointPart 1 123 114 = 3048997112462 :=
    certifiedMarkedConcat 1 123 4 110
      170608702151 2878388410311 3048997112462
      endpointMark1At123 totalAt127 (by decide)
  have totalAt119 : markedEndpointPart 1 119 118 = 3225697653854 :=
    certifiedMarkedConcat 1 119 4 114
      176700541392 3048997112462 3225697653854
      endpointMark1At119 totalAt123 (by decide)
  have totalAt115 : markedEndpointPart 1 115 122 = 3409540614090 :=
    certifiedMarkedConcat 1 115 4 118
      183842960236 3225697653854 3409540614090
      endpointMark1At115 totalAt119 (by decide)
  have totalAt111 : markedEndpointPart 1 111 126 = 3601581197351 :=
    certifiedMarkedConcat 1 111 4 122
      192040583261 3409540614090 3601581197351
      endpointMark1At111 totalAt115 (by decide)
  have totalAt107 : markedEndpointPart 1 107 130 = 3802902287514 :=
    certifiedMarkedConcat 1 107 4 126
      201321090163 3601581197351 3802902287514
      endpointMark1At107 totalAt111 (by decide)
  have totalAt103 : markedEndpointPart 1 103 134 = 4014644985382 :=
    certifiedMarkedConcat 1 103 4 130
      211742697868 3802902287514 4014644985382
      endpointMark1At103 totalAt107 (by decide)
  have totalAt101 : markedEndpointPart 1 101 136 = 4124798383290 :=
    certifiedMarkedConcat 1 101 2 134
      110153397908 4014644985382 4124798383290
      endpointMark1At101 totalAt103 (by decide)
  have totalAt99 : markedEndpointPart 1 99 138 = 4238006391819 :=
    certifiedMarkedConcat 1 99 2 136
      113208008529 4124798383290 4238006391819
      endpointMark1At99 totalAt101 (by decide)
  have totalAt97 : markedEndpointPart 1 97 140 = 4354445792424 :=
    certifiedMarkedConcat 1 97 2 138
      116439400605 4238006391819 4354445792424
      endpointMark1At97 totalAt99 (by decide)
  have totalAt95 : markedEndpointPart 1 95 142 = 4474282047419 :=
    certifiedMarkedConcat 1 95 2 140
      119836254995 4354445792424 4474282047419
      endpointMark1At95 totalAt97 (by decide)
  have totalAt93 : markedEndpointPart 1 93 144 = 4597696072105 :=
    certifiedMarkedConcat 1 93 2 142
      123414024686 4474282047419 4597696072105
      endpointMark1At93 totalAt95 (by decide)
  have totalAt91 : markedEndpointPart 1 91 146 = 4724883424819 :=
    certifiedMarkedConcat 1 91 2 144
      127187352714 4597696072105 4724883424819
      endpointMark1At91 totalAt93 (by decide)
  have totalAt89 : markedEndpointPart 1 89 148 = 4856033278633 :=
    certifiedMarkedConcat 1 89 2 146
      131149853814 4724883424819 4856033278633
      endpointMark1At89 totalAt91 (by decide)
  have totalAt87 : markedEndpointPart 1 87 150 = 4991368432401 :=
    certifiedMarkedConcat 1 87 2 148
      135335153768 4856033278633 4991368432401
      endpointMark1At87 totalAt89 (by decide)
  have totalAt85 : markedEndpointPart 1 85 152 = 5131100432353 :=
    certifiedMarkedConcat 1 85 2 150
      139731999952 4991368432401 5131100432353
      endpointMark1At85 totalAt87 (by decide)
  have totalAt83 : markedEndpointPart 1 83 154 = 5275473708988 :=
    certifiedMarkedConcat 1 83 2 152
      144373276635 5131100432353 5275473708988
      endpointMark1At83 totalAt85 (by decide)
  have totalAt81 : markedEndpointPart 1 81 156 = 5424744845758 :=
    certifiedMarkedConcat 1 81 2 154
      149271136770 5275473708988 5424744845758
      endpointMark1At81 totalAt83 (by decide)
  have totalAt79 : markedEndpointPart 1 79 158 = 5579189731280 :=
    certifiedMarkedConcat 1 79 2 156
      154444885522 5424744845758 5579189731280
      endpointMark1At79 totalAt81 (by decide)
  have totalAt77 : markedEndpointPart 1 77 160 = 5739117661866 :=
    certifiedMarkedConcat 1 77 2 158
      159927930586 5579189731280 5739117661866
      endpointMark1At77 totalAt79 (by decide)
  have totalAt75 : markedEndpointPart 1 75 162 = 5904880645839 :=
    certifiedMarkedConcat 1 75 2 160
      165762983973 5739117661866 5904880645839
      endpointMark1At75 totalAt77 (by decide)
  have totalAt73 : markedEndpointPart 1 73 164 = 6076842023241 :=
    certifiedMarkedConcat 1 73 2 162
      171961377402 5904880645839 6076842023241
      endpointMark1At73 totalAt75 (by decide)
  have totalAt71 : markedEndpointPart 1 71 166 = 6255374275504 :=
    certifiedMarkedConcat 1 71 2 164
      178532252263 6076842023241 6255374275504
      endpointMark1At71 totalAt73 (by decide)
  have totalAt69 : markedEndpointPart 1 69 168 = 6440866071640 :=
    certifiedMarkedConcat 1 69 2 166
      185491796136 6255374275504 6440866071640
      endpointMark1At69 totalAt71 (by decide)
  have totalAt67 : markedEndpointPart 1 67 170 = 6633733534245 :=
    certifiedMarkedConcat 1 67 2 168
      192867462605 6440866071640 6633733534245
      endpointMark1At67 totalAt69 (by decide)
  have totalAt63 : markedEndpointPart 1 63 174 = 7043440959604 :=
    certifiedMarkedConcat 1 63 4 170
      409707425359 6633733534245 7043440959604
      endpointMark1At63 totalAt67 (by decide)
  have totalAt59 : markedEndpointPart 1 59 178 = 7488636120420 :=
    certifiedMarkedConcat 1 59 4 174
      445195160816 7043440959604 7488636120420
      endpointMark1At59 totalAt63 (by decide)
  have totalAt55 : markedEndpointPart 1 55 182 = 7974326960927 :=
    certifiedMarkedConcat 1 55 4 178
      485690840507 7488636120420 7974326960927
      endpointMark1At55 totalAt59 (by decide)
  have totalAt51 : markedEndpointPart 1 51 186 = 8437345210399 :=
    certifiedMarkedConcat 1 51 4 182
      463018249472 7974326960927 8437345210399
      endpointMark1At51 totalAt55 (by decide)
  exact (markedEndpoint_whole 1).symm.trans totalAt51

private theorem endpointPairTotal1 : analyticPairWord 1 ⟨0, by decide⟩=294748099056 := by
  have totalAt684 : pairEndpointPart 1 ⟨0, by decide⟩ 684 5 = 157709084 :=
    endpointPair1At684
  have totalAt666 : pairEndpointPart 1 ⟨0, by decide⟩ 666 23 = 2635893411 :=
    (pairEndpoint_split 1 ⟨0, by decide⟩ 666 18 5).trans
      ((congrArg₂ (fun x y : ℤ => x+y) endpointPair1At666 totalAt684).trans (by decide))
  have totalAt648 : pairEndpointPart 1 ⟨0, by decide⟩ 648 41 = 6039103609 :=
    (pairEndpoint_split 1 ⟨0, by decide⟩ 648 18 23).trans
      ((congrArg₂ (fun x y : ℤ => x+y) endpointPair1At648 totalAt666).trans (by decide))
  have totalAt630 : pairEndpointPart 1 ⟨0, by decide⟩ 630 59 = 9074821464 :=
    (pairEndpoint_split 1 ⟨0, by decide⟩ 630 18 41).trans
      ((congrArg₂ (fun x y : ℤ => x+y) endpointPair1At630 totalAt648).trans (by decide))
  have totalAt612 : pairEndpointPart 1 ⟨0, by decide⟩ 612 77 = 12299136019 :=
    (pairEndpoint_split 1 ⟨0, by decide⟩ 612 18 59).trans
      ((congrArg₂ (fun x y : ℤ => x+y) endpointPair1At612 totalAt630).trans (by decide))
  have totalAt594 : pairEndpointPart 1 ⟨0, by decide⟩ 594 95 = 17605387173 :=
    (pairEndpoint_split 1 ⟨0, by decide⟩ 594 18 77).trans
      ((congrArg₂ (fun x y : ℤ => x+y) endpointPair1At594 totalAt612).trans (by decide))
  have totalAt576 : pairEndpointPart 1 ⟨0, by decide⟩ 576 113 = 20955799759 :=
    (pairEndpoint_split 1 ⟨0, by decide⟩ 576 18 95).trans
      ((congrArg₂ (fun x y : ℤ => x+y) endpointPair1At576 totalAt594).trans (by decide))
  have totalAt558 : pairEndpointPart 1 ⟨0, by decide⟩ 558 131 = 26420951799 :=
    (pairEndpoint_split 1 ⟨0, by decide⟩ 558 18 113).trans
      ((congrArg₂ (fun x y : ℤ => x+y) endpointPair1At558 totalAt576).trans (by decide))
  have totalAt540 : pairEndpointPart 1 ⟨0, by decide⟩ 540 149 = 31203797282 :=
    (pairEndpoint_split 1 ⟨0, by decide⟩ 540 18 131).trans
      ((congrArg₂ (fun x y : ℤ => x+y) endpointPair1At540 totalAt558).trans (by decide))
  have totalAt522 : pairEndpointPart 1 ⟨0, by decide⟩ 522 167 = 37164845916 :=
    (pairEndpoint_split 1 ⟨0, by decide⟩ 522 18 149).trans
      ((congrArg₂ (fun x y : ℤ => x+y) endpointPair1At522 totalAt540).trans (by decide))
  have totalAt504 : pairEndpointPart 1 ⟨0, by decide⟩ 504 185 = 42116734597 :=
    (pairEndpoint_split 1 ⟨0, by decide⟩ 504 18 167).trans
      ((congrArg₂ (fun x y : ℤ => x+y) endpointPair1At504 totalAt522).trans (by decide))
  have totalAt486 : pairEndpointPart 1 ⟨0, by decide⟩ 486 203 = 50072739776 :=
    (pairEndpoint_split 1 ⟨0, by decide⟩ 486 18 185).trans
      ((congrArg₂ (fun x y : ℤ => x+y) endpointPair1At486 totalAt504).trans (by decide))
  have totalAt468 : pairEndpointPart 1 ⟨0, by decide⟩ 468 221 = 54251721109 :=
    (pairEndpoint_split 1 ⟨0, by decide⟩ 468 18 203).trans
      ((congrArg₂ (fun x y : ℤ => x+y) endpointPair1At468 totalAt486).trans (by decide))
  have totalAt450 : pairEndpointPart 1 ⟨0, by decide⟩ 450 239 = 65005701205 :=
    (pairEndpoint_split 1 ⟨0, by decide⟩ 450 18 221).trans
      ((congrArg₂ (fun x y : ℤ => x+y) endpointPair1At450 totalAt468).trans (by decide))
  have totalAt432 : pairEndpointPart 1 ⟨0, by decide⟩ 432 257 = 68090560973 :=
    (pairEndpoint_split 1 ⟨0, by decide⟩ 432 18 239).trans
      ((congrArg₂ (fun x y : ℤ => x+y) endpointPair1At432 totalAt450).trans (by decide))
  have totalAt414 : pairEndpointPart 1 ⟨0, by decide⟩ 414 275 = 76212042813 :=
    (pairEndpoint_split 1 ⟨0, by decide⟩ 414 18 257).trans
      ((congrArg₂ (fun x y : ℤ => x+y) endpointPair1At414 totalAt432).trans (by decide))
  have totalAt396 : pairEndpointPart 1 ⟨0, by decide⟩ 396 293 = 85360744884 :=
    (pairEndpoint_split 1 ⟨0, by decide⟩ 396 18 275).trans
      ((congrArg₂ (fun x y : ℤ => x+y) endpointPair1At396 totalAt414).trans (by decide))
  have totalAt378 : pairEndpointPart 1 ⟨0, by decide⟩ 378 311 = 90239741477 :=
    (pairEndpoint_split 1 ⟨0, by decide⟩ 378 18 293).trans
      ((congrArg₂ (fun x y : ℤ => x+y) endpointPair1At378 totalAt396).trans (by decide))
  have totalAt360 : pairEndpointPart 1 ⟨0, by decide⟩ 360 329 = 101817570215 :=
    (pairEndpoint_split 1 ⟨0, by decide⟩ 360 18 311).trans
      ((congrArg₂ (fun x y : ℤ => x+y) endpointPair1At360 totalAt378).trans (by decide))
  have totalAt342 : pairEndpointPart 1 ⟨0, by decide⟩ 342 347 = 108676187282 :=
    (pairEndpoint_split 1 ⟨0, by decide⟩ 342 18 329).trans
      ((congrArg₂ (fun x y : ℤ => x+y) endpointPair1At342 totalAt360).trans (by decide))
  have totalAt324 : pairEndpointPart 1 ⟨0, by decide⟩ 324 365 = 115084634971 :=
    (pairEndpoint_split 1 ⟨0, by decide⟩ 324 18 347).trans
      ((congrArg₂ (fun x y : ℤ => x+y) endpointPair1At324 totalAt342).trans (by decide))
  have totalAt306 : pairEndpointPart 1 ⟨0, by decide⟩ 306 383 = 128681046831 :=
    (pairEndpoint_split 1 ⟨0, by decide⟩ 306 18 365).trans
      ((congrArg₂ (fun x y : ℤ => x+y) endpointPair1At306 totalAt324).trans (by decide))
  have totalAt288 : pairEndpointPart 1 ⟨0, by decide⟩ 288 401 = 135457387052 :=
    (pairEndpoint_split 1 ⟨0, by decide⟩ 288 18 383).trans
      ((congrArg₂ (fun x y : ℤ => x+y) endpointPair1At288 totalAt306).trans (by decide))
  have totalAt270 : pairEndpointPart 1 ⟨0, by decide⟩ 270 419 = 142444241026 :=
    (pairEndpoint_split 1 ⟨0, by decide⟩ 270 18 401).trans
      ((congrArg₂ (fun x y : ℤ => x+y) endpointPair1At270 totalAt288).trans (by decide))
  have totalAt252 : pairEndpointPart 1 ⟨0, by decide⟩ 252 437 = 156755844833 :=
    (pairEndpoint_split 1 ⟨0, by decide⟩ 252 18 419).trans
      ((congrArg₂ (fun x y : ℤ => x+y) endpointPair1At252 totalAt270).trans (by decide))
  have totalAt234 : pairEndpointPart 1 ⟨0, by decide⟩ 234 455 = 165729843392 :=
    (pairEndpoint_split 1 ⟨0, by decide⟩ 234 18 437).trans
      ((congrArg₂ (fun x y : ℤ => x+y) endpointPair1At234 totalAt252).trans (by decide))
  have totalAt216 : pairEndpointPart 1 ⟨0, by decide⟩ 216 473 = 171913585034 :=
    (pairEndpoint_split 1 ⟨0, by decide⟩ 216 18 455).trans
      ((congrArg₂ (fun x y : ℤ => x+y) endpointPair1At216 totalAt234).trans (by decide))
  have totalAt198 : pairEndpointPart 1 ⟨0, by decide⟩ 198 491 = 185059153520 :=
    (pairEndpoint_split 1 ⟨0, by decide⟩ 198 18 473).trans
      ((congrArg₂ (fun x y : ℤ => x+y) endpointPair1At198 totalAt216).trans (by decide))
  have totalAt180 : pairEndpointPart 1 ⟨0, by decide⟩ 180 509 = 199191906424 :=
    (pairEndpoint_split 1 ⟨0, by decide⟩ 180 18 491).trans
      ((congrArg₂ (fun x y : ℤ => x+y) endpointPair1At180 totalAt198).trans (by decide))
  have totalAt162 : pairEndpointPart 1 ⟨0, by decide⟩ 162 527 = 203959948210 :=
    (pairEndpoint_split 1 ⟨0, by decide⟩ 162 18 509).trans
      ((congrArg₂ (fun x y : ℤ => x+y) endpointPair1At162 totalAt180).trans (by decide))
  have totalAt144 : pairEndpointPart 1 ⟨0, by decide⟩ 144 545 = 215234678510 :=
    (pairEndpoint_split 1 ⟨0, by decide⟩ 144 18 527).trans
      ((congrArg₂ (fun x y : ℤ => x+y) endpointPair1At144 totalAt162).trans (by decide))
  have totalAt126 : pairEndpointPart 1 ⟨0, by decide⟩ 126 563 = 235194138361 :=
    (pairEndpoint_split 1 ⟨0, by decide⟩ 126 18 545).trans
      ((congrArg₂ (fun x y : ℤ => x+y) endpointPair1At126 totalAt144).trans (by decide))
  have totalAt108 : pairEndpointPart 1 ⟨0, by decide⟩ 108 581 = 237966667381 :=
    (pairEndpoint_split 1 ⟨0, by decide⟩ 108 18 563).trans
      ((congrArg₂ (fun x y : ℤ => x+y) endpointPair1At108 totalAt126).trans (by decide))
  have totalAt90 : pairEndpointPart 1 ⟨0, by decide⟩ 90 599 = 246783307066 :=
    (pairEndpoint_split 1 ⟨0, by decide⟩ 90 18 581).trans
      ((congrArg₂ (fun x y : ℤ => x+y) endpointPair1At90 totalAt108).trans (by decide))
  have totalAt72 : pairEndpointPart 1 ⟨0, by decide⟩ 72 617 = 263351032500 :=
    (pairEndpoint_split 1 ⟨0, by decide⟩ 72 18 599).trans
      ((congrArg₂ (fun x y : ℤ => x+y) endpointPair1At72 totalAt90).trans (by decide))
  have totalAt54 : pairEndpointPart 1 ⟨0, by decide⟩ 54 635 = 274357657899 :=
    (pairEndpoint_split 1 ⟨0, by decide⟩ 54 18 617).trans
      ((congrArg₂ (fun x y : ℤ => x+y) endpointPair1At54 totalAt72).trans (by decide))
  have totalAt36 : pairEndpointPart 1 ⟨0, by decide⟩ 36 653 = 277524295475 :=
    (pairEndpoint_split 1 ⟨0, by decide⟩ 36 18 635).trans
      ((congrArg₂ (fun x y : ℤ => x+y) endpointPair1At36 totalAt54).trans (by decide))
  have totalAt18 : pairEndpointPart 1 ⟨0, by decide⟩ 18 671 = 284173969936 :=
    (pairEndpoint_split 1 ⟨0, by decide⟩ 18 18 653).trans
      ((congrArg₂ (fun x y : ℤ => x+y) endpointPair1At18 totalAt36).trans (by decide))
  have totalAt0 : pairEndpointPart 1 ⟨0, by decide⟩ 0 689 = 294748099056 :=
    (pairEndpoint_split 1 ⟨0, by decide⟩ 0 18 671).trans
      ((congrArg₂ (fun x y : ℤ => x+y) endpointPair1At0 totalAt18).trans (by decide))
  exact (pairEndpoint_whole 1 ⟨0, by decide⟩).symm.trans totalAt0

private theorem checkedCost1 : signedEndpointCost 1 ⟨0, by decide⟩=8403160218905976 := by
  change (1032:ℤ)*((analyticMarkedFor packedPower 1:ℤ)-analyticPairWord 1 ⟨0, by decide⟩)=8403160218905976
  exact (congrArg₂ (fun mark : ℕ => fun refund : ℤ => (1032:ℤ)*((mark:ℤ)-refund))
    endpointMarkTotal1 endpointPairTotal1).trans (by decide)

private theorem endpointMarkTotal13 : analyticMarkedFor packedPower 13=8452979518009 := by
  have totalAt235 : markedEndpointPart 13 235 2 = 34487758127 :=
    endpointMark13At235
  have totalAt231 : markedEndpointPart 13 231 6 = 103016141944 :=
    certifiedMarkedConcat 13 231 4 2
      68528383817 34487758127 103016141944
      endpointMark13At231 totalAt235 (by decide)
  have totalAt227 : markedEndpointPart 13 227 10 = 171097438065 :=
    certifiedMarkedConcat 13 227 4 6
      68081296121 103016141944 171097438065
      endpointMark13At227 totalAt231 (by decide)
  have totalAt223 : markedEndpointPart 13 223 14 = 238874711503 :=
    certifiedMarkedConcat 13 223 4 10
      67777273438 171097438065 238874711503
      endpointMark13At223 totalAt227 (by decide)
  have totalAt219 : markedEndpointPart 13 219 18 = 307009152355 :=
    certifiedMarkedConcat 13 219 4 14
      68134440852 238874711503 307009152355
      endpointMark13At219 totalAt223 (by decide)
  have totalAt215 : markedEndpointPart 13 215 22 = 375204501349 :=
    certifiedMarkedConcat 13 215 4 18
      68195348994 307009152355 375204501349
      endpointMark13At215 totalAt219 (by decide)
  have totalAt213 : markedEndpointPart 13 213 24 = 409402730508 :=
    certifiedMarkedConcat 13 213 2 22
      34198229159 375204501349 409402730508
      endpointMark13At213 totalAt215 (by decide)
  have totalAt211 : markedEndpointPart 13 211 26 = 443983282304 :=
    certifiedMarkedConcat 13 211 2 24
      34580551796 409402730508 443983282304
      endpointMark13At211 totalAt213 (by decide)
  have totalAt209 : markedEndpointPart 13 209 28 = 478852306430 :=
    certifiedMarkedConcat 13 209 2 26
      34869024126 443983282304 478852306430
      endpointMark13At209 totalAt211 (by decide)
  have totalAt207 : markedEndpointPart 13 207 30 = 514266369097 :=
    certifiedMarkedConcat 13 207 2 28
      35414062667 478852306430 514266369097
      endpointMark13At207 totalAt209 (by decide)
  have totalAt205 : markedEndpointPart 13 205 32 = 550853222616 :=
    certifiedMarkedConcat 13 205 2 30
      36586853519 514266369097 550853222616
      endpointMark13At205 totalAt207 (by decide)
  have totalAt203 : markedEndpointPart 13 203 34 = 588567188571 :=
    certifiedMarkedConcat 13 203 2 32
      37713965955 550853222616 588567188571
      endpointMark13At203 totalAt205 (by decide)
  have totalAt201 : markedEndpointPart 13 201 36 = 627568832658 :=
    certifiedMarkedConcat 13 201 2 34
      39001644087 588567188571 627568832658
      endpointMark13At201 totalAt203 (by decide)
  have totalAt199 : markedEndpointPart 13 199 38 = 667722145945 :=
    certifiedMarkedConcat 13 199 2 36
      40153313287 627568832658 667722145945
      endpointMark13At199 totalAt201 (by decide)
  have totalAt197 : markedEndpointPart 13 197 40 = 709140710218 :=
    certifiedMarkedConcat 13 197 2 38
      41418564273 667722145945 709140710218
      endpointMark13At197 totalAt199 (by decide)
  have totalAt195 : markedEndpointPart 13 195 42 = 751554884401 :=
    certifiedMarkedConcat 13 195 2 40
      42414174183 709140710218 751554884401
      endpointMark13At195 totalAt197 (by decide)
  have totalAt193 : markedEndpointPart 13 193 44 = 795196839240 :=
    certifiedMarkedConcat 13 193 2 42
      43641954839 751554884401 795196839240
      endpointMark13At193 totalAt195 (by decide)
  have totalAt191 : markedEndpointPart 13 191 46 = 839818674726 :=
    certifiedMarkedConcat 13 191 2 44
      44621835486 795196839240 839818674726
      endpointMark13At191 totalAt193 (by decide)
  have totalAt189 : markedEndpointPart 13 189 48 = 885542522308 :=
    certifiedMarkedConcat 13 189 2 46
      45723847582 839818674726 885542522308
      endpointMark13At189 totalAt191 (by decide)
  have totalAt187 : markedEndpointPart 13 187 50 = 932370376127 :=
    certifiedMarkedConcat 13 187 2 48
      46827853819 885542522308 932370376127
      endpointMark13At187 totalAt189 (by decide)
  have totalAt185 : markedEndpointPart 13 185 52 = 980332162695 :=
    certifiedMarkedConcat 13 185 2 50
      47961786568 932370376127 980332162695
      endpointMark13At185 totalAt187 (by decide)
  have totalAt183 : markedEndpointPart 13 183 54 = 1029382554765 :=
    certifiedMarkedConcat 13 183 2 52
      49050392070 980332162695 1029382554765
      endpointMark13At183 totalAt185 (by decide)
  have totalAt179 : markedEndpointPart 13 179 58 = 1130652515706 :=
    certifiedMarkedConcat 13 179 4 54
      101269960941 1029382554765 1130652515706
      endpointMark13At179 totalAt183 (by decide)
  have totalAt175 : markedEndpointPart 13 175 62 = 1236311241671 :=
    certifiedMarkedConcat 13 175 4 58
      105658725965 1130652515706 1236311241671
      endpointMark13At175 totalAt179 (by decide)
  have totalAt171 : markedEndpointPart 13 171 66 = 1346437450141 :=
    certifiedMarkedConcat 13 171 4 62
      110126208470 1236311241671 1346437450141
      endpointMark13At171 totalAt175 (by decide)
  have totalAt167 : markedEndpointPart 13 167 70 = 1461262135862 :=
    certifiedMarkedConcat 13 167 4 66
      114824685721 1346437450141 1461262135862
      endpointMark13At167 totalAt171 (by decide)
  have totalAt163 : markedEndpointPart 13 163 74 = 1580909911058 :=
    certifiedMarkedConcat 13 163 4 70
      119647775196 1461262135862 1580909911058
      endpointMark13At163 totalAt167 (by decide)
  have totalAt159 : markedEndpointPart 13 159 78 = 1705371381983 :=
    certifiedMarkedConcat 13 159 4 74
      124461470925 1580909911058 1705371381983
      endpointMark13At159 totalAt163 (by decide)
  have totalAt155 : markedEndpointPart 13 155 82 = 1834792268048 :=
    certifiedMarkedConcat 13 155 4 78
      129420886065 1705371381983 1834792268048
      endpointMark13At155 totalAt159 (by decide)
  have totalAt151 : markedEndpointPart 13 151 86 = 1969337616904 :=
    certifiedMarkedConcat 13 151 4 82
      134545348856 1834792268048 1969337616904
      endpointMark13At151 totalAt155 (by decide)
  have totalAt147 : markedEndpointPart 13 147 90 = 2109192307013 :=
    certifiedMarkedConcat 13 147 4 86
      139854690109 1969337616904 2109192307013
      endpointMark13At147 totalAt151 (by decide)
  have totalAt143 : markedEndpointPart 13 143 94 = 2254717861636 :=
    certifiedMarkedConcat 13 143 4 90
      145525554623 2109192307013 2254717861636
      endpointMark13At143 totalAt147 (by decide)
  have totalAt139 : markedEndpointPart 13 139 98 = 2405985371451 :=
    certifiedMarkedConcat 13 139 4 94
      151267509815 2254717861636 2405985371451
      endpointMark13At139 totalAt143 (by decide)
  have totalAt135 : markedEndpointPart 13 135 102 = 2562039788592 :=
    certifiedMarkedConcat 13 135 4 98
      156054417141 2405985371451 2562039788592
      endpointMark13At135 totalAt139 (by decide)
  have totalAt131 : markedEndpointPart 13 131 106 = 2722476191351 :=
    certifiedMarkedConcat 13 131 4 102
      160436402759 2562039788592 2722476191351
      endpointMark13At131 totalAt135 (by decide)
  have totalAt127 : markedEndpointPart 13 127 110 = 2887541601700 :=
    certifiedMarkedConcat 13 127 4 106
      165065410349 2722476191351 2887541601700
      endpointMark13At127 totalAt131 (by decide)
  have totalAt123 : markedEndpointPart 13 123 114 = 3057909706698 :=
    certifiedMarkedConcat 13 123 4 110
      170368104998 2887541601700 3057909706698
      endpointMark13At123 totalAt127 (by decide)
  have totalAt119 : markedEndpointPart 13 119 118 = 3234416803390 :=
    certifiedMarkedConcat 13 119 4 114
      176507096692 3057909706698 3234416803390
      endpointMark13At119 totalAt123 (by decide)
  have totalAt115 : markedEndpointPart 13 115 122 = 3418218227448 :=
    certifiedMarkedConcat 13 115 4 118
      183801424058 3234416803390 3418218227448
      endpointMark13At115 totalAt119 (by decide)
  have totalAt111 : markedEndpointPart 13 111 126 = 3610343536449 :=
    certifiedMarkedConcat 13 111 4 122
      192125309001 3418218227448 3610343536449
      endpointMark13At111 totalAt115 (by decide)
  have totalAt107 : markedEndpointPart 13 107 130 = 3811780826116 :=
    certifiedMarkedConcat 13 107 4 126
      201437289667 3610343536449 3811780826116
      endpointMark13At107 totalAt111 (by decide)
  have totalAt103 : markedEndpointPart 13 103 134 = 4023744191760 :=
    certifiedMarkedConcat 13 103 4 130
      211963365644 3811780826116 4023744191760
      endpointMark13At103 totalAt107 (by decide)
  have totalAt101 : markedEndpointPart 13 101 136 = 4134016879351 :=
    certifiedMarkedConcat 13 101 2 134
      110272687591 4023744191760 4134016879351
      endpointMark13At101 totalAt103 (by decide)
  have totalAt99 : markedEndpointPart 13 99 138 = 4247354107932 :=
    certifiedMarkedConcat 13 99 2 136
      113337228581 4134016879351 4247354107932
      endpointMark13At99 totalAt101 (by decide)
  have totalAt97 : markedEndpointPart 13 97 140 = 4363983894458 :=
    certifiedMarkedConcat 13 97 2 138
      116629786526 4247354107932 4363983894458
      endpointMark13At97 totalAt99 (by decide)
  have totalAt95 : markedEndpointPart 13 95 142 = 4483962374828 :=
    certifiedMarkedConcat 13 95 2 140
      119978480370 4363983894458 4483962374828
      endpointMark13At95 totalAt97 (by decide)
  have totalAt93 : markedEndpointPart 13 93 144 = 4607576245739 :=
    certifiedMarkedConcat 13 93 2 142
      123613870911 4483962374828 4607576245739
      endpointMark13At93 totalAt95 (by decide)
  have totalAt91 : markedEndpointPart 13 91 146 = 4734965736302 :=
    certifiedMarkedConcat 13 91 2 144
      127389490563 4607576245739 4734965736302
      endpointMark13At91 totalAt93 (by decide)
  have totalAt89 : markedEndpointPart 13 89 148 = 4866324373968 :=
    certifiedMarkedConcat 13 89 2 146
      131358637666 4734965736302 4866324373968
      endpointMark13At89 totalAt91 (by decide)
  have totalAt87 : markedEndpointPart 13 87 150 = 5001910501959 :=
    certifiedMarkedConcat 13 87 2 148
      135586127991 4866324373968 5001910501959
      endpointMark13At87 totalAt89 (by decide)
  have totalAt85 : markedEndpointPart 13 85 152 = 5141859790853 :=
    certifiedMarkedConcat 13 85 2 150
      139949288894 5001910501959 5141859790853
      endpointMark13At85 totalAt87 (by decide)
  have totalAt83 : markedEndpointPart 13 83 154 = 5286490181276 :=
    certifiedMarkedConcat 13 83 2 152
      144630390423 5141859790853 5286490181276
      endpointMark13At83 totalAt85 (by decide)
  have totalAt81 : markedEndpointPart 13 81 156 = 5436017511276 :=
    certifiedMarkedConcat 13 81 2 154
      149527330000 5286490181276 5436017511276
      endpointMark13At81 totalAt83 (by decide)
  have totalAt79 : markedEndpointPart 13 79 158 = 5590712673248 :=
    certifiedMarkedConcat 13 79 2 156
      154695161972 5436017511276 5590712673248
      endpointMark13At79 totalAt81 (by decide)
  have totalAt77 : markedEndpointPart 13 77 160 = 5750901028492 :=
    certifiedMarkedConcat 13 77 2 158
      160188355244 5590712673248 5750901028492
      endpointMark13At77 totalAt79 (by decide)
  have totalAt75 : markedEndpointPart 13 75 162 = 5916968527836 :=
    certifiedMarkedConcat 13 75 2 160
      166067499344 5750901028492 5916968527836
      endpointMark13At75 totalAt77 (by decide)
  have totalAt73 : markedEndpointPart 13 73 164 = 6089222965307 :=
    certifiedMarkedConcat 13 73 2 162
      172254437471 5916968527836 6089222965307
      endpointMark13At73 totalAt75 (by decide)
  have totalAt71 : markedEndpointPart 13 71 166 = 6268056642905 :=
    certifiedMarkedConcat 13 71 2 164
      178833677598 6089222965307 6268056642905
      endpointMark13At71 totalAt73 (by decide)
  have totalAt69 : markedEndpointPart 13 69 168 = 6453852765665 :=
    certifiedMarkedConcat 13 69 2 166
      185796122760 6268056642905 6453852765665
      endpointMark13At69 totalAt71 (by decide)
  have totalAt67 : markedEndpointPart 13 67 170 = 6647025261974 :=
    certifiedMarkedConcat 13 67 2 168
      193172496309 6453852765665 6647025261974
      endpointMark13At67 totalAt69 (by decide)
  have totalAt63 : markedEndpointPart 13 63 174 = 7057342045656 :=
    certifiedMarkedConcat 13 63 4 170
      410316783682 6647025261974 7057342045656
      endpointMark13At63 totalAt67 (by decide)
  have totalAt59 : markedEndpointPart 13 59 178 = 7503144295414 :=
    certifiedMarkedConcat 13 59 4 174
      445802249758 7057342045656 7503144295414
      endpointMark13At59 totalAt63 (by decide)
  have totalAt55 : markedEndpointPart 13 55 182 = 7989439453439 :=
    certifiedMarkedConcat 13 55 4 178
      486295158025 7503144295414 7989439453439
      endpointMark13At55 totalAt59 (by decide)
  have totalAt51 : markedEndpointPart 13 51 186 = 8452979518009 :=
    certifiedMarkedConcat 13 51 4 182
      463540064570 7989439453439 8452979518009
      endpointMark13At51 totalAt55 (by decide)
  exact (markedEndpoint_whole 13).symm.trans totalAt51

private theorem endpointPairTotal13 : analyticPairWord 1 ⟨6, by decide⟩=302739008593 := by
  have totalAt684 : pairEndpointPart 1 ⟨6, by decide⟩ 684 5 = 235537030 :=
    endpointPair13At684
  have totalAt666 : pairEndpointPart 1 ⟨6, by decide⟩ 666 23 = 2944252971 :=
    (pairEndpoint_split 1 ⟨6, by decide⟩ 666 18 5).trans
      ((congrArg₂ (fun x y : ℤ => x+y) endpointPair13At666 totalAt684).trans (by decide))
  have totalAt648 : pairEndpointPart 1 ⟨6, by decide⟩ 648 41 = 6568053228 :=
    (pairEndpoint_split 1 ⟨6, by decide⟩ 648 18 23).trans
      ((congrArg₂ (fun x y : ℤ => x+y) endpointPair13At648 totalAt666).trans (by decide))
  have totalAt630 : pairEndpointPart 1 ⟨6, by decide⟩ 630 59 = 9856478528 :=
    (pairEndpoint_split 1 ⟨6, by decide⟩ 630 18 41).trans
      ((congrArg₂ (fun x y : ℤ => x+y) endpointPair13At630 totalAt648).trans (by decide))
  have totalAt612 : pairEndpointPart 1 ⟨6, by decide⟩ 612 77 = 13302251407 :=
    (pairEndpoint_split 1 ⟨6, by decide⟩ 612 18 59).trans
      ((congrArg₂ (fun x y : ℤ => x+y) endpointPair13At612 totalAt630).trans (by decide))
  have totalAt594 : pairEndpointPart 1 ⟨6, by decide⟩ 594 95 = 18839749096 :=
    (pairEndpoint_split 1 ⟨6, by decide⟩ 594 18 77).trans
      ((congrArg₂ (fun x y : ℤ => x+y) endpointPair13At594 totalAt612).trans (by decide))
  have totalAt576 : pairEndpointPart 1 ⟨6, by decide⟩ 576 113 = 22447662240 :=
    (pairEndpoint_split 1 ⟨6, by decide⟩ 576 18 95).trans
      ((congrArg₂ (fun x y : ℤ => x+y) endpointPair13At576 totalAt594).trans (by decide))
  have totalAt558 : pairEndpointPart 1 ⟨6, by decide⟩ 558 131 = 28115951293 :=
    (pairEndpoint_split 1 ⟨6, by decide⟩ 558 18 113).trans
      ((congrArg₂ (fun x y : ℤ => x+y) endpointPair13At558 totalAt576).trans (by decide))
  have totalAt540 : pairEndpointPart 1 ⟨6, by decide⟩ 540 149 = 33113682038 :=
    (pairEndpoint_split 1 ⟨6, by decide⟩ 540 18 131).trans
      ((congrArg₂ (fun x y : ℤ => x+y) endpointPair13At540 totalAt558).trans (by decide))
  have totalAt522 : pairEndpointPart 1 ⟨6, by decide⟩ 522 167 = 39326170708 :=
    (pairEndpoint_split 1 ⟨6, by decide⟩ 522 18 149).trans
      ((congrArg₂ (fun x y : ℤ => x+y) endpointPair13At522 totalAt540).trans (by decide))
  have totalAt504 : pairEndpointPart 1 ⟨6, by decide⟩ 504 185 = 44529982594 :=
    (pairEndpoint_split 1 ⟨6, by decide⟩ 504 18 167).trans
      ((congrArg₂ (fun x y : ℤ => x+y) endpointPair13At504 totalAt522).trans (by decide))
  have totalAt486 : pairEndpointPart 1 ⟨6, by decide⟩ 486 203 = 52672171333 :=
    (pairEndpoint_split 1 ⟨6, by decide⟩ 486 18 185).trans
      ((congrArg₂ (fun x y : ℤ => x+y) endpointPair13At486 totalAt504).trans (by decide))
  have totalAt468 : pairEndpointPart 1 ⟨6, by decide⟩ 468 221 = 57062475871 :=
    (pairEndpoint_split 1 ⟨6, by decide⟩ 468 18 203).trans
      ((congrArg₂ (fun x y : ℤ => x+y) endpointPair13At468 totalAt486).trans (by decide))
  have totalAt450 : pairEndpointPart 1 ⟨6, by decide⟩ 450 239 = 68045454570 :=
    (pairEndpoint_split 1 ⟨6, by decide⟩ 450 18 221).trans
      ((congrArg₂ (fun x y : ℤ => x+y) endpointPair13At450 totalAt468).trans (by decide))
  have totalAt432 : pairEndpointPart 1 ⟨6, by decide⟩ 432 257 = 71388810126 :=
    (pairEndpoint_split 1 ⟨6, by decide⟩ 432 18 239).trans
      ((congrArg₂ (fun x y : ℤ => x+y) endpointPair13At432 totalAt450).trans (by decide))
  have totalAt414 : pairEndpointPart 1 ⟨6, by decide⟩ 414 275 = 79718523007 :=
    (pairEndpoint_split 1 ⟨6, by decide⟩ 414 18 257).trans
      ((congrArg₂ (fun x y : ℤ => x+y) endpointPair13At414 totalAt432).trans (by decide))
  have totalAt396 : pairEndpointPart 1 ⟨6, by decide⟩ 396 293 = 89045870486 :=
    (pairEndpoint_split 1 ⟨6, by decide⟩ 396 18 275).trans
      ((congrArg₂ (fun x y : ℤ => x+y) endpointPair13At396 totalAt414).trans (by decide))
  have totalAt378 : pairEndpointPart 1 ⟨6, by decide⟩ 378 311 = 94138836279 :=
    (pairEndpoint_split 1 ⟨6, by decide⟩ 378 18 293).trans
      ((congrArg₂ (fun x y : ℤ => x+y) endpointPair13At378 totalAt396).trans (by decide))
  have totalAt360 : pairEndpointPart 1 ⟨6, by decide⟩ 360 329 = 105952976354 :=
    (pairEndpoint_split 1 ⟨6, by decide⟩ 360 18 311).trans
      ((congrArg₂ (fun x y : ℤ => x+y) endpointPair13At360 totalAt378).trans (by decide))
  have totalAt342 : pairEndpointPart 1 ⟨6, by decide⟩ 342 347 = 113036238217 :=
    (pairEndpoint_split 1 ⟨6, by decide⟩ 342 18 329).trans
      ((congrArg₂ (fun x y : ℤ => x+y) endpointPair13At342 totalAt360).trans (by decide))
  have totalAt324 : pairEndpointPart 1 ⟨6, by decide⟩ 324 365 = 119686498658 :=
    (pairEndpoint_split 1 ⟨6, by decide⟩ 324 18 347).trans
      ((congrArg₂ (fun x y : ℤ => x+y) endpointPair13At324 totalAt342).trans (by decide))
  have totalAt306 : pairEndpointPart 1 ⟨6, by decide⟩ 306 383 = 133468349460 :=
    (pairEndpoint_split 1 ⟨6, by decide⟩ 306 18 365).trans
      ((congrArg₂ (fun x y : ℤ => x+y) endpointPair13At306 totalAt324).trans (by decide))
  have totalAt288 : pairEndpointPart 1 ⟨6, by decide⟩ 288 401 = 140414984482 :=
    (pairEndpoint_split 1 ⟨6, by decide⟩ 288 18 383).trans
      ((congrArg₂ (fun x y : ℤ => x+y) endpointPair13At288 totalAt306).trans (by decide))
  have totalAt270 : pairEndpointPart 1 ⟨6, by decide⟩ 270 419 = 147623801491 :=
    (pairEndpoint_split 1 ⟨6, by decide⟩ 270 18 401).trans
      ((congrArg₂ (fun x y : ℤ => x+y) endpointPair13At270 totalAt288).trans (by decide))
  have totalAt252 : pairEndpointPart 1 ⟨6, by decide⟩ 252 437 = 162171625747 :=
    (pairEndpoint_split 1 ⟨6, by decide⟩ 252 18 419).trans
      ((congrArg₂ (fun x y : ℤ => x+y) endpointPair13At252 totalAt270).trans (by decide))
  have totalAt234 : pairEndpointPart 1 ⟨6, by decide⟩ 234 455 = 171349877969 :=
    (pairEndpoint_split 1 ⟨6, by decide⟩ 234 18 437).trans
      ((congrArg₂ (fun x y : ℤ => x+y) endpointPair13At234 totalAt252).trans (by decide))
  have totalAt216 : pairEndpointPart 1 ⟨6, by decide⟩ 216 473 = 177785575971 :=
    (pairEndpoint_split 1 ⟨6, by decide⟩ 216 18 455).trans
      ((congrArg₂ (fun x y : ℤ => x+y) endpointPair13At216 totalAt234).trans (by decide))
  have totalAt198 : pairEndpointPart 1 ⟨6, by decide⟩ 198 491 = 191120139008 :=
    (pairEndpoint_split 1 ⟨6, by decide⟩ 198 18 473).trans
      ((congrArg₂ (fun x y : ℤ => x+y) endpointPair13At198 totalAt216).trans (by decide))
  have totalAt180 : pairEndpointPart 1 ⟨6, by decide⟩ 180 509 = 205406442246 :=
    (pairEndpoint_split 1 ⟨6, by decide⟩ 180 18 491).trans
      ((congrArg₂ (fun x y : ℤ => x+y) endpointPair13At180 totalAt198).trans (by decide))
  have totalAt162 : pairEndpointPart 1 ⟨6, by decide⟩ 162 527 = 210389288503 :=
    (pairEndpoint_split 1 ⟨6, by decide⟩ 162 18 509).trans
      ((congrArg₂ (fun x y : ℤ => x+y) endpointPair13At162 totalAt180).trans (by decide))
  have totalAt144 : pairEndpointPart 1 ⟨6, by decide⟩ 144 545 = 221898778572 :=
    (pairEndpoint_split 1 ⟨6, by decide⟩ 144 18 527).trans
      ((congrArg₂ (fun x y : ℤ => x+y) endpointPair13At144 totalAt162).trans (by decide))
  have totalAt126 : pairEndpointPart 1 ⟨6, by decide⟩ 126 563 = 242043702602 :=
    (pairEndpoint_split 1 ⟨6, by decide⟩ 126 18 545).trans
      ((congrArg₂ (fun x y : ℤ => x+y) endpointPair13At126 totalAt144).trans (by decide))
  have totalAt108 : pairEndpointPart 1 ⟨6, by decide⟩ 108 581 = 245096919675 :=
    (pairEndpoint_split 1 ⟨6, by decide⟩ 108 18 563).trans
      ((congrArg₂ (fun x y : ℤ => x+y) endpointPair13At108 totalAt126).trans (by decide))
  have totalAt90 : pairEndpointPart 1 ⟨6, by decide⟩ 90 599 = 254142135297 :=
    (pairEndpoint_split 1 ⟨6, by decide⟩ 90 18 581).trans
      ((congrArg₂ (fun x y : ℤ => x+y) endpointPair13At90 totalAt108).trans (by decide))
  have totalAt72 : pairEndpointPart 1 ⟨6, by decide⟩ 72 617 = 270907301973 :=
    (pairEndpoint_split 1 ⟨6, by decide⟩ 72 18 599).trans
      ((congrArg₂ (fun x y : ℤ => x+y) endpointPair13At72 totalAt90).trans (by decide))
  have totalAt54 : pairEndpointPart 1 ⟨6, by decide⟩ 54 635 = 282022850116 :=
    (pairEndpoint_split 1 ⟨6, by decide⟩ 54 18 617).trans
      ((congrArg₂ (fun x y : ℤ => x+y) endpointPair13At54 totalAt72).trans (by decide))
  have totalAt36 : pairEndpointPart 1 ⟨6, by decide⟩ 36 653 = 285301256365 :=
    (pairEndpoint_split 1 ⟨6, by decide⟩ 36 18 635).trans
      ((congrArg₂ (fun x y : ℤ => x+y) endpointPair13At36 totalAt54).trans (by decide))
  have totalAt18 : pairEndpointPart 1 ⟨6, by decide⟩ 18 671 = 292071648605 :=
    (pairEndpoint_split 1 ⟨6, by decide⟩ 18 18 653).trans
      ((congrArg₂ (fun x y : ℤ => x+y) endpointPair13At18 totalAt36).trans (by decide))
  have totalAt0 : pairEndpointPart 1 ⟨6, by decide⟩ 0 689 = 302739008593 :=
    (pairEndpoint_split 1 ⟨6, by decide⟩ 0 18 671).trans
      ((congrArg₂ (fun x y : ℤ => x+y) endpointPair13At0 totalAt18).trans (by decide))
  exact (pairEndpoint_whole 1 ⟨6, by decide⟩).symm.trans totalAt0

private theorem checkedCost13 : signedEndpointCost 1 ⟨6, by decide⟩=8459949648773808 := by
  change (1038:ℤ)*((analyticMarkedFor packedPower 13:ℤ)-analyticPairWord 1 ⟨6, by decide⟩)=8459949648773808
  exact (congrArg₂ (fun mark : ℕ => fun refund : ℤ => (1038:ℤ)*((mark:ℤ)-refund))
    endpointMarkTotal13 endpointPairTotal13).trans (by decide)

theorem verified {n : ℕ} (lo : 2^2110 ≤ (n^2+2*n)^4) (hi : (n^2+2*n)^4 < 2^2124) : HoldsAt n :=
  of_four_signed_costs checkedCost0.le checkedCost12.le checkedCost1.le checkedCost13.le lo hi

def intervalStop : ℕ := 83842428423643266680372430380011139386887610850553074751305578087174916897264939

set_option exponentiation.threshold 10000000 in
theorem holdsAt_interval {n : ℕ} (lo : 24926503105125736949909818568131786992696019381278569706150506802526785426856431 ≤ n) (hi : n < intervalStop) : HoldsAt n := by
  have monotone {x y : ℕ} (h : x ≤ y) : (x^2+2*x)^4 ≤ (y^2+2*y)^4 :=
    Nat.pow_le_pow_left (Nat.add_le_add (Nat.pow_le_pow_left h 2) (Nat.mul_le_mul_left 2 h)) 4
  have first : 2^2110 ≤ ((24926503105125736949909818568131786992696019381278569706150506802526785426856431:ℕ)^2+2*(24926503105125736949909818568131786992696019381278569706150506802526785426856431:ℕ))^4 := by decide +kernel
  have last : ((83842428423643266680372430380011139386887610850553074751305578087174916897264938:ℕ)^2+2*83842428423643266680372430380011139386887610850553074751305578087174916897264938)^4 < 2^2124 := by decide +kernel
  have inside : n ≤ 83842428423643266680372430380011139386887610850553074751305578087174916897264938 := Nat.le_of_lt_succ hi
  exact verified (first.trans (monotone lo)) ((monotone inside).trans_lt last)

#print axioms verified
#print axioms holdsAt_interval

end OppermannP2.AdaptiveD9CompactBand2110Through2124
