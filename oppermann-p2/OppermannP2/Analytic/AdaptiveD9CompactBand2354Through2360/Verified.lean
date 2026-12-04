import OppermannP2.Analytic.AdaptiveD9CompactBand2354Through2360.EndpointChunks.Mark60
import OppermannP2.Analytic.AdaptiveD9CompactBand2354Through2360.EndpointChunks.Mark68
import OppermannP2.Analytic.AdaptiveD9CompactBand2354Through2360.EndpointChunks.Mark76
import OppermannP2.Analytic.AdaptiveD9CompactBand2354Through2360.EndpointChunks.Mark84
import OppermannP2.Analytic.AdaptiveD9CompactBand2354Through2360.EndpointChunks.Mark92
import OppermannP2.Analytic.AdaptiveD9CompactBand2354Through2360.EndpointChunks.Mark100
import OppermannP2.Analytic.AdaptiveD9CompactBand2354Through2360.EndpointChunks.Mark108
import OppermannP2.Analytic.AdaptiveD9CompactBand2354Through2360.EndpointChunks.Mark116
import OppermannP2.Analytic.AdaptiveD9CompactBand2354Through2360.EndpointChunks.Mark124
import OppermannP2.Analytic.AdaptiveD9CompactBand2354Through2360.EndpointChunks.Mark132
import OppermannP2.Analytic.AdaptiveD9CompactBand2354Through2360.EndpointChunks.Mark140
import OppermannP2.Analytic.AdaptiveD9CompactBand2354Through2360.EndpointChunks.Mark148
import OppermannP2.Analytic.AdaptiveD9CompactBand2354Through2360.EndpointChunks.Mark156
import OppermannP2.Analytic.AdaptiveD9CompactBand2354Through2360.EndpointChunks.Mark164
import OppermannP2.Analytic.AdaptiveD9CompactBand2354Through2360.EndpointChunks.Mark172
import OppermannP2.Analytic.AdaptiveD9CompactBand2354Through2360.EndpointChunks.Mark180
import OppermannP2.Analytic.AdaptiveD9CompactBand2354Through2360.EndpointChunks.Mark188
import OppermannP2.Analytic.AdaptiveD9CompactBand2354Through2360.EndpointChunks.Mark196
import OppermannP2.Analytic.AdaptiveD9CompactBand2354Through2360.EndpointChunks.Mark204
import OppermannP2.Analytic.AdaptiveD9CompactBand2354Through2360.EndpointChunks.Mark212
import OppermannP2.Analytic.AdaptiveD9CompactBand2354Through2360.EndpointChunks.Mark220
import OppermannP2.Analytic.AdaptiveD9CompactBand2354Through2360.EndpointChunks.Mark228
import OppermannP2.Analytic.AdaptiveD9CompactBand2354Through2360.EndpointChunks.Mark236
import OppermannP2.Analytic.AdaptiveD9CompactBand2354Through2360.EndpointChunks.Mark244
import OppermannP2.Analytic.AdaptiveD9CompactBand2354Through2360.EndpointChunks.Mark252
import OppermannP2.Analytic.AdaptiveD9CompactBand2354Through2360.EndpointChunks.Pair0
import OppermannP2.Analytic.AdaptiveD9CompactBand2354Through2360.EndpointChunks.Pair72
import OppermannP2.Analytic.AdaptiveD9CompactBand2354Through2360.EndpointChunks.Pair144
import OppermannP2.Analytic.AdaptiveD9CompactBand2354Through2360.EndpointChunks.Pair216
import OppermannP2.Analytic.AdaptiveD9CompactBand2354Through2360.EndpointChunks.Pair288
import OppermannP2.Analytic.AdaptiveD9CompactBand2354Through2360.EndpointChunks.Pair360

/-! Generated integer endpoint certificate. -/

namespace OppermannP2.AdaptiveD9CompactBand2354Through2360

set_option Elab.async false
set_option maxHeartbeats 0
set_option maxRecDepth 60000

private theorem certifiedMarkedConcat (k : Fin 6)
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

private theorem endpointMarkTotal0 : analyticMarkedFor packedPower 0=8272648868639 := by
  have totalAt264 : markedEndpointPart 0 264 1 = 15234862113 :=
    endpointMark0At264
  have totalAt260 : markedEndpointPart 0 260 5 = 76225314499 :=
    certifiedMarkedConcat 0 260 4 1
      60990452386 15234862113 76225314499
      endpointMark0At260 totalAt264 (by decide)
  have totalAt256 : markedEndpointPart 0 256 9 = 137107448803 :=
    certifiedMarkedConcat 0 256 4 5
      60882134304 76225314499 137107448803
      endpointMark0At256 totalAt260 (by decide)
  have totalAt252 : markedEndpointPart 0 252 13 = 198097837816 :=
    certifiedMarkedConcat 0 252 4 9
      60990389013 137107448803 198097837816
      endpointMark0At252 totalAt256 (by decide)
  have totalAt250 : markedEndpointPart 0 250 15 = 228709469451 :=
    certifiedMarkedConcat 0 250 2 13
      30611631635 198097837816 228709469451
      endpointMark0At250 totalAt252 (by decide)
  have totalAt248 : markedEndpointPart 0 248 17 = 259429972856 :=
    certifiedMarkedConcat 0 248 2 15
      30720503405 228709469451 259429972856
      endpointMark0At248 totalAt250 (by decide)
  have totalAt246 : markedEndpointPart 0 246 19 = 290125153011 :=
    certifiedMarkedConcat 0 246 2 17
      30695180155 259429972856 290125153011
      endpointMark0At246 totalAt248 (by decide)
  have totalAt244 : markedEndpointPart 0 244 21 = 320926177183 :=
    certifiedMarkedConcat 0 244 2 19
      30801024172 290125153011 320926177183
      endpointMark0At244 totalAt246 (by decide)
  have totalAt242 : markedEndpointPart 0 242 23 = 351856044638 :=
    certifiedMarkedConcat 0 242 2 21
      30929867455 320926177183 351856044638
      endpointMark0At242 totalAt244 (by decide)
  have totalAt240 : markedEndpointPart 0 240 25 = 382927851651 :=
    certifiedMarkedConcat 0 240 2 23
      31071807013 351856044638 382927851651
      endpointMark0At240 totalAt242 (by decide)
  have totalAt238 : markedEndpointPart 0 238 27 = 414148715325 :=
    certifiedMarkedConcat 0 238 2 25
      31220863674 382927851651 414148715325
      endpointMark0At238 totalAt240 (by decide)
  have totalAt236 : markedEndpointPart 0 236 29 = 445521216169 :=
    certifiedMarkedConcat 0 236 2 27
      31372500844 414148715325 445521216169
      endpointMark0At236 totalAt238 (by decide)
  have totalAt234 : markedEndpointPart 0 234 31 = 477120406473 :=
    certifiedMarkedConcat 0 234 2 29
      31599190304 445521216169 477120406473
      endpointMark0At234 totalAt236 (by decide)
  have totalAt232 : markedEndpointPart 0 232 33 = 509207899504 :=
    certifiedMarkedConcat 0 232 2 31
      32087493031 477120406473 509207899504
      endpointMark0At232 totalAt234 (by decide)
  have totalAt230 : markedEndpointPart 0 230 35 = 542104829561 :=
    certifiedMarkedConcat 0 230 2 33
      32896930057 509207899504 542104829561
      endpointMark0At230 totalAt232 (by decide)
  have totalAt228 : markedEndpointPart 0 228 37 = 575969396759 :=
    certifiedMarkedConcat 0 228 2 35
      33864567198 542104829561 575969396759
      endpointMark0At228 totalAt230 (by decide)
  have totalAt226 : markedEndpointPart 0 226 39 = 610887750323 :=
    certifiedMarkedConcat 0 226 2 37
      34918353564 575969396759 610887750323
      endpointMark0At226 totalAt228 (by decide)
  have totalAt224 : markedEndpointPart 0 224 41 = 646878178816 :=
    certifiedMarkedConcat 0 224 2 39
      35990428493 610887750323 646878178816
      endpointMark0At224 totalAt226 (by decide)
  have totalAt222 : markedEndpointPart 0 222 43 = 683900571975 :=
    certifiedMarkedConcat 0 222 2 41
      37022393159 646878178816 683900571975
      endpointMark0At222 totalAt224 (by decide)
  have totalAt220 : markedEndpointPart 0 220 45 = 721879930495 :=
    certifiedMarkedConcat 0 220 2 43
      37979358520 683900571975 721879930495
      endpointMark0At220 totalAt222 (by decide)
  have totalAt218 : markedEndpointPart 0 218 47 = 760864647189 :=
    certifiedMarkedConcat 0 218 2 45
      38984716694 721879930495 760864647189
      endpointMark0At218 totalAt220 (by decide)
  have totalAt216 : markedEndpointPart 0 216 49 = 800745018930 :=
    certifiedMarkedConcat 0 216 2 47
      39880371741 760864647189 800745018930
      endpointMark0At216 totalAt218 (by decide)
  have totalAt214 : markedEndpointPart 0 214 51 = 841588190449 :=
    certifiedMarkedConcat 0 214 2 49
      40843171519 800745018930 841588190449
      endpointMark0At214 totalAt216 (by decide)
  have totalAt212 : markedEndpointPart 0 212 53 = 883386035218 :=
    certifiedMarkedConcat 0 212 2 51
      41797844769 841588190449 883386035218
      endpointMark0At212 totalAt214 (by decide)
  have totalAt210 : markedEndpointPart 0 210 55 = 926130090199 :=
    certifiedMarkedConcat 0 210 2 53
      42744054981 883386035218 926130090199
      endpointMark0At210 totalAt212 (by decide)
  have totalAt208 : markedEndpointPart 0 208 57 = 969862185552 :=
    certifiedMarkedConcat 0 208 2 55
      43732095353 926130090199 969862185552
      endpointMark0At208 totalAt210 (by decide)
  have totalAt206 : markedEndpointPart 0 206 59 = 1014353582389 :=
    certifiedMarkedConcat 0 206 2 57
      44491396837 969862185552 1014353582389
      endpointMark0At206 totalAt208 (by decide)
  have totalAt204 : markedEndpointPart 0 204 61 = 1059815740890 :=
    certifiedMarkedConcat 0 204 2 59
      45462158501 1014353582389 1059815740890
      endpointMark0At204 totalAt206 (by decide)
  have totalAt202 : markedEndpointPart 0 202 63 = 1106215992766 :=
    certifiedMarkedConcat 0 202 2 61
      46400251876 1059815740890 1106215992766
      endpointMark0At202 totalAt204 (by decide)
  have totalAt200 : markedEndpointPart 0 200 65 = 1153519072129 :=
    certifiedMarkedConcat 0 200 2 63
      47303079363 1106215992766 1153519072129
      endpointMark0At200 totalAt202 (by decide)
  have totalAt198 : markedEndpointPart 0 198 67 = 1201839133845 :=
    certifiedMarkedConcat 0 198 2 65
      48320061716 1153519072129 1201839133845
      endpointMark0At198 totalAt200 (by decide)
  have totalAt196 : markedEndpointPart 0 196 69 = 1251015299344 :=
    certifiedMarkedConcat 0 196 2 67
      49176165499 1201839133845 1251015299344
      endpointMark0At196 totalAt198 (by decide)
  have totalAt194 : markedEndpointPart 0 194 71 = 1301201339034 :=
    certifiedMarkedConcat 0 194 2 69
      50186039690 1251015299344 1301201339034
      endpointMark0At194 totalAt196 (by decide)
  have totalAt192 : markedEndpointPart 0 192 73 = 1352288457881 :=
    certifiedMarkedConcat 0 192 2 71
      51087118847 1301201339034 1352288457881
      endpointMark0At192 totalAt194 (by decide)
  have totalAt190 : markedEndpointPart 0 190 75 = 1404382220704 :=
    certifiedMarkedConcat 0 190 2 73
      52093762823 1352288457881 1404382220704
      endpointMark0At190 totalAt192 (by decide)
  have totalAt188 : markedEndpointPart 0 188 77 = 1457473606078 :=
    certifiedMarkedConcat 0 188 2 75
      53091385374 1404382220704 1457473606078
      endpointMark0At188 totalAt190 (by decide)
  have totalAt186 : markedEndpointPart 0 186 79 = 1511521859229 :=
    certifiedMarkedConcat 0 186 2 77
      54048253151 1457473606078 1511521859229
      endpointMark0At186 totalAt188 (by decide)
  have totalAt184 : markedEndpointPart 0 184 81 = 1566643198593 :=
    certifiedMarkedConcat 0 184 2 79
      55121339364 1511521859229 1566643198593
      endpointMark0At184 totalAt186 (by decide)
  have totalAt182 : markedEndpointPart 0 182 83 = 1622698616830 :=
    certifiedMarkedConcat 0 182 2 81
      56055418237 1566643198593 1622698616830
      endpointMark0At182 totalAt184 (by decide)
  have totalAt180 : markedEndpointPart 0 180 85 = 1679828722132 :=
    certifiedMarkedConcat 0 180 2 83
      57130105302 1622698616830 1679828722132
      endpointMark0At180 totalAt182 (by decide)
  have totalAt178 : markedEndpointPart 0 178 87 = 1738005691078 :=
    certifiedMarkedConcat 0 178 2 85
      58176968946 1679828722132 1738005691078
      endpointMark0At178 totalAt180 (by decide)
  have totalAt176 : markedEndpointPart 0 176 89 = 1797206964050 :=
    certifiedMarkedConcat 0 176 2 87
      59201272972 1738005691078 1797206964050
      endpointMark0At176 totalAt178 (by decide)
  have totalAt174 : markedEndpointPart 0 174 91 = 1857553671615 :=
    certifiedMarkedConcat 0 174 2 89
      60346707565 1797206964050 1857553671615
      endpointMark0At174 totalAt176 (by decide)
  have totalAt172 : markedEndpointPart 0 172 93 = 1918895023165 :=
    certifiedMarkedConcat 0 172 2 91
      61341351550 1857553671615 1918895023165
      endpointMark0At172 totalAt174 (by decide)
  have totalAt170 : markedEndpointPart 0 170 95 = 1981390160785 :=
    certifiedMarkedConcat 0 170 2 93
      62495137620 1918895023165 1981390160785
      endpointMark0At170 totalAt172 (by decide)
  have totalAt168 : markedEndpointPart 0 168 97 = 2045013530444 :=
    certifiedMarkedConcat 0 168 2 95
      63623369659 1981390160785 2045013530444
      endpointMark0At168 totalAt170 (by decide)
  have totalAt166 : markedEndpointPart 0 166 99 = 2109736986714 :=
    certifiedMarkedConcat 0 166 2 97
      64723456270 2045013530444 2109736986714
      endpointMark0At166 totalAt168 (by decide)
  have totalAt164 : markedEndpointPart 0 164 101 = 2175700863816 :=
    certifiedMarkedConcat 0 164 2 99
      65963877102 2109736986714 2175700863816
      endpointMark0At164 totalAt166 (by decide)
  have totalAt162 : markedEndpointPart 0 162 103 = 2242740030551 :=
    certifiedMarkedConcat 0 162 2 101
      67039166735 2175700863816 2242740030551
      endpointMark0At162 totalAt164 (by decide)
  have totalAt160 : markedEndpointPart 0 160 105 = 2311035568231 :=
    certifiedMarkedConcat 0 160 2 103
      68295537680 2242740030551 2311035568231
      endpointMark0At160 totalAt162 (by decide)
  have totalAt158 : markedEndpointPart 0 158 107 = 2380484983341 :=
    certifiedMarkedConcat 0 158 2 105
      69449415110 2311035568231 2380484983341
      endpointMark0At158 totalAt160 (by decide)
  have totalAt156 : markedEndpointPart 0 156 109 = 2451138091205 :=
    certifiedMarkedConcat 0 156 2 107
      70653107864 2380484983341 2451138091205
      endpointMark0At156 totalAt158 (by decide)
  have totalAt154 : markedEndpointPart 0 154 111 = 2522876215715 :=
    certifiedMarkedConcat 0 154 2 109
      71738124510 2451138091205 2522876215715
      endpointMark0At154 totalAt156 (by decide)
  have totalAt152 : markedEndpointPart 0 152 113 = 2595543938134 :=
    certifiedMarkedConcat 0 152 2 111
      72667722419 2522876215715 2595543938134
      endpointMark0At152 totalAt154 (by decide)
  have totalAt150 : markedEndpointPart 0 150 115 = 2669149609353 :=
    certifiedMarkedConcat 0 150 2 113
      73605671219 2595543938134 2669149609353
      endpointMark0At150 totalAt152 (by decide)
  have totalAt148 : markedEndpointPart 0 148 117 = 2743675492669 :=
    certifiedMarkedConcat 0 148 2 115
      74525883316 2669149609353 2743675492669
      endpointMark0At148 totalAt150 (by decide)
  have totalAt146 : markedEndpointPart 0 146 119 = 2819179898264 :=
    certifiedMarkedConcat 0 146 2 117
      75504405595 2743675492669 2819179898264
      endpointMark0At146 totalAt148 (by decide)
  have totalAt144 : markedEndpointPart 0 144 121 = 2895650950268 :=
    certifiedMarkedConcat 0 144 2 119
      76471052004 2819179898264 2895650950268
      endpointMark0At144 totalAt146 (by decide)
  have totalAt142 : markedEndpointPart 0 142 123 = 2973155749965 :=
    certifiedMarkedConcat 0 142 2 121
      77504799697 2895650950268 2973155749965
      endpointMark0At142 totalAt144 (by decide)
  have totalAt140 : markedEndpointPart 0 140 125 = 3051692067702 :=
    certifiedMarkedConcat 0 140 2 123
      78536317737 2973155749965 3051692067702
      endpointMark0At140 totalAt142 (by decide)
  have totalAt138 : markedEndpointPart 0 138 127 = 3131319270435 :=
    certifiedMarkedConcat 0 138 2 125
      79627202733 3051692067702 3131319270435
      endpointMark0At138 totalAt140 (by decide)
  have totalAt136 : markedEndpointPart 0 136 129 = 3212035829305 :=
    certifiedMarkedConcat 0 136 2 127
      80716558870 3131319270435 3212035829305
      endpointMark0At136 totalAt138 (by decide)
  have totalAt134 : markedEndpointPart 0 134 131 = 3293934148375 :=
    certifiedMarkedConcat 0 134 2 129
      81898319070 3212035829305 3293934148375
      endpointMark0At134 totalAt136 (by decide)
  have totalAt132 : markedEndpointPart 0 132 133 = 3377081123496 :=
    certifiedMarkedConcat 0 132 2 131
      83146975121 3293934148375 3377081123496
      endpointMark0At132 totalAt134 (by decide)
  have totalAt130 : markedEndpointPart 0 130 135 = 3461542448250 :=
    certifiedMarkedConcat 0 130 2 133
      84461324754 3377081123496 3461542448250
      endpointMark0At130 totalAt132 (by decide)
  have totalAt128 : markedEndpointPart 0 128 137 = 3547521796152 :=
    certifiedMarkedConcat 0 128 2 135
      85979347902 3461542448250 3547521796152
      endpointMark0At128 totalAt130 (by decide)
  have totalAt126 : markedEndpointPart 0 126 139 = 3635008325629 :=
    certifiedMarkedConcat 0 126 2 137
      87486529477 3547521796152 3635008325629
      endpointMark0At126 totalAt128 (by decide)
  have totalAt124 : markedEndpointPart 0 124 141 = 3724172342677 :=
    certifiedMarkedConcat 0 124 2 139
      89164017048 3635008325629 3724172342677
      endpointMark0At124 totalAt126 (by decide)
  have totalAt122 : markedEndpointPart 0 122 143 = 3815092284569 :=
    certifiedMarkedConcat 0 122 2 141
      90919941892 3724172342677 3815092284569
      endpointMark0At122 totalAt124 (by decide)
  have totalAt120 : markedEndpointPart 0 120 145 = 3907896782067 :=
    certifiedMarkedConcat 0 120 2 143
      92804497498 3815092284569 3907896782067
      endpointMark0At120 totalAt122 (by decide)
  have totalAt118 : markedEndpointPart 0 118 147 = 4002669363869 :=
    certifiedMarkedConcat 0 118 2 145
      94772581802 3907896782067 4002669363869
      endpointMark0At118 totalAt120 (by decide)
  have totalAt116 : markedEndpointPart 0 116 149 = 4099497573616 :=
    certifiedMarkedConcat 0 116 2 147
      96828209747 4002669363869 4099497573616
      endpointMark0At116 totalAt118 (by decide)
  have totalAt114 : markedEndpointPart 0 114 151 = 4198559501749 :=
    certifiedMarkedConcat 0 114 2 149
      99061928133 4099497573616 4198559501749
      endpointMark0At114 totalAt116 (by decide)
  have totalAt112 : markedEndpointPart 0 112 153 = 4299898408785 :=
    certifiedMarkedConcat 0 112 2 151
      101338907036 4198559501749 4299898408785
      endpointMark0At112 totalAt114 (by decide)
  have totalAt110 : markedEndpointPart 0 110 155 = 4403677735600 :=
    certifiedMarkedConcat 0 110 2 153
      103779326815 4299898408785 4403677735600
      endpointMark0At110 totalAt112 (by decide)
  have totalAt108 : markedEndpointPart 0 108 157 = 4510003902699 :=
    certifiedMarkedConcat 0 108 2 155
      106326167099 4403677735600 4510003902699
      endpointMark0At108 totalAt110 (by decide)
  have totalAt106 : markedEndpointPart 0 106 159 = 4619020837041 :=
    certifiedMarkedConcat 0 106 2 157
      109016934342 4510003902699 4619020837041
      endpointMark0At106 totalAt108 (by decide)
  have totalAt104 : markedEndpointPart 0 104 161 = 4730845694353 :=
    certifiedMarkedConcat 0 104 2 159
      111824857312 4619020837041 4730845694353
      endpointMark0At104 totalAt106 (by decide)
  have totalAt102 : markedEndpointPart 0 102 163 = 4845603851755 :=
    certifiedMarkedConcat 0 102 2 161
      114758157402 4730845694353 4845603851755
      endpointMark0At102 totalAt104 (by decide)
  have totalAt100 : markedEndpointPart 0 100 165 = 4963482236871 :=
    certifiedMarkedConcat 0 100 2 163
      117878385116 4845603851755 4963482236871
      endpointMark0At100 totalAt102 (by decide)
  have totalAt98 : markedEndpointPart 0 98 167 = 5084586590592 :=
    certifiedMarkedConcat 0 98 2 165
      121104353721 4963482236871 5084586590592
      endpointMark0At98 totalAt100 (by decide)
  have totalAt96 : markedEndpointPart 0 96 169 = 5209126548277 :=
    certifiedMarkedConcat 0 96 2 167
      124539957685 5084586590592 5209126548277
      endpointMark0At96 totalAt98 (by decide)
  have totalAt94 : markedEndpointPart 0 94 171 = 5337216784912 :=
    certifiedMarkedConcat 0 94 2 169
      128090236635 5209126548277 5337216784912
      endpointMark0At94 totalAt96 (by decide)
  have totalAt92 : markedEndpointPart 0 92 173 = 5469069847302 :=
    certifiedMarkedConcat 0 92 2 171
      131853062390 5337216784912 5469069847302
      endpointMark0At92 totalAt94 (by decide)
  have totalAt90 : markedEndpointPart 0 90 175 = 5604874025491 :=
    certifiedMarkedConcat 0 90 2 173
      135804178189 5469069847302 5604874025491
      endpointMark0At90 totalAt92 (by decide)
  have totalAt88 : markedEndpointPart 0 88 177 = 5744844009489 :=
    certifiedMarkedConcat 0 88 2 175
      139969983998 5604874025491 5744844009489
      endpointMark0At88 totalAt90 (by decide)
  have totalAt86 : markedEndpointPart 0 86 179 = 5889224899640 :=
    certifiedMarkedConcat 0 86 2 177
      144380890151 5744844009489 5889224899640
      endpointMark0At86 totalAt88 (by decide)
  have totalAt84 : markedEndpointPart 0 84 181 = 6038300246544 :=
    certifiedMarkedConcat 0 84 2 179
      149075346904 5889224899640 6038300246544
      endpointMark0At84 totalAt86 (by decide)
  have totalAt82 : markedEndpointPart 0 82 183 = 6192319623314 :=
    certifiedMarkedConcat 0 82 2 181
      154019376770 6038300246544 6192319623314
      endpointMark0At82 totalAt84 (by decide)
  have totalAt80 : markedEndpointPart 0 80 185 = 6351549427185 :=
    certifiedMarkedConcat 0 80 2 183
      159229803871 6192319623314 6351549427185
      endpointMark0At80 totalAt82 (by decide)
  have totalAt78 : markedEndpointPart 0 78 187 = 6516263786749 :=
    certifiedMarkedConcat 0 78 2 185
      164714359564 6351549427185 6516263786749
      endpointMark0At78 totalAt80 (by decide)
  have totalAt76 : markedEndpointPart 0 76 189 = 6686752726250 :=
    certifiedMarkedConcat 0 76 2 187
      170488939501 6516263786749 6686752726250
      endpointMark0At76 totalAt78 (by decide)
  have totalAt74 : markedEndpointPart 0 74 191 = 6863327357278 :=
    certifiedMarkedConcat 0 74 2 189
      176574631028 6686752726250 6863327357278
      endpointMark0At74 totalAt76 (by decide)
  have totalAt72 : markedEndpointPart 0 72 193 = 7046323575363 :=
    certifiedMarkedConcat 0 72 2 191
      182996218085 6863327357278 7046323575363
      endpointMark0At72 totalAt74 (by decide)
  have totalAt70 : markedEndpointPart 0 70 195 = 7236105363895 :=
    certifiedMarkedConcat 0 70 2 193
      189781788532 7046323575363 7236105363895
      endpointMark0At70 totalAt72 (by decide)
  have totalAt68 : markedEndpointPart 0 68 197 = 7433068244508 :=
    certifiedMarkedConcat 0 68 2 195
      196962880613 7236105363895 7433068244508
      endpointMark0At68 totalAt70 (by decide)
  have totalAt66 : markedEndpointPart 0 66 199 = 7637643108949 :=
    certifiedMarkedConcat 0 66 2 197
      204574864441 7433068244508 7637643108949
      endpointMark0At66 totalAt68 (by decide)
  have totalAt64 : markedEndpointPart 0 64 201 = 7850300605664 :=
    certifiedMarkedConcat 0 64 2 199
      212657496715 7637643108949 7850300605664
      endpointMark0At64 totalAt66 (by decide)
  have totalAt62 : markedEndpointPart 0 62 203 = 8071539122259 :=
    certifiedMarkedConcat 0 62 2 201
      221238516595 7850300605664 8071539122259
      endpointMark0At62 totalAt64 (by decide)
  have totalAt60 : markedEndpointPart 0 60 205 = 8272648868639 :=
    certifiedMarkedConcat 0 60 2 203
      201109746380 8071539122259 8272648868639
      endpointMark0At60 totalAt62 (by decide)
  exact (markedEndpoint_whole 0).symm.trans totalAt60

private theorem endpointPairTotal0 : analyticPairWord 0 ⟨0, by decide⟩=109960873664 := by
  have totalAt360 : pairEndpointPart 0 ⟨0, by decide⟩ 360 1 = 3961067 :=
    endpointPair0At360
  have totalAt342 : pairEndpointPart 0 ⟨0, by decide⟩ 342 19 = 2082490459 :=
    (pairEndpoint_split 0 ⟨0, by decide⟩ 342 18 1).trans
      ((congrArg₂ (fun x y : ℤ => x+y) endpointPair0At342 totalAt360).trans (by decide))
  have totalAt324 : pairEndpointPart 0 ⟨0, by decide⟩ 324 37 = 8092978059 :=
    (pairEndpoint_split 0 ⟨0, by decide⟩ 324 18 19).trans
      ((congrArg₂ (fun x y : ℤ => x+y) endpointPair0At324 totalAt342).trans (by decide))
  have totalAt306 : pairEndpointPart 0 ⟨0, by decide⟩ 306 55 = 13377713064 :=
    (pairEndpoint_split 0 ⟨0, by decide⟩ 306 18 37).trans
      ((congrArg₂ (fun x y : ℤ => x+y) endpointPair0At306 totalAt324).trans (by decide))
  have totalAt288 : pairEndpointPart 0 ⟨0, by decide⟩ 288 73 = 16687499761 :=
    (pairEndpoint_split 0 ⟨0, by decide⟩ 288 18 55).trans
      ((congrArg₂ (fun x y : ℤ => x+y) endpointPair0At288 totalAt306).trans (by decide))
  have totalAt270 : pairEndpointPart 0 ⟨0, by decide⟩ 270 91 = 23918543006 :=
    (pairEndpoint_split 0 ⟨0, by decide⟩ 270 18 73).trans
      ((congrArg₂ (fun x y : ℤ => x+y) endpointPair0At270 totalAt288).trans (by decide))
  have totalAt252 : pairEndpointPart 0 ⟨0, by decide⟩ 252 109 = 29116308346 :=
    (pairEndpoint_split 0 ⟨0, by decide⟩ 252 18 91).trans
      ((congrArg₂ (fun x y : ℤ => x+y) endpointPair0At252 totalAt270).trans (by decide))
  have totalAt234 : pairEndpointPart 0 ⟨0, by decide⟩ 234 127 = 33065525079 :=
    (pairEndpoint_split 0 ⟨0, by decide⟩ 234 18 109).trans
      ((congrArg₂ (fun x y : ℤ => x+y) endpointPair0At234 totalAt252).trans (by decide))
  have totalAt216 : pairEndpointPart 0 ⟨0, by decide⟩ 216 145 = 41018515652 :=
    (pairEndpoint_split 0 ⟨0, by decide⟩ 216 18 127).trans
      ((congrArg₂ (fun x y : ℤ => x+y) endpointPair0At216 totalAt234).trans (by decide))
  have totalAt198 : pairEndpointPart 0 ⟨0, by decide⟩ 198 163 = 47156386589 :=
    (pairEndpoint_split 0 ⟨0, by decide⟩ 198 18 145).trans
      ((congrArg₂ (fun x y : ℤ => x+y) endpointPair0At198 totalAt216).trans (by decide))
  have totalAt180 : pairEndpointPart 0 ⟨0, by decide⟩ 180 181 = 50756929349 :=
    (pairEndpoint_split 0 ⟨0, by decide⟩ 180 18 163).trans
      ((congrArg₂ (fun x y : ℤ => x+y) endpointPair0At180 totalAt198).trans (by decide))
  have totalAt162 : pairEndpointPart 0 ⟨0, by decide⟩ 162 199 = 58650649919 :=
    (pairEndpoint_split 0 ⟨0, by decide⟩ 162 18 181).trans
      ((congrArg₂ (fun x y : ℤ => x+y) endpointPair0At162 totalAt180).trans (by decide))
  have totalAt144 : pairEndpointPart 0 ⟨0, by decide⟩ 144 217 = 67977971313 :=
    (pairEndpoint_split 0 ⟨0, by decide⟩ 144 18 199).trans
      ((congrArg₂ (fun x y : ℤ => x+y) endpointPair0At144 totalAt162).trans (by decide))
  have totalAt126 : pairEndpointPart 0 ⟨0, by decide⟩ 126 235 = 70597999686 :=
    (pairEndpoint_split 0 ⟨0, by decide⟩ 126 18 217).trans
      ((congrArg₂ (fun x y : ℤ => x+y) endpointPair0At126 totalAt144).trans (by decide))
  have totalAt108 : pairEndpointPart 0 ⟨0, by decide⟩ 108 253 = 77626466633 :=
    (pairEndpoint_split 0 ⟨0, by decide⟩ 108 18 235).trans
      ((congrArg₂ (fun x y : ℤ => x+y) endpointPair0At108 totalAt126).trans (by decide))
  have totalAt90 : pairEndpointPart 0 ⟨0, by decide⟩ 90 271 = 82530116916 :=
    (pairEndpoint_split 0 ⟨0, by decide⟩ 90 18 253).trans
      ((congrArg₂ (fun x y : ℤ => x+y) endpointPair0At90 totalAt108).trans (by decide))
  have totalAt72 : pairEndpointPart 0 ⟨0, by decide⟩ 72 289 = 86683425956 :=
    (pairEndpoint_split 0 ⟨0, by decide⟩ 72 18 271).trans
      ((congrArg₂ (fun x y : ℤ => x+y) endpointPair0At72 totalAt90).trans (by decide))
  have totalAt54 : pairEndpointPart 0 ⟨0, by decide⟩ 54 307 = 95407898809 :=
    (pairEndpoint_split 0 ⟨0, by decide⟩ 54 18 289).trans
      ((congrArg₂ (fun x y : ℤ => x+y) endpointPair0At54 totalAt72).trans (by decide))
  have totalAt36 : pairEndpointPart 0 ⟨0, by decide⟩ 36 325 = 98210362297 :=
    (pairEndpoint_split 0 ⟨0, by decide⟩ 36 18 307).trans
      ((congrArg₂ (fun x y : ℤ => x+y) endpointPair0At36 totalAt54).trans (by decide))
  have totalAt18 : pairEndpointPart 0 ⟨0, by decide⟩ 18 343 = 102324670481 :=
    (pairEndpoint_split 0 ⟨0, by decide⟩ 18 18 325).trans
      ((congrArg₂ (fun x y : ℤ => x+y) endpointPair0At18 totalAt36).trans (by decide))
  have totalAt0 : pairEndpointPart 0 ⟨0, by decide⟩ 0 361 = 109960873664 :=
    (pairEndpoint_split 0 ⟨0, by decide⟩ 0 18 343).trans
      ((congrArg₂ (fun x y : ℤ => x+y) endpointPair0At0 totalAt18).trans (by decide))
  exact (pairEndpoint_whole 0 ⟨0, by decide⟩).symm.trans totalAt0

private theorem checkedCost0 : signedEndpointCost 0 ⟨0, by decide⟩=9387091194221250 := by
  change (1150:ℤ)*((analyticMarkedFor packedPower 0:ℤ)-analyticPairWord 0 ⟨0, by decide⟩)=9387091194221250
  exact (congrArg₂ (fun mark : ℕ => fun refund : ℤ => (1150:ℤ)*((mark:ℤ)-refund))
    endpointMarkTotal0 endpointPairTotal0).trans (by decide)

private theorem endpointMarkTotal4 : analyticMarkedFor packedPower 4=8266416157999 := by
  have totalAt264 : markedEndpointPart 4 264 1 = 15167969507 :=
    endpointMark4At264
  have totalAt260 : markedEndpointPart 4 260 5 = 75753913877 :=
    certifiedMarkedConcat 4 260 4 1
      60585944370 15167969507 75753913877
      endpointMark4At260 totalAt264 (by decide)
  have totalAt256 : markedEndpointPart 4 256 9 = 136353557156 :=
    certifiedMarkedConcat 4 256 4 5
      60599643279 75753913877 136353557156
      endpointMark4At256 totalAt260 (by decide)
  have totalAt252 : markedEndpointPart 4 252 13 = 197030486282 :=
    certifiedMarkedConcat 4 252 4 9
      60676929126 136353557156 197030486282
      endpointMark4At252 totalAt256 (by decide)
  have totalAt250 : markedEndpointPart 4 250 15 = 227448295209 :=
    certifiedMarkedConcat 4 250 2 13
      30417808927 197030486282 227448295209
      endpointMark4At250 totalAt252 (by decide)
  have totalAt248 : markedEndpointPart 4 248 17 = 257949493414 :=
    certifiedMarkedConcat 4 248 2 15
      30501198205 227448295209 257949493414
      endpointMark4At248 totalAt250 (by decide)
  have totalAt246 : markedEndpointPart 4 246 19 = 288559816552 :=
    certifiedMarkedConcat 4 246 2 17
      30610323138 257949493414 288559816552
      endpointMark4At246 totalAt248 (by decide)
  have totalAt244 : markedEndpointPart 4 244 21 = 319260737930 :=
    certifiedMarkedConcat 4 244 2 19
      30700921378 288559816552 319260737930
      endpointMark4At244 totalAt246 (by decide)
  have totalAt242 : markedEndpointPart 4 242 23 = 350072958408 :=
    certifiedMarkedConcat 4 242 2 21
      30812220478 319260737930 350072958408
      endpointMark4At242 totalAt244 (by decide)
  have totalAt240 : markedEndpointPart 4 240 25 = 381011020511 :=
    certifiedMarkedConcat 4 240 2 23
      30938062103 350072958408 381011020511
      endpointMark4At240 totalAt242 (by decide)
  have totalAt238 : markedEndpointPart 4 238 27 = 412085874529 :=
    certifiedMarkedConcat 4 238 2 25
      31074854018 381011020511 412085874529
      endpointMark4At238 totalAt240 (by decide)
  have totalAt236 : markedEndpointPart 4 236 29 = 443350687470 :=
    certifiedMarkedConcat 4 236 2 27
      31264812941 412085874529 443350687470
      endpointMark4At236 totalAt238 (by decide)
  have totalAt234 : markedEndpointPart 4 234 31 = 474911742302 :=
    certifiedMarkedConcat 4 234 2 29
      31561054832 443350687470 474911742302
      endpointMark4At234 totalAt236 (by decide)
  have totalAt232 : markedEndpointPart 4 232 33 = 507050144225 :=
    certifiedMarkedConcat 4 232 2 31
      32138401923 474911742302 507050144225
      endpointMark4At232 totalAt234 (by decide)
  have totalAt230 : markedEndpointPart 4 230 35 = 540000357565 :=
    certifiedMarkedConcat 4 230 2 33
      32950213340 507050144225 540000357565
      endpointMark4At230 totalAt232 (by decide)
  have totalAt228 : markedEndpointPart 4 228 37 = 573953951550 :=
    certifiedMarkedConcat 4 228 2 35
      33953593985 540000357565 573953951550
      endpointMark4At228 totalAt230 (by decide)
  have totalAt226 : markedEndpointPart 4 226 39 = 608972248715 :=
    certifiedMarkedConcat 4 226 2 37
      35018297165 573953951550 608972248715
      endpointMark4At226 totalAt228 (by decide)
  have totalAt224 : markedEndpointPart 4 224 41 = 645026749357 :=
    certifiedMarkedConcat 4 224 2 39
      36054500642 608972248715 645026749357
      endpointMark4At224 totalAt226 (by decide)
  have totalAt222 : markedEndpointPart 4 222 43 = 682081586167 :=
    certifiedMarkedConcat 4 222 2 41
      37054836810 645026749357 682081586167
      endpointMark4At222 totalAt224 (by decide)
  have totalAt220 : markedEndpointPart 4 220 45 = 720127029322 :=
    certifiedMarkedConcat 4 220 2 43
      38045443155 682081586167 720127029322
      endpointMark4At220 totalAt222 (by decide)
  have totalAt218 : markedEndpointPart 4 218 47 = 759111568219 :=
    certifiedMarkedConcat 4 218 2 45
      38984538897 720127029322 759111568219
      endpointMark4At218 totalAt220 (by decide)
  have totalAt216 : markedEndpointPart 4 216 49 = 799041655178 :=
    certifiedMarkedConcat 4 216 2 47
      39930086959 759111568219 799041655178
      endpointMark4At216 totalAt218 (by decide)
  have totalAt214 : markedEndpointPart 4 214 51 = 839878912217 :=
    certifiedMarkedConcat 4 214 2 49
      40837257039 799041655178 839878912217
      endpointMark4At214 totalAt216 (by decide)
  have totalAt212 : markedEndpointPart 4 212 53 = 881665261998 :=
    certifiedMarkedConcat 4 212 2 51
      41786349781 839878912217 881665261998
      endpointMark4At212 totalAt214 (by decide)
  have totalAt210 : markedEndpointPart 4 210 55 = 924393262079 :=
    certifiedMarkedConcat 4 210 2 53
      42728000081 881665261998 924393262079
      endpointMark4At210 totalAt212 (by decide)
  have totalAt208 : markedEndpointPart 4 208 57 = 968049398419 :=
    certifiedMarkedConcat 4 208 2 55
      43656136340 924393262079 968049398419
      endpointMark4At208 totalAt210 (by decide)
  have totalAt206 : markedEndpointPart 4 206 59 = 1012551144322 :=
    certifiedMarkedConcat 4 206 2 57
      44501745903 968049398419 1012551144322
      endpointMark4At206 totalAt208 (by decide)
  have totalAt204 : markedEndpointPart 4 204 61 = 1057969650835 :=
    certifiedMarkedConcat 4 204 2 59
      45418506513 1012551144322 1057969650835
      endpointMark4At204 totalAt206 (by decide)
  have totalAt202 : markedEndpointPart 4 202 63 = 1104328316398 :=
    certifiedMarkedConcat 4 202 2 61
      46358665563 1057969650835 1104328316398
      endpointMark4At202 totalAt204 (by decide)
  have totalAt200 : markedEndpointPart 4 200 65 = 1151601885179 :=
    certifiedMarkedConcat 4 200 2 63
      47273568781 1104328316398 1151601885179
      endpointMark4At200 totalAt202 (by decide)
  have totalAt198 : markedEndpointPart 4 198 67 = 1199830437352 :=
    certifiedMarkedConcat 4 198 2 65
      48228552173 1151601885179 1199830437352
      endpointMark4At198 totalAt200 (by decide)
  have totalAt196 : markedEndpointPart 4 196 69 = 1248989992525 :=
    certifiedMarkedConcat 4 196 2 67
      49159555173 1199830437352 1248989992525
      endpointMark4At196 totalAt198 (by decide)
  have totalAt194 : markedEndpointPart 4 194 71 = 1299102316767 :=
    certifiedMarkedConcat 4 194 2 69
      50112324242 1248989992525 1299102316767
      endpointMark4At194 totalAt196 (by decide)
  have totalAt192 : markedEndpointPart 4 192 73 = 1350184684469 :=
    certifiedMarkedConcat 4 192 2 71
      51082367702 1299102316767 1350184684469
      endpointMark4At192 totalAt194 (by decide)
  have totalAt190 : markedEndpointPart 4 190 75 = 1402221517262 :=
    certifiedMarkedConcat 4 190 2 73
      52036832793 1350184684469 1402221517262
      endpointMark4At190 totalAt192 (by decide)
  have totalAt188 : markedEndpointPart 4 188 77 = 1455256853941 :=
    certifiedMarkedConcat 4 188 2 75
      53035336679 1402221517262 1455256853941
      endpointMark4At188 totalAt190 (by decide)
  have totalAt186 : markedEndpointPart 4 186 79 = 1509263379149 :=
    certifiedMarkedConcat 4 186 2 77
      54006525208 1455256853941 1509263379149
      endpointMark4At186 totalAt188 (by decide)
  have totalAt184 : markedEndpointPart 4 184 81 = 1564280774249 :=
    certifiedMarkedConcat 4 184 2 79
      55017395100 1509263379149 1564280774249
      endpointMark4At184 totalAt186 (by decide)
  have totalAt182 : markedEndpointPart 4 182 83 = 1620308365949 :=
    certifiedMarkedConcat 4 182 2 81
      56027591700 1564280774249 1620308365949
      endpointMark4At182 totalAt184 (by decide)
  have totalAt180 : markedEndpointPart 4 180 85 = 1677353927918 :=
    certifiedMarkedConcat 4 180 2 83
      57045561969 1620308365949 1677353927918
      endpointMark4At180 totalAt182 (by decide)
  have totalAt178 : markedEndpointPart 4 178 87 = 1735450906033 :=
    certifiedMarkedConcat 4 178 2 85
      58096978115 1677353927918 1735450906033
      endpointMark4At178 totalAt180 (by decide)
  have totalAt176 : markedEndpointPart 4 176 89 = 1794585146156 :=
    certifiedMarkedConcat 4 176 2 87
      59134240123 1735450906033 1794585146156
      endpointMark4At176 totalAt178 (by decide)
  have totalAt174 : markedEndpointPart 4 174 91 = 1854800394453 :=
    certifiedMarkedConcat 4 174 2 89
      60215248297 1794585146156 1854800394453
      endpointMark4At174 totalAt176 (by decide)
  have totalAt172 : markedEndpointPart 4 172 93 = 1916090668734 :=
    certifiedMarkedConcat 4 172 2 91
      61290274281 1854800394453 1916090668734
      endpointMark4At172 totalAt174 (by decide)
  have totalAt170 : markedEndpointPart 4 170 95 = 1978476058106 :=
    certifiedMarkedConcat 4 170 2 93
      62385389372 1916090668734 1978476058106
      endpointMark4At170 totalAt172 (by decide)
  have totalAt168 : markedEndpointPart 4 168 97 = 2041993515972 :=
    certifiedMarkedConcat 4 168 2 95
      63517457866 1978476058106 2041993515972
      endpointMark4At168 totalAt170 (by decide)
  have totalAt166 : markedEndpointPart 4 166 99 = 2106626773461 :=
    certifiedMarkedConcat 4 166 2 97
      64633257489 2041993515972 2106626773461
      endpointMark4At166 totalAt168 (by decide)
  have totalAt164 : markedEndpointPart 4 164 101 = 2172432621639 :=
    certifiedMarkedConcat 4 164 2 99
      65805848178 2106626773461 2172432621639
      endpointMark4At164 totalAt166 (by decide)
  have totalAt162 : markedEndpointPart 4 162 103 = 2239399363653 :=
    certifiedMarkedConcat 4 162 2 101
      66966742014 2172432621639 2239399363653
      endpointMark4At162 totalAt164 (by decide)
  have totalAt160 : markedEndpointPart 4 160 105 = 2307560771996 :=
    certifiedMarkedConcat 4 160 2 103
      68161408343 2239399363653 2307560771996
      endpointMark4At160 totalAt162 (by decide)
  have totalAt158 : markedEndpointPart 4 158 107 = 2376954244385 :=
    certifiedMarkedConcat 4 158 2 105
      69393472389 2307560771996 2376954244385
      endpointMark4At158 totalAt160 (by decide)
  have totalAt156 : markedEndpointPart 4 156 109 = 2447513726643 :=
    certifiedMarkedConcat 4 156 2 107
      70559482258 2376954244385 2447513726643
      endpointMark4At156 totalAt158 (by decide)
  have totalAt154 : markedEndpointPart 4 154 111 = 2519099747333 :=
    certifiedMarkedConcat 4 154 2 109
      71586020690 2447513726643 2519099747333
      endpointMark4At154 totalAt156 (by decide)
  have totalAt152 : markedEndpointPart 4 152 113 = 2591600824866 :=
    certifiedMarkedConcat 4 152 2 111
      72501077533 2519099747333 2591600824866
      endpointMark4At152 totalAt154 (by decide)
  have totalAt150 : markedEndpointPart 4 150 115 = 2665030830511 :=
    certifiedMarkedConcat 4 150 2 113
      73430005645 2591600824866 2665030830511
      endpointMark4At150 totalAt152 (by decide)
  have totalAt148 : markedEndpointPart 4 148 117 = 2739381585915 :=
    certifiedMarkedConcat 4 148 2 115
      74350755404 2665030830511 2739381585915
      endpointMark4At148 totalAt150 (by decide)
  have totalAt146 : markedEndpointPart 4 146 119 = 2814704102122 :=
    certifiedMarkedConcat 4 146 2 117
      75322516207 2739381585915 2814704102122
      endpointMark4At146 totalAt148 (by decide)
  have totalAt144 : markedEndpointPart 4 144 121 = 2890995716728 :=
    certifiedMarkedConcat 4 144 2 119
      76291614606 2814704102122 2890995716728
      endpointMark4At144 totalAt146 (by decide)
  have totalAt142 : markedEndpointPart 4 142 123 = 2968314490443 :=
    certifiedMarkedConcat 4 142 2 121
      77318773715 2890995716728 2968314490443
      endpointMark4At142 totalAt144 (by decide)
  have totalAt140 : markedEndpointPart 4 140 125 = 3046665394388 :=
    certifiedMarkedConcat 4 140 2 123
      78350903945 2968314490443 3046665394388
      endpointMark4At140 totalAt142 (by decide)
  have totalAt138 : markedEndpointPart 4 138 127 = 3126101697579 :=
    certifiedMarkedConcat 4 138 2 125
      79436303191 3046665394388 3126101697579
      endpointMark4At138 totalAt140 (by decide)
  have totalAt136 : markedEndpointPart 4 136 129 = 3206630900133 :=
    certifiedMarkedConcat 4 136 2 127
      80529202554 3126101697579 3206630900133
      endpointMark4At136 totalAt138 (by decide)
  have totalAt134 : markedEndpointPart 4 134 131 = 3288345415773 :=
    certifiedMarkedConcat 4 134 2 129
      81714515640 3206630900133 3288345415773
      endpointMark4At134 totalAt136 (by decide)
  have totalAt132 : markedEndpointPart 4 132 133 = 3371318001745 :=
    certifiedMarkedConcat 4 132 2 131
      82972585972 3288345415773 3371318001745
      endpointMark4At132 totalAt134 (by decide)
  have totalAt130 : markedEndpointPart 4 130 135 = 3455668917809 :=
    certifiedMarkedConcat 4 130 2 133
      84350916064 3371318001745 3455668917809
      endpointMark4At130 totalAt132 (by decide)
  have totalAt128 : markedEndpointPart 4 128 137 = 3541486107433 :=
    certifiedMarkedConcat 4 128 2 135
      85817189624 3455668917809 3541486107433
      endpointMark4At128 totalAt130 (by decide)
  have totalAt126 : markedEndpointPart 4 126 139 = 3628871282155 :=
    certifiedMarkedConcat 4 126 2 137
      87385174722 3541486107433 3628871282155
      endpointMark4At126 totalAt128 (by decide)
  have totalAt124 : markedEndpointPart 4 124 141 = 3717935889077 :=
    certifiedMarkedConcat 4 124 2 139
      89064606922 3628871282155 3717935889077
      endpointMark4At124 totalAt126 (by decide)
  have totalAt122 : markedEndpointPart 4 122 143 = 3808763087177 :=
    certifiedMarkedConcat 4 122 2 141
      90827198100 3717935889077 3808763087177
      endpointMark4At122 totalAt124 (by decide)
  have totalAt120 : markedEndpointPart 4 120 145 = 3901476664006 :=
    certifiedMarkedConcat 4 120 2 143
      92713576829 3808763087177 3901476664006
      endpointMark4At120 totalAt122 (by decide)
  have totalAt118 : markedEndpointPart 4 118 147 = 3996164671830 :=
    certifiedMarkedConcat 4 118 2 145
      94688007824 3901476664006 3996164671830
      endpointMark4At118 totalAt120 (by decide)
  have totalAt116 : markedEndpointPart 4 116 149 = 4092951187141 :=
    certifiedMarkedConcat 4 116 2 147
      96786515311 3996164671830 4092951187141
      endpointMark4At116 totalAt118 (by decide)
  have totalAt114 : markedEndpointPart 4 114 151 = 4191936299982 :=
    certifiedMarkedConcat 4 114 2 149
      98985112841 4092951187141 4191936299982
      endpointMark4At114 totalAt116 (by decide)
  have totalAt112 : markedEndpointPart 4 112 153 = 4293239300363 :=
    certifiedMarkedConcat 4 112 2 151
      101303000381 4191936299982 4293239300363
      endpointMark4At112 totalAt114 (by decide)
  have totalAt110 : markedEndpointPart 4 110 155 = 4396983839358 :=
    certifiedMarkedConcat 4 110 2 153
      103744538995 4293239300363 4396983839358
      endpointMark4At110 totalAt112 (by decide)
  have totalAt108 : markedEndpointPart 4 108 157 = 4503279917189 :=
    certifiedMarkedConcat 4 108 2 155
      106296077831 4396983839358 4503279917189
      endpointMark4At108 totalAt110 (by decide)
  have totalAt106 : markedEndpointPart 4 106 159 = 4612268436409 :=
    certifiedMarkedConcat 4 106 2 157
      108988519220 4503279917189 4612268436409
      endpointMark4At106 totalAt108 (by decide)
  have totalAt104 : markedEndpointPart 4 104 161 = 4724069502683 :=
    certifiedMarkedConcat 4 104 2 159
      111801066274 4612268436409 4724069502683
      endpointMark4At104 totalAt106 (by decide)
  have totalAt102 : markedEndpointPart 4 102 163 = 4838833027535 :=
    certifiedMarkedConcat 4 102 2 161
      114763524852 4724069502683 4838833027535
      endpointMark4At102 totalAt104 (by decide)
  have totalAt100 : markedEndpointPart 4 100 165 = 4956693333038 :=
    certifiedMarkedConcat 4 100 2 163
      117860305503 4838833027535 4956693333038
      endpointMark4At100 totalAt102 (by decide)
  have totalAt98 : markedEndpointPart 4 98 167 = 5077807268285 :=
    certifiedMarkedConcat 4 98 2 165
      121113935247 4956693333038 5077807268285
      endpointMark4At98 totalAt100 (by decide)
  have totalAt96 : markedEndpointPart 4 96 169 = 5202334244788 :=
    certifiedMarkedConcat 4 96 2 167
      124526976503 5077807268285 5202334244788
      endpointMark4At96 totalAt98 (by decide)
  have totalAt94 : markedEndpointPart 4 94 171 = 5330437780358 :=
    certifiedMarkedConcat 4 94 2 169
      128103535570 5202334244788 5330437780358
      endpointMark4At94 totalAt96 (by decide)
  have totalAt92 : markedEndpointPart 4 92 173 = 5462303539255 :=
    certifiedMarkedConcat 4 92 2 171
      131865758897 5330437780358 5462303539255
      endpointMark4At92 totalAt94 (by decide)
  have totalAt90 : markedEndpointPart 4 90 175 = 5598118597583 :=
    certifiedMarkedConcat 4 90 2 173
      135815058328 5462303539255 5598118597583
      endpointMark4At90 totalAt92 (by decide)
  have totalAt88 : markedEndpointPart 4 88 177 = 5738107952584 :=
    certifiedMarkedConcat 4 88 2 175
      139989355001 5598118597583 5738107952584
      endpointMark4At88 totalAt90 (by decide)
  have totalAt86 : markedEndpointPart 4 86 179 = 5882519372291 :=
    certifiedMarkedConcat 4 86 2 177
      144411419707 5738107952584 5882519372291
      endpointMark4At86 totalAt88 (by decide)
  have totalAt84 : markedEndpointPart 4 84 181 = 6031618997992 :=
    certifiedMarkedConcat 4 84 2 179
      149099625701 5882519372291 6031618997992
      endpointMark4At84 totalAt86 (by decide)
  have totalAt82 : markedEndpointPart 4 82 183 = 6185669554467 :=
    certifiedMarkedConcat 4 82 2 181
      154050556475 6031618997992 6185669554467
      endpointMark4At82 totalAt84 (by decide)
  have totalAt80 : markedEndpointPart 4 80 185 = 6344932984097 :=
    certifiedMarkedConcat 4 80 2 183
      159263429630 6185669554467 6344932984097
      endpointMark4At80 totalAt82 (by decide)
  have totalAt78 : markedEndpointPart 4 78 187 = 6509681606459 :=
    certifiedMarkedConcat 4 78 2 185
      164748622362 6344932984097 6509681606459
      endpointMark4At78 totalAt80 (by decide)
  have totalAt76 : markedEndpointPart 4 76 189 = 6680204755971 :=
    certifiedMarkedConcat 4 76 2 187
      170523149512 6509681606459 6680204755971
      endpointMark4At76 totalAt78 (by decide)
  have totalAt74 : markedEndpointPart 4 74 191 = 6856813280892 :=
    certifiedMarkedConcat 4 74 2 189
      176608524921 6680204755971 6856813280892
      endpointMark4At74 totalAt76 (by decide)
  have totalAt72 : markedEndpointPart 4 72 193 = 7039842970988 :=
    certifiedMarkedConcat 4 72 2 191
      183029690096 6856813280892 7039842970988
      endpointMark4At72 totalAt74 (by decide)
  have totalAt70 : markedEndpointPart 4 70 195 = 7229657758478 :=
    certifiedMarkedConcat 4 70 2 193
      189814787490 7039842970988 7229657758478
      endpointMark4At70 totalAt72 (by decide)
  have totalAt68 : markedEndpointPart 4 68 197 = 7426653131441 :=
    certifiedMarkedConcat 4 68 2 195
      196995372963 7229657758478 7426653131441
      endpointMark4At68 totalAt70 (by decide)
  have totalAt66 : markedEndpointPart 4 66 199 = 7631259956563 :=
    certifiedMarkedConcat 4 66 2 197
      204606825122 7426653131441 7631259956563
      endpointMark4At66 totalAt68 (by decide)
  have totalAt64 : markedEndpointPart 4 64 201 = 7843948855479 :=
    certifiedMarkedConcat 4 64 2 199
      212688898916 7631259956563 7843948855479
      endpointMark4At64 totalAt66 (by decide)
  have totalAt62 : markedEndpointPart 4 62 203 = 8065240266955 :=
    certifiedMarkedConcat 4 62 2 201
      221291411476 7843948855479 8065240266955
      endpointMark4At62 totalAt64 (by decide)
  have totalAt60 : markedEndpointPart 4 60 205 = 8266416157999 :=
    certifiedMarkedConcat 4 60 2 203
      201175891044 8065240266955 8266416157999
      endpointMark4At60 totalAt62 (by decide)
  exact (markedEndpoint_whole 4).symm.trans totalAt60

private theorem endpointPairTotal4 : analyticPairWord 0 ⟨2, by decide⟩=111333099093 := by
  have totalAt360 : pairEndpointPart 0 ⟨2, by decide⟩ 360 1 = 9074473 :=
    endpointPair4At360
  have totalAt342 : pairEndpointPart 0 ⟨2, by decide⟩ 342 19 = 2176621971 :=
    (pairEndpoint_split 0 ⟨2, by decide⟩ 342 18 1).trans
      ((congrArg₂ (fun x y : ℤ => x+y) endpointPair4At342 totalAt360).trans (by decide))
  have totalAt324 : pairEndpointPart 0 ⟨2, by decide⟩ 324 37 = 8233522168 :=
    (pairEndpoint_split 0 ⟨2, by decide⟩ 324 18 19).trans
      ((congrArg₂ (fun x y : ℤ => x+y) endpointPair4At324 totalAt342).trans (by decide))
  have totalAt306 : pairEndpointPart 0 ⟨2, by decide⟩ 306 55 = 13565410767 :=
    (pairEndpoint_split 0 ⟨2, by decide⟩ 306 18 37).trans
      ((congrArg₂ (fun x y : ℤ => x+y) endpointPair4At306 totalAt324).trans (by decide))
  have totalAt288 : pairEndpointPart 0 ⟨2, by decide⟩ 288 73 = 16992237709 :=
    (pairEndpoint_split 0 ⟨2, by decide⟩ 288 18 55).trans
      ((congrArg₂ (fun x y : ℤ => x+y) endpointPair4At288 totalAt306).trans (by decide))
  have totalAt270 : pairEndpointPart 0 ⟨2, by decide⟩ 270 91 = 24254695009 :=
    (pairEndpoint_split 0 ⟨2, by decide⟩ 270 18 73).trans
      ((congrArg₂ (fun x y : ℤ => x+y) endpointPair4At270 totalAt288).trans (by decide))
  have totalAt252 : pairEndpointPart 0 ⟨2, by decide⟩ 252 109 = 29502473850 :=
    (pairEndpoint_split 0 ⟨2, by decide⟩ 252 18 91).trans
      ((congrArg₂ (fun x y : ℤ => x+y) endpointPair4At252 totalAt270).trans (by decide))
  have totalAt234 : pairEndpointPart 0 ⟨2, by decide⟩ 234 127 = 33542685654 :=
    (pairEndpoint_split 0 ⟨2, by decide⟩ 234 18 109).trans
      ((congrArg₂ (fun x y : ℤ => x+y) endpointPair4At234 totalAt252).trans (by decide))
  have totalAt216 : pairEndpointPart 0 ⟨2, by decide⟩ 216 145 = 41525481606 :=
    (pairEndpoint_split 0 ⟨2, by decide⟩ 216 18 127).trans
      ((congrArg₂ (fun x y : ℤ => x+y) endpointPair4At216 totalAt234).trans (by decide))
  have totalAt198 : pairEndpointPart 0 ⟨2, by decide⟩ 198 163 = 47724405965 :=
    (pairEndpoint_split 0 ⟨2, by decide⟩ 198 18 145).trans
      ((congrArg₂ (fun x y : ℤ => x+y) endpointPair4At198 totalAt216).trans (by decide))
  have totalAt180 : pairEndpointPart 0 ⟨2, by decide⟩ 180 181 = 51441776768 :=
    (pairEndpoint_split 0 ⟨2, by decide⟩ 180 18 163).trans
      ((congrArg₂ (fun x y : ℤ => x+y) endpointPair4At180 totalAt198).trans (by decide))
  have totalAt162 : pairEndpointPart 0 ⟨2, by decide⟩ 162 199 = 59385293231 :=
    (pairEndpoint_split 0 ⟨2, by decide⟩ 162 18 181).trans
      ((congrArg₂ (fun x y : ℤ => x+y) endpointPair4At162 totalAt180).trans (by decide))
  have totalAt144 : pairEndpointPart 0 ⟨2, by decide⟩ 144 217 = 68739032578 :=
    (pairEndpoint_split 0 ⟨2, by decide⟩ 144 18 199).trans
      ((congrArg₂ (fun x y : ℤ => x+y) endpointPair4At144 totalAt162).trans (by decide))
  have totalAt126 : pairEndpointPart 0 ⟨2, by decide⟩ 126 235 = 71448381012 :=
    (pairEndpoint_split 0 ⟨2, by decide⟩ 126 18 217).trans
      ((congrArg₂ (fun x y : ℤ => x+y) endpointPair4At126 totalAt144).trans (by decide))
  have totalAt108 : pairEndpointPart 0 ⟨2, by decide⟩ 108 253 = 78551564151 :=
    (pairEndpoint_split 0 ⟨2, by decide⟩ 108 18 235).trans
      ((congrArg₂ (fun x y : ℤ => x+y) endpointPair4At108 totalAt126).trans (by decide))
  have totalAt90 : pairEndpointPart 0 ⟨2, by decide⟩ 90 271 = 83529057756 :=
    (pairEndpoint_split 0 ⟨2, by decide⟩ 90 18 253).trans
      ((congrArg₂ (fun x y : ℤ => x+y) endpointPair4At90 totalAt108).trans (by decide))
  have totalAt72 : pairEndpointPart 0 ⟨2, by decide⟩ 72 289 = 87799341535 :=
    (pairEndpoint_split 0 ⟨2, by decide⟩ 72 18 271).trans
      ((congrArg₂ (fun x y : ℤ => x+y) endpointPair4At72 totalAt90).trans (by decide))
  have totalAt54 : pairEndpointPart 0 ⟨2, by decide⟩ 54 307 = 96584773784 :=
    (pairEndpoint_split 0 ⟨2, by decide⟩ 54 18 289).trans
      ((congrArg₂ (fun x y : ℤ => x+y) endpointPair4At54 totalAt72).trans (by decide))
  have totalAt36 : pairEndpointPart 0 ⟨2, by decide⟩ 36 325 = 99462509922 :=
    (pairEndpoint_split 0 ⟨2, by decide⟩ 36 18 307).trans
      ((congrArg₂ (fun x y : ℤ => x+y) endpointPair4At36 totalAt54).trans (by decide))
  have totalAt18 : pairEndpointPart 0 ⟨2, by decide⟩ 18 343 = 103664249552 :=
    (pairEndpoint_split 0 ⟨2, by decide⟩ 18 18 325).trans
      ((congrArg₂ (fun x y : ℤ => x+y) endpointPair4At18 totalAt36).trans (by decide))
  have totalAt0 : pairEndpointPart 0 ⟨2, by decide⟩ 0 361 = 111333099093 :=
    (pairEndpoint_split 0 ⟨2, by decide⟩ 0 18 343).trans
      ((congrArg₂ (fun x y : ℤ => x+y) endpointPair4At0 totalAt18).trans (by decide))
  exact (pairEndpoint_whole 0 ⟨2, by decide⟩).symm.trans totalAt0

private theorem checkedCost4 : signedEndpointCost 0 ⟨2, by decide⟩=9394655683859712 := by
  change (1152:ℤ)*((analyticMarkedFor packedPower 4:ℤ)-analyticPairWord 0 ⟨2, by decide⟩)=9394655683859712
  exact (congrArg₂ (fun mark : ℕ => fun refund : ℤ => (1152:ℤ)*((mark:ℤ)-refund))
    endpointMarkTotal4 endpointPairTotal4).trans (by decide)

private theorem endpointMarkTotal1 : analyticMarkedFor packedPower 1=8265698589276 := by
  have totalAt264 : markedEndpointPart 1 264 1 = 15131746196 :=
    endpointMark1At264
  have totalAt260 : markedEndpointPart 1 260 5 = 75706075468 :=
    certifiedMarkedConcat 1 260 4 1
      60574329272 15131746196 75706075468
      endpointMark1At260 totalAt264 (by decide)
  have totalAt256 : markedEndpointPart 1 256 9 = 136251086533 :=
    certifiedMarkedConcat 1 256 4 5
      60545011065 75706075468 136251086533
      endpointMark1At256 totalAt260 (by decide)
  have totalAt252 : markedEndpointPart 1 252 13 = 196929151523 :=
    certifiedMarkedConcat 1 252 4 9
      60678064990 136251086533 196929151523
      endpointMark1At252 totalAt256 (by decide)
  have totalAt250 : markedEndpointPart 1 250 15 = 227384217979 :=
    certifiedMarkedConcat 1 250 2 13
      30455066456 196929151523 227384217979
      endpointMark1At250 totalAt252 (by decide)
  have totalAt248 : markedEndpointPart 1 248 17 = 257946654431 :=
    certifiedMarkedConcat 1 248 2 15
      30562436452 227384217979 257946654431
      endpointMark1At248 totalAt250 (by decide)
  have totalAt246 : markedEndpointPart 1 246 19 = 288526937457 :=
    certifiedMarkedConcat 1 246 2 17
      30580283026 257946654431 288526937457
      endpointMark1At246 totalAt248 (by decide)
  have totalAt244 : markedEndpointPart 1 244 21 = 319213417012 :=
    certifiedMarkedConcat 1 244 2 19
      30686479555 288526937457 319213417012
      endpointMark1At244 totalAt246 (by decide)
  have totalAt242 : markedEndpointPart 1 242 23 = 350027974752 :=
    certifiedMarkedConcat 1 242 2 21
      30814557740 319213417012 350027974752
      endpointMark1At242 totalAt244 (by decide)
  have totalAt240 : markedEndpointPart 1 240 25 = 380983728254 :=
    certifiedMarkedConcat 1 240 2 23
      30955753502 350027974752 380983728254
      endpointMark1At240 totalAt242 (by decide)
  have totalAt238 : markedEndpointPart 1 238 27 = 412088557004 :=
    certifiedMarkedConcat 1 238 2 25
      31104828750 380983728254 412088557004
      endpointMark1At238 totalAt240 (by decide)
  have totalAt236 : markedEndpointPart 1 236 29 = 443359022495 :=
    certifiedMarkedConcat 1 236 2 27
      31270465491 412088557004 443359022495
      endpointMark1At236 totalAt238 (by decide)
  have totalAt234 : markedEndpointPart 1 234 31 = 474878699228 :=
    certifiedMarkedConcat 1 234 2 29
      31519676733 443359022495 474878699228
      endpointMark1At234 totalAt236 (by decide)
  have totalAt232 : markedEndpointPart 1 232 33 = 506914017221 :=
    certifiedMarkedConcat 1 232 2 31
      32035317993 474878699228 506914017221
      endpointMark1At232 totalAt234 (by decide)
  have totalAt230 : markedEndpointPart 1 230 35 = 539761211558 :=
    certifiedMarkedConcat 1 230 2 33
      32847194337 506914017221 539761211558
      endpointMark1At230 totalAt232 (by decide)
  have totalAt228 : markedEndpointPart 1 228 37 = 573587054202 :=
    certifiedMarkedConcat 1 228 2 35
      33825842644 539761211558 573587054202
      endpointMark1At228 totalAt230 (by decide)
  have totalAt226 : markedEndpointPart 1 226 39 = 608470494025 :=
    certifiedMarkedConcat 1 226 2 37
      34883439823 573587054202 608470494025
      endpointMark1At226 totalAt228 (by decide)
  have totalAt224 : markedEndpointPart 1 224 41 = 644416773314 :=
    certifiedMarkedConcat 1 224 2 39
      35946279289 608470494025 644416773314
      endpointMark1At224 totalAt226 (by decide)
  have totalAt222 : markedEndpointPart 1 222 43 = 681386866251 :=
    certifiedMarkedConcat 1 222 2 41
      36970092937 644416773314 681386866251
      endpointMark1At222 totalAt224 (by decide)
  have totalAt220 : markedEndpointPart 1 220 45 = 719324030590 :=
    certifiedMarkedConcat 1 220 2 43
      37937164339 681386866251 719324030590
      endpointMark1At220 totalAt222 (by decide)
  have totalAt218 : markedEndpointPart 1 218 47 = 758248910420 :=
    certifiedMarkedConcat 1 218 2 45
      38924879830 719324030590 758248910420
      endpointMark1At218 totalAt220 (by decide)
  have totalAt216 : markedEndpointPart 1 216 49 = 798084104391 :=
    certifiedMarkedConcat 1 216 2 47
      39835193971 758248910420 798084104391
      endpointMark1At216 totalAt218 (by decide)
  have totalAt214 : markedEndpointPart 1 214 51 = 838867435715 :=
    certifiedMarkedConcat 1 214 2 49
      40783331324 798084104391 838867435715
      endpointMark1At214 totalAt216 (by decide)
  have totalAt212 : markedEndpointPart 1 212 53 = 880604699313 :=
    certifiedMarkedConcat 1 212 2 51
      41737263598 838867435715 880604699313
      endpointMark1At212 totalAt214 (by decide)
  have totalAt210 : markedEndpointPart 1 210 55 = 923287702638 :=
    certifiedMarkedConcat 1 210 2 53
      42683003325 880604699313 923287702638
      endpointMark1At210 totalAt212 (by decide)
  have totalAt208 : markedEndpointPart 1 208 57 = 966942818892 :=
    certifiedMarkedConcat 1 208 2 55
      43655116254 923287702638 966942818892
      endpointMark1At208 totalAt210 (by decide)
  have totalAt206 : markedEndpointPart 1 206 59 = 1011382007327 :=
    certifiedMarkedConcat 1 206 2 57
      44439188435 966942818892 1011382007327
      endpointMark1At206 totalAt208 (by decide)
  have totalAt204 : markedEndpointPart 1 204 61 = 1056777661498 :=
    certifiedMarkedConcat 1 204 2 59
      45395654171 1011382007327 1056777661498
      endpointMark1At204 totalAt206 (by decide)
  have totalAt202 : markedEndpointPart 1 202 63 = 1103112698381 :=
    certifiedMarkedConcat 1 202 2 61
      46335036883 1056777661498 1103112698381
      endpointMark1At202 totalAt204 (by decide)
  have totalAt200 : markedEndpointPart 1 200 65 = 1150354653894 :=
    certifiedMarkedConcat 1 200 2 63
      47241955513 1103112698381 1150354653894
      endpointMark1At200 totalAt202 (by decide)
  have totalAt198 : markedEndpointPart 1 198 67 = 1198596987571 :=
    certifiedMarkedConcat 1 198 2 65
      48242333677 1150354653894 1198596987571
      endpointMark1At198 totalAt200 (by decide)
  have totalAt196 : markedEndpointPart 1 196 69 = 1247716972452 :=
    certifiedMarkedConcat 1 196 2 67
      49119984881 1198596987571 1247716972452
      endpointMark1At196 totalAt198 (by decide)
  have totalAt194 : markedEndpointPart 1 194 71 = 1297831573876 :=
    certifiedMarkedConcat 1 194 2 69
      50114601424 1247716972452 1297831573876
      endpointMark1At194 totalAt196 (by decide)
  have totalAt192 : markedEndpointPart 1 192 73 = 1348867093140 :=
    certifiedMarkedConcat 1 192 2 71
      51035519264 1297831573876 1348867093140
      endpointMark1At192 totalAt194 (by decide)
  have totalAt190 : markedEndpointPart 1 190 75 = 1400895365321 :=
    certifiedMarkedConcat 1 190 2 73
      52028272181 1348867093140 1400895365321
      endpointMark1At190 totalAt192 (by decide)
  have totalAt188 : markedEndpointPart 1 188 77 = 1453922085261 :=
    certifiedMarkedConcat 1 188 2 75
      53026719940 1400895365321 1453922085261
      endpointMark1At188 totalAt190 (by decide)
  have totalAt186 : markedEndpointPart 1 186 79 = 1507910275223 :=
    certifiedMarkedConcat 1 186 2 77
      53988189962 1453922085261 1507910275223
      endpointMark1At186 totalAt188 (by decide)
  have totalAt184 : markedEndpointPart 1 184 81 = 1562954785536 :=
    certifiedMarkedConcat 1 184 2 79
      55044510313 1507910275223 1562954785536
      endpointMark1At184 totalAt186 (by decide)
  have totalAt182 : markedEndpointPart 1 182 83 = 1618955145158 :=
    certifiedMarkedConcat 1 182 2 81
      56000359622 1562954785536 1618955145158
      endpointMark1At182 totalAt184 (by decide)
  have totalAt180 : markedEndpointPart 1 180 85 = 1676014958534 :=
    certifiedMarkedConcat 1 180 2 83
      57059813376 1618955145158 1676014958534
      endpointMark1At180 totalAt182 (by decide)
  have totalAt178 : markedEndpointPart 1 178 87 = 1734123421891 :=
    certifiedMarkedConcat 1 178 2 85
      58108463357 1676014958534 1734123421891
      endpointMark1At178 totalAt180 (by decide)
  have totalAt176 : markedEndpointPart 1 176 89 = 1793260342437 :=
    certifiedMarkedConcat 1 176 2 87
      59136920546 1734123421891 1793260342437
      endpointMark1At176 totalAt178 (by decide)
  have totalAt174 : markedEndpointPart 1 174 91 = 1853525250674 :=
    certifiedMarkedConcat 1 174 2 89
      60264908237 1793260342437 1853525250674
      endpointMark1At174 totalAt176 (by decide)
  have totalAt172 : markedEndpointPart 1 172 93 = 1914807704792 :=
    certifiedMarkedConcat 1 172 2 91
      61282454118 1853525250674 1914807704792
      endpointMark1At172 totalAt174 (by decide)
  have totalAt170 : markedEndpointPart 1 170 95 = 1977228105854 :=
    certifiedMarkedConcat 1 170 2 93
      62420401062 1914807704792 1977228105854
      endpointMark1At170 totalAt172 (by decide)
  have totalAt168 : markedEndpointPart 1 168 97 = 2040778268743 :=
    certifiedMarkedConcat 1 168 2 95
      63550162889 1977228105854 2040778268743
      endpointMark1At168 totalAt170 (by decide)
  have totalAt166 : markedEndpointPart 1 166 99 = 2105433384654 :=
    certifiedMarkedConcat 1 166 2 97
      64655115911 2040778268743 2105433384654
      endpointMark1At166 totalAt168 (by decide)
  have totalAt164 : markedEndpointPart 1 164 101 = 2171310471744 :=
    certifiedMarkedConcat 1 164 2 99
      65877087090 2105433384654 2171310471744
      endpointMark1At164 totalAt166 (by decide)
  have totalAt162 : markedEndpointPart 1 162 103 = 2238287155827 :=
    certifiedMarkedConcat 1 162 2 101
      66976684083 2171310471744 2238287155827
      endpointMark1At162 totalAt164 (by decide)
  have totalAt160 : markedEndpointPart 1 160 105 = 2306503475584 :=
    certifiedMarkedConcat 1 160 2 103
      68216319757 2238287155827 2306503475584
      endpointMark1At160 totalAt162 (by decide)
  have totalAt158 : markedEndpointPart 1 158 107 = 2375895875587 :=
    certifiedMarkedConcat 1 158 2 105
      69392400003 2306503475584 2375895875587
      endpointMark1At158 totalAt160 (by decide)
  have totalAt156 : markedEndpointPart 1 156 109 = 2446481959319 :=
    certifiedMarkedConcat 1 156 2 107
      70586083732 2375895875587 2446481959319
      endpointMark1At156 totalAt158 (by decide)
  have totalAt154 : markedEndpointPart 1 154 111 = 2518137320773 :=
    certifiedMarkedConcat 1 154 2 109
      71655361454 2446481959319 2518137320773
      endpointMark1At154 totalAt156 (by decide)
  have totalAt152 : markedEndpointPart 1 152 113 = 2590718835417 :=
    certifiedMarkedConcat 1 152 2 111
      72581514644 2518137320773 2590718835417
      endpointMark1At152 totalAt154 (by decide)
  have totalAt150 : markedEndpointPart 1 150 115 = 2664236413005 :=
    certifiedMarkedConcat 1 150 2 113
      73517577588 2590718835417 2664236413005
      endpointMark1At150 totalAt152 (by decide)
  have totalAt148 : markedEndpointPart 1 148 117 = 2738674950688 :=
    certifiedMarkedConcat 1 148 2 115
      74438537683 2664236413005 2738674950688
      endpointMark1At148 totalAt150 (by decide)
  have totalAt146 : markedEndpointPart 1 146 119 = 2814090709181 :=
    certifiedMarkedConcat 1 146 2 117
      75415758493 2738674950688 2814090709181
      endpointMark1At146 totalAt148 (by decide)
  have totalAt144 : markedEndpointPart 1 144 121 = 2890474352308 :=
    certifiedMarkedConcat 1 144 2 119
      76383643127 2814090709181 2890474352308
      endpointMark1At144 totalAt146 (by decide)
  have totalAt142 : markedEndpointPart 1 142 123 = 2967890448346 :=
    certifiedMarkedConcat 1 142 2 121
      77416096038 2890474352308 2967890448346
      endpointMark1At142 totalAt144 (by decide)
  have totalAt140 : markedEndpointPart 1 140 125 = 3046338749247 :=
    certifiedMarkedConcat 1 140 2 123
      78448300901 2967890448346 3046338749247
      endpointMark1At140 totalAt142 (by decide)
  have totalAt138 : markedEndpointPart 1 138 127 = 3125876916812 :=
    certifiedMarkedConcat 1 138 2 125
      79538167565 3046338749247 3125876916812
      endpointMark1At138 totalAt140 (by decide)
  have totalAt136 : markedEndpointPart 1 136 129 = 3206505915045 :=
    certifiedMarkedConcat 1 136 2 127
      80628998233 3125876916812 3206505915045
      endpointMark1At136 totalAt138 (by decide)
  have totalAt134 : markedEndpointPart 1 134 131 = 3288318128076 :=
    certifiedMarkedConcat 1 134 2 129
      81812213031 3206505915045 3288318128076
      endpointMark1At134 totalAt136 (by decide)
  have totalAt132 : markedEndpointPart 1 132 133 = 3371382040523 :=
    certifiedMarkedConcat 1 132 2 131
      83063912447 3288318128076 3371382040523
      endpointMark1At132 totalAt134 (by decide)
  have totalAt130 : markedEndpointPart 1 130 135 = 3455778516720 :=
    certifiedMarkedConcat 1 130 2 133
      84396476197 3371382040523 3455778516720
      endpointMark1At130 totalAt132 (by decide)
  have totalAt128 : markedEndpointPart 1 128 137 = 3541678951917 :=
    certifiedMarkedConcat 1 128 2 135
      85900435197 3455778516720 3541678951917
      endpointMark1At128 totalAt130 (by decide)
  have totalAt126 : markedEndpointPart 1 126 139 = 3629103843909 :=
    certifiedMarkedConcat 1 126 2 137
      87424891992 3541678951917 3629103843909
      endpointMark1At126 totalAt128 (by decide)
  have totalAt124 : markedEndpointPart 1 124 141 = 3718207061439 :=
    certifiedMarkedConcat 1 124 2 139
      89103217530 3629103843909 3718207061439
      endpointMark1At124 totalAt126 (by decide)
  have totalAt122 : markedEndpointPart 1 122 143 = 3809068344767 :=
    certifiedMarkedConcat 1 122 2 141
      90861283328 3718207061439 3809068344767
      endpointMark1At122 totalAt124 (by decide)
  have totalAt120 : markedEndpointPart 1 120 145 = 3901814941482 :=
    certifiedMarkedConcat 1 120 2 143
      92746596715 3809068344767 3901814941482
      endpointMark1At120 totalAt122 (by decide)
  have totalAt118 : markedEndpointPart 1 118 147 = 3996531630670 :=
    certifiedMarkedConcat 1 118 2 145
      94716689188 3901814941482 3996531630670
      endpointMark1At118 totalAt120 (by decide)
  have totalAt116 : markedEndpointPart 1 116 149 = 4093316116124 :=
    certifiedMarkedConcat 1 116 2 147
      96784485454 3996531630670 4093316116124
      endpointMark1At116 totalAt118 (by decide)
  have totalAt114 : markedEndpointPart 1 114 151 = 4192324726565 :=
    certifiedMarkedConcat 1 114 2 149
      99008610441 4093316116124 4192324726565
      endpointMark1At114 totalAt116 (by decide)
  have totalAt112 : markedEndpointPart 1 112 153 = 4293621906465 :=
    certifiedMarkedConcat 1 112 2 151
      101297179900 4192324726565 4293621906465
      endpointMark1At112 totalAt114 (by decide)
  have totalAt110 : markedEndpointPart 1 110 155 = 4397359981622 :=
    certifiedMarkedConcat 1 110 2 153
      103738075157 4293621906465 4397359981622
      endpointMark1At110 totalAt112 (by decide)
  have totalAt108 : markedEndpointPart 1 108 157 = 4503646377480 :=
    certifiedMarkedConcat 1 108 2 155
      106286395858 4397359981622 4503646377480
      endpointMark1At108 totalAt110 (by decide)
  have totalAt106 : markedEndpointPart 1 106 159 = 4612624169157 :=
    certifiedMarkedConcat 1 106 2 157
      108977791677 4503646377480 4612624169157
      endpointMark1At106 totalAt108 (by decide)
  have totalAt104 : markedEndpointPart 1 104 161 = 4724411324115 :=
    certifiedMarkedConcat 1 104 2 159
      111787154958 4612624169157 4724411324115
      endpointMark1At104 totalAt106 (by decide)
  have totalAt102 : markedEndpointPart 1 102 163 = 4839140030779 :=
    certifiedMarkedConcat 1 102 2 161
      114728706664 4724411324115 4839140030779
      endpointMark1At102 totalAt104 (by decide)
  have totalAt100 : markedEndpointPart 1 100 165 = 4956982559540 :=
    certifiedMarkedConcat 1 100 2 163
      117842528761 4839140030779 4956982559540
      endpointMark1At100 totalAt102 (by decide)
  have totalAt98 : markedEndpointPart 1 98 167 = 5078058867751 :=
    certifiedMarkedConcat 1 98 2 165
      121076308211 4956982559540 5078058867751
      endpointMark1At98 totalAt100 (by decide)
  have totalAt96 : markedEndpointPart 1 96 169 = 5202564594225 :=
    certifiedMarkedConcat 1 96 2 167
      124505726474 5078058867751 5202564594225
      endpointMark1At96 totalAt98 (by decide)
  have totalAt94 : markedEndpointPart 1 94 171 = 5330628007857 :=
    certifiedMarkedConcat 1 94 2 169
      128063413632 5202564594225 5330628007857
      endpointMark1At94 totalAt96 (by decide)
  have totalAt92 : markedEndpointPart 1 92 173 = 5462454138547 :=
    certifiedMarkedConcat 1 92 2 171
      131826130690 5330628007857 5462454138547
      endpointMark1At92 totalAt94 (by decide)
  have totalAt90 : markedEndpointPart 1 90 175 = 5598230922270 :=
    certifiedMarkedConcat 1 90 2 173
      135776783723 5462454138547 5598230922270
      endpointMark1At90 totalAt92 (by decide)
  have totalAt88 : markedEndpointPart 1 88 177 = 5738175914381 :=
    certifiedMarkedConcat 1 88 2 175
      139944992111 5598230922270 5738175914381
      endpointMark1At88 totalAt90 (by decide)
  have totalAt86 : markedEndpointPart 1 86 179 = 5882534854534 :=
    certifiedMarkedConcat 1 86 2 177
      144358940153 5738175914381 5882534854534
      endpointMark1At86 totalAt88 (by decide)
  have totalAt84 : markedEndpointPart 1 84 181 = 6031586408796 :=
    certifiedMarkedConcat 1 84 2 179
      149051554262 5882534854534 6031586408796
      endpointMark1At84 totalAt86 (by decide)
  have totalAt82 : markedEndpointPart 1 82 183 = 6185583923927 :=
    certifiedMarkedConcat 1 82 2 181
      153997515131 6031586408796 6185583923927
      endpointMark1At82 totalAt84 (by decide)
  have totalAt80 : markedEndpointPart 1 80 185 = 6344792560747 :=
    certifiedMarkedConcat 1 80 2 183
      159208636820 6185583923927 6344792560747
      endpointMark1At80 totalAt82 (by decide)
  have totalAt78 : markedEndpointPart 1 78 187 = 6509485948702 :=
    certifiedMarkedConcat 1 78 2 185
      164693387955 6344792560747 6509485948702
      endpointMark1At78 totalAt80 (by decide)
  have totalAt76 : markedEndpointPart 1 76 189 = 6679953919510 :=
    certifiedMarkedConcat 1 76 2 187
      170467970808 6509485948702 6679953919510
      endpointMark1At76 totalAt78 (by decide)
  have totalAt74 : markedEndpointPart 1 74 191 = 6856507511951 :=
    certifiedMarkedConcat 1 74 2 189
      176553592441 6679953919510 6856507511951
      endpointMark1At74 totalAt76 (by decide)
  have totalAt72 : markedEndpointPart 1 72 193 = 7039482592357 :=
    certifiedMarkedConcat 1 72 2 191
      182975080406 6856507511951 7039482592357
      endpointMark1At72 totalAt74 (by decide)
  have totalAt70 : markedEndpointPart 1 70 195 = 7229243127956 :=
    certifiedMarkedConcat 1 70 2 193
      189760535599 7039482592357 7229243127956
      endpointMark1At70 totalAt72 (by decide)
  have totalAt68 : markedEndpointPart 1 68 197 = 7426184632006 :=
    certifiedMarkedConcat 1 68 2 195
      196941504050 7229243127956 7426184632006
      endpointMark1At68 totalAt70 (by decide)
  have totalAt66 : markedEndpointPart 1 66 199 = 7630737987496 :=
    certifiedMarkedConcat 1 66 2 197
      204553355490 7426184632006 7630737987496
      endpointMark1At66 totalAt68 (by decide)
  have totalAt64 : markedEndpointPart 1 64 201 = 7843373834068 :=
    certifiedMarkedConcat 1 64 2 199
      212635846572 7630737987496 7843373834068
      endpointMark1At64 totalAt66 (by decide)
  have totalAt62 : markedEndpointPart 1 62 203 = 8064596807448 :=
    certifiedMarkedConcat 1 62 2 201
      221222973380 7843373834068 8064596807448
      endpointMark1At62 totalAt64 (by decide)
  have totalAt60 : markedEndpointPart 1 60 205 = 8265698589276 :=
    certifiedMarkedConcat 1 60 2 203
      201101781828 8064596807448 8265698589276
      endpointMark1At60 totalAt62 (by decide)
  exact (markedEndpoint_whole 1).symm.trans totalAt60

private theorem endpointPairTotal1 : analyticPairWord 1 ⟨0, by decide⟩=110483033054 := by
  have totalAt360 : pairEndpointPart 1 ⟨0, by decide⟩ 360 1 = 5413863 :=
    endpointPair1At360
  have totalAt342 : pairEndpointPart 1 ⟨0, by decide⟩ 342 19 = 2111884337 :=
    (pairEndpoint_split 1 ⟨0, by decide⟩ 342 18 1).trans
      ((congrArg₂ (fun x y : ℤ => x+y) endpointPair1At342 totalAt360).trans (by decide))
  have totalAt324 : pairEndpointPart 1 ⟨0, by decide⟩ 324 37 = 8142880134 :=
    (pairEndpoint_split 1 ⟨0, by decide⟩ 324 18 19).trans
      ((congrArg₂ (fun x y : ℤ => x+y) endpointPair1At324 totalAt342).trans (by decide))
  have totalAt306 : pairEndpointPart 1 ⟨0, by decide⟩ 306 55 = 13446265070 :=
    (pairEndpoint_split 1 ⟨0, by decide⟩ 306 18 37).trans
      ((congrArg₂ (fun x y : ℤ => x+y) endpointPair1At306 totalAt324).trans (by decide))
  have totalAt288 : pairEndpointPart 1 ⟨0, by decide⟩ 288 73 = 16793492064 :=
    (pairEndpoint_split 1 ⟨0, by decide⟩ 288 18 55).trans
      ((congrArg₂ (fun x y : ℤ => x+y) endpointPair1At288 totalAt306).trans (by decide))
  have totalAt270 : pairEndpointPart 1 ⟨0, by decide⟩ 270 91 = 24042154643 :=
    (pairEndpoint_split 1 ⟨0, by decide⟩ 270 18 73).trans
      ((congrArg₂ (fun x y : ℤ => x+y) endpointPair1At270 totalAt288).trans (by decide))
  have totalAt252 : pairEndpointPart 1 ⟨0, by decide⟩ 252 109 = 29260157203 :=
    (pairEndpoint_split 1 ⟨0, by decide⟩ 252 18 91).trans
      ((congrArg₂ (fun x y : ℤ => x+y) endpointPair1At252 totalAt270).trans (by decide))
  have totalAt234 : pairEndpointPart 1 ⟨0, by decide⟩ 234 127 = 33240246912 :=
    (pairEndpoint_split 1 ⟨0, by decide⟩ 234 18 109).trans
      ((congrArg₂ (fun x y : ℤ => x+y) endpointPair1At234 totalAt252).trans (by decide))
  have totalAt216 : pairEndpointPart 1 ⟨0, by decide⟩ 216 145 = 41211235470 :=
    (pairEndpoint_split 1 ⟨0, by decide⟩ 216 18 127).trans
      ((congrArg₂ (fun x y : ℤ => x+y) endpointPair1At216 totalAt234).trans (by decide))
  have totalAt198 : pairEndpointPart 1 ⟨0, by decide⟩ 198 163 = 47373481925 :=
    (pairEndpoint_split 1 ⟨0, by decide⟩ 198 18 145).trans
      ((congrArg₂ (fun x y : ℤ => x+y) endpointPair1At198 totalAt216).trans (by decide))
  have totalAt180 : pairEndpointPart 1 ⟨0, by decide⟩ 180 181 = 51011825585 :=
    (pairEndpoint_split 1 ⟨0, by decide⟩ 180 18 163).trans
      ((congrArg₂ (fun x y : ℤ => x+y) endpointPair1At180 totalAt198).trans (by decide))
  have totalAt162 : pairEndpointPart 1 ⟨0, by decide⟩ 162 199 = 58929246325 :=
    (pairEndpoint_split 1 ⟨0, by decide⟩ 162 18 181).trans
      ((congrArg₂ (fun x y : ℤ => x+y) endpointPair1At162 totalAt180).trans (by decide))
  have totalAt144 : pairEndpointPart 1 ⟨0, by decide⟩ 144 217 = 68274733166 :=
    (pairEndpoint_split 1 ⟨0, by decide⟩ 144 18 199).trans
      ((congrArg₂ (fun x y : ℤ => x+y) endpointPair1At144 totalAt162).trans (by decide))
  have totalAt126 : pairEndpointPart 1 ⟨0, by decide⟩ 126 235 = 70923578227 :=
    (pairEndpoint_split 1 ⟨0, by decide⟩ 126 18 217).trans
      ((congrArg₂ (fun x y : ℤ => x+y) endpointPair1At126 totalAt144).trans (by decide))
  have totalAt108 : pairEndpointPart 1 ⟨0, by decide⟩ 108 253 = 77981956929 :=
    (pairEndpoint_split 1 ⟨0, by decide⟩ 108 18 235).trans
      ((congrArg₂ (fun x y : ℤ => x+y) endpointPair1At108 totalAt126).trans (by decide))
  have totalAt90 : pairEndpointPart 1 ⟨0, by decide⟩ 90 271 = 82912440057 :=
    (pairEndpoint_split 1 ⟨0, by decide⟩ 90 18 253).trans
      ((congrArg₂ (fun x y : ℤ => x+y) endpointPair1At90 totalAt108).trans (by decide))
  have totalAt72 : pairEndpointPart 1 ⟨0, by decide⟩ 72 289 = 87104342990 :=
    (pairEndpoint_split 1 ⟨0, by decide⟩ 72 18 271).trans
      ((congrArg₂ (fun x y : ℤ => x+y) endpointPair1At72 totalAt90).trans (by decide))
  have totalAt54 : pairEndpointPart 1 ⟨0, by decide⟩ 54 307 = 95856727394 :=
    (pairEndpoint_split 1 ⟨0, by decide⟩ 54 18 289).trans
      ((congrArg₂ (fun x y : ℤ => x+y) endpointPair1At54 totalAt72).trans (by decide))
  have totalAt36 : pairEndpointPart 1 ⟨0, by decide⟩ 36 325 = 98684006306 :=
    (pairEndpoint_split 1 ⟨0, by decide⟩ 36 18 307).trans
      ((congrArg₂ (fun x y : ℤ => x+y) endpointPair1At36 totalAt54).trans (by decide))
  have totalAt18 : pairEndpointPart 1 ⟨0, by decide⟩ 18 343 = 102828403364 :=
    (pairEndpoint_split 1 ⟨0, by decide⟩ 18 18 325).trans
      ((congrArg₂ (fun x y : ℤ => x+y) endpointPair1At18 totalAt36).trans (by decide))
  have totalAt0 : pairEndpointPart 1 ⟨0, by decide⟩ 0 361 = 110483033054 :=
    (pairEndpoint_split 1 ⟨0, by decide⟩ 0 18 343).trans
      ((congrArg₂ (fun x y : ℤ => x+y) endpointPair1At0 totalAt18).trans (by decide))
  exact (pairEndpoint_whole 1 ⟨0, by decide⟩).symm.trans totalAt0

private theorem checkedCost1 : signedEndpointCost 1 ⟨0, by decide⟩=9378497889655300 := by
  change (1150:ℤ)*((analyticMarkedFor packedPower 1:ℤ)-analyticPairWord 1 ⟨0, by decide⟩)=9378497889655300
  exact (congrArg₂ (fun mark : ℕ => fun refund : ℤ => (1150:ℤ)*((mark:ℤ)-refund))
    endpointMarkTotal1 endpointPairTotal1).trans (by decide)

private theorem endpointMarkTotal5 : analyticMarkedFor packedPower 5=8261308711889 := by
  have totalAt264 : markedEndpointPart 5 264 1 = 15093905469 :=
    endpointMark5At264
  have totalAt260 : markedEndpointPart 5 260 5 = 75381199308 :=
    certifiedMarkedConcat 5 260 4 1
      60287293839 15093905469 75381199308
      endpointMark5At260 totalAt264 (by decide)
  have totalAt256 : markedEndpointPart 5 256 9 = 135739036824 :=
    certifiedMarkedConcat 5 256 4 5
      60357837516 75381199308 135739036824
      endpointMark5At256 totalAt260 (by decide)
  have totalAt252 : markedEndpointPart 5 252 13 = 196192278295 :=
    certifiedMarkedConcat 5 252 4 9
      60453241471 135739036824 196192278295
      endpointMark5At252 totalAt256 (by decide)
  have totalAt250 : markedEndpointPart 5 250 15 = 226498080958 :=
    certifiedMarkedConcat 5 250 2 13
      30305802663 196192278295 226498080958
      endpointMark5At250 totalAt252 (by decide)
  have totalAt248 : markedEndpointPart 5 248 17 = 256886273047 :=
    certifiedMarkedConcat 5 248 2 15
      30388192089 226498080958 256886273047
      endpointMark5At248 totalAt250 (by decide)
  have totalAt246 : markedEndpointPart 5 246 19 = 287414504055 :=
    certifiedMarkedConcat 5 246 2 17
      30528231008 256886273047 287414504055
      endpointMark5At246 totalAt248 (by decide)
  have totalAt244 : markedEndpointPart 5 244 21 = 318033630758 :=
    certifiedMarkedConcat 5 244 2 19
      30619126703 287414504055 318033630758
      endpointMark5At244 totalAt246 (by decide)
  have totalAt242 : markedEndpointPart 5 242 23 = 348763551699 :=
    certifiedMarkedConcat 5 242 2 21
      30729920941 318033630758 348763551699
      endpointMark5At242 totalAt244 (by decide)
  have totalAt240 : markedEndpointPart 5 240 25 = 379618819018 :=
    certifiedMarkedConcat 5 240 2 23
      30855267319 348763551699 379618819018
      endpointMark5At240 totalAt242 (by decide)
  have totalAt238 : markedEndpointPart 5 238 27 = 410610904490 :=
    certifiedMarkedConcat 5 238 2 25
      30992085472 379618819018 410610904490
      endpointMark5At238 totalAt240 (by decide)
  have totalAt236 : markedEndpointPart 5 236 29 = 441802855992 :=
    certifiedMarkedConcat 5 236 2 27
      31191951502 410610904490 441802855992
      endpointMark5At236 totalAt238 (by decide)
  have totalAt234 : markedEndpointPart 5 234 31 = 473306746321 :=
    certifiedMarkedConcat 5 234 2 29
      31503890329 441802855992 473306746321
      endpointMark5At234 totalAt236 (by decide)
  have totalAt232 : markedEndpointPart 5 232 33 = 505406971351 :=
    certifiedMarkedConcat 5 232 2 31
      32100225030 473306746321 505406971351
      endpointMark5At232 totalAt234 (by decide)
  have totalAt230 : markedEndpointPart 5 230 35 = 538319763338 :=
    certifiedMarkedConcat 5 230 2 33
      32912791987 505406971351 538319763338
      endpointMark5At230 totalAt232 (by decide)
  have totalAt228 : markedEndpointPart 5 228 37 = 572243738743 :=
    certifiedMarkedConcat 5 228 2 35
      33923975405 538319763338 572243738743
      endpointMark5At228 totalAt230 (by decide)
  have totalAt226 : markedEndpointPart 5 226 39 = 607235150582 :=
    certifiedMarkedConcat 5 226 2 37
      34991411839 572243738743 607235150582
      endpointMark5At226 totalAt228 (by decide)
  have totalAt224 : markedEndpointPart 5 224 41 = 643255854458 :=
    certifiedMarkedConcat 5 224 2 39
      36020703876 607235150582 643255854458
      endpointMark5At224 totalAt226 (by decide)
  have totalAt222 : markedEndpointPart 5 222 43 = 680271092602 :=
    certifiedMarkedConcat 5 222 2 41
      37015238144 643255854458 680271092602
      endpointMark5At222 totalAt224 (by decide)
  have totalAt220 : markedEndpointPart 5 220 45 = 718284611780 :=
    certifiedMarkedConcat 5 220 2 43
      38013519178 680271092602 718284611780
      endpointMark5At220 totalAt222 (by decide)
  have totalAt218 : markedEndpointPart 5 218 47 = 757224134141 :=
    certifiedMarkedConcat 5 218 2 45
      38939522361 718284611780 757224134141
      endpointMark5At218 totalAt220 (by decide)
  have totalAt216 : markedEndpointPart 5 216 49 = 797120282431 :=
    certifiedMarkedConcat 5 216 2 47
      39896148290 757224134141 797120282431
      endpointMark5At216 totalAt218 (by decide)
  have totalAt214 : markedEndpointPart 5 214 51 = 837912706026 :=
    certifiedMarkedConcat 5 214 2 49
      40792423595 797120282431 837912706026
      endpointMark5At214 totalAt216 (by decide)
  have totalAt212 : markedEndpointPart 5 212 53 = 879653595555 :=
    certifiedMarkedConcat 5 212 2 51
      41740889529 837912706026 879653595555
      endpointMark5At212 totalAt214 (by decide)
  have totalAt210 : markedEndpointPart 5 210 55 = 922335728476 :=
    certifiedMarkedConcat 5 210 2 53
      42682132921 879653595555 922335728476
      endpointMark5At210 totalAt212 (by decide)
  have totalAt208 : markedEndpointPart 5 208 57 = 965934139268 :=
    certifiedMarkedConcat 5 208 2 55
      43598410792 922335728476 965934139268
      endpointMark5At208 totalAt210 (by decide)
  have totalAt206 : markedEndpointPart 5 206 59 = 1010396920592 :=
    certifiedMarkedConcat 5 206 2 57
      44462781324 965934139268 1010396920592
      endpointMark5At206 totalAt208 (by decide)
  have totalAt204 : markedEndpointPart 5 204 61 = 1055765809073 :=
    certifiedMarkedConcat 5 204 2 59
      45368888481 1010396920592 1055765809073
      endpointMark5At204 totalAt206 (by decide)
  have totalAt202 : markedEndpointPart 5 202 63 = 1102075813316 :=
    certifiedMarkedConcat 5 202 2 61
      46310004243 1055765809073 1102075813316
      endpointMark5At202 totalAt204 (by decide)
  have totalAt200 : markedEndpointPart 5 200 65 = 1149303774206 :=
    certifiedMarkedConcat 5 200 2 63
      47227960890 1102075813316 1149303774206
      endpointMark5At200 totalAt202 (by decide)
  have totalAt198 : markedEndpointPart 5 198 67 = 1197474346982 :=
    certifiedMarkedConcat 5 198 2 65
      48170572776 1149303774206 1197474346982
      endpointMark5At198 totalAt200 (by decide)
  have totalAt196 : markedEndpointPart 5 196 69 = 1246592000959 :=
    certifiedMarkedConcat 5 196 2 67
      49117653977 1197474346982 1246592000959
      endpointMark5At196 totalAt198 (by decide)
  have totalAt194 : markedEndpointPart 5 194 71 = 1296651059826 :=
    certifiedMarkedConcat 5 194 2 69
      50059058867 1246592000959 1296651059826
      endpointMark5At194 totalAt196 (by decide)
  have totalAt192 : markedEndpointPart 5 192 73 = 1347694958117 :=
    certifiedMarkedConcat 5 192 2 71
      51043898291 1296651059826 1347694958117
      endpointMark5At192 totalAt194 (by decide)
  have totalAt190 : markedEndpointPart 5 190 75 = 1399682953452 :=
    certifiedMarkedConcat 5 190 2 73
      51987995335 1347694958117 1399682953452
      endpointMark5At190 totalAt192 (by decide)
  have totalAt188 : markedEndpointPart 5 188 77 = 1452670091429 :=
    certifiedMarkedConcat 5 188 2 75
      52987137977 1399682953452 1452670091429
      endpointMark5At188 totalAt190 (by decide)
  have totalAt186 : markedEndpointPart 5 186 79 = 1506631844332 :=
    certifiedMarkedConcat 5 186 2 77
      53961752903 1452670091429 1506631844332
      endpointMark5At186 totalAt188 (by decide)
  have totalAt184 : markedEndpointPart 5 184 81 = 1561591984021 :=
    certifiedMarkedConcat 5 184 2 79
      54960139689 1506631844332 1561591984021
      endpointMark5At184 totalAt186 (by decide)
  have totalAt182 : markedEndpointPart 5 182 83 = 1617578548575 :=
    certifiedMarkedConcat 5 182 2 81
      55986564554 1561591984021 1617578548575
      endpointMark5At182 totalAt184 (by decide)
  have totalAt180 : markedEndpointPart 5 180 85 = 1674571717504 :=
    certifiedMarkedConcat 5 180 2 83
      56993168929 1617578548575 1674571717504
      endpointMark5At180 totalAt182 (by decide)
  have totalAt178 : markedEndpointPart 5 178 87 = 1732617658391 :=
    certifiedMarkedConcat 5 178 2 85
      58045940887 1674571717504 1732617658391
      endpointMark5At178 totalAt180 (by decide)
  have totalAt176 : markedEndpointPart 5 176 89 = 1791703949647 :=
    certifiedMarkedConcat 5 176 2 87
      59086291256 1732617658391 1791703949647
      endpointMark5At176 totalAt178 (by decide)
  have totalAt174 : markedEndpointPart 5 174 91 = 1851858265020 :=
    certifiedMarkedConcat 5 174 2 89
      60154315373 1791703949647 1851858265020
      endpointMark5At174 totalAt176 (by decide)
  have totalAt172 : markedEndpointPart 5 172 93 = 1913104669103 :=
    certifiedMarkedConcat 5 172 2 91
      61246404083 1851858265020 1913104669103
      endpointMark5At172 totalAt174 (by decide)
  have totalAt170 : markedEndpointPart 5 170 95 = 1975434374860 :=
    certifiedMarkedConcat 5 170 2 93
      62329705757 1913104669103 1975434374860
      endpointMark5At170 totalAt172 (by decide)
  have totalAt168 : markedEndpointPart 5 168 97 = 2038897313671 :=
    certifiedMarkedConcat 5 168 2 95
      63462938811 1975434374860 2038897313671
      endpointMark5At168 totalAt170 (by decide)
  have totalAt166 : markedEndpointPart 5 166 99 = 2103479670361 :=
    certifiedMarkedConcat 5 166 2 97
      64582356690 2038897313671 2103479670361
      endpointMark5At166 totalAt168 (by decide)
  have totalAt164 : markedEndpointPart 5 164 101 = 2169220890956 :=
    certifiedMarkedConcat 5 164 2 99
      65741220595 2103479670361 2169220890956
      endpointMark5At164 totalAt166 (by decide)
  have totalAt162 : markedEndpointPart 5 162 103 = 2236141109288 :=
    certifiedMarkedConcat 5 162 2 101
      66920218332 2169220890956 2236141109288
      endpointMark5At162 totalAt164 (by decide)
  have totalAt160 : markedEndpointPart 5 160 105 = 2304243515314 :=
    certifiedMarkedConcat 5 160 2 103
      68102406026 2236141109288 2304243515314
      endpointMark5At160 totalAt162 (by decide)
  have totalAt158 : markedEndpointPart 5 158 107 = 2373594525262 :=
    certifiedMarkedConcat 5 158 2 105
      69351009948 2304243515314 2373594525262
      endpointMark5At158 totalAt160 (by decide)
  have totalAt156 : markedEndpointPart 5 156 109 = 2444104054259 :=
    certifiedMarkedConcat 5 156 2 107
      70509528997 2373594525262 2444104054259
      endpointMark5At156 totalAt158 (by decide)
  have totalAt154 : markedEndpointPart 5 154 111 = 2515628406079 :=
    certifiedMarkedConcat 5 154 2 109
      71524351820 2444104054259 2515628406079
      endpointMark5At154 totalAt156 (by decide)
  have totalAt152 : markedEndpointPart 5 152 113 = 2588065262403 :=
    certifiedMarkedConcat 5 152 2 111
      72436856324 2515628406079 2588065262403
      endpointMark5At152 totalAt154 (by decide)
  have totalAt150 : markedEndpointPart 5 150 115 = 2661429584468 :=
    certifiedMarkedConcat 5 150 2 113
      73364322065 2588065262403 2661429584468
      endpointMark5At150 totalAt152 (by decide)
  have totalAt148 : markedEndpointPart 5 148 117 = 2735715215861 :=
    certifiedMarkedConcat 5 148 2 115
      74285631393 2661429584468 2735715215861
      endpointMark5At148 totalAt150 (by decide)
  have totalAt146 : markedEndpointPart 5 146 119 = 2810971612032 :=
    certifiedMarkedConcat 5 146 2 117
      75256396171 2735715215861 2810971612032
      endpointMark5At146 totalAt148 (by decide)
  have totalAt144 : markedEndpointPart 5 144 121 = 2887198054928 :=
    certifiedMarkedConcat 5 144 2 119
      76226442896 2810971612032 2887198054928
      endpointMark5At144 totalAt146 (by decide)
  have totalAt142 : markedEndpointPart 5 142 123 = 2964450686299 :=
    certifiedMarkedConcat 5 142 2 121
      77252631371 2887198054928 2964450686299
      endpointMark5At142 totalAt144 (by decide)
  have totalAt140 : markedEndpointPart 5 140 125 = 3042735996131 :=
    certifiedMarkedConcat 5 140 2 123
      78285309832 2964450686299 3042735996131
      endpointMark5At140 totalAt142 (by decide)
  have totalAt138 : markedEndpointPart 5 138 127 = 3122105947096 :=
    certifiedMarkedConcat 5 138 2 125
      79369950965 3042735996131 3122105947096
      endpointMark5At138 totalAt140 (by decide)
  have totalAt136 : markedEndpointPart 5 136 129 = 3202569932755 :=
    certifiedMarkedConcat 5 136 2 127
      80463985659 3122105947096 3202569932755
      endpointMark5At136 totalAt138 (by decide)
  have totalAt134 : markedEndpointPart 5 134 131 = 3284220321053 :=
    certifiedMarkedConcat 5 134 2 129
      81650388298 3202569932755 3284220321053
      endpointMark5At134 totalAt136 (by decide)
  have totalAt132 : markedEndpointPart 5 132 133 = 3367131082485 :=
    certifiedMarkedConcat 5 132 2 131
      82910761432 3284220321053 3367131082485
      endpointMark5At132 totalAt134 (by decide)
  have totalAt130 : markedEndpointPart 5 130 135 = 3451433736496 :=
    certifiedMarkedConcat 5 130 2 133
      84302654011 3367131082485 3451433736496
      endpointMark5At130 totalAt132 (by decide)
  have totalAt128 : markedEndpointPart 5 128 137 = 3537192231420 :=
    certifiedMarkedConcat 5 128 2 135
      85758494924 3451433736496 3537192231420
      endpointMark5At128 totalAt130 (by decide)
  have totalAt126 : markedEndpointPart 5 126 139 = 3624531565819 :=
    certifiedMarkedConcat 5 126 2 137
      87339334399 3537192231420 3624531565819
      endpointMark5At126 totalAt128 (by decide)
  have totalAt124 : markedEndpointPart 5 124 141 = 3713550976868 :=
    certifiedMarkedConcat 5 124 2 139
      89019411049 3624531565819 3713550976868
      endpointMark5At124 totalAt126 (by decide)
  have totalAt122 : markedEndpointPart 5 122 143 = 3804334580452 :=
    certifiedMarkedConcat 5 122 2 141
      90783603584 3713550976868 3804334580452
      endpointMark5At122 totalAt124 (by decide)
  have totalAt120 : markedEndpointPart 5 120 145 = 3897005145697 :=
    certifiedMarkedConcat 5 120 2 143
      92670565245 3804334580452 3897005145697
      endpointMark5At120 totalAt122 (by decide)
  have totalAt118 : markedEndpointPart 5 118 147 = 3991651642635 :=
    certifiedMarkedConcat 5 118 2 145
      94646496938 3897005145697 3991651642635
      endpointMark5At118 totalAt120 (by decide)
  have totalAt116 : markedEndpointPart 5 116 149 = 4088405690737 :=
    certifiedMarkedConcat 5 116 2 147
      96754048102 3991651642635 4088405690737
      endpointMark5At116 totalAt118 (by decide)
  have totalAt114 : markedEndpointPart 5 114 151 = 4187351230998 :=
    certifiedMarkedConcat 5 114 2 149
      98945540261 4088405690737 4187351230998
      endpointMark5At114 totalAt116 (by decide)
  have totalAt112 : markedEndpointPart 5 112 153 = 4288623268336 :=
    certifiedMarkedConcat 5 112 2 151
      101272037338 4187351230998 4288623268336
      endpointMark5At112 totalAt114 (by decide)
  have totalAt110 : markedEndpointPart 5 110 155 = 4392337212426 :=
    certifiedMarkedConcat 5 110 2 153
      103713944090 4288623268336 4392337212426
      endpointMark5At110 totalAt112 (by decide)
  have totalAt108 : markedEndpointPart 5 108 157 = 4498603774645 :=
    certifiedMarkedConcat 5 108 2 155
      106266562219 4392337212426 4498603774645
      endpointMark5At108 totalAt110 (by decide)
  have totalAt106 : markedEndpointPart 5 106 159 = 4607563210955 :=
    certifiedMarkedConcat 5 106 2 157
      108959436310 4498603774645 4607563210955
      endpointMark5At106 totalAt108 (by decide)
  have totalAt104 : markedEndpointPart 5 104 161 = 4719336233627 :=
    certifiedMarkedConcat 5 104 2 159
      111773022672 4607563210955 4719336233627
      endpointMark5At104 totalAt106 (by decide)
  have totalAt102 : markedEndpointPart 5 102 163 = 4834077838432 :=
    certifiedMarkedConcat 5 102 2 161
      114741604805 4719336233627 4834077838432
      endpointMark5At102 totalAt104 (by decide)
  have totalAt100 : markedEndpointPart 5 100 165 = 4951911439063 :=
    certifiedMarkedConcat 5 100 2 163
      117833600631 4834077838432 4951911439063
      endpointMark5At100 totalAt102 (by decide)
  have totalAt98 : markedEndpointPart 5 98 167 = 5073004478603 :=
    certifiedMarkedConcat 5 98 2 165
      121093039540 4951911439063 5073004478603
      endpointMark5At98 totalAt100 (by decide)
  have totalAt96 : markedEndpointPart 5 96 169 = 5197505952447 :=
    certifiedMarkedConcat 5 96 2 167
      124501473844 5073004478603 5197505952447
      endpointMark5At96 totalAt98 (by decide)
  have totalAt94 : markedEndpointPart 5 94 171 = 5325589502043 :=
    certifiedMarkedConcat 5 94 2 169
      128083549596 5197505952447 5325589502043
      endpointMark5At94 totalAt96 (by decide)
  have totalAt92 : markedEndpointPart 5 92 173 = 5457435239958 :=
    certifiedMarkedConcat 5 92 2 171
      131845737915 5325589502043 5457435239958
      endpointMark5At92 totalAt94 (by decide)
  have totalAt90 : markedEndpointPart 5 90 175 = 5593229997644 :=
    certifiedMarkedConcat 5 90 2 173
      135794757686 5457435239958 5593229997644
      endpointMark5At90 totalAt92 (by decide)
  have totalAt88 : markedEndpointPart 5 88 177 = 5733200895850 :=
    certifiedMarkedConcat 5 88 2 175
      139970898206 5593229997644 5733200895850
      endpointMark5At88 totalAt90 (by decide)
  have totalAt86 : markedEndpointPart 5 86 179 = 5877596366810 :=
    certifiedMarkedConcat 5 86 2 177
      144395470960 5733200895850 5877596366810
      endpointMark5At86 totalAt88 (by decide)
  have totalAt84 : markedEndpointPart 5 84 181 = 6026678964988 :=
    certifiedMarkedConcat 5 84 2 179
      149082598178 5877596366810 6026678964988
      endpointMark5At84 totalAt86 (by decide)
  have totalAt82 : markedEndpointPart 5 82 183 = 6180713974525 :=
    certifiedMarkedConcat 5 82 2 181
      154035009537 6026678964988 6180713974525
      endpointMark5At82 totalAt84 (by decide)
  have totalAt80 : markedEndpointPart 5 80 185 = 6339962397128 :=
    certifiedMarkedConcat 5 80 2 183
      159248422603 6180713974525 6339962397128
      endpointMark5At80 totalAt82 (by decide)
  have totalAt78 : markedEndpointPart 5 78 187 = 6504696170196 :=
    certifiedMarkedConcat 5 78 2 185
      164733773068 6339962397128 6504696170196
      endpointMark5At78 totalAt80 (by decide)
  have totalAt76 : markedEndpointPart 5 76 189 = 6675204479421 :=
    certifiedMarkedConcat 5 76 2 187
      170508309225 6504696170196 6675204479421
      endpointMark5At76 totalAt78 (by decide)
  have totalAt74 : markedEndpointPart 5 74 191 = 6851798117748 :=
    certifiedMarkedConcat 5 74 2 189
      176593638327 6675204479421 6851798117748
      endpointMark5At74 totalAt76 (by decide)
  have totalAt72 : markedEndpointPart 5 72 193 = 7034812851521 :=
    certifiedMarkedConcat 5 72 2 191
      183014733773 6851798117748 7034812851521
      endpointMark5At72 totalAt74 (by decide)
  have totalAt70 : markedEndpointPart 5 70 195 = 7224612602442 :=
    certifiedMarkedConcat 5 70 2 193
      189799750921 7034812851521 7224612602442
      endpointMark5At70 totalAt72 (by decide)
  have totalAt68 : markedEndpointPart 5 68 197 = 7421592851712 :=
    certifiedMarkedConcat 5 68 2 195
      196980249270 7224612602442 7421592851712
      endpointMark5At68 totalAt70 (by decide)
  have totalAt66 : markedEndpointPart 5 66 199 = 7626184459397 :=
    certifiedMarkedConcat 5 66 2 197
      204591607685 7421592851712 7626184459397
      endpointMark5At66 totalAt68 (by decide)
  have totalAt64 : markedEndpointPart 5 64 201 = 7838858041098 :=
    certifiedMarkedConcat 5 64 2 199
      212673581701 7626184459397 7838858041098
      endpointMark5At64 totalAt66 (by decide)
  have totalAt62 : markedEndpointPart 5 62 203 = 8060138456009 :=
    certifiedMarkedConcat 5 62 2 201
      221280414911 7838858041098 8060138456009
      endpointMark5At62 totalAt64 (by decide)
  have totalAt60 : markedEndpointPart 5 60 205 = 8261308711889 :=
    certifiedMarkedConcat 5 60 2 203
      201170255880 8060138456009 8261308711889
      endpointMark5At60 totalAt62 (by decide)
  exact (markedEndpoint_whole 5).symm.trans totalAt60

private theorem endpointPairTotal5 : analyticPairWord 1 ⟨2, by decide⟩=111765516255 := by
  have totalAt360 : pairEndpointPart 1 ⟨2, by decide⟩ 360 1 = 10121930 :=
    endpointPair5At360
  have totalAt342 : pairEndpointPart 1 ⟨2, by decide⟩ 342 19 = 2198796446 :=
    (pairEndpoint_split 1 ⟨2, by decide⟩ 342 18 1).trans
      ((congrArg₂ (fun x y : ℤ => x+y) endpointPair5At342 totalAt360).trans (by decide))
  have totalAt324 : pairEndpointPart 1 ⟨2, by decide⟩ 324 37 = 8273224403 :=
    (pairEndpoint_split 1 ⟨2, by decide⟩ 324 18 19).trans
      ((congrArg₂ (fun x y : ℤ => x+y) endpointPair5At324 totalAt342).trans (by decide))
  have totalAt306 : pairEndpointPart 1 ⟨2, by decide⟩ 306 55 = 13627134597 :=
    (pairEndpoint_split 1 ⟨2, by decide⟩ 306 18 37).trans
      ((congrArg₂ (fun x y : ℤ => x+y) endpointPair5At306 totalAt324).trans (by decide))
  have totalAt288 : pairEndpointPart 1 ⟨2, by decide⟩ 288 73 = 17082495562 :=
    (pairEndpoint_split 1 ⟨2, by decide⟩ 288 18 55).trans
      ((congrArg₂ (fun x y : ℤ => x+y) endpointPair5At288 totalAt306).trans (by decide))
  have totalAt270 : pairEndpointPart 1 ⟨2, by decide⟩ 270 91 = 24360912145 :=
    (pairEndpoint_split 1 ⟨2, by decide⟩ 270 18 73).trans
      ((congrArg₂ (fun x y : ℤ => x+y) endpointPair5At270 totalAt288).trans (by decide))
  have totalAt252 : pairEndpointPart 1 ⟨2, by decide⟩ 252 109 = 29625493455 :=
    (pairEndpoint_split 1 ⟨2, by decide⟩ 252 18 91).trans
      ((congrArg₂ (fun x y : ℤ => x+y) endpointPair5At252 totalAt270).trans (by decide))
  have totalAt234 : pairEndpointPart 1 ⟨2, by decide⟩ 234 127 = 33689846039 :=
    (pairEndpoint_split 1 ⟨2, by decide⟩ 234 18 109).trans
      ((congrArg₂ (fun x y : ℤ => x+y) endpointPair5At234 totalAt252).trans (by decide))
  have totalAt216 : pairEndpointPart 1 ⟨2, by decide⟩ 216 145 = 41689186622 :=
    (pairEndpoint_split 1 ⟨2, by decide⟩ 216 18 127).trans
      ((congrArg₂ (fun x y : ℤ => x+y) endpointPair5At216 totalAt234).trans (by decide))
  have totalAt198 : pairEndpointPart 1 ⟨2, by decide⟩ 198 163 = 47908250987 :=
    (pairEndpoint_split 1 ⟨2, by decide⟩ 198 18 145).trans
      ((congrArg₂ (fun x y : ℤ => x+y) endpointPair5At198 totalAt216).trans (by decide))
  have totalAt180 : pairEndpointPart 1 ⟨2, by decide⟩ 180 181 = 51654589739 :=
    (pairEndpoint_split 1 ⟨2, by decide⟩ 180 18 163).trans
      ((congrArg₂ (fun x y : ℤ => x+y) endpointPair5At180 totalAt198).trans (by decide))
  have totalAt162 : pairEndpointPart 1 ⟨2, by decide⟩ 162 199 = 59618765927 :=
    (pairEndpoint_split 1 ⟨2, by decide⟩ 162 18 181).trans
      ((congrArg₂ (fun x y : ℤ => x+y) endpointPair5At162 totalAt180).trans (by decide))
  have totalAt144 : pairEndpointPart 1 ⟨2, by decide⟩ 144 217 = 68989490835 :=
    (pairEndpoint_split 1 ⟨2, by decide⟩ 144 18 199).trans
      ((congrArg₂ (fun x y : ℤ => x+y) endpointPair5At144 totalAt162).trans (by decide))
  have totalAt126 : pairEndpointPart 1 ⟨2, by decide⟩ 126 235 = 71720927145 :=
    (pairEndpoint_split 1 ⟨2, by decide⟩ 126 18 217).trans
      ((congrArg₂ (fun x y : ℤ => x+y) endpointPair5At126 totalAt144).trans (by decide))
  have totalAt108 : pairEndpointPart 1 ⟨2, by decide⟩ 108 253 = 78848933631 :=
    (pairEndpoint_split 1 ⟨2, by decide⟩ 108 18 235).trans
      ((congrArg₂ (fun x y : ℤ => x+y) endpointPair5At108 totalAt126).trans (by decide))
  have totalAt90 : pairEndpointPart 1 ⟨2, by decide⟩ 90 271 = 83847967463 :=
    (pairEndpoint_split 1 ⟨2, by decide⟩ 90 18 253).trans
      ((congrArg₂ (fun x y : ℤ => x+y) endpointPair5At90 totalAt108).trans (by decide))
  have totalAt72 : pairEndpointPart 1 ⟨2, by decide⟩ 72 289 = 88148109210 :=
    (pairEndpoint_split 1 ⟨2, by decide⟩ 72 18 271).trans
      ((congrArg₂ (fun x y : ℤ => x+y) endpointPair5At72 totalAt90).trans (by decide))
  have totalAt54 : pairEndpointPart 1 ⟨2, by decide⟩ 54 307 = 96957630065 :=
    (pairEndpoint_split 1 ⟨2, by decide⟩ 54 18 289).trans
      ((congrArg₂ (fun x y : ℤ => x+y) endpointPair5At54 totalAt72).trans (by decide))
  have totalAt36 : pairEndpointPart 1 ⟨2, by decide⟩ 36 325 = 99854551483 :=
    (pairEndpoint_split 1 ⟨2, by decide⟩ 36 18 307).trans
      ((congrArg₂ (fun x y : ℤ => x+y) endpointPair5At36 totalAt54).trans (by decide))
  have totalAt18 : pairEndpointPart 1 ⟨2, by decide⟩ 18 343 = 104079961659 :=
    (pairEndpoint_split 1 ⟨2, by decide⟩ 18 18 325).trans
      ((congrArg₂ (fun x y : ℤ => x+y) endpointPair5At18 totalAt36).trans (by decide))
  have totalAt0 : pairEndpointPart 1 ⟨2, by decide⟩ 0 361 = 111765516255 :=
    (pairEndpoint_split 1 ⟨2, by decide⟩ 0 18 343).trans
      ((congrArg₂ (fun x y : ℤ => x+y) endpointPair5At0 totalAt18).trans (by decide))
  exact (pairEndpoint_whole 1 ⟨2, by decide⟩).symm.trans totalAt0

private theorem checkedCost5 : signedEndpointCost 1 ⟨2, by decide⟩=9388273761370368 := by
  change (1152:ℤ)*((analyticMarkedFor packedPower 5:ℤ)-analyticPairWord 1 ⟨2, by decide⟩)=9388273761370368
  exact (congrArg₂ (fun mark : ℕ => fun refund : ℤ => (1152:ℤ)*((mark:ℤ)-refund))
    endpointMarkTotal5 endpointPairTotal5).trans (by decide)

theorem verified {n : ℕ} (lo : 2^2354 ≤ (n^2+2*n)^4) (hi : (n^2+2*n)^4 < 2^2360) : HoldsAt n :=
  of_four_signed_costs checkedCost0.le checkedCost4.le checkedCost1.le checkedCost5.le lo hi

def intervalStop : ℕ := 63657374260452690195888927762793067532858387302060507832379389042324415617604272068231168

set_option exponentiation.threshold 10000000 in
theorem holdsAt_interval {n : ℕ} (lo : 37850901196460709132132706881483558694803293265430560087659267731750695368993869026928284 ≤ n) (hi : n < intervalStop) : HoldsAt n := by
  have monotone {x y : ℕ} (h : x ≤ y) : (x^2+2*x)^4 ≤ (y^2+2*y)^4 :=
    Nat.pow_le_pow_left (Nat.add_le_add (Nat.pow_le_pow_left h 2) (Nat.mul_le_mul_left 2 h)) 4
  have first : 2^2354 ≤ ((37850901196460709132132706881483558694803293265430560087659267731750695368993869026928284:ℕ)^2+2*(37850901196460709132132706881483558694803293265430560087659267731750695368993869026928284:ℕ))^4 := by decide +kernel
  have last : ((63657374260452690195888927762793067532858387302060507832379389042324415617604272068231167:ℕ)^2+2*63657374260452690195888927762793067532858387302060507832379389042324415617604272068231167)^4 < 2^2360 := by decide +kernel
  have inside : n ≤ 63657374260452690195888927762793067532858387302060507832379389042324415617604272068231167 := Nat.le_of_lt_succ hi
  exact verified (first.trans (monotone lo)) ((monotone inside).trans_lt last)

#print axioms verified
#print axioms holdsAt_interval

end OppermannP2.AdaptiveD9CompactBand2354Through2360
