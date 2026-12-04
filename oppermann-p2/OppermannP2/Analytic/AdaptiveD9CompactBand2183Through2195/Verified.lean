import OppermannP2.Analytic.AdaptiveD9CompactBand2183Through2195.EndpointChunks.Mark53
import OppermannP2.Analytic.AdaptiveD9CompactBand2183Through2195.EndpointChunks.Mark61
import OppermannP2.Analytic.AdaptiveD9CompactBand2183Through2195.EndpointChunks.Mark69
import OppermannP2.Analytic.AdaptiveD9CompactBand2183Through2195.EndpointChunks.Mark77
import OppermannP2.Analytic.AdaptiveD9CompactBand2183Through2195.EndpointChunks.Mark85
import OppermannP2.Analytic.AdaptiveD9CompactBand2183Through2195.EndpointChunks.Mark93
import OppermannP2.Analytic.AdaptiveD9CompactBand2183Through2195.EndpointChunks.Mark101
import OppermannP2.Analytic.AdaptiveD9CompactBand2183Through2195.EndpointChunks.Mark109
import OppermannP2.Analytic.AdaptiveD9CompactBand2183Through2195.EndpointChunks.Mark117
import OppermannP2.Analytic.AdaptiveD9CompactBand2183Through2195.EndpointChunks.Mark125
import OppermannP2.Analytic.AdaptiveD9CompactBand2183Through2195.EndpointChunks.Mark133
import OppermannP2.Analytic.AdaptiveD9CompactBand2183Through2195.EndpointChunks.Mark145
import OppermannP2.Analytic.AdaptiveD9CompactBand2183Through2195.EndpointChunks.Mark157
import OppermannP2.Analytic.AdaptiveD9CompactBand2183Through2195.EndpointChunks.Mark165
import OppermannP2.Analytic.AdaptiveD9CompactBand2183Through2195.EndpointChunks.Mark173
import OppermannP2.Analytic.AdaptiveD9CompactBand2183Through2195.EndpointChunks.Mark181
import OppermannP2.Analytic.AdaptiveD9CompactBand2183Through2195.EndpointChunks.Mark189
import OppermannP2.Analytic.AdaptiveD9CompactBand2183Through2195.EndpointChunks.Mark197
import OppermannP2.Analytic.AdaptiveD9CompactBand2183Through2195.EndpointChunks.Mark205
import OppermannP2.Analytic.AdaptiveD9CompactBand2183Through2195.EndpointChunks.Mark213
import OppermannP2.Analytic.AdaptiveD9CompactBand2183Through2195.EndpointChunks.Mark221
import OppermannP2.Analytic.AdaptiveD9CompactBand2183Through2195.EndpointChunks.Mark229
import OppermannP2.Analytic.AdaptiveD9CompactBand2183Through2195.EndpointChunks.Pair0
import OppermannP2.Analytic.AdaptiveD9CompactBand2183Through2195.EndpointChunks.Pair72
import OppermannP2.Analytic.AdaptiveD9CompactBand2183Through2195.EndpointChunks.Pair144
import OppermannP2.Analytic.AdaptiveD9CompactBand2183Through2195.EndpointChunks.Pair216
import OppermannP2.Analytic.AdaptiveD9CompactBand2183Through2195.EndpointChunks.Pair288
import OppermannP2.Analytic.AdaptiveD9CompactBand2183Through2195.EndpointChunks.Pair360
import OppermannP2.Analytic.AdaptiveD9CompactBand2183Through2195.EndpointChunks.Pair432
import OppermannP2.Analytic.AdaptiveD9CompactBand2183Through2195.EndpointChunks.Pair504
import OppermannP2.Analytic.AdaptiveD9CompactBand2183Through2195.EndpointChunks.Pair576

/-! Generated integer endpoint certificate. -/

namespace OppermannP2.AdaptiveD9CompactBand2183Through2195

set_option Elab.async false
set_option maxHeartbeats 0
set_option maxRecDepth 60000

private theorem certifiedMarkedConcat (k : Fin 12)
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

private theorem endpointMarkTotal0 : analyticMarkedFor packedPower 0=8417566691546 := by
  have totalAt241 : markedEndpointPart 0 241 3 = 49221497390 :=
    endpointMark0At241
  have totalAt237 : markedEndpointPart 0 237 7 = 114724444147 :=
    certifiedMarkedConcat 0 237 4 3
      65502946757 49221497390 114724444147
      endpointMark0At237 totalAt241 (by decide)
  have totalAt233 : markedEndpointPart 0 233 11 = 179783239704 :=
    certifiedMarkedConcat 0 233 4 7
      65058795557 114724444147 179783239704
      endpointMark0At233 totalAt237 (by decide)
  have totalAt229 : markedEndpointPart 0 229 15 = 245115945671 :=
    certifiedMarkedConcat 0 229 4 11
      65332705967 179783239704 245115945671
      endpointMark0At229 totalAt233 (by decide)
  have totalAt227 : markedEndpointPart 0 227 17 = 277666323882 :=
    certifiedMarkedConcat 0 227 2 15
      32550378211 245115945671 277666323882
      endpointMark0At227 totalAt229 (by decide)
  have totalAt225 : markedEndpointPart 0 225 19 = 310337352286 :=
    certifiedMarkedConcat 0 225 2 17
      32671028404 277666323882 310337352286
      endpointMark0At225 totalAt227 (by decide)
  have totalAt223 : markedEndpointPart 0 223 21 = 343124715128 :=
    certifiedMarkedConcat 0 223 2 19
      32787362842 310337352286 343124715128
      endpointMark0At223 totalAt225 (by decide)
  have totalAt221 : markedEndpointPart 0 221 23 = 376061949703 :=
    certifiedMarkedConcat 0 221 2 21
      32937234575 343124715128 376061949703
      endpointMark0At221 totalAt223 (by decide)
  have totalAt219 : markedEndpointPart 0 219 25 = 409194100384 :=
    certifiedMarkedConcat 0 219 2 23
      33132150681 376061949703 409194100384
      endpointMark0At219 totalAt221 (by decide)
  have totalAt217 : markedEndpointPart 0 217 27 = 442443454661 :=
    certifiedMarkedConcat 0 217 2 25
      33249354277 409194100384 442443454661
      endpointMark0At217 totalAt219 (by decide)
  have totalAt215 : markedEndpointPart 0 215 29 = 476102610837 :=
    certifiedMarkedConcat 0 215 2 27
      33659156176 442443454661 476102610837
      endpointMark0At215 totalAt217 (by decide)
  have totalAt213 : markedEndpointPart 0 213 31 = 510536256542 :=
    certifiedMarkedConcat 0 213 2 29
      34433645705 476102610837 510536256542
      endpointMark0At213 totalAt215 (by decide)
  have totalAt211 : markedEndpointPart 0 211 33 = 546016733554 :=
    certifiedMarkedConcat 0 211 2 31
      35480477012 510536256542 546016733554
      endpointMark0At211 totalAt213 (by decide)
  have totalAt209 : markedEndpointPart 0 209 35 = 582641095950 :=
    certifiedMarkedConcat 0 209 2 33
      36624362396 546016733554 582641095950
      endpointMark0At209 totalAt211 (by decide)
  have totalAt207 : markedEndpointPart 0 207 37 = 620457212562 :=
    certifiedMarkedConcat 0 207 2 35
      37816116612 582641095950 620457212562
      endpointMark0At207 totalAt209 (by decide)
  have totalAt205 : markedEndpointPart 0 205 39 = 659410305030 :=
    certifiedMarkedConcat 0 205 2 37
      38953092468 620457212562 659410305030
      endpointMark0At205 totalAt207 (by decide)
  have totalAt203 : markedEndpointPart 0 203 41 = 699527816818 :=
    certifiedMarkedConcat 0 203 2 39
      40117511788 659410305030 699527816818
      endpointMark0At203 totalAt205 (by decide)
  have totalAt201 : markedEndpointPart 0 201 43 = 740742100376 :=
    certifiedMarkedConcat 0 201 2 41
      41214283558 699527816818 740742100376
      endpointMark0At201 totalAt203 (by decide)
  have totalAt199 : markedEndpointPart 0 199 45 = 782961604370 :=
    certifiedMarkedConcat 0 199 2 43
      42219503994 740742100376 782961604370
      endpointMark0At199 totalAt201 (by decide)
  have totalAt197 : markedEndpointPart 0 197 47 = 826153582341 :=
    certifiedMarkedConcat 0 197 2 45
      43191977971 782961604370 826153582341
      endpointMark0At197 totalAt199 (by decide)
  have totalAt195 : markedEndpointPart 0 195 49 = 870341361321 :=
    certifiedMarkedConcat 0 195 2 47
      44187778980 826153582341 870341361321
      endpointMark0At195 totalAt197 (by decide)
  have totalAt193 : markedEndpointPart 0 193 51 = 915596819171 :=
    certifiedMarkedConcat 0 193 2 49
      45255457850 870341361321 915596819171
      endpointMark0At193 totalAt195 (by decide)
  have totalAt191 : markedEndpointPart 0 191 53 = 961914766336 :=
    certifiedMarkedConcat 0 191 2 51
      46317947165 915596819171 961914766336
      endpointMark0At191 totalAt193 (by decide)
  have totalAt189 : markedEndpointPart 0 189 55 = 1009220372401 :=
    certifiedMarkedConcat 0 189 2 53
      47305606065 961914766336 1009220372401
      endpointMark0At189 totalAt191 (by decide)
  have totalAt187 : markedEndpointPart 0 187 57 = 1057543784843 :=
    certifiedMarkedConcat 0 187 2 55
      48323412442 1009220372401 1057543784843
      endpointMark0At187 totalAt189 (by decide)
  have totalAt185 : markedEndpointPart 0 185 59 = 1106854615912 :=
    certifiedMarkedConcat 0 185 2 57
      49310831069 1057543784843 1106854615912
      endpointMark0At185 totalAt187 (by decide)
  have totalAt183 : markedEndpointPart 0 183 61 = 1157236326408 :=
    certifiedMarkedConcat 0 183 2 59
      50381710496 1106854615912 1157236326408
      endpointMark0At183 totalAt185 (by decide)
  have totalAt181 : markedEndpointPart 0 181 63 = 1208665008353 :=
    certifiedMarkedConcat 0 181 2 61
      51428681945 1157236326408 1208665008353
      endpointMark0At181 totalAt183 (by decide)
  have totalAt179 : markedEndpointPart 0 179 65 = 1261128326432 :=
    certifiedMarkedConcat 0 179 2 63
      52463318079 1208665008353 1261128326432
      endpointMark0At179 totalAt181 (by decide)
  have totalAt177 : markedEndpointPart 0 177 67 = 1314718544471 :=
    certifiedMarkedConcat 0 177 2 65
      53590218039 1261128326432 1314718544471
      endpointMark0At177 totalAt179 (by decide)
  have totalAt175 : markedEndpointPart 0 175 69 = 1369349430125 :=
    certifiedMarkedConcat 0 175 2 67
      54630885654 1314718544471 1369349430125
      endpointMark0At175 totalAt177 (by decide)
  have totalAt173 : markedEndpointPart 0 173 71 = 1425098117890 :=
    certifiedMarkedConcat 0 173 2 69
      55748687765 1369349430125 1425098117890
      endpointMark0At173 totalAt175 (by decide)
  have totalAt171 : markedEndpointPart 0 171 73 = 1481951578674 :=
    certifiedMarkedConcat 0 171 2 71
      56853460784 1425098117890 1481951578674
      endpointMark0At171 totalAt173 (by decide)
  have totalAt169 : markedEndpointPart 0 169 75 = 1539903415277 :=
    certifiedMarkedConcat 0 169 2 73
      57951836603 1481951578674 1539903415277
      endpointMark0At169 totalAt171 (by decide)
  have totalAt167 : markedEndpointPart 0 167 77 = 1599042100867 :=
    certifiedMarkedConcat 0 167 2 75
      59138685590 1539903415277 1599042100867
      endpointMark0At167 totalAt169 (by decide)
  have totalAt165 : markedEndpointPart 0 165 79 = 1659293657909 :=
    certifiedMarkedConcat 0 165 2 77
      60251557042 1599042100867 1659293657909
      endpointMark0At165 totalAt167 (by decide)
  have totalAt163 : markedEndpointPart 0 163 81 = 1720787963864 :=
    certifiedMarkedConcat 0 163 2 79
      61494305955 1659293657909 1720787963864
      endpointMark0At163 totalAt165 (by decide)
  have totalAt161 : markedEndpointPart 0 161 83 = 1783414290598 :=
    certifiedMarkedConcat 0 161 2 81
      62626326734 1720787963864 1783414290598
      endpointMark0At161 totalAt163 (by decide)
  have totalAt159 : markedEndpointPart 0 159 85 = 1847342324736 :=
    certifiedMarkedConcat 0 159 2 83
      63928034138 1783414290598 1847342324736
      endpointMark0At159 totalAt161 (by decide)
  have totalAt157 : markedEndpointPart 0 157 87 = 1912427075378 :=
    certifiedMarkedConcat 0 157 2 85
      65084750642 1847342324736 1912427075378
      endpointMark0At157 totalAt159 (by decide)
  have totalAt155 : markedEndpointPart 0 155 89 = 1978721875352 :=
    certifiedMarkedConcat 0 155 2 87
      66294799974 1912427075378 1978721875352
      endpointMark0At155 totalAt157 (by decide)
  have totalAt153 : markedEndpointPart 0 153 91 = 2046357671823 :=
    certifiedMarkedConcat 0 153 2 89
      67635796471 1978721875352 2046357671823
      endpointMark0At153 totalAt155 (by decide)
  have totalAt149 : markedEndpointPart 0 149 95 = 2185457708783 :=
    certifiedMarkedConcat 0 149 4 91
      139100036960 2046357671823 2185457708783
      endpointMark0At149 totalAt153 (by decide)
  have totalAt145 : markedEndpointPart 0 145 99 = 2329919650931 :=
    certifiedMarkedConcat 0 145 4 95
      144461942148 2185457708783 2329919650931
      endpointMark0At145 totalAt149 (by decide)
  have totalAt141 : markedEndpointPart 0 141 103 = 2479427735262 :=
    certifiedMarkedConcat 0 141 4 99
      149508084331 2329919650931 2479427735262
      endpointMark0At141 totalAt145 (by decide)
  have totalAt137 : markedEndpointPart 0 137 107 = 2633170490707 :=
    certifiedMarkedConcat 0 137 4 103
      153742755445 2479427735262 2633170490707
      endpointMark0At137 totalAt141 (by decide)
  have totalAt135 : markedEndpointPart 0 135 109 = 2711663722955 :=
    certifiedMarkedConcat 0 135 2 107
      78493232248 2633170490707 2711663722955
      endpointMark0At135 totalAt137 (by decide)
  have totalAt133 : markedEndpointPart 0 133 111 = 2791168143783 :=
    certifiedMarkedConcat 0 133 2 109
      79504420828 2711663722955 2791168143783
      endpointMark0At133 totalAt135 (by decide)
  have totalAt131 : markedEndpointPart 0 131 113 = 2871887402403 :=
    certifiedMarkedConcat 0 131 2 111
      80719258620 2791168143783 2871887402403
      endpointMark0At131 totalAt133 (by decide)
  have totalAt129 : markedEndpointPart 0 129 115 = 2953724301846 :=
    certifiedMarkedConcat 0 129 2 113
      81836899443 2871887402403 2953724301846
      endpointMark0At129 totalAt131 (by decide)
  have totalAt127 : markedEndpointPart 0 127 117 = 3036948049261 :=
    certifiedMarkedConcat 0 127 2 115
      83223747415 2953724301846 3036948049261
      endpointMark0At127 totalAt129 (by decide)
  have totalAt125 : markedEndpointPart 0 125 119 = 3121615329032 :=
    certifiedMarkedConcat 0 125 2 117
      84667279771 3036948049261 3121615329032
      endpointMark0At125 totalAt127 (by decide)
  have totalAt123 : markedEndpointPart 0 123 121 = 3207824777563 :=
    certifiedMarkedConcat 0 123 2 119
      86209448531 3121615329032 3207824777563
      endpointMark0At123 totalAt125 (by decide)
  have totalAt121 : markedEndpointPart 0 121 123 = 3295775431749 :=
    certifiedMarkedConcat 0 121 2 121
      87950654186 3207824777563 3295775431749
      endpointMark0At121 totalAt123 (by decide)
  have totalAt119 : markedEndpointPart 0 119 125 = 3385450256462 :=
    certifiedMarkedConcat 0 119 2 123
      89674824713 3295775431749 3385450256462
      endpointMark0At119 totalAt121 (by decide)
  have totalAt117 : markedEndpointPart 0 117 127 = 3477091068755 :=
    certifiedMarkedConcat 0 117 2 125
      91640812293 3385450256462 3477091068755
      endpointMark0At117 totalAt119 (by decide)
  have totalAt115 : markedEndpointPart 0 115 129 = 3570714980876 :=
    certifiedMarkedConcat 0 115 2 127
      93623912121 3477091068755 3570714980876
      endpointMark0At115 totalAt117 (by decide)
  have totalAt113 : markedEndpointPart 0 113 131 = 3666537711981 :=
    certifiedMarkedConcat 0 113 2 129
      95822731105 3570714980876 3666537711981
      endpointMark0At113 totalAt115 (by decide)
  have totalAt111 : markedEndpointPart 0 111 133 = 3764647680431 :=
    certifiedMarkedConcat 0 111 2 131
      98109968450 3666537711981 3764647680431
      endpointMark0At111 totalAt113 (by decide)
  have totalAt109 : markedEndpointPart 0 109 135 = 3865161228283 :=
    certifiedMarkedConcat 0 109 2 133
      100513547852 3764647680431 3865161228283
      endpointMark0At109 totalAt111 (by decide)
  have totalAt107 : markedEndpointPart 0 107 137 = 3968261795960 :=
    certifiedMarkedConcat 0 107 2 135
      103100567677 3865161228283 3968261795960
      endpointMark0At107 totalAt109 (by decide)
  have totalAt105 : markedEndpointPart 0 105 139 = 4074001268927 :=
    certifiedMarkedConcat 0 105 2 137
      105739472967 3968261795960 4074001268927
      endpointMark0At105 totalAt107 (by decide)
  have totalAt103 : markedEndpointPart 0 103 141 = 4182598087040 :=
    certifiedMarkedConcat 0 103 2 139
      108596818113 4074001268927 4182598087040
      endpointMark0At103 totalAt105 (by decide)
  have totalAt101 : markedEndpointPart 0 101 143 = 4294167582134 :=
    certifiedMarkedConcat 0 101 2 141
      111569495094 4182598087040 4294167582134
      endpointMark0At101 totalAt103 (by decide)
  have totalAt99 : markedEndpointPart 0 99 145 = 4408854470582 :=
    certifiedMarkedConcat 0 99 2 143
      114686888448 4294167582134 4408854470582
      endpointMark0At99 totalAt101 (by decide)
  have totalAt97 : markedEndpointPart 0 97 147 = 4526829119452 :=
    certifiedMarkedConcat 0 97 2 145
      117974648870 4408854470582 4526829119452
      endpointMark0At97 totalAt99 (by decide)
  have totalAt95 : markedEndpointPart 0 95 149 = 4648251328216 :=
    certifiedMarkedConcat 0 95 2 147
      121422208764 4526829119452 4648251328216
      endpointMark0At95 totalAt97 (by decide)
  have totalAt93 : markedEndpointPart 0 93 151 = 4773329845603 :=
    certifiedMarkedConcat 0 93 2 149
      125078517387 4648251328216 4773329845603
      endpointMark0At93 totalAt95 (by decide)
  have totalAt91 : markedEndpointPart 0 91 153 = 4902196602281 :=
    certifiedMarkedConcat 0 91 2 151
      128866756678 4773329845603 4902196602281
      endpointMark0At91 totalAt93 (by decide)
  have totalAt89 : markedEndpointPart 0 89 155 = 5035123195860 :=
    certifiedMarkedConcat 0 89 2 153
      132926593579 4902196602281 5035123195860
      endpointMark0At89 totalAt91 (by decide)
  have totalAt87 : markedEndpointPart 0 87 157 = 5172246589580 :=
    certifiedMarkedConcat 0 87 2 155
      137123393720 5035123195860 5172246589580
      endpointMark0At87 totalAt89 (by decide)
  have totalAt85 : markedEndpointPart 0 85 159 = 5313820506307 :=
    certifiedMarkedConcat 0 85 2 157
      141573916727 5172246589580 5313820506307
      endpointMark0At85 totalAt87 (by decide)
  have totalAt83 : markedEndpointPart 0 83 161 = 5460069770635 :=
    certifiedMarkedConcat 0 83 2 159
      146249264328 5313820506307 5460069770635
      endpointMark0At83 totalAt85 (by decide)
  have totalAt81 : markedEndpointPart 0 81 163 = 5611254887544 :=
    certifiedMarkedConcat 0 81 2 161
      151185116909 5460069770635 5611254887544
      endpointMark0At81 totalAt83 (by decide)
  have totalAt79 : markedEndpointPart 0 79 165 = 5767703939557 :=
    certifiedMarkedConcat 0 79 2 163
      156449052013 5611254887544 5767703939557
      endpointMark0At79 totalAt81 (by decide)
  have totalAt77 : markedEndpointPart 0 77 167 = 5929701266662 :=
    certifiedMarkedConcat 0 77 2 165
      161997327105 5767703939557 5929701266662
      endpointMark0At77 totalAt79 (by decide)
  have totalAt75 : markedEndpointPart 0 75 169 = 6097589127481 :=
    certifiedMarkedConcat 0 75 2 167
      167887860819 5929701266662 6097589127481
      endpointMark0At75 totalAt77 (by decide)
  have totalAt73 : markedEndpointPart 0 73 171 = 6271707120693 :=
    certifiedMarkedConcat 0 73 2 169
      174117993212 6097589127481 6271707120693
      endpointMark0At73 totalAt75 (by decide)
  have totalAt71 : markedEndpointPart 0 71 173 = 6452410964968 :=
    certifiedMarkedConcat 0 71 2 171
      180703844275 6271707120693 6452410964968
      endpointMark0At71 totalAt73 (by decide)
  have totalAt69 : markedEndpointPart 0 69 175 = 6640082062930 :=
    certifiedMarkedConcat 0 69 2 173
      187671097962 6452410964968 6640082062930
      endpointMark0At69 totalAt71 (by decide)
  have totalAt67 : markedEndpointPart 0 67 177 = 6835133485790 :=
    certifiedMarkedConcat 0 67 2 175
      195051422860 6640082062930 6835133485790
      endpointMark0At67 totalAt69 (by decide)
  have totalAt65 : markedEndpointPart 0 65 179 = 7038015104115 :=
    certifiedMarkedConcat 0 65 2 177
      202881618325 6835133485790 7038015104115
      endpointMark0At65 totalAt67 (by decide)
  have totalAt63 : markedEndpointPart 0 63 181 = 7249218682683 :=
    certifiedMarkedConcat 0 63 2 179
      211203578568 7038015104115 7249218682683
      endpointMark0At63 totalAt65 (by decide)
  have totalAt61 : markedEndpointPart 0 61 183 = 7469283474423 :=
    certifiedMarkedConcat 0 61 2 181
      220064791740 7249218682683 7469283474423
      endpointMark0At61 totalAt63 (by decide)
  have totalAt59 : markedEndpointPart 0 59 185 = 7698802624377 :=
    certifiedMarkedConcat 0 59 2 183
      229519149954 7469283474423 7698802624377
      endpointMark0At59 totalAt61 (by decide)
  have totalAt57 : markedEndpointPart 0 57 187 = 7938430648494 :=
    certifiedMarkedConcat 0 57 2 185
      239628024117 7698802624377 7938430648494
      endpointMark0At57 totalAt59 (by decide)
  have totalAt55 : markedEndpointPart 0 55 189 = 8188892247510 :=
    certifiedMarkedConcat 0 55 2 187
      250461599016 7938430648494 8188892247510
      endpointMark0At55 totalAt57 (by decide)
  have totalAt53 : markedEndpointPart 0 53 191 = 8417566691546 :=
    certifiedMarkedConcat 0 53 2 189
      228674444036 8188892247510 8417566691546
      endpointMark0At53 totalAt55 (by decide)
  exact (markedEndpoint_whole 0).symm.trans totalAt53

private theorem endpointPairTotal0 : analyticPairWord 0 ⟨0, by decide⟩=253092922246 := by
  have totalAt630 : pairEndpointPart 0 ⟨0, by decide⟩ 630 1 = 19579642 :=
    endpointPair0At630
  have totalAt612 : pairEndpointPart 0 ⟨0, by decide⟩ 612 19 = 2841356233 :=
    (pairEndpoint_split 0 ⟨0, by decide⟩ 612 18 1).trans
      ((congrArg₂ (fun x y : ℤ => x+y) endpointPair0At612 totalAt630).trans (by decide))
  have totalAt594 : pairEndpointPart 0 ⟨0, by decide⟩ 594 37 = 6065178570 :=
    (pairEndpoint_split 0 ⟨0, by decide⟩ 594 18 19).trans
      ((congrArg₂ (fun x y : ℤ => x+y) endpointPair0At594 totalAt612).trans (by decide))
  have totalAt576 : pairEndpointPart 0 ⟨0, by decide⟩ 576 55 = 11519105163 :=
    (pairEndpoint_split 0 ⟨0, by decide⟩ 576 18 37).trans
      ((congrArg₂ (fun x y : ℤ => x+y) endpointPair0At576 totalAt594).trans (by decide))
  have totalAt558 : pairEndpointPart 0 ⟨0, by decide⟩ 558 73 = 14350158371 :=
    (pairEndpoint_split 0 ⟨0, by decide⟩ 558 18 55).trans
      ((congrArg₂ (fun x y : ℤ => x+y) endpointPair0At558 totalAt576).trans (by decide))
  have totalAt540 : pairEndpointPart 0 ⟨0, by decide⟩ 540 91 = 20035134936 :=
    (pairEndpoint_split 0 ⟨0, by decide⟩ 540 18 73).trans
      ((congrArg₂ (fun x y : ℤ => x+y) endpointPair0At540 totalAt558).trans (by decide))
  have totalAt522 : pairEndpointPart 0 ⟨0, by decide⟩ 522 109 = 23844767103 :=
    (pairEndpoint_split 0 ⟨0, by decide⟩ 522 18 91).trans
      ((congrArg₂ (fun x y : ℤ => x+y) endpointPair0At522 totalAt540).trans (by decide))
  have totalAt504 : pairEndpointPart 0 ⟨0, by decide⟩ 504 127 = 30368802911 :=
    (pairEndpoint_split 0 ⟨0, by decide⟩ 504 18 109).trans
      ((congrArg₂ (fun x y : ℤ => x+y) endpointPair0At504 totalAt522).trans (by decide))
  have totalAt486 : pairEndpointPart 0 ⟨0, by decide⟩ 486 145 = 34349076168 :=
    (pairEndpoint_split 0 ⟨0, by decide⟩ 486 18 127).trans
      ((congrArg₂ (fun x y : ℤ => x+y) endpointPair0At486 totalAt504).trans (by decide))
  have totalAt468 : pairEndpointPart 0 ⟨0, by decide⟩ 468 163 = 42796027769 :=
    (pairEndpoint_split 0 ⟨0, by decide⟩ 468 18 145).trans
      ((congrArg₂ (fun x y : ℤ => x+y) endpointPair0At468 totalAt486).trans (by decide))
  have totalAt450 : pairEndpointPart 0 ⟨0, by decide⟩ 450 181 = 45839254384 :=
    (pairEndpoint_split 0 ⟨0, by decide⟩ 450 18 163).trans
      ((congrArg₂ (fun x y : ℤ => x+y) endpointPair0At450 totalAt468).trans (by decide))
  have totalAt432 : pairEndpointPart 0 ⟨0, by decide⟩ 432 199 = 54427546980 :=
    (pairEndpoint_split 0 ⟨0, by decide⟩ 432 18 181).trans
      ((congrArg₂ (fun x y : ℤ => x+y) endpointPair0At432 totalAt450).trans (by decide))
  have totalAt414 : pairEndpointPart 0 ⟨0, by decide⟩ 414 217 = 59302647790 :=
    (pairEndpoint_split 0 ⟨0, by decide⟩ 414 18 199).trans
      ((congrArg₂ (fun x y : ℤ => x+y) endpointPair0At414 totalAt432).trans (by decide))
  have totalAt396 : pairEndpointPart 0 ⟨0, by decide⟩ 396 235 = 65754350345 :=
    (pairEndpoint_split 0 ⟨0, by decide⟩ 396 18 217).trans
      ((congrArg₂ (fun x y : ℤ => x+y) endpointPair0At396 totalAt414).trans (by decide))
  have totalAt378 : pairEndpointPart 0 ⟨0, by decide⟩ 378 253 = 76024948513 :=
    (pairEndpoint_split 0 ⟨0, by decide⟩ 378 18 235).trans
      ((congrArg₂ (fun x y : ℤ => x+y) endpointPair0At378 totalAt396).trans (by decide))
  have totalAt360 : pairEndpointPart 0 ⟨0, by decide⟩ 360 271 = 79402541230 :=
    (pairEndpoint_split 0 ⟨0, by decide⟩ 360 18 253).trans
      ((congrArg₂ (fun x y : ℤ => x+y) endpointPair0At360 totalAt378).trans (by decide))
  have totalAt342 : pairEndpointPart 0 ⟨0, by decide⟩ 342 289 = 88365512362 :=
    (pairEndpoint_split 0 ⟨0, by decide⟩ 342 18 271).trans
      ((congrArg₂ (fun x y : ℤ => x+y) endpointPair0At342 totalAt360).trans (by decide))
  have totalAt324 : pairEndpointPart 0 ⟨0, by decide⟩ 324 307 = 97561390757 :=
    (pairEndpoint_split 0 ⟨0, by decide⟩ 324 18 289).trans
      ((congrArg₂ (fun x y : ℤ => x+y) endpointPair0At324 totalAt342).trans (by decide))
  have totalAt306 : pairEndpointPart 0 ⟨0, by decide⟩ 306 325 = 102234900886 :=
    (pairEndpoint_split 0 ⟨0, by decide⟩ 306 18 307).trans
      ((congrArg₂ (fun x y : ℤ => x+y) endpointPair0At306 totalAt324).trans (by decide))
  have totalAt288 : pairEndpointPart 0 ⟨0, by decide⟩ 288 343 = 112954012121 :=
    (pairEndpoint_split 0 ⟨0, by decide⟩ 288 18 325).trans
      ((congrArg₂ (fun x y : ℤ => x+y) endpointPair0At288 totalAt306).trans (by decide))
  have totalAt270 : pairEndpointPart 0 ⟨0, by decide⟩ 270 361 = 120728732893 :=
    (pairEndpoint_split 0 ⟨0, by decide⟩ 270 18 343).trans
      ((congrArg₂ (fun x y : ℤ => x+y) endpointPair0At270 totalAt288).trans (by decide))
  have totalAt252 : pairEndpointPart 0 ⟨0, by decide⟩ 252 379 = 126185204613 :=
    (pairEndpoint_split 0 ⟨0, by decide⟩ 252 18 361).trans
      ((congrArg₂ (fun x y : ℤ => x+y) endpointPair0At252 totalAt270).trans (by decide))
  have totalAt234 : pairEndpointPart 0 ⟨0, by decide⟩ 234 397 = 137848558395 :=
    (pairEndpoint_split 0 ⟨0, by decide⟩ 234 18 379).trans
      ((congrArg₂ (fun x y : ℤ => x+y) endpointPair0At234 totalAt252).trans (by decide))
  have totalAt216 : pairEndpointPart 0 ⟨0, by decide⟩ 216 415 = 145358923018 :=
    (pairEndpoint_split 0 ⟨0, by decide⟩ 216 18 397).trans
      ((congrArg₂ (fun x y : ℤ => x+y) endpointPair0At216 totalAt234).trans (by decide))
  have totalAt198 : pairEndpointPart 0 ⟨0, by decide⟩ 198 433 = 151341335893 :=
    (pairEndpoint_split 0 ⟨0, by decide⟩ 198 18 415).trans
      ((congrArg₂ (fun x y : ℤ => x+y) endpointPair0At198 totalAt216).trans (by decide))
  have totalAt180 : pairEndpointPart 0 ⟨0, by decide⟩ 180 451 = 163693458709 :=
    (pairEndpoint_split 0 ⟨0, by decide⟩ 180 18 433).trans
      ((congrArg₂ (fun x y : ℤ => x+y) endpointPair0At180 totalAt198).trans (by decide))
  have totalAt162 : pairEndpointPart 0 ⟨0, by decide⟩ 162 469 = 171508463019 :=
    (pairEndpoint_split 0 ⟨0, by decide⟩ 162 18 451).trans
      ((congrArg₂ (fun x y : ℤ => x+y) endpointPair0At162 totalAt180).trans (by decide))
  have totalAt144 : pairEndpointPart 0 ⟨0, by decide⟩ 144 487 = 177391465332 :=
    (pairEndpoint_split 0 ⟨0, by decide⟩ 144 18 469).trans
      ((congrArg₂ (fun x y : ℤ => x+y) endpointPair0At144 totalAt162).trans (by decide))
  have totalAt126 : pairEndpointPart 0 ⟨0, by decide⟩ 126 505 = 189526669008 :=
    (pairEndpoint_split 0 ⟨0, by decide⟩ 126 18 487).trans
      ((congrArg₂ (fun x y : ℤ => x+y) endpointPair0At126 totalAt144).trans (by decide))
  have totalAt108 : pairEndpointPart 0 ⟨0, by decide⟩ 108 523 = 199209561029 :=
    (pairEndpoint_split 0 ⟨0, by decide⟩ 108 18 505).trans
      ((congrArg₂ (fun x y : ℤ => x+y) endpointPair0At108 totalAt126).trans (by decide))
  have totalAt90 : pairEndpointPart 0 ⟨0, by decide⟩ 90 541 = 204704621566 :=
    (pairEndpoint_split 0 ⟨0, by decide⟩ 90 18 523).trans
      ((congrArg₂ (fun x y : ℤ => x+y) endpointPair0At90 totalAt108).trans (by decide))
  have totalAt72 : pairEndpointPart 0 ⟨0, by decide⟩ 72 559 = 216360060397 :=
    (pairEndpoint_split 0 ⟨0, by decide⟩ 72 18 541).trans
      ((congrArg₂ (fun x y : ℤ => x+y) endpointPair0At72 totalAt90).trans (by decide))
  have totalAt54 : pairEndpointPart 0 ⟨0, by decide⟩ 54 577 = 228626640923 :=
    (pairEndpoint_split 0 ⟨0, by decide⟩ 54 18 559).trans
      ((congrArg₂ (fun x y : ℤ => x+y) endpointPair0At54 totalAt72).trans (by decide))
  have totalAt36 : pairEndpointPart 0 ⟨0, by decide⟩ 36 595 = 231995235636 :=
    (pairEndpoint_split 0 ⟨0, by decide⟩ 36 18 577).trans
      ((congrArg₂ (fun x y : ℤ => x+y) endpointPair0At36 totalAt54).trans (by decide))
  have totalAt18 : pairEndpointPart 0 ⟨0, by decide⟩ 18 613 = 239727063330 :=
    (pairEndpoint_split 0 ⟨0, by decide⟩ 18 18 595).trans
      ((congrArg₂ (fun x y : ℤ => x+y) endpointPair0At18 totalAt36).trans (by decide))
  have totalAt0 : pairEndpointPart 0 ⟨0, by decide⟩ 0 631 = 253092922246 :=
    (pairEndpoint_split 0 ⟨0, by decide⟩ 0 18 613).trans
      ((congrArg₂ (fun x y : ℤ => x+y) endpointPair0At0 totalAt18).trans (by decide))
  exact (pairEndpoint_whole 0 ⟨0, by decide⟩).symm.trans totalAt0

private theorem checkedCost0 : signedEndpointCost 0 ⟨0, by decide⟩=8719657985612400 := by
  change (1068:ℤ)*((analyticMarkedFor packedPower 0:ℤ)-analyticPairWord 0 ⟨0, by decide⟩)=8719657985612400
  exact (congrArg₂ (fun mark : ℕ => fun refund : ℤ => (1068:ℤ)*((mark:ℤ)-refund))
    endpointMarkTotal0 endpointPairTotal0).trans (by decide)

private theorem endpointMarkTotal10 : analyticMarkedFor packedPower 10=8424188378084 := by
  have totalAt241 : markedEndpointPart 10 241 3 = 48527056898 :=
    endpointMark10At241
  have totalAt237 : markedEndpointPart 10 237 7 = 112898649447 :=
    certifiedMarkedConcat 10 237 4 3
      64371592549 48527056898 112898649447
      endpointMark10At237 totalAt241 (by decide)
  have totalAt233 : markedEndpointPart 10 233 11 = 177263690126 :=
    certifiedMarkedConcat 10 233 4 7
      64365040679 112898649447 177263690126
      endpointMark10At233 totalAt237 (by decide)
  have totalAt229 : markedEndpointPart 10 229 15 = 241604536308 :=
    certifiedMarkedConcat 10 229 4 11
      64340846182 177263690126 241604536308
      endpointMark10At229 totalAt233 (by decide)
  have totalAt227 : markedEndpointPart 10 227 17 = 273984997190 :=
    certifiedMarkedConcat 10 227 2 15
      32380460882 241604536308 273984997190
      endpointMark10At227 totalAt229 (by decide)
  have totalAt225 : markedEndpointPart 10 225 19 = 306420203007 :=
    certifiedMarkedConcat 10 225 2 17
      32435205817 273984997190 306420203007
      endpointMark10At225 totalAt227 (by decide)
  have totalAt223 : markedEndpointPart 10 223 21 = 338933142759 :=
    certifiedMarkedConcat 10 223 2 19
      32512939752 306420203007 338933142759
      endpointMark10At223 totalAt225 (by decide)
  have totalAt221 : markedEndpointPart 10 221 23 = 371549460488 :=
    certifiedMarkedConcat 10 221 2 21
      32616317729 338933142759 371549460488
      endpointMark10At221 totalAt223 (by decide)
  have totalAt219 : markedEndpointPart 10 219 25 = 404304125942 :=
    certifiedMarkedConcat 10 219 2 23
      32754665454 371549460488 404304125942
      endpointMark10At219 totalAt221 (by decide)
  have totalAt217 : markedEndpointPart 10 217 27 = 437393386021 :=
    certifiedMarkedConcat 10 217 2 25
      33089260079 404304125942 437393386021
      endpointMark10At217 totalAt219 (by decide)
  have totalAt215 : markedEndpointPart 10 215 29 = 471058112568 :=
    certifiedMarkedConcat 10 215 2 27
      33664726547 437393386021 471058112568
      endpointMark10At215 totalAt217 (by decide)
  have totalAt213 : markedEndpointPart 10 213 31 = 505654195050 :=
    certifiedMarkedConcat 10 213 2 29
      34596082482 471058112568 505654195050
      endpointMark10At213 totalAt215 (by decide)
  have totalAt211 : markedEndpointPart 10 211 33 = 541303761469 :=
    certifiedMarkedConcat 10 211 2 31
      35649566419 505654195050 541303761469
      endpointMark10At211 totalAt213 (by decide)
  have totalAt209 : markedEndpointPart 10 209 35 = 578134395348 :=
    certifiedMarkedConcat 10 209 2 33
      36830633879 541303761469 578134395348
      endpointMark10At209 totalAt211 (by decide)
  have totalAt207 : markedEndpointPart 10 207 37 = 616167025323 :=
    certifiedMarkedConcat 10 207 2 35
      38032629975 578134395348 616167025323
      endpointMark10At207 totalAt209 (by decide)
  have totalAt205 : markedEndpointPart 10 205 39 = 655371920725 :=
    certifiedMarkedConcat 10 205 2 37
      39204895402 616167025323 655371920725
      endpointMark10At205 totalAt207 (by decide)
  have totalAt203 : markedEndpointPart 10 203 41 = 695665219169 :=
    certifiedMarkedConcat 10 203 2 39
      40293298444 655371920725 695665219169
      endpointMark10At203 totalAt205 (by decide)
  have totalAt201 : markedEndpointPart 10 201 43 = 737015680026 :=
    certifiedMarkedConcat 10 201 2 41
      41350460857 695665219169 737015680026
      endpointMark10At201 totalAt203 (by decide)
  have totalAt199 : markedEndpointPart 10 199 45 = 779369844458 :=
    certifiedMarkedConcat 10 199 2 43
      42354164432 737015680026 779369844458
      endpointMark10At199 totalAt201 (by decide)
  have totalAt197 : markedEndpointPart 10 197 47 = 822716282584 :=
    certifiedMarkedConcat 10 197 2 45
      43346438126 779369844458 822716282584
      endpointMark10At197 totalAt199 (by decide)
  have totalAt195 : markedEndpointPart 10 195 49 = 867176694231 :=
    certifiedMarkedConcat 10 195 2 47
      44460411647 822716282584 867176694231
      endpointMark10At195 totalAt197 (by decide)
  have totalAt193 : markedEndpointPart 10 193 51 = 912688133320 :=
    certifiedMarkedConcat 10 193 2 49
      45511439089 867176694231 912688133320
      endpointMark10At193 totalAt195 (by decide)
  have totalAt191 : markedEndpointPart 10 191 53 = 959250107888 :=
    certifiedMarkedConcat 10 191 2 51
      46561974568 912688133320 959250107888
      endpointMark10At191 totalAt193 (by decide)
  have totalAt189 : markedEndpointPart 10 189 55 = 1006717072082 :=
    certifiedMarkedConcat 10 189 2 53
      47466964194 959250107888 1006717072082
      endpointMark10At189 totalAt191 (by decide)
  have totalAt187 : markedEndpointPart 10 187 57 = 1055324824323 :=
    certifiedMarkedConcat 10 187 2 55
      48607752241 1006717072082 1055324824323
      endpointMark10At187 totalAt189 (by decide)
  have totalAt185 : markedEndpointPart 10 185 59 = 1104843393221 :=
    certifiedMarkedConcat 10 185 2 57
      49518568898 1055324824323 1104843393221
      endpointMark10At185 totalAt187 (by decide)
  have totalAt183 : markedEndpointPart 10 183 61 = 1155429468985 :=
    certifiedMarkedConcat 10 183 2 59
      50586075764 1104843393221 1155429468985
      endpointMark10At183 totalAt185 (by decide)
  have totalAt181 : markedEndpointPart 10 181 63 = 1207077363507 :=
    certifiedMarkedConcat 10 181 2 61
      51647894522 1155429468985 1207077363507
      endpointMark10At181 totalAt183 (by decide)
  have totalAt179 : markedEndpointPart 10 179 65 = 1259670132281 :=
    certifiedMarkedConcat 10 179 2 63
      52592768774 1207077363507 1259670132281
      endpointMark10At179 totalAt181 (by decide)
  have totalAt177 : markedEndpointPart 10 177 67 = 1313489751707 :=
    certifiedMarkedConcat 10 177 2 65
      53819619426 1259670132281 1313489751707
      endpointMark10At177 totalAt179 (by decide)
  have totalAt175 : markedEndpointPart 10 175 69 = 1368267292491 :=
    certifiedMarkedConcat 10 175 2 67
      54777540784 1313489751707 1368267292491
      endpointMark10At175 totalAt177 (by decide)
  have totalAt173 : markedEndpointPart 10 173 71 = 1424165678092 :=
    certifiedMarkedConcat 10 173 2 69
      55898385601 1368267292491 1424165678092
      endpointMark10At173 totalAt175 (by decide)
  have totalAt171 : markedEndpointPart 10 171 73 = 1481181999389 :=
    certifiedMarkedConcat 10 171 2 71
      57016321297 1424165678092 1481181999389
      endpointMark10At171 totalAt173 (by decide)
  have totalAt169 : markedEndpointPart 10 169 75 = 1539204479835 :=
    certifiedMarkedConcat 10 169 2 73
      58022480446 1481181999389 1539204479835
      endpointMark10At169 totalAt171 (by decide)
  have totalAt167 : markedEndpointPart 10 167 77 = 1598520379204 :=
    certifiedMarkedConcat 10 167 2 75
      59315899369 1539204479835 1598520379204
      endpointMark10At167 totalAt169 (by decide)
  have totalAt165 : markedEndpointPart 10 165 79 = 1658864210748 :=
    certifiedMarkedConcat 10 165 2 77
      60343831544 1598520379204 1658864210748
      endpointMark10At165 totalAt167 (by decide)
  have totalAt163 : markedEndpointPart 10 163 81 = 1720548599255 :=
    certifiedMarkedConcat 10 163 2 79
      61684388507 1658864210748 1720548599255
      endpointMark10At163 totalAt165 (by decide)
  have totalAt161 : markedEndpointPart 10 161 83 = 1783287363191 :=
    certifiedMarkedConcat 10 161 2 81
      62738763936 1720548599255 1783287363191
      endpointMark10At161 totalAt163 (by decide)
  have totalAt159 : markedEndpointPart 10 159 85 = 1847417380769 :=
    certifiedMarkedConcat 10 159 2 83
      64130017578 1783287363191 1847417380769
      endpointMark10At159 totalAt161 (by decide)
  have totalAt157 : markedEndpointPart 10 157 87 = 1912632435597 :=
    certifiedMarkedConcat 10 157 2 85
      65215054828 1847417380769 1912632435597
      endpointMark10At157 totalAt159 (by decide)
  have totalAt155 : markedEndpointPart 10 155 89 = 1978968547150 :=
    certifiedMarkedConcat 10 155 2 87
      66336111553 1912632435597 1978968547150
      endpointMark10At155 totalAt157 (by decide)
  have totalAt153 : markedEndpointPart 10 153 91 = 2046750674980 :=
    certifiedMarkedConcat 10 153 2 89
      67782127830 1978968547150 2046750674980
      endpointMark10At153 totalAt155 (by decide)
  have totalAt149 : markedEndpointPart 10 149 95 = 2185981301292 :=
    certifiedMarkedConcat 10 149 4 91
      139230626312 2046750674980 2185981301292
      endpointMark10At149 totalAt153 (by decide)
  have totalAt145 : markedEndpointPart 10 145 99 = 2330523599343 :=
    certifiedMarkedConcat 10 145 4 95
      144542298051 2185981301292 2330523599343
      endpointMark10At145 totalAt149 (by decide)
  have totalAt141 : markedEndpointPart 10 141 103 = 2480084599168 :=
    certifiedMarkedConcat 10 141 4 99
      149560999825 2330523599343 2480084599168
      endpointMark10At141 totalAt145 (by decide)
  have totalAt137 : markedEndpointPart 10 137 107 = 2633860583163 :=
    certifiedMarkedConcat 10 137 4 103
      153775983995 2480084599168 2633860583163
      endpointMark10At137 totalAt141 (by decide)
  have totalAt135 : markedEndpointPart 10 135 109 = 2712401991821 :=
    certifiedMarkedConcat 10 135 2 107
      78541408658 2633860583163 2712401991821
      endpointMark10At135 totalAt137 (by decide)
  have totalAt133 : markedEndpointPart 10 133 111 = 2791863391372 :=
    certifiedMarkedConcat 10 133 2 109
      79461399551 2712401991821 2791863391372
      endpointMark10At133 totalAt135 (by decide)
  have totalAt131 : markedEndpointPart 10 131 113 = 2872618473972 :=
    certifiedMarkedConcat 10 131 2 111
      80755082600 2791863391372 2872618473972
      endpointMark10At131 totalAt133 (by decide)
  have totalAt129 : markedEndpointPart 10 129 115 = 2954414404750 :=
    certifiedMarkedConcat 10 129 2 113
      81795930778 2872618473972 2954414404750
      endpointMark10At129 totalAt131 (by decide)
  have totalAt127 : markedEndpointPart 10 127 117 = 3037681900330 :=
    certifiedMarkedConcat 10 127 2 115
      83267495580 2954414404750 3037681900330
      endpointMark10At127 totalAt129 (by decide)
  have totalAt125 : markedEndpointPart 10 125 119 = 3122394588791 :=
    certifiedMarkedConcat 10 125 2 117
      84712688461 3037681900330 3122394588791
      endpointMark10At125 totalAt127 (by decide)
  have totalAt123 : markedEndpointPart 10 123 121 = 3208657554889 :=
    certifiedMarkedConcat 10 123 2 119
      86262966098 3122394588791 3208657554889
      endpointMark10At123 totalAt125 (by decide)
  have totalAt121 : markedEndpointPart 10 121 123 = 3296723418855 :=
    certifiedMarkedConcat 10 121 2 121
      88065863966 3208657554889 3296723418855
      endpointMark10At121 totalAt123 (by decide)
  have totalAt119 : markedEndpointPart 10 119 125 = 3386461562564 :=
    certifiedMarkedConcat 10 119 2 123
      89738143709 3296723418855 3386461562564
      endpointMark10At119 totalAt121 (by decide)
  have totalAt117 : markedEndpointPart 10 117 127 = 3478224107057 :=
    certifiedMarkedConcat 10 117 2 125
      91762544493 3386461562564 3478224107057
      endpointMark10At117 totalAt119 (by decide)
  have totalAt115 : markedEndpointPart 10 115 129 = 3571921108541 :=
    certifiedMarkedConcat 10 115 2 127
      93697001484 3478224107057 3571921108541
      endpointMark10At115 totalAt117 (by decide)
  have totalAt113 : markedEndpointPart 10 113 131 = 3667872269665 :=
    certifiedMarkedConcat 10 113 2 129
      95951161124 3571921108541 3667872269665
      endpointMark10At113 totalAt115 (by decide)
  have totalAt111 : markedEndpointPart 10 111 133 = 3766111872262 :=
    certifiedMarkedConcat 10 111 2 131
      98239602597 3667872269665 3766111872262
      endpointMark10At111 totalAt113 (by decide)
  have totalAt109 : markedEndpointPart 10 109 135 = 3866760595024 :=
    certifiedMarkedConcat 10 109 2 133
      100648722762 3766111872262 3866760595024
      endpointMark10At109 totalAt111 (by decide)
  have totalAt107 : markedEndpointPart 10 107 137 = 3970036916715 :=
    certifiedMarkedConcat 10 107 2 135
      103276321691 3866760595024 3970036916715
      endpointMark10At107 totalAt109 (by decide)
  have totalAt105 : markedEndpointPart 10 105 139 = 4075918556540 :=
    certifiedMarkedConcat 10 105 2 137
      105881639825 3970036916715 4075918556540
      endpointMark10At105 totalAt107 (by decide)
  have totalAt103 : markedEndpointPart 10 103 141 = 4184696351340 :=
    certifiedMarkedConcat 10 103 2 139
      108777794800 4075918556540 4184696351340
      endpointMark10At103 totalAt105 (by decide)
  have totalAt101 : markedEndpointPart 10 101 143 = 4296448052611 :=
    certifiedMarkedConcat 10 101 2 141
      111751701271 4184696351340 4296448052611
      endpointMark10At101 totalAt103 (by decide)
  have totalAt99 : markedEndpointPart 10 99 145 = 4411321360223 :=
    certifiedMarkedConcat 10 99 2 143
      114873307612 4296448052611 4411321360223
      endpointMark10At99 totalAt101 (by decide)
  have totalAt97 : markedEndpointPart 10 97 147 = 4529483578402 :=
    certifiedMarkedConcat 10 97 2 145
      118162218179 4411321360223 4529483578402
      endpointMark10At97 totalAt99 (by decide)
  have totalAt95 : markedEndpointPart 10 95 149 = 4651097317734 :=
    certifiedMarkedConcat 10 95 2 147
      121613739332 4529483578402 4651097317734
      endpointMark10At95 totalAt97 (by decide)
  have totalAt93 : markedEndpointPart 10 93 151 = 4776394100255 :=
    certifiedMarkedConcat 10 93 2 149
      125296782521 4651097317734 4776394100255
      endpointMark10At93 totalAt95 (by decide)
  have totalAt91 : markedEndpointPart 10 91 153 = 4905457219968 :=
    certifiedMarkedConcat 10 91 2 151
      129063119713 4776394100255 4905457219968
      endpointMark10At91 totalAt93 (by decide)
  have totalAt89 : markedEndpointPart 10 89 155 = 5038527572100 :=
    certifiedMarkedConcat 10 89 2 153
      133070352132 4905457219968 5038527572100
      endpointMark10At89 totalAt91 (by decide)
  have totalAt87 : markedEndpointPart 10 87 157 = 5175810904945 :=
    certifiedMarkedConcat 10 87 2 155
      137283332845 5038527572100 5175810904945
      endpointMark10At87 totalAt89 (by decide)
  have totalAt85 : markedEndpointPart 10 85 159 = 5317515632617 :=
    certifiedMarkedConcat 10 85 2 157
      141704727672 5175810904945 5317515632617
      endpointMark10At85 totalAt87 (by decide)
  have totalAt83 : markedEndpointPart 10 83 161 = 5463899547077 :=
    certifiedMarkedConcat 10 83 2 159
      146383914460 5317515632617 5463899547077
      endpointMark10At83 totalAt85 (by decide)
  have totalAt81 : markedEndpointPart 10 81 163 = 5615241813768 :=
    certifiedMarkedConcat 10 81 2 161
      151342266691 5463899547077 5615241813768
      endpointMark10At81 totalAt83 (by decide)
  have totalAt79 : markedEndpointPart 10 79 165 = 5771831900408 :=
    certifiedMarkedConcat 10 79 2 163
      156590086640 5615241813768 5771831900408
      endpointMark10At79 totalAt81 (by decide)
  have totalAt77 : markedEndpointPart 10 77 167 = 5934005286300 :=
    certifiedMarkedConcat 10 77 2 165
      162173385892 5771831900408 5934005286300
      endpointMark10At77 totalAt79 (by decide)
  have totalAt75 : markedEndpointPart 10 75 169 = 6102082630487 :=
    certifiedMarkedConcat 10 75 2 167
      168077344187 5934005286300 6102082630487
      endpointMark10At75 totalAt77 (by decide)
  have totalAt73 : markedEndpointPart 10 73 171 = 6276395002736 :=
    certifiedMarkedConcat 10 73 2 169
      174312372249 6102082630487 6276395002736
      endpointMark10At73 totalAt75 (by decide)
  have totalAt71 : markedEndpointPart 10 71 173 = 6457294721210 :=
    certifiedMarkedConcat 10 71 2 171
      180899718474 6276395002736 6457294721210
      endpointMark10At71 totalAt73 (by decide)
  have totalAt69 : markedEndpointPart 10 69 175 = 6645161856211 :=
    certifiedMarkedConcat 10 69 2 173
      187867135001 6457294721210 6645161856211
      endpointMark10At69 totalAt71 (by decide)
  have totalAt67 : markedEndpointPart 10 67 177 = 6840408971736 :=
    certifiedMarkedConcat 10 67 2 175
      195247115525 6645161856211 6840408971736
      endpointMark10At67 totalAt69 (by decide)
  have totalAt65 : markedEndpointPart 10 65 179 = 7043485736801 :=
    certifiedMarkedConcat 10 65 2 177
      203076765065 6840408971736 7043485736801
      endpointMark10At65 totalAt67 (by decide)
  have totalAt63 : markedEndpointPart 10 63 181 = 7254883823548 :=
    certifiedMarkedConcat 10 63 2 179
      211398086747 7043485736801 7254883823548
      endpointMark10At63 totalAt65 (by decide)
  have totalAt61 : markedEndpointPart 10 61 183 = 7475142427312 :=
    certifiedMarkedConcat 10 61 2 181
      220258603764 7254883823548 7475142427312
      endpointMark10At61 totalAt63 (by decide)
  have totalAt59 : markedEndpointPart 10 59 185 = 7704854648819 :=
    certifiedMarkedConcat 10 59 2 183
      229712221507 7475142427312 7704854648819
      endpointMark10At59 totalAt61 (by decide)
  have totalAt57 : markedEndpointPart 10 57 187 = 7944674959784 :=
    certifiedMarkedConcat 10 57 2 185
      239820310965 7704854648819 7944674959784
      endpointMark10At57 totalAt59 (by decide)
  have totalAt55 : markedEndpointPart 10 55 189 = 8195328010220 :=
    certifiedMarkedConcat 10 55 2 187
      250653050436 7944674959784 8195328010220
      endpointMark10At55 totalAt57 (by decide)
  have totalAt53 : markedEndpointPart 10 53 191 = 8424188378084 :=
    certifiedMarkedConcat 10 53 2 189
      228860367864 8195328010220 8424188378084
      endpointMark10At53 totalAt55 (by decide)
  exact (markedEndpoint_whole 10).symm.trans totalAt53

private theorem endpointPairTotal10 : analyticPairWord 0 ⟨5, by decide⟩=255910642130 := by
  have totalAt630 : pairEndpointPart 0 ⟨5, by decide⟩ 630 1 = 23243575 :=
    endpointPair10At630
  have totalAt612 : pairEndpointPart 0 ⟨5, by decide⟩ 612 19 = 2917604829 :=
    (pairEndpoint_split 0 ⟨5, by decide⟩ 612 18 1).trans
      ((congrArg₂ (fun x y : ℤ => x+y) endpointPair10At612 totalAt630).trans (by decide))
  have totalAt594 : pairEndpointPart 0 ⟨5, by decide⟩ 594 37 = 6222183786 :=
    (pairEndpoint_split 0 ⟨5, by decide⟩ 594 18 19).trans
      ((congrArg₂ (fun x y : ℤ => x+y) endpointPair10At594 totalAt612).trans (by decide))
  have totalAt576 : pairEndpointPart 0 ⟨5, by decide⟩ 576 55 = 11750541904 :=
    (pairEndpoint_split 0 ⟨5, by decide⟩ 576 18 37).trans
      ((congrArg₂ (fun x y : ℤ => x+y) endpointPair10At576 totalAt594).trans (by decide))
  have totalAt558 : pairEndpointPart 0 ⟨5, by decide⟩ 558 73 = 14654088366 :=
    (pairEndpoint_split 0 ⟨5, by decide⟩ 558 18 55).trans
      ((congrArg₂ (fun x y : ℤ => x+y) endpointPair10At558 totalAt576).trans (by decide))
  have totalAt540 : pairEndpointPart 0 ⟨5, by decide⟩ 540 91 = 20423315043 :=
    (pairEndpoint_split 0 ⟨5, by decide⟩ 540 18 73).trans
      ((congrArg₂ (fun x y : ℤ => x+y) endpointPair10At540 totalAt558).trans (by decide))
  have totalAt522 : pairEndpointPart 0 ⟨5, by decide⟩ 522 109 = 24309229298 :=
    (pairEndpoint_split 0 ⟨5, by decide⟩ 522 18 91).trans
      ((congrArg₂ (fun x y : ℤ => x+y) endpointPair10At522 totalAt540).trans (by decide))
  have totalAt504 : pairEndpointPart 0 ⟨5, by decide⟩ 504 127 = 30900533150 :=
    (pairEndpoint_split 0 ⟨5, by decide⟩ 504 18 109).trans
      ((congrArg₂ (fun x y : ℤ => x+y) endpointPair10At504 totalAt522).trans (by decide))
  have totalAt486 : pairEndpointPart 0 ⟨5, by decide⟩ 486 145 = 34958034974 :=
    (pairEndpoint_split 0 ⟨5, by decide⟩ 486 18 127).trans
      ((congrArg₂ (fun x y : ℤ => x+y) endpointPair10At486 totalAt504).trans (by decide))
  have totalAt468 : pairEndpointPart 0 ⟨5, by decide⟩ 468 163 = 43484626651 :=
    (pairEndpoint_split 0 ⟨5, by decide⟩ 468 18 145).trans
      ((congrArg₂ (fun x y : ℤ => x+y) endpointPair10At468 totalAt486).trans (by decide))
  have totalAt450 : pairEndpointPart 0 ⟨5, by decide⟩ 450 181 = 46612962641 :=
    (pairEndpoint_split 0 ⟨5, by decide⟩ 450 18 163).trans
      ((congrArg₂ (fun x y : ℤ => x+y) endpointPair10At450 totalAt468).trans (by decide))
  have totalAt432 : pairEndpointPart 0 ⟨5, by decide⟩ 432 199 = 55275448435 :=
    (pairEndpoint_split 0 ⟨5, by decide⟩ 432 18 181).trans
      ((congrArg₂ (fun x y : ℤ => x+y) endpointPair10At432 totalAt450).trans (by decide))
  have totalAt414 : pairEndpointPart 0 ⟨5, by decide⟩ 414 217 = 60213753145 :=
    (pairEndpoint_split 0 ⟨5, by decide⟩ 414 18 199).trans
      ((congrArg₂ (fun x y : ℤ => x+y) endpointPair10At414 totalAt432).trans (by decide))
  have totalAt396 : pairEndpointPart 0 ⟨5, by decide⟩ 396 235 = 66751690384 :=
    (pairEndpoint_split 0 ⟨5, by decide⟩ 396 18 217).trans
      ((congrArg₂ (fun x y : ℤ => x+y) endpointPair10At396 totalAt414).trans (by decide))
  have totalAt378 : pairEndpointPart 0 ⟨5, by decide⟩ 378 253 = 77098362567 :=
    (pairEndpoint_split 0 ⟨5, by decide⟩ 378 18 235).trans
      ((congrArg₂ (fun x y : ℤ => x+y) endpointPair10At378 totalAt396).trans (by decide))
  have totalAt360 : pairEndpointPart 0 ⟨5, by decide⟩ 360 271 = 80564477802 :=
    (pairEndpoint_split 0 ⟨5, by decide⟩ 360 18 253).trans
      ((congrArg₂ (fun x y : ℤ => x+y) endpointPair10At360 totalAt378).trans (by decide))
  have totalAt342 : pairEndpointPart 0 ⟨5, by decide⟩ 342 289 = 89604974903 :=
    (pairEndpoint_split 0 ⟨5, by decide⟩ 342 18 271).trans
      ((congrArg₂ (fun x y : ℤ => x+y) endpointPair10At342 totalAt360).trans (by decide))
  have totalAt324 : pairEndpointPart 0 ⟨5, by decide⟩ 324 307 = 98862949302 :=
    (pairEndpoint_split 0 ⟨5, by decide⟩ 324 18 289).trans
      ((congrArg₂ (fun x y : ℤ => x+y) endpointPair10At324 totalAt342).trans (by decide))
  have totalAt306 : pairEndpointPart 0 ⟨5, by decide⟩ 306 325 = 103617371376 :=
    (pairEndpoint_split 0 ⟨5, by decide⟩ 306 18 307).trans
      ((congrArg₂ (fun x y : ℤ => x+y) endpointPair10At306 totalAt324).trans (by decide))
  have totalAt288 : pairEndpointPart 0 ⟨5, by decide⟩ 288 343 = 114433087394 :=
    (pairEndpoint_split 0 ⟨5, by decide⟩ 288 18 325).trans
      ((congrArg₂ (fun x y : ℤ => x+y) endpointPair10At288 totalAt306).trans (by decide))
  have totalAt270 : pairEndpointPart 0 ⟨5, by decide⟩ 270 361 = 122282985534 :=
    (pairEndpoint_split 0 ⟨5, by decide⟩ 270 18 343).trans
      ((congrArg₂ (fun x y : ℤ => x+y) endpointPair10At270 totalAt288).trans (by decide))
  have totalAt252 : pairEndpointPart 0 ⟨5, by decide⟩ 252 379 = 127823539506 :=
    (pairEndpoint_split 0 ⟨5, by decide⟩ 252 18 361).trans
      ((congrArg₂ (fun x y : ℤ => x+y) endpointPair10At252 totalAt270).trans (by decide))
  have totalAt234 : pairEndpointPart 0 ⟨5, by decide⟩ 234 397 = 139570826202 :=
    (pairEndpoint_split 0 ⟨5, by decide⟩ 234 18 379).trans
      ((congrArg₂ (fun x y : ℤ => x+y) endpointPair10At234 totalAt252).trans (by decide))
  have totalAt216 : pairEndpointPart 0 ⟨5, by decide⟩ 216 415 = 147146001071 :=
    (pairEndpoint_split 0 ⟨5, by decide⟩ 216 18 397).trans
      ((congrArg₂ (fun x y : ℤ => x+y) endpointPair10At216 totalAt234).trans (by decide))
  have totalAt198 : pairEndpointPart 0 ⟨5, by decide⟩ 198 433 = 153214944430 :=
    (pairEndpoint_split 0 ⟨5, by decide⟩ 198 18 415).trans
      ((congrArg₂ (fun x y : ℤ => x+y) endpointPair10At198 totalAt216).trans (by decide))
  have totalAt180 : pairEndpointPart 0 ⟨5, by decide⟩ 180 451 = 165668410994 :=
    (pairEndpoint_split 0 ⟨5, by decide⟩ 180 18 433).trans
      ((congrArg₂ (fun x y : ℤ => x+y) endpointPair10At180 totalAt198).trans (by decide))
  have totalAt162 : pairEndpointPart 0 ⟨5, by decide⟩ 162 469 = 173564168179 :=
    (pairEndpoint_split 0 ⟨5, by decide⟩ 162 18 451).trans
      ((congrArg₂ (fun x y : ℤ => x+y) endpointPair10At162 totalAt180).trans (by decide))
  have totalAt144 : pairEndpointPart 0 ⟨5, by decide⟩ 144 487 = 179535542624 :=
    (pairEndpoint_split 0 ⟨5, by decide⟩ 144 18 469).trans
      ((congrArg₂ (fun x y : ℤ => x+y) endpointPair10At144 totalAt162).trans (by decide))
  have totalAt126 : pairEndpointPart 0 ⟨5, by decide⟩ 126 505 = 191758623622 :=
    (pairEndpoint_split 0 ⟨5, by decide⟩ 126 18 487).trans
      ((congrArg₂ (fun x y : ℤ => x+y) endpointPair10At126 totalAt144).trans (by decide))
  have totalAt108 : pairEndpointPart 0 ⟨5, by decide⟩ 108 523 = 201512210780 :=
    (pairEndpoint_split 0 ⟨5, by decide⟩ 108 18 505).trans
      ((congrArg₂ (fun x y : ℤ => x+y) endpointPair10At108 totalAt126).trans (by decide))
  have totalAt90 : pairEndpointPart 0 ⟨5, by decide⟩ 90 541 = 207093379514 :=
    (pairEndpoint_split 0 ⟨5, by decide⟩ 90 18 523).trans
      ((congrArg₂ (fun x y : ℤ => x+y) endpointPair10At90 totalAt108).trans (by decide))
  have totalAt72 : pairEndpointPart 0 ⟨5, by decide⟩ 72 559 = 218852049707 :=
    (pairEndpoint_split 0 ⟨5, by decide⟩ 72 18 541).trans
      ((congrArg₂ (fun x y : ℤ => x+y) endpointPair10At72 totalAt90).trans (by decide))
  have totalAt54 : pairEndpointPart 0 ⟨5, by decide⟩ 54 577 = 231206100118 :=
    (pairEndpoint_split 0 ⟨5, by decide⟩ 54 18 559).trans
      ((congrArg₂ (fun x y : ℤ => x+y) endpointPair10At54 totalAt72).trans (by decide))
  have totalAt36 : pairEndpointPart 0 ⟨5, by decide⟩ 36 595 = 234665249488 :=
    (pairEndpoint_split 0 ⟨5, by decide⟩ 36 18 577).trans
      ((congrArg₂ (fun x y : ℤ => x+y) endpointPair10At36 totalAt54).trans (by decide))
  have totalAt18 : pairEndpointPart 0 ⟨5, by decide⟩ 18 613 = 242473277377 :=
    (pairEndpoint_split 0 ⟨5, by decide⟩ 18 18 595).trans
      ((congrArg₂ (fun x y : ℤ => x+y) endpointPair10At18 totalAt36).trans (by decide))
  have totalAt0 : pairEndpointPart 0 ⟨5, by decide⟩ 0 631 = 255910642130 :=
    (pairEndpoint_split 0 ⟨5, by decide⟩ 0 18 613).trans
      ((congrArg₂ (fun x y : ℤ => x+y) endpointPair10At0 totalAt18).trans (by decide))
  exact (pairEndpoint_whole 0 ⟨5, by decide⟩).symm.trans totalAt0

private theorem checkedCost10 : signedEndpointCost 0 ⟨5, by decide⟩=8764562010678642 := by
  change (1073:ℤ)*((analyticMarkedFor packedPower 10:ℤ)-analyticPairWord 0 ⟨5, by decide⟩)=8764562010678642
  exact (congrArg₂ (fun mark : ℕ => fun refund : ℤ => (1073:ℤ)*((mark:ℤ)-refund))
    endpointMarkTotal10 endpointPairTotal10).trans (by decide)

private theorem endpointMarkTotal1 : analyticMarkedFor packedPower 1=8411943660029 := by
  have totalAt241 : markedEndpointPart 1 241 3 = 48814206098 :=
    endpointMark1At241
  have totalAt237 : markedEndpointPart 1 237 7 = 113801771714 :=
    certifiedMarkedConcat 1 237 4 3
      64987565616 48814206098 113801771714
      endpointMark1At237 totalAt241 (by decide)
  have totalAt233 : markedEndpointPart 1 233 11 = 178455905675 :=
    certifiedMarkedConcat 1 233 4 7
      64654133961 113801771714 178455905675
      endpointMark1At233 totalAt237 (by decide)
  have totalAt229 : markedEndpointPart 1 229 15 = 243378914989 :=
    certifiedMarkedConcat 1 229 4 11
      64923009314 178455905675 243378914989
      endpointMark1At229 totalAt233 (by decide)
  have totalAt227 : markedEndpointPart 1 227 17 = 275782004816 :=
    certifiedMarkedConcat 1 227 2 15
      32403089827 243378914989 275782004816
      endpointMark1At227 totalAt229 (by decide)
  have totalAt225 : markedEndpointPart 1 225 19 = 308302961288 :=
    certifiedMarkedConcat 1 225 2 17
      32520956472 275782004816 308302961288
      endpointMark1At225 totalAt227 (by decide)
  have totalAt223 : markedEndpointPart 1 223 21 = 340940703208 :=
    certifiedMarkedConcat 1 223 2 19
      32637741920 308302961288 340940703208
      endpointMark1At223 totalAt225 (by decide)
  have totalAt221 : markedEndpointPart 1 221 23 = 373727064338 :=
    certifiedMarkedConcat 1 221 2 21
      32786361130 340940703208 373727064338
      endpointMark1At221 totalAt223 (by decide)
  have totalAt219 : markedEndpointPart 1 219 25 = 406705266263 :=
    certifiedMarkedConcat 1 219 2 23
      32978201925 373727064338 406705266263
      endpointMark1At219 totalAt221 (by decide)
  have totalAt217 : markedEndpointPart 1 217 27 = 439836321848 :=
    certifiedMarkedConcat 1 217 2 25
      33131055585 406705266263 439836321848
      endpointMark1At217 totalAt219 (by decide)
  have totalAt215 : markedEndpointPart 1 215 29 = 473405099157 :=
    certifiedMarkedConcat 1 215 2 27
      33568777309 439836321848 473405099157
      endpointMark1At215 totalAt217 (by decide)
  have totalAt213 : markedEndpointPart 1 213 31 = 507773598668 :=
    certifiedMarkedConcat 1 213 2 29
      34368499511 473405099157 507773598668
      endpointMark1At213 totalAt215 (by decide)
  have totalAt211 : markedEndpointPart 1 211 33 = 543192531458 :=
    certifiedMarkedConcat 1 211 2 31
      35418932790 507773598668 543192531458
      endpointMark1At211 totalAt213 (by decide)
  have totalAt209 : markedEndpointPart 1 209 35 = 579761845805 :=
    certifiedMarkedConcat 1 209 2 33
      36569314347 543192531458 579761845805
      endpointMark1At209 totalAt211 (by decide)
  have totalAt207 : markedEndpointPart 1 207 37 = 617525370039 :=
    certifiedMarkedConcat 1 207 2 35
      37763524234 579761845805 617525370039
      endpointMark1At207 totalAt209 (by decide)
  have totalAt205 : markedEndpointPart 1 205 39 = 656431305482 :=
    certifiedMarkedConcat 1 205 2 37
      38905935443 617525370039 656431305482
      endpointMark1At205 totalAt207 (by decide)
  have totalAt203 : markedEndpointPart 1 203 41 = 696492402870 :=
    certifiedMarkedConcat 1 203 2 39
      40061097388 656431305482 696492402870
      endpointMark1At203 totalAt205 (by decide)
  have totalAt201 : markedEndpointPart 1 201 43 = 737646018476 :=
    certifiedMarkedConcat 1 201 2 41
      41153615606 696492402870 737646018476
      endpointMark1At201 totalAt203 (by decide)
  have totalAt199 : markedEndpointPart 1 199 45 = 779805365806 :=
    certifiedMarkedConcat 1 199 2 43
      42159347330 737646018476 779805365806
      endpointMark1At199 totalAt201 (by decide)
  have totalAt197 : markedEndpointPart 1 197 47 = 822940710325 :=
    certifiedMarkedConcat 1 197 2 45
      43135344519 779805365806 822940710325
      endpointMark1At197 totalAt199 (by decide)
  have totalAt195 : markedEndpointPart 1 195 49 = 867088703400 :=
    certifiedMarkedConcat 1 195 2 47
      44147993075 822940710325 867088703400
      endpointMark1At195 totalAt197 (by decide)
  have totalAt193 : markedEndpointPart 1 193 51 = 912303275649 :=
    certifiedMarkedConcat 1 193 2 49
      45214572249 867088703400 912303275649
      endpointMark1At193 totalAt195 (by decide)
  have totalAt191 : markedEndpointPart 1 191 53 = 958579842311 :=
    certifiedMarkedConcat 1 191 2 51
      46276566662 912303275649 958579842311
      endpointMark1At191 totalAt193 (by decide)
  have totalAt189 : markedEndpointPart 1 189 55 = 1005834002174 :=
    certifiedMarkedConcat 1 189 2 53
      47254159863 958579842311 1005834002174
      endpointMark1At189 totalAt191 (by decide)
  have totalAt187 : markedEndpointPart 1 187 57 = 1054123385526 :=
    certifiedMarkedConcat 1 187 2 55
      48289383352 1005834002174 1054123385526
      endpointMark1At187 totalAt189 (by decide)
  have totalAt185 : markedEndpointPart 1 185 59 = 1103390912906 :=
    certifiedMarkedConcat 1 185 2 57
      49267527380 1054123385526 1103390912906
      endpointMark1At185 totalAt187 (by decide)
  have totalAt183 : markedEndpointPart 1 183 61 = 1153729831493 :=
    certifiedMarkedConcat 1 183 2 59
      50338918587 1103390912906 1153729831493
      endpointMark1At183 totalAt185 (by decide)
  have totalAt181 : markedEndpointPart 1 181 63 = 1205118712350 :=
    certifiedMarkedConcat 1 181 2 61
      51388880857 1153729831493 1205118712350
      endpointMark1At181 totalAt183 (by decide)
  have totalAt179 : markedEndpointPart 1 179 65 = 1257531041009 :=
    certifiedMarkedConcat 1 179 2 63
      52412328659 1205118712350 1257531041009
      endpointMark1At179 totalAt181 (by decide)
  have totalAt177 : markedEndpointPart 1 177 67 = 1311084661136 :=
    certifiedMarkedConcat 1 177 2 65
      53553620127 1257531041009 1311084661136
      endpointMark1At177 totalAt179 (by decide)
  have totalAt175 : markedEndpointPart 1 175 69 = 1365668672343 :=
    certifiedMarkedConcat 1 175 2 67
      54584011207 1311084661136 1365668672343
      endpointMark1At175 totalAt177 (by decide)
  have totalAt173 : markedEndpointPart 1 173 71 = 1421371753154 :=
    certifiedMarkedConcat 1 173 2 69
      55703080811 1365668672343 1421371753154
      endpointMark1At173 totalAt175 (by decide)
  have totalAt171 : markedEndpointPart 1 171 73 = 1478182248989 :=
    certifiedMarkedConcat 1 171 2 71
      56810495835 1421371753154 1478182248989
      endpointMark1At171 totalAt173 (by decide)
  have totalAt169 : markedEndpointPart 1 169 75 = 1536079455185 :=
    certifiedMarkedConcat 1 169 2 73
      57897206196 1478182248989 1536079455185
      endpointMark1At169 totalAt171 (by decide)
  have totalAt167 : markedEndpointPart 1 167 77 = 1595178723414 :=
    certifiedMarkedConcat 1 167 2 75
      59099268229 1536079455185 1595178723414
      endpointMark1At167 totalAt169 (by decide)
  have totalAt165 : markedEndpointPart 1 165 79 = 1655380155383 :=
    certifiedMarkedConcat 1 165 2 77
      60201431969 1595178723414 1655380155383
      endpointMark1At165 totalAt167 (by decide)
  have totalAt163 : markedEndpointPart 1 163 81 = 1716838312660 :=
    certifiedMarkedConcat 1 163 2 79
      61458157277 1655380155383 1716838312660
      endpointMark1At163 totalAt165 (by decide)
  have totalAt161 : markedEndpointPart 1 161 83 = 1779418767730 :=
    certifiedMarkedConcat 1 161 2 81
      62580455070 1716838312660 1779418767730
      endpointMark1At161 totalAt163 (by decide)
  have totalAt159 : markedEndpointPart 1 159 85 = 1843313734121 :=
    certifiedMarkedConcat 1 159 2 83
      63894966391 1779418767730 1843313734121
      endpointMark1At159 totalAt161 (by decide)
  have totalAt157 : markedEndpointPart 1 157 87 = 1908356456303 :=
    certifiedMarkedConcat 1 157 2 85
      65042722182 1843313734121 1908356456303
      endpointMark1At157 totalAt159 (by decide)
  have totalAt155 : markedEndpointPart 1 155 89 = 1974597857556 :=
    certifiedMarkedConcat 1 155 2 87
      66241401253 1908356456303 1974597857556
      endpointMark1At155 totalAt157 (by decide)
  have totalAt153 : markedEndpointPart 1 153 91 = 2042195152804 :=
    certifiedMarkedConcat 1 153 2 89
      67597295248 1974597857556 2042195152804
      endpointMark1At153 totalAt155 (by decide)
  have totalAt149 : markedEndpointPart 1 149 95 = 2181198223808 :=
    certifiedMarkedConcat 1 149 4 91
      139003071004 2042195152804 2181198223808
      endpointMark1At149 totalAt153 (by decide)
  have totalAt145 : markedEndpointPart 1 145 99 = 2325558963194 :=
    certifiedMarkedConcat 1 145 4 95
      144360739386 2181198223808 2325558963194
      endpointMark1At145 totalAt149 (by decide)
  have totalAt141 : markedEndpointPart 1 141 103 = 2474965370201 :=
    certifiedMarkedConcat 1 141 4 99
      149406407007 2325558963194 2474965370201
      endpointMark1At141 totalAt145 (by decide)
  have totalAt137 : markedEndpointPart 1 137 107 = 2628607218374 :=
    certifiedMarkedConcat 1 137 4 103
      153641848173 2474965370201 2628607218374
      endpointMark1At137 totalAt141 (by decide)
  have totalAt135 : markedEndpointPart 1 135 109 = 2707055523068 :=
    certifiedMarkedConcat 1 135 2 107
      78448304694 2628607218374 2707055523068
      endpointMark1At135 totalAt137 (by decide)
  have totalAt133 : markedEndpointPart 1 133 111 = 2786503501487 :=
    certifiedMarkedConcat 1 133 2 109
      79447978419 2707055523068 2786503501487
      endpointMark1At133 totalAt135 (by decide)
  have totalAt131 : markedEndpointPart 1 131 113 = 2867177742529 :=
    certifiedMarkedConcat 1 131 2 111
      80674241042 2786503501487 2867177742529
      endpointMark1At131 totalAt133 (by decide)
  have totalAt129 : markedEndpointPart 1 129 115 = 2948959977334 :=
    certifiedMarkedConcat 1 129 2 113
      81782234805 2867177742529 2948959977334
      endpointMark1At129 totalAt131 (by decide)
  have totalAt127 : markedEndpointPart 1 127 117 = 3032141190144 :=
    certifiedMarkedConcat 1 127 2 115
      83181212810 2948959977334 3032141190144
      endpointMark1At127 totalAt129 (by decide)
  have totalAt125 : markedEndpointPart 1 125 119 = 3116766755326 :=
    certifiedMarkedConcat 1 125 2 117
      84625565182 3032141190144 3116766755326
      endpointMark1At125 totalAt127 (by decide)
  have totalAt123 : markedEndpointPart 1 123 121 = 3202936149729 :=
    certifiedMarkedConcat 1 123 2 119
      86169394403 3116766755326 3202936149729
      endpointMark1At123 totalAt125 (by decide)
  have totalAt121 : markedEndpointPart 1 121 123 = 3290855599349 :=
    certifiedMarkedConcat 1 121 2 121
      87919449620 3202936149729 3290855599349
      endpointMark1At121 totalAt123 (by decide)
  have totalAt119 : markedEndpointPart 1 119 125 = 3380492648102 :=
    certifiedMarkedConcat 1 119 2 123
      89637048753 3290855599349 3380492648102
      endpointMark1At119 totalAt121 (by decide)
  have totalAt117 : markedEndpointPart 1 117 127 = 3472104018211 :=
    certifiedMarkedConcat 1 117 2 125
      91611370109 3380492648102 3472104018211
      endpointMark1At117 totalAt119 (by decide)
  have totalAt115 : markedEndpointPart 1 115 129 = 3565692263884 :=
    certifiedMarkedConcat 1 115 2 127
      93588245673 3472104018211 3565692263884
      endpointMark1At115 totalAt117 (by decide)
  have totalAt113 : markedEndpointPart 1 113 131 = 3661487185407 :=
    certifiedMarkedConcat 1 113 2 129
      95794921523 3565692263884 3661487185407
      endpointMark1At113 totalAt115 (by decide)
  have totalAt111 : markedEndpointPart 1 111 133 = 3759569810724 :=
    certifiedMarkedConcat 1 111 2 131
      98082625317 3661487185407 3759569810724
      endpointMark1At111 totalAt113 (by decide)
  have totalAt109 : markedEndpointPart 1 109 135 = 3860057062769 :=
    certifiedMarkedConcat 1 109 2 133
      100487252045 3759569810724 3860057062769
      endpointMark1At109 totalAt111 (by decide)
  have totalAt107 : markedEndpointPart 1 107 137 = 3963137104458 :=
    certifiedMarkedConcat 1 107 2 135
      103080041689 3860057062769 3963137104458
      endpointMark1At107 totalAt109 (by decide)
  have totalAt105 : markedEndpointPart 1 105 139 = 4068851744265 :=
    certifiedMarkedConcat 1 105 2 137
      105714639807 3963137104458 4068851744265
      endpointMark1At105 totalAt107 (by decide)
  have totalAt103 : markedEndpointPart 1 103 141 = 4177429240770 :=
    certifiedMarkedConcat 1 103 2 139
      108577496505 4068851744265 4177429240770
      endpointMark1At103 totalAt105 (by decide)
  have totalAt101 : markedEndpointPart 1 101 143 = 4288979795654 :=
    certifiedMarkedConcat 1 101 2 141
      111550554884 4177429240770 4288979795654
      endpointMark1At101 totalAt103 (by decide)
  have totalAt99 : markedEndpointPart 1 99 145 = 4403648526708 :=
    certifiedMarkedConcat 1 99 2 143
      114668731054 4288979795654 4403648526708
      endpointMark1At99 totalAt101 (by decide)
  have totalAt97 : markedEndpointPart 1 97 147 = 4521605343450 :=
    certifiedMarkedConcat 1 97 2 145
      117956816742 4403648526708 4521605343450
      endpointMark1At97 totalAt99 (by decide)
  have totalAt95 : markedEndpointPart 1 95 149 = 4643010424546 :=
    certifiedMarkedConcat 1 95 2 147
      121405081096 4521605343450 4643010424546
      endpointMark1At95 totalAt97 (by decide)
  have totalAt93 : markedEndpointPart 1 93 151 = 4768075572279 :=
    certifiedMarkedConcat 1 93 2 149
      125065147733 4643010424546 4768075572279
      endpointMark1At93 totalAt95 (by decide)
  have totalAt91 : markedEndpointPart 1 91 153 = 4896926121587 :=
    certifiedMarkedConcat 1 91 2 151
      128850549308 4768075572279 4896926121587
      endpointMark1At91 totalAt93 (by decide)
  have totalAt89 : markedEndpointPart 1 89 155 = 5029829606724 :=
    certifiedMarkedConcat 1 89 2 153
      132903485137 4896926121587 5029829606724
      endpointMark1At89 totalAt91 (by decide)
  have totalAt87 : markedEndpointPart 1 87 157 = 5166932144144 :=
    certifiedMarkedConcat 1 87 2 155
      137102537420 5029829606724 5166932144144
      endpointMark1At87 totalAt89 (by decide)
  have totalAt85 : markedEndpointPart 1 85 159 = 5308481326354 :=
    certifiedMarkedConcat 1 85 2 157
      141549182210 5166932144144 5308481326354
      endpointMark1At85 totalAt87 (by decide)
  have totalAt83 : markedEndpointPart 1 83 161 = 5454706366342 :=
    certifiedMarkedConcat 1 83 2 159
      146225039988 5308481326354 5454706366342
      endpointMark1At83 totalAt85 (by decide)
  have totalAt81 : markedEndpointPart 1 81 163 = 5605870245882 :=
    certifiedMarkedConcat 1 81 2 161
      151163879540 5454706366342 5605870245882
      endpointMark1At81 totalAt83 (by decide)
  have totalAt79 : markedEndpointPart 1 79 165 = 5762295484529 :=
    certifiedMarkedConcat 1 79 2 163
      156425238647 5605870245882 5762295484529
      endpointMark1At79 totalAt81 (by decide)
  have totalAt77 : markedEndpointPart 1 77 167 = 5924273689744 :=
    certifiedMarkedConcat 1 77 2 165
      161978205215 5762295484529 5924273689744
      endpointMark1At77 totalAt79 (by decide)
  have totalAt75 : markedEndpointPart 1 75 169 = 6092144235975 :=
    certifiedMarkedConcat 1 75 2 167
      167870546231 5924273689744 6092144235975
      endpointMark1At75 totalAt77 (by decide)
  have totalAt73 : markedEndpointPart 1 73 171 = 6266245585781 :=
    certifiedMarkedConcat 1 73 2 169
      174101349806 6092144235975 6266245585781
      endpointMark1At73 totalAt75 (by decide)
  have totalAt71 : markedEndpointPart 1 71 173 = 6446933001984 :=
    certifiedMarkedConcat 1 71 2 171
      180687416203 6266245585781 6446933001984
      endpointMark1At71 totalAt73 (by decide)
  have totalAt69 : markedEndpointPart 1 69 175 = 6634587709813 :=
    certifiedMarkedConcat 1 69 2 173
      187654707829 6446933001984 6634587709813
      endpointMark1At69 totalAt71 (by decide)
  have totalAt67 : markedEndpointPart 1 67 177 = 6829622712290 :=
    certifiedMarkedConcat 1 67 2 175
      195035002477 6634587709813 6829622712290
      endpointMark1At67 totalAt69 (by decide)
  have totalAt65 : markedEndpointPart 1 65 179 = 7032487852607 :=
    certifiedMarkedConcat 1 65 2 177
      202865140317 6829622712290 7032487852607
      endpointMark1At65 totalAt67 (by decide)
  have totalAt63 : markedEndpointPart 1 63 181 = 7243674881811 :=
    certifiedMarkedConcat 1 63 2 179
      211187029204 7032487852607 7243674881811
      endpointMark1At63 totalAt65 (by decide)
  have totalAt61 : markedEndpointPart 1 61 183 = 7463723042987 :=
    certifiedMarkedConcat 1 61 2 181
      220048161176 7243674881811 7463723042987
      endpointMark1At61 totalAt63 (by decide)
  have totalAt59 : markedEndpointPart 1 59 185 = 7693225474985 :=
    certifiedMarkedConcat 1 59 2 183
      229502431998 7463723042987 7693225474985
      endpointMark1At59 totalAt61 (by decide)
  have totalAt57 : markedEndpointPart 1 57 187 = 7932836686819 :=
    certifiedMarkedConcat 1 57 2 185
      239611211834 7693225474985 7932836686819
      endpointMark1At57 totalAt59 (by decide)
  have totalAt55 : markedEndpointPart 1 55 189 = 8183281370905 :=
    certifiedMarkedConcat 1 55 2 187
      250444684086 7932836686819 8183281370905
      endpointMark1At55 totalAt57 (by decide)
  have totalAt53 : markedEndpointPart 1 53 191 = 8411943660029 :=
    certifiedMarkedConcat 1 53 2 189
      228662289124 8183281370905 8411943660029
      endpointMark1At53 totalAt55 (by decide)
  exact (markedEndpoint_whole 1).symm.trans totalAt53

private theorem endpointPairTotal1 : analyticPairWord 1 ⟨0, by decide⟩=253793946482 := by
  have totalAt630 : pairEndpointPart 1 ⟨0, by decide⟩ 630 1 = 20126422 :=
    endpointPair1At630
  have totalAt612 : pairEndpointPart 1 ⟨0, by decide⟩ 612 19 = 2855679471 :=
    (pairEndpoint_split 1 ⟨0, by decide⟩ 612 18 1).trans
      ((congrArg₂ (fun x y : ℤ => x+y) endpointPair1At612 totalAt630).trans (by decide))
  have totalAt594 : pairEndpointPart 1 ⟨0, by decide⟩ 594 37 = 6094880842 :=
    (pairEndpoint_split 1 ⟨0, by decide⟩ 594 18 19).trans
      ((congrArg₂ (fun x y : ℤ => x+y) endpointPair1At594 totalAt612).trans (by decide))
  have totalAt576 : pairEndpointPart 1 ⟨0, by decide⟩ 576 55 = 11565885685 :=
    (pairEndpoint_split 1 ⟨0, by decide⟩ 576 18 37).trans
      ((congrArg₂ (fun x y : ℤ => x+y) endpointPair1At576 totalAt594).trans (by decide))
  have totalAt558 : pairEndpointPart 1 ⟨0, by decide⟩ 558 73 = 14410748523 :=
    (pairEndpoint_split 1 ⟨0, by decide⟩ 558 18 55).trans
      ((congrArg₂ (fun x y : ℤ => x+y) endpointPair1At558 totalAt576).trans (by decide))
  have totalAt540 : pairEndpointPart 1 ⟨0, by decide⟩ 540 91 = 20114426380 :=
    (pairEndpoint_split 1 ⟨0, by decide⟩ 540 18 73).trans
      ((congrArg₂ (fun x y : ℤ => x+y) endpointPair1At540 totalAt558).trans (by decide))
  have totalAt522 : pairEndpointPart 1 ⟨0, by decide⟩ 522 109 = 23939584651 :=
    (pairEndpoint_split 1 ⟨0, by decide⟩ 522 18 91).trans
      ((congrArg₂ (fun x y : ℤ => x+y) endpointPair1At522 totalAt540).trans (by decide))
  have totalAt504 : pairEndpointPart 1 ⟨0, by decide⟩ 504 127 = 30480840570 :=
    (pairEndpoint_split 1 ⟨0, by decide⟩ 504 18 109).trans
      ((congrArg₂ (fun x y : ℤ => x+y) endpointPair1At504 totalAt522).trans (by decide))
  have totalAt486 : pairEndpointPart 1 ⟨0, by decide⟩ 486 145 = 34477000623 :=
    (pairEndpoint_split 1 ⟨0, by decide⟩ 486 18 127).trans
      ((congrArg₂ (fun x y : ℤ => x+y) endpointPair1At486 totalAt504).trans (by decide))
  have totalAt468 : pairEndpointPart 1 ⟨0, by decide⟩ 468 163 = 42945136258 :=
    (pairEndpoint_split 1 ⟨0, by decide⟩ 468 18 145).trans
      ((congrArg₂ (fun x y : ℤ => x+y) endpointPair1At468 totalAt486).trans (by decide))
  have totalAt450 : pairEndpointPart 1 ⟨0, by decide⟩ 450 181 = 46004289275 :=
    (pairEndpoint_split 1 ⟨0, by decide⟩ 450 18 163).trans
      ((congrArg₂ (fun x y : ℤ => x+y) endpointPair1At450 totalAt468).trans (by decide))
  have totalAt432 : pairEndpointPart 1 ⟨0, by decide⟩ 432 199 = 54613257631 :=
    (pairEndpoint_split 1 ⟨0, by decide⟩ 432 18 181).trans
      ((congrArg₂ (fun x y : ℤ => x+y) endpointPair1At432 totalAt450).trans (by decide))
  have totalAt414 : pairEndpointPart 1 ⟨0, by decide⟩ 414 217 = 59503111921 :=
    (pairEndpoint_split 1 ⟨0, by decide⟩ 414 18 199).trans
      ((congrArg₂ (fun x y : ℤ => x+y) endpointPair1At414 totalAt432).trans (by decide))
  have totalAt396 : pairEndpointPart 1 ⟨0, by decide⟩ 396 235 = 65974890187 :=
    (pairEndpoint_split 1 ⟨0, by decide⟩ 396 18 217).trans
      ((congrArg₂ (fun x y : ℤ => x+y) endpointPair1At396 totalAt414).trans (by decide))
  have totalAt378 : pairEndpointPart 1 ⟨0, by decide⟩ 378 253 = 76268140991 :=
    (pairEndpoint_split 1 ⟨0, by decide⟩ 378 18 235).trans
      ((congrArg₂ (fun x y : ℤ => x+y) endpointPair1At378 totalAt396).trans (by decide))
  have totalAt360 : pairEndpointPart 1 ⟨0, by decide⟩ 360 271 = 79662596762 :=
    (pairEndpoint_split 1 ⟨0, by decide⟩ 360 18 253).trans
      ((congrArg₂ (fun x y : ℤ => x+y) endpointPair1At360 totalAt378).trans (by decide))
  have totalAt342 : pairEndpointPart 1 ⟨0, by decide⟩ 342 289 = 88647225047 :=
    (pairEndpoint_split 1 ⟨0, by decide⟩ 342 18 271).trans
      ((congrArg₂ (fun x y : ℤ => x+y) endpointPair1At342 totalAt360).trans (by decide))
  have totalAt324 : pairEndpointPart 1 ⟨0, by decide⟩ 324 307 = 97862482054 :=
    (pairEndpoint_split 1 ⟨0, by decide⟩ 324 18 289).trans
      ((congrArg₂ (fun x y : ℤ => x+y) endpointPair1At324 totalAt342).trans (by decide))
  have totalAt306 : pairEndpointPart 1 ⟨0, by decide⟩ 306 325 = 102553338005 :=
    (pairEndpoint_split 1 ⟨0, by decide⟩ 306 18 307).trans
      ((congrArg₂ (fun x y : ℤ => x+y) endpointPair1At306 totalAt324).trans (by decide))
  have totalAt288 : pairEndpointPart 1 ⟨0, by decide⟩ 288 343 = 113298793893 :=
    (pairEndpoint_split 1 ⟨0, by decide⟩ 288 18 325).trans
      ((congrArg₂ (fun x y : ℤ => x+y) endpointPair1At288 totalAt306).trans (by decide))
  have totalAt270 : pairEndpointPart 1 ⟨0, by decide⟩ 270 361 = 121093177232 :=
    (pairEndpoint_split 1 ⟨0, by decide⟩ 270 18 343).trans
      ((congrArg₂ (fun x y : ℤ => x+y) endpointPair1At270 totalAt288).trans (by decide))
  have totalAt252 : pairEndpointPart 1 ⟨0, by decide⟩ 252 379 = 126568398376 :=
    (pairEndpoint_split 1 ⟨0, by decide⟩ 252 18 361).trans
      ((congrArg₂ (fun x y : ℤ => x+y) endpointPair1At252 totalAt270).trans (by decide))
  have totalAt234 : pairEndpointPart 1 ⟨0, by decide⟩ 234 397 = 138257353806 :=
    (pairEndpoint_split 1 ⟨0, by decide⟩ 234 18 379).trans
      ((congrArg₂ (fun x y : ℤ => x+y) endpointPair1At234 totalAt252).trans (by decide))
  have totalAt216 : pairEndpointPart 1 ⟨0, by decide⟩ 216 415 = 145785641221 :=
    (pairEndpoint_split 1 ⟨0, by decide⟩ 216 18 397).trans
      ((congrArg₂ (fun x y : ℤ => x+y) endpointPair1At216 totalAt234).trans (by decide))
  have totalAt198 : pairEndpointPart 1 ⟨0, by decide⟩ 198 433 = 151787806915 :=
    (pairEndpoint_split 1 ⟨0, by decide⟩ 198 18 415).trans
      ((congrArg₂ (fun x y : ℤ => x+y) endpointPair1At198 totalAt216).trans (by decide))
  have totalAt180 : pairEndpointPart 1 ⟨0, by decide⟩ 180 451 = 164168823555 :=
    (pairEndpoint_split 1 ⟨0, by decide⟩ 180 18 433).trans
      ((congrArg₂ (fun x y : ℤ => x+y) endpointPair1At180 totalAt198).trans (by decide))
  have totalAt162 : pairEndpointPart 1 ⟨0, by decide⟩ 162 469 = 172004369754 :=
    (pairEndpoint_split 1 ⟨0, by decide⟩ 162 18 451).trans
      ((congrArg₂ (fun x y : ℤ => x+y) endpointPair1At162 totalAt180).trans (by decide))
  have totalAt144 : pairEndpointPart 1 ⟨0, by decide⟩ 144 487 = 177907317227 :=
    (pairEndpoint_split 1 ⟨0, by decide⟩ 144 18 469).trans
      ((congrArg₂ (fun x y : ℤ => x+y) endpointPair1At144 totalAt162).trans (by decide))
  have totalAt126 : pairEndpointPart 1 ⟨0, by decide⟩ 126 505 = 190069322889 :=
    (pairEndpoint_split 1 ⟨0, by decide⟩ 126 18 487).trans
      ((congrArg₂ (fun x y : ℤ => x+y) endpointPair1At126 totalAt144).trans (by decide))
  have totalAt108 : pairEndpointPart 1 ⟨0, by decide⟩ 108 523 = 199773419176 :=
    (pairEndpoint_split 1 ⟨0, by decide⟩ 108 18 505).trans
      ((congrArg₂ (fun x y : ℤ => x+y) endpointPair1At108 totalAt126).trans (by decide))
  have totalAt90 : pairEndpointPart 1 ⟨0, by decide⟩ 90 541 = 205287693869 :=
    (pairEndpoint_split 1 ⟨0, by decide⟩ 90 18 523).trans
      ((congrArg₂ (fun x y : ℤ => x+y) endpointPair1At90 totalAt108).trans (by decide))
  have totalAt72 : pairEndpointPart 1 ⟨0, by decide⟩ 72 559 = 216971690544 :=
    (pairEndpoint_split 1 ⟨0, by decide⟩ 72 18 541).trans
      ((congrArg₂ (fun x y : ℤ => x+y) endpointPair1At72 totalAt90).trans (by decide))
  have totalAt54 : pairEndpointPart 1 ⟨0, by decide⟩ 54 577 = 229264744944 :=
    (pairEndpoint_split 1 ⟨0, by decide⟩ 54 18 559).trans
      ((congrArg₂ (fun x y : ℤ => x+y) endpointPair1At54 totalAt72).trans (by decide))
  have totalAt36 : pairEndpointPart 1 ⟨0, by decide⟩ 36 595 = 232650586275 :=
    (pairEndpoint_split 1 ⟨0, by decide⟩ 36 18 577).trans
      ((congrArg₂ (fun x y : ℤ => x+y) endpointPair1At36 totalAt54).trans (by decide))
  have totalAt18 : pairEndpointPart 1 ⟨0, by decide⟩ 18 613 = 240402612001 :=
    (pairEndpoint_split 1 ⟨0, by decide⟩ 18 18 595).trans
      ((congrArg₂ (fun x y : ℤ => x+y) endpointPair1At18 totalAt36).trans (by decide))
  have totalAt0 : pairEndpointPart 1 ⟨0, by decide⟩ 0 631 = 253793946482 :=
    (pairEndpoint_split 1 ⟨0, by decide⟩ 0 18 613).trans
      ((congrArg₂ (fun x y : ℤ => x+y) endpointPair1At0 totalAt18).trans (by decide))
  exact (pairEndpoint_whole 1 ⟨0, by decide⟩).symm.trans totalAt0

private theorem checkedCost1 : signedEndpointCost 1 ⟨0, by decide⟩=8712903894068196 := by
  change (1068:ℤ)*((analyticMarkedFor packedPower 1:ℤ)-analyticPairWord 1 ⟨0, by decide⟩)=8712903894068196
  exact (congrArg₂ (fun mark : ℕ => fun refund : ℤ => (1068:ℤ)*((mark:ℤ)-refund))
    endpointMarkTotal1 endpointPairTotal1).trans (by decide)

private theorem endpointMarkTotal11 : analyticMarkedFor packedPower 11=8421606774481 := by
  have totalAt241 : markedEndpointPart 11 241 3 = 48349430903 :=
    endpointMark11At241
  have totalAt237 : markedEndpointPart 11 237 7 = 112496261655 :=
    certifiedMarkedConcat 11 237 4 3
      64146830752 48349430903 112496261655
      endpointMark11At237 totalAt241 (by decide)
  have totalAt233 : markedEndpointPart 11 233 11 = 176685522461 :=
    certifiedMarkedConcat 11 233 4 7
      64189260806 112496261655 176685522461
      endpointMark11At233 totalAt237 (by decide)
  have totalAt229 : markedEndpointPart 11 229 15 = 240849049721 :=
    certifiedMarkedConcat 11 229 4 11
      64163527260 176685522461 240849049721
      endpointMark11At229 totalAt233 (by decide)
  have totalAt227 : markedEndpointPart 11 227 17 = 273165923121 :=
    certifiedMarkedConcat 11 227 2 15
      32316873400 240849049721 273165923121
      endpointMark11At227 totalAt229 (by decide)
  have totalAt225 : markedEndpointPart 11 225 19 = 305536433470 :=
    certifiedMarkedConcat 11 225 2 17
      32370510349 273165923121 305536433470
      endpointMark11At225 totalAt227 (by decide)
  have totalAt223 : markedEndpointPart 11 223 21 = 337984955099 :=
    certifiedMarkedConcat 11 223 2 19
      32448521629 305536433470 337984955099
      endpointMark11At223 totalAt225 (by decide)
  have totalAt221 : markedEndpointPart 11 221 23 = 370536365722 :=
    certifiedMarkedConcat 11 221 2 21
      32551410623 337984955099 370536365722
      endpointMark11At221 totalAt223 (by decide)
  have totalAt219 : markedEndpointPart 11 219 25 = 403224650481 :=
    certifiedMarkedConcat 11 219 2 23
      32688284759 370536365722 403224650481
      endpointMark11At219 totalAt221 (by decide)
  have totalAt217 : markedEndpointPart 11 217 27 = 436262140244 :=
    certifiedMarkedConcat 11 217 2 25
      33037489763 403224650481 436262140244
      endpointMark11At217 totalAt219 (by decide)
  have totalAt215 : markedEndpointPart 11 215 29 = 469885625955 :=
    certifiedMarkedConcat 11 215 2 27
      33623485711 436262140244 469885625955
      endpointMark11At215 totalAt217 (by decide)
  have totalAt213 : markedEndpointPart 11 213 31 = 504450175636 :=
    certifiedMarkedConcat 11 213 2 29
      34564549681 469885625955 504450175636
      endpointMark11At213 totalAt215 (by decide)
  have totalAt211 : markedEndpointPart 11 211 33 = 540068321761 :=
    certifiedMarkedConcat 11 211 2 31
      35618146125 504450175636 540068321761
      endpointMark11At211 totalAt213 (by decide)
  have totalAt209 : markedEndpointPart 11 209 35 = 576870202622 :=
    certifiedMarkedConcat 11 209 2 33
      36801880861 540068321761 576870202622
      endpointMark11At209 totalAt211 (by decide)
  have totalAt207 : markedEndpointPart 11 207 37 = 614875151037 :=
    certifiedMarkedConcat 11 207 2 35
      38004948415 576870202622 614875151037
      endpointMark11At207 totalAt209 (by decide)
  have totalAt205 : markedEndpointPart 11 205 39 = 654055476742 :=
    certifiedMarkedConcat 11 205 2 37
      39180325705 614875151037 654055476742
      endpointMark11At205 totalAt207 (by decide)
  have totalAt203 : markedEndpointPart 11 203 41 = 694319765492 :=
    certifiedMarkedConcat 11 203 2 39
      40264288750 654055476742 694319765492
      endpointMark11At203 totalAt205 (by decide)
  have totalAt201 : markedEndpointPart 11 201 43 = 735639208105 :=
    certifiedMarkedConcat 11 201 2 41
      41319442613 694319765492 735639208105
      endpointMark11At201 totalAt203 (by decide)
  have totalAt199 : markedEndpointPart 11 199 45 = 777963264755 :=
    certifiedMarkedConcat 11 199 2 43
      42324056650 735639208105 777963264755
      endpointMark11At199 totalAt201 (by decide)
  have totalAt197 : markedEndpointPart 11 197 47 = 821281824988 :=
    certifiedMarkedConcat 11 197 2 45
      43318560233 777963264755 821281824988
      endpointMark11At197 totalAt199 (by decide)
  have totalAt195 : markedEndpointPart 11 195 49 = 865722869079 :=
    certifiedMarkedConcat 11 195 2 47
      44441044091 821281824988 865722869079
      endpointMark11At195 totalAt197 (by decide)
  have totalAt193 : markedEndpointPart 11 193 51 = 911214314598 :=
    certifiedMarkedConcat 11 193 2 49
      45491445519 865722869079 911214314598
      endpointMark11At193 totalAt195 (by decide)
  have totalAt191 : markedEndpointPart 11 191 53 = 957755978022 :=
    certifiedMarkedConcat 11 191 2 51
      46541663424 911214314598 957755978022
      endpointMark11At191 totalAt193 (by decide)
  have totalAt189 : markedEndpointPart 11 189 55 = 1005197830561 :=
    certifiedMarkedConcat 11 189 2 53
      47441852539 957755978022 1005197830561
      endpointMark11At189 totalAt191 (by decide)
  have totalAt187 : markedEndpointPart 11 187 57 = 1053789210549 :=
    certifiedMarkedConcat 11 187 2 55
      48591379988 1005197830561 1053789210549
      endpointMark11At187 totalAt189 (by decide)
  have totalAt185 : markedEndpointPart 11 185 59 = 1103286961655 :=
    certifiedMarkedConcat 11 185 2 57
      49497751106 1053789210549 1103286961655
      endpointMark11At185 totalAt187 (by decide)
  have totalAt183 : markedEndpointPart 11 183 61 = 1153852460997 :=
    certifiedMarkedConcat 11 183 2 59
      50565499342 1103286961655 1153852460997
      endpointMark11At183 totalAt185 (by decide)
  have totalAt181 : markedEndpointPart 11 181 63 = 1205481218035 :=
    certifiedMarkedConcat 11 181 2 61
      51628757038 1153852460997 1205481218035
      endpointMark11At181 totalAt183 (by decide)
  have totalAt179 : markedEndpointPart 11 179 65 = 1258049489100 :=
    certifiedMarkedConcat 11 179 2 63
      52568271065 1205481218035 1258049489100
      endpointMark11At179 totalAt181 (by decide)
  have totalAt177 : markedEndpointPart 11 177 67 = 1311851530812 :=
    certifiedMarkedConcat 11 177 2 65
      53802041712 1258049489100 1311851530812
      endpointMark11At177 totalAt179 (by decide)
  have totalAt175 : markedEndpointPart 11 175 69 = 1366606574331 :=
    certifiedMarkedConcat 11 175 2 67
      54755043519 1311851530812 1366606574331
      endpointMark11At175 totalAt177 (by decide)
  have totalAt173 : markedEndpointPart 11 173 71 = 1422483064374 :=
    certifiedMarkedConcat 11 173 2 69
      55876490043 1366606574331 1422483064374
      endpointMark11At173 totalAt175 (by decide)
  have totalAt171 : markedEndpointPart 11 171 73 = 1479478757657 :=
    certifiedMarkedConcat 11 171 2 71
      56995693283 1422483064374 1479478757657
      endpointMark11At171 totalAt173 (by decide)
  have totalAt169 : markedEndpointPart 11 169 75 = 1537475028902 :=
    certifiedMarkedConcat 11 169 2 73
      57996271245 1479478757657 1537475028902
      endpointMark11At169 totalAt171 (by decide)
  have totalAt167 : markedEndpointPart 11 167 77 = 1596772022634 :=
    certifiedMarkedConcat 11 167 2 75
      59296993732 1537475028902 1596772022634
      endpointMark11At167 totalAt169 (by decide)
  have totalAt165 : markedEndpointPart 11 165 79 = 1657091828972 :=
    certifiedMarkedConcat 11 165 2 77
      60319806338 1596772022634 1657091828972
      endpointMark11At165 totalAt167 (by decide)
  have totalAt163 : markedEndpointPart 11 163 81 = 1718758895386 :=
    certifiedMarkedConcat 11 163 2 79
      61667066414 1657091828972 1718758895386
      endpointMark11At163 totalAt165 (by decide)
  have totalAt161 : markedEndpointPart 11 161 83 = 1781475663298 :=
    certifiedMarkedConcat 11 161 2 81
      62716767912 1718758895386 1781475663298
      endpointMark11At161 totalAt163 (by decide)
  have totalAt159 : markedEndpointPart 11 159 85 = 1845589827673 :=
    certifiedMarkedConcat 11 159 2 83
      64114164375 1781475663298 1845589827673
      endpointMark11At159 totalAt161 (by decide)
  have totalAt157 : markedEndpointPart 11 157 87 = 1910784747352 :=
    certifiedMarkedConcat 11 157 2 85
      65194919679 1845589827673 1910784747352
      endpointMark11At157 totalAt159 (by decide)
  have totalAt155 : markedEndpointPart 11 155 89 = 1977095292719 :=
    certifiedMarkedConcat 11 155 2 87
      66310545367 1910784747352 1977095292719
      endpointMark11At155 totalAt157 (by decide)
  have totalAt153 : markedEndpointPart 11 153 91 = 2044858990237 :=
    certifiedMarkedConcat 11 153 2 89
      67763697518 1977095292719 2044858990237
      endpointMark11At153 totalAt155 (by decide)
  have totalAt149 : markedEndpointPart 11 149 95 = 2184043193739 :=
    certifiedMarkedConcat 11 149 4 91
      139184203502 2044858990237 2184043193739
      endpointMark11At149 totalAt153 (by decide)
  have totalAt145 : markedEndpointPart 11 145 99 = 2328537019400 :=
    certifiedMarkedConcat 11 145 4 95
      144493825661 2184043193739 2328537019400
      endpointMark11At145 totalAt149 (by decide)
  have totalAt141 : markedEndpointPart 11 141 103 = 2478048836220 :=
    certifiedMarkedConcat 11 141 4 99
      149511816820 2328537019400 2478048836220
      endpointMark11At141 totalAt145 (by decide)
  have totalAt137 : markedEndpointPart 11 137 107 = 2631775999639 :=
    certifiedMarkedConcat 11 137 4 103
      153727163419 2478048836220 2631775999639
      endpointMark11At137 totalAt141 (by decide)
  have totalAt135 : markedEndpointPart 11 135 109 = 2710295672340 :=
    certifiedMarkedConcat 11 135 2 107
      78519672701 2631775999639 2710295672340
      endpointMark11At135 totalAt137 (by decide)
  have totalAt133 : markedEndpointPart 11 133 111 = 2789729799069 :=
    certifiedMarkedConcat 11 133 2 109
      79434126729 2710295672340 2789729799069
      endpointMark11At133 totalAt135 (by decide)
  have totalAt131 : markedEndpointPart 11 131 113 = 2870463135365 :=
    certifiedMarkedConcat 11 131 2 111
      80733336296 2789729799069 2870463135365
      endpointMark11At131 totalAt133 (by decide)
  have totalAt129 : markedEndpointPart 11 129 115 = 2952232697754 :=
    certifiedMarkedConcat 11 129 2 113
      81769562389 2870463135365 2952232697754
      endpointMark11At129 totalAt131 (by decide)
  have totalAt127 : markedEndpointPart 11 127 117 = 3035479684339 :=
    certifiedMarkedConcat 11 127 2 115
      83246986585 2952232697754 3035479684339
      endpointMark11At127 totalAt129 (by decide)
  have totalAt125 : markedEndpointPart 11 125 119 = 3120172283403 :=
    certifiedMarkedConcat 11 125 2 117
      84692599064 3035479684339 3120172283403
      endpointMark11At125 totalAt127 (by decide)
  have totalAt123 : markedEndpointPart 11 123 121 = 3206415974622 :=
    certifiedMarkedConcat 11 123 2 119
      86243691219 3120172283403 3206415974622
      endpointMark11At123 totalAt125 (by decide)
  have totalAt121 : markedEndpointPart 11 121 123 = 3294466830504 :=
    certifiedMarkedConcat 11 121 2 121
      88050855882 3206415974622 3294466830504
      endpointMark11At121 totalAt123 (by decide)
  have totalAt119 : markedEndpointPart 11 119 125 = 3384186830669 :=
    certifiedMarkedConcat 11 119 2 123
      89720000165 3294466830504 3384186830669
      endpointMark11At119 totalAt121 (by decide)
  have totalAt117 : markedEndpointPart 11 117 127 = 3475935242420 :=
    certifiedMarkedConcat 11 117 2 125
      91748411751 3384186830669 3475935242420
      endpointMark11At117 totalAt119 (by decide)
  have totalAt115 : markedEndpointPart 11 115 129 = 3569615145779 :=
    certifiedMarkedConcat 11 115 2 127
      93679903359 3475935242420 3569615145779
      endpointMark11At115 totalAt117 (by decide)
  have totalAt113 : markedEndpointPart 11 113 131 = 3665552984514 :=
    certifiedMarkedConcat 11 113 2 129
      95937838735 3569615145779 3665552984514
      endpointMark11At113 totalAt115 (by decide)
  have totalAt111 : markedEndpointPart 11 111 133 = 3763779506330 :=
    certifiedMarkedConcat 11 111 2 131
      98226521816 3665552984514 3763779506330
      endpointMark11At111 totalAt113 (by decide)
  have totalAt109 : markedEndpointPart 11 109 135 = 3864415654985 :=
    certifiedMarkedConcat 11 109 2 133
      100636148655 3763779506330 3864415654985
      endpointMark11At109 totalAt111 (by decide)
  have totalAt107 : markedEndpointPart 11 107 137 = 3967682170681 :=
    certifiedMarkedConcat 11 107 2 135
      103266515696 3864415654985 3967682170681
      endpointMark11At107 totalAt109 (by decide)
  have totalAt105 : markedEndpointPart 11 105 139 = 4073551934352 :=
    certifiedMarkedConcat 11 105 2 137
      105869763671 3967682170681 4073551934352
      endpointMark11At105 totalAt107 (by decide)
  have totalAt103 : markedEndpointPart 11 103 141 = 4182320470733 :=
    certifiedMarkedConcat 11 103 2 139
      108768536381 4073551934352 4182320470733
      endpointMark11At103 totalAt105 (by decide)
  have totalAt101 : markedEndpointPart 11 101 143 = 4294063080476 :=
    certifiedMarkedConcat 11 101 2 141
      111742609743 4182320470733 4294063080476
      endpointMark11At101 totalAt103 (by decide)
  have totalAt99 : markedEndpointPart 11 99 145 = 4408927644749 :=
    certifiedMarkedConcat 11 99 2 143
      114864564273 4294063080476 4408927644749
      endpointMark11At99 totalAt101 (by decide)
  have totalAt97 : markedEndpointPart 11 97 147 = 4527081272144 :=
    certifiedMarkedConcat 11 97 2 145
      118153627395 4408927644749 4527081272144
      endpointMark11At97 totalAt99 (by decide)
  have totalAt95 : markedEndpointPart 11 95 149 = 4648686745837 :=
    certifiedMarkedConcat 11 95 2 147
      121605473693 4527081272144 4648686745837
      endpointMark11At95 totalAt97 (by decide)
  have totalAt93 : markedEndpointPart 11 93 151 = 4773977078925 :=
    certifiedMarkedConcat 11 93 2 149
      125290333088 4648686745837 4773977078925
      endpointMark11At93 totalAt95 (by decide)
  have totalAt91 : markedEndpointPart 11 91 153 = 4903032377554 :=
    certifiedMarkedConcat 11 91 2 151
      129055298629 4773977078925 4903032377554
      endpointMark11At91 totalAt93 (by decide)
  have totalAt89 : markedEndpointPart 11 89 155 = 5036091404331 :=
    certifiedMarkedConcat 11 89 2 153
      133059026777 4903032377554 5036091404331
      endpointMark11At89 totalAt91 (by decide)
  have totalAt87 : markedEndpointPart 11 87 157 = 5173364566517 :=
    certifiedMarkedConcat 11 87 2 155
      137273162186 5036091404331 5173364566517
      endpointMark11At87 totalAt89 (by decide)
  have totalAt85 : markedEndpointPart 11 85 159 = 5315057268900 :=
    certifiedMarkedConcat 11 85 2 157
      141692702383 5173364566517 5315057268900
      endpointMark11At85 totalAt87 (by decide)
  have totalAt83 : markedEndpointPart 11 83 161 = 5461429523415 :=
    certifiedMarkedConcat 11 83 2 159
      146372254515 5315057268900 5461429523415
      endpointMark11At83 totalAt85 (by decide)
  have totalAt81 : markedEndpointPart 11 81 163 = 5612761755983 :=
    certifiedMarkedConcat 11 81 2 161
      151332232568 5461429523415 5612761755983
      endpointMark11At81 totalAt83 (by decide)
  have totalAt79 : markedEndpointPart 11 79 165 = 5769341108787 :=
    certifiedMarkedConcat 11 79 2 163
      156579352804 5612761755983 5769341108787
      endpointMark11At79 totalAt81 (by decide)
  have totalAt77 : markedEndpointPart 11 77 167 = 5931506160788 :=
    certifiedMarkedConcat 11 77 2 165
      162165052001 5769341108787 5931506160788
      endpointMark11At77 totalAt79 (by decide)
  have totalAt75 : markedEndpointPart 11 75 169 = 6099576102810 :=
    certifiedMarkedConcat 11 75 2 167
      168069942022 5931506160788 6099576102810
      endpointMark11At75 totalAt77 (by decide)
  have totalAt73 : markedEndpointPart 11 73 171 = 6273881421652 :=
    certifiedMarkedConcat 11 73 2 169
      174305318842 6099576102810 6273881421652
      endpointMark11At73 totalAt75 (by decide)
  have totalAt71 : markedEndpointPart 11 71 173 = 6454774205535 :=
    certifiedMarkedConcat 11 71 2 171
      180892783883 6273881421652 6454774205535
      endpointMark11At71 totalAt73 (by decide)
  have totalAt69 : markedEndpointPart 11 69 175 = 6642634432517 :=
    certifiedMarkedConcat 11 69 2 173
      187860226982 6454774205535 6642634432517
      endpointMark11At69 totalAt71 (by decide)
  have totalAt67 : markedEndpointPart 11 67 177 = 6837874631126 :=
    certifiedMarkedConcat 11 67 2 175
      195240198609 6642634432517 6837874631126
      endpointMark11At67 totalAt69 (by decide)
  have totalAt65 : markedEndpointPart 11 65 179 = 7040944455975 :=
    certifiedMarkedConcat 11 65 2 177
      203069824849 6837874631126 7040944455975
      endpointMark11At65 totalAt67 (by decide)
  have totalAt63 : markedEndpointPart 11 63 181 = 7252335574177 :=
    certifiedMarkedConcat 11 63 2 179
      211391118202 7040944455975 7252335574177
      endpointMark11At63 totalAt65 (by decide)
  have totalAt61 : markedEndpointPart 11 61 183 = 7472587176160 :=
    certifiedMarkedConcat 11 61 2 181
      220251601983 7252335574177 7472587176160
      endpointMark11At61 totalAt63 (by decide)
  have totalAt59 : markedEndpointPart 11 59 185 = 7702292360049 :=
    certifiedMarkedConcat 11 59 2 183
      229705183889 7472587176160 7702292360049
      endpointMark11At59 totalAt61 (by decide)
  have totalAt57 : markedEndpointPart 11 57 187 = 7942105593101 :=
    certifiedMarkedConcat 11 57 2 185
      239813233052 7702292360049 7942105593101
      endpointMark11At57 totalAt59 (by decide)
  have totalAt55 : markedEndpointPart 11 55 189 = 8192751523544 :=
    certifiedMarkedConcat 11 55 2 187
      250645930443 7942105593101 8192751523544
      endpointMark11At55 totalAt57 (by decide)
  have totalAt53 : markedEndpointPart 11 53 191 = 8421606774481 :=
    certifiedMarkedConcat 11 53 2 189
      228855250937 8192751523544 8421606774481
      endpointMark11At53 totalAt55 (by decide)
  exact (markedEndpoint_whole 11).symm.trans totalAt53

private theorem endpointPairTotal11 : analyticPairWord 1 ⟨5, by decide⟩=256468389672 := by
  have totalAt630 : pairEndpointPart 1 ⟨5, by decide⟩ 630 1 = 23508285 :=
    endpointPair11At630
  have totalAt612 : pairEndpointPart 1 ⟨5, by decide⟩ 612 19 = 2926845118 :=
    (pairEndpoint_split 1 ⟨5, by decide⟩ 612 18 1).trans
      ((congrArg₂ (fun x y : ℤ => x+y) endpointPair11At612 totalAt630).trans (by decide))
  have totalAt594 : pairEndpointPart 1 ⟨5, by decide⟩ 594 37 = 6241441772 :=
    (pairEndpoint_split 1 ⟨5, by decide⟩ 594 18 19).trans
      ((congrArg₂ (fun x y : ℤ => x+y) endpointPair11At594 totalAt612).trans (by decide))
  have totalAt576 : pairEndpointPart 1 ⟨5, by decide⟩ 576 55 = 11782685200 :=
    (pairEndpoint_split 1 ⟨5, by decide⟩ 576 18 37).trans
      ((congrArg₂ (fun x y : ℤ => x+y) endpointPair11At576 totalAt594).trans (by decide))
  have totalAt558 : pairEndpointPart 1 ⟨5, by decide⟩ 558 73 = 14695304576 :=
    (pairEndpoint_split 1 ⟨5, by decide⟩ 558 18 55).trans
      ((congrArg₂ (fun x y : ℤ => x+y) endpointPair11At558 totalAt576).trans (by decide))
  have totalAt540 : pairEndpointPart 1 ⟨5, by decide⟩ 540 91 = 20478276477 :=
    (pairEndpoint_split 1 ⟨5, by decide⟩ 540 18 73).trans
      ((congrArg₂ (fun x y : ℤ => x+y) endpointPair11At540 totalAt558).trans (by decide))
  have totalAt522 : pairEndpointPart 1 ⟨5, by decide⟩ 522 109 = 24375021212 :=
    (pairEndpoint_split 1 ⟨5, by decide⟩ 522 18 91).trans
      ((congrArg₂ (fun x y : ℤ => x+y) endpointPair11At522 totalAt540).trans (by decide))
  have totalAt504 : pairEndpointPart 1 ⟨5, by decide⟩ 504 127 = 30980163832 :=
    (pairEndpoint_split 1 ⟨5, by decide⟩ 504 18 109).trans
      ((congrArg₂ (fun x y : ℤ => x+y) endpointPair11At504 totalAt522).trans (by decide))
  have totalAt486 : pairEndpointPart 1 ⟨5, by decide⟩ 486 145 = 35048868864 :=
    (pairEndpoint_split 1 ⟨5, by decide⟩ 486 18 127).trans
      ((congrArg₂ (fun x y : ℤ => x+y) endpointPair11At486 totalAt504).trans (by decide))
  have totalAt468 : pairEndpointPart 1 ⟨5, by decide⟩ 468 163 = 43592790150 :=
    (pairEndpoint_split 1 ⟨5, by decide⟩ 468 18 145).trans
      ((congrArg₂ (fun x y : ℤ => x+y) endpointPair11At468 totalAt486).trans (by decide))
  have totalAt450 : pairEndpointPart 1 ⟨5, by decide⟩ 450 181 = 46731465381 :=
    (pairEndpoint_split 1 ⟨5, by decide⟩ 450 18 163).trans
      ((congrArg₂ (fun x y : ℤ => x+y) endpointPair11At450 totalAt468).trans (by decide))
  have totalAt432 : pairEndpointPart 1 ⟨5, by decide⟩ 432 199 = 55411391990 :=
    (pairEndpoint_split 1 ⟨5, by decide⟩ 432 18 181).trans
      ((congrArg₂ (fun x y : ℤ => x+y) endpointPair11At432 totalAt450).trans (by decide))
  have totalAt414 : pairEndpointPart 1 ⟨5, by decide⟩ 414 217 = 60360949629 :=
    (pairEndpoint_split 1 ⟨5, by decide⟩ 414 18 199).trans
      ((congrArg₂ (fun x y : ℤ => x+y) endpointPair11At414 totalAt432).trans (by decide))
  have totalAt396 : pairEndpointPart 1 ⟨5, by decide⟩ 396 235 = 66914339090 :=
    (pairEndpoint_split 1 ⟨5, by decide⟩ 396 18 217).trans
      ((congrArg₂ (fun x y : ℤ => x+y) endpointPair11At396 totalAt414).trans (by decide))
  have totalAt378 : pairEndpointPart 1 ⟨5, by decide⟩ 378 253 = 77280475128 :=
    (pairEndpoint_split 1 ⟨5, by decide⟩ 378 18 235).trans
      ((congrArg₂ (fun x y : ℤ => x+y) endpointPair11At378 totalAt396).trans (by decide))
  have totalAt360 : pairEndpointPart 1 ⟨5, by decide⟩ 360 271 = 80757779482 :=
    (pairEndpoint_split 1 ⟨5, by decide⟩ 360 18 253).trans
      ((congrArg₂ (fun x y : ℤ => x+y) endpointPair11At360 totalAt378).trans (by decide))
  have totalAt342 : pairEndpointPart 1 ⟨5, by decide⟩ 342 289 = 89816644661 :=
    (pairEndpoint_split 1 ⟨5, by decide⟩ 342 18 271).trans
      ((congrArg₂ (fun x y : ℤ => x+y) endpointPair11At342 totalAt360).trans (by decide))
  have totalAt324 : pairEndpointPart 1 ⟨5, by decide⟩ 324 307 = 99091571370 :=
    (pairEndpoint_split 1 ⟨5, by decide⟩ 324 18 289).trans
      ((congrArg₂ (fun x y : ℤ => x+y) endpointPair11At324 totalAt342).trans (by decide))
  have totalAt306 : pairEndpointPart 1 ⟨5, by decide⟩ 306 325 = 103858749382 :=
    (pairEndpoint_split 1 ⟨5, by decide⟩ 306 18 307).trans
      ((congrArg₂ (fun x y : ℤ => x+y) endpointPair11At306 totalAt324).trans (by decide))
  have totalAt288 : pairEndpointPart 1 ⟨5, by decide⟩ 288 343 = 114696405273 :=
    (pairEndpoint_split 1 ⟨5, by decide⟩ 288 18 325).trans
      ((congrArg₂ (fun x y : ℤ => x+y) endpointPair11At288 totalAt306).trans (by decide))
  have totalAt270 : pairEndpointPart 1 ⟨5, by decide⟩ 270 361 = 122562181613 :=
    (pairEndpoint_split 1 ⟨5, by decide⟩ 270 18 343).trans
      ((congrArg₂ (fun x y : ℤ => x+y) endpointPair11At270 totalAt288).trans (by decide))
  have totalAt252 : pairEndpointPart 1 ⟨5, by decide⟩ 252 379 = 128116938476 :=
    (pairEndpoint_split 1 ⟨5, by decide⟩ 252 18 361).trans
      ((congrArg₂ (fun x y : ℤ => x+y) endpointPair11At252 totalAt270).trans (by decide))
  have totalAt234 : pairEndpointPart 1 ⟨5, by decide⟩ 234 397 = 139886690100 :=
    (pairEndpoint_split 1 ⟨5, by decide⟩ 234 18 379).trans
      ((congrArg₂ (fun x y : ℤ => x+y) endpointPair11At234 totalAt252).trans (by decide))
  have totalAt216 : pairEndpointPart 1 ⟨5, by decide⟩ 216 415 = 147476799772 :=
    (pairEndpoint_split 1 ⟨5, by decide⟩ 216 18 397).trans
      ((congrArg₂ (fun x y : ℤ => x+y) endpointPair11At216 totalAt234).trans (by decide))
  have totalAt198 : pairEndpointPart 1 ⟨5, by decide⟩ 198 433 = 153560964699 :=
    (pairEndpoint_split 1 ⟨5, by decide⟩ 198 18 415).trans
      ((congrArg₂ (fun x y : ℤ => x+y) endpointPair11At198 totalAt216).trans (by decide))
  have totalAt180 : pairEndpointPart 1 ⟨5, by decide⟩ 180 451 = 166038999126 :=
    (pairEndpoint_split 1 ⟨5, by decide⟩ 180 18 433).trans
      ((congrArg₂ (fun x y : ℤ => x+y) endpointPair11At180 totalAt198).trans (by decide))
  have totalAt162 : pairEndpointPart 1 ⟨5, by decide⟩ 162 469 = 173951142954 :=
    (pairEndpoint_split 1 ⟨5, by decide⟩ 162 18 451).trans
      ((congrArg₂ (fun x y : ℤ => x+y) endpointPair11At162 totalAt180).trans (by decide))
  have totalAt144 : pairEndpointPart 1 ⟨5, by decide⟩ 144 487 = 179937823130 :=
    (pairEndpoint_split 1 ⟨5, by decide⟩ 144 18 469).trans
      ((congrArg₂ (fun x y : ℤ => x+y) endpointPair11At144 totalAt162).trans (by decide))
  have totalAt126 : pairEndpointPart 1 ⟨5, by decide⟩ 126 505 = 192184521282 :=
    (pairEndpoint_split 1 ⟨5, by decide⟩ 126 18 487).trans
      ((congrArg₂ (fun x y : ℤ => x+y) endpointPair11At126 totalAt144).trans (by decide))
  have totalAt108 : pairEndpointPart 1 ⟨5, by decide⟩ 108 523 = 201956405289 :=
    (pairEndpoint_split 1 ⟨5, by decide⟩ 108 18 505).trans
      ((congrArg₂ (fun x y : ℤ => x+y) endpointPair11At108 totalAt126).trans (by decide))
  have totalAt90 : pairEndpointPart 1 ⟨5, by decide⟩ 90 541 = 207552273181 :=
    (pairEndpoint_split 1 ⟨5, by decide⟩ 90 18 523).trans
      ((congrArg₂ (fun x y : ℤ => x+y) endpointPair11At90 totalAt108).trans (by decide))
  have totalAt72 : pairEndpointPart 1 ⟨5, by decide⟩ 72 559 = 219335098797 :=
    (pairEndpoint_split 1 ⟨5, by decide⟩ 72 18 541).trans
      ((congrArg₂ (fun x y : ℤ => x+y) endpointPair11At72 totalAt90).trans (by decide))
  have totalAt54 : pairEndpointPart 1 ⟨5, by decide⟩ 54 577 = 231711993836 :=
    (pairEndpoint_split 1 ⟨5, by decide⟩ 54 18 559).trans
      ((congrArg₂ (fun x y : ℤ => x+y) endpointPair11At54 totalAt72).trans (by decide))
  have totalAt36 : pairEndpointPart 1 ⟨5, by decide⟩ 36 595 = 235182718591 :=
    (pairEndpoint_split 1 ⟨5, by decide⟩ 36 18 577).trans
      ((congrArg₂ (fun x y : ℤ => x+y) endpointPair11At36 totalAt54).trans (by decide))
  have totalAt18 : pairEndpointPart 1 ⟨5, by decide⟩ 18 613 = 243007616870 :=
    (pairEndpoint_split 1 ⟨5, by decide⟩ 18 18 595).trans
      ((congrArg₂ (fun x y : ℤ => x+y) endpointPair11At18 totalAt36).trans (by decide))
  have totalAt0 : pairEndpointPart 1 ⟨5, by decide⟩ 0 631 = 256468389672 :=
    (pairEndpoint_split 1 ⟨5, by decide⟩ 0 18 613).trans
      ((congrArg₂ (fun x y : ℤ => x+y) endpointPair11At0 totalAt18).trans (by decide))
  exact (pairEndpoint_whole 1 ⟨5, by decide⟩).symm.trans totalAt0

private theorem checkedCost11 : signedEndpointCost 1 ⟨5, by decide⟩=8761193486900057 := by
  change (1073:ℤ)*((analyticMarkedFor packedPower 11:ℤ)-analyticPairWord 1 ⟨5, by decide⟩)=8761193486900057
  exact (congrArg₂ (fun mark : ℕ => fun refund : ℤ => (1073:ℤ)*((mark:ℤ)-refund))
    endpointMarkTotal11 endpointPairTotal11).trans (by decide)

theorem verified {n : ℕ} (lo : 2^2183 ≤ (n^2+2*n)^4) (hi : (n^2+2*n)^4 < 2^2195) : HoldsAt n :=
  of_four_signed_costs checkedCost0.le checkedCost10.le checkedCost1.le checkedCost11.le lo hi

def intervalStop : ℕ := 39364529078568512221934334587939312244689116234814871565244508760624827386950752797

set_option exponentiation.threshold 10000000 in
theorem holdsAt_interval {n : ℕ} (lo : 13917462724835416107011575945638446661671005797865160995712126129558915109275133553 ≤ n) (hi : n < intervalStop) : HoldsAt n := by
  have monotone {x y : ℕ} (h : x ≤ y) : (x^2+2*x)^4 ≤ (y^2+2*y)^4 :=
    Nat.pow_le_pow_left (Nat.add_le_add (Nat.pow_le_pow_left h 2) (Nat.mul_le_mul_left 2 h)) 4
  have first : 2^2183 ≤ ((13917462724835416107011575945638446661671005797865160995712126129558915109275133553:ℕ)^2+2*(13917462724835416107011575945638446661671005797865160995712126129558915109275133553:ℕ))^4 := by decide +kernel
  have last : ((39364529078568512221934334587939312244689116234814871565244508760624827386950752796:ℕ)^2+2*39364529078568512221934334587939312244689116234814871565244508760624827386950752796)^4 < 2^2195 := by decide +kernel
  have inside : n ≤ 39364529078568512221934334587939312244689116234814871565244508760624827386950752796 := Nat.le_of_lt_succ hi
  exact verified (first.trans (monotone lo)) ((monotone inside).trans_lt last)

#print axioms verified
#print axioms holdsAt_interval

end OppermannP2.AdaptiveD9CompactBand2183Through2195
