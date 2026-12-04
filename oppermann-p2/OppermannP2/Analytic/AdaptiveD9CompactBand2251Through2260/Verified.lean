import OppermannP2.Analytic.AdaptiveD9CompactBand2251Through2260.EndpointChunks.Mark58
import OppermannP2.Analytic.AdaptiveD9CompactBand2251Through2260.EndpointChunks.Mark66
import OppermannP2.Analytic.AdaptiveD9CompactBand2251Through2260.EndpointChunks.Mark74
import OppermannP2.Analytic.AdaptiveD9CompactBand2251Through2260.EndpointChunks.Mark82
import OppermannP2.Analytic.AdaptiveD9CompactBand2251Through2260.EndpointChunks.Mark90
import OppermannP2.Analytic.AdaptiveD9CompactBand2251Through2260.EndpointChunks.Mark98
import OppermannP2.Analytic.AdaptiveD9CompactBand2251Through2260.EndpointChunks.Mark106
import OppermannP2.Analytic.AdaptiveD9CompactBand2251Through2260.EndpointChunks.Mark114
import OppermannP2.Analytic.AdaptiveD9CompactBand2251Through2260.EndpointChunks.Mark122
import OppermannP2.Analytic.AdaptiveD9CompactBand2251Through2260.EndpointChunks.Mark130
import OppermannP2.Analytic.AdaptiveD9CompactBand2251Through2260.EndpointChunks.Mark138
import OppermannP2.Analytic.AdaptiveD9CompactBand2251Through2260.EndpointChunks.Mark146
import OppermannP2.Analytic.AdaptiveD9CompactBand2251Through2260.EndpointChunks.Mark154
import OppermannP2.Analytic.AdaptiveD9CompactBand2251Through2260.EndpointChunks.Mark162
import OppermannP2.Analytic.AdaptiveD9CompactBand2251Through2260.EndpointChunks.Mark170
import OppermannP2.Analytic.AdaptiveD9CompactBand2251Through2260.EndpointChunks.Mark178
import OppermannP2.Analytic.AdaptiveD9CompactBand2251Through2260.EndpointChunks.Mark186
import OppermannP2.Analytic.AdaptiveD9CompactBand2251Through2260.EndpointChunks.Mark194
import OppermannP2.Analytic.AdaptiveD9CompactBand2251Through2260.EndpointChunks.Mark202
import OppermannP2.Analytic.AdaptiveD9CompactBand2251Through2260.EndpointChunks.Mark210
import OppermannP2.Analytic.AdaptiveD9CompactBand2251Through2260.EndpointChunks.Mark218
import OppermannP2.Analytic.AdaptiveD9CompactBand2251Through2260.EndpointChunks.Mark226
import OppermannP2.Analytic.AdaptiveD9CompactBand2251Through2260.EndpointChunks.Mark234
import OppermannP2.Analytic.AdaptiveD9CompactBand2251Through2260.EndpointChunks.Mark246
import OppermannP2.Analytic.AdaptiveD9CompactBand2251Through2260.EndpointChunks.Pair0
import OppermannP2.Analytic.AdaptiveD9CompactBand2251Through2260.EndpointChunks.Pair72
import OppermannP2.Analytic.AdaptiveD9CompactBand2251Through2260.EndpointChunks.Pair144
import OppermannP2.Analytic.AdaptiveD9CompactBand2251Through2260.EndpointChunks.Pair216
import OppermannP2.Analytic.AdaptiveD9CompactBand2251Through2260.EndpointChunks.Pair288
import OppermannP2.Analytic.AdaptiveD9CompactBand2251Through2260.EndpointChunks.Pair360

/-! Generated integer endpoint certificate. -/

namespace OppermannP2.AdaptiveD9CompactBand2251Through2260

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

private theorem endpointMarkTotal0 : analyticMarkedFor packedPower 0=8306971951563 := by
  have totalAt254 : markedEndpointPart 0 254 1 = 16383246523 :=
    endpointMark0At254
  have totalAt250 : markedEndpointPart 0 250 5 = 81710490988 :=
    certifiedMarkedConcat 0 250 4 1
      65327244465 16383246523 81710490988
      endpointMark0At250 totalAt254 (by decide)
  have totalAt246 : markedEndpointPart 0 246 9 = 146947800993 :=
    certifiedMarkedConcat 0 246 4 5
      65237310005 81710490988 146947800993
      endpointMark0At246 totalAt250 (by decide)
  have totalAt242 : markedEndpointPart 0 242 13 = 212066645750 :=
    certifiedMarkedConcat 0 242 4 9
      65118844757 146947800993 212066645750
      endpointMark0At242 totalAt246 (by decide)
  have totalAt238 : markedEndpointPart 0 238 17 = 277349735112 :=
    certifiedMarkedConcat 0 238 4 13
      65283089362 212066645750 277349735112
      endpointMark0At238 totalAt242 (by decide)
  have totalAt236 : markedEndpointPart 0 236 19 = 310084085030 :=
    certifiedMarkedConcat 0 236 2 17
      32734349918 277349735112 310084085030
      endpointMark0At236 totalAt238 (by decide)
  have totalAt234 : markedEndpointPart 0 234 21 = 342879300365 :=
    certifiedMarkedConcat 0 234 2 19
      32795215335 310084085030 342879300365
      endpointMark0At234 totalAt236 (by decide)
  have totalAt232 : markedEndpointPart 0 232 23 = 375783349278 :=
    certifiedMarkedConcat 0 232 2 21
      32904048913 342879300365 375783349278
      endpointMark0At232 totalAt234 (by decide)
  have totalAt230 : markedEndpointPart 0 230 25 = 408813771344 :=
    certifiedMarkedConcat 0 230 2 23
      33030422066 375783349278 408813771344
      endpointMark0At230 totalAt232 (by decide)
  have totalAt228 : markedEndpointPart 0 228 27 = 441981666189 :=
    certifiedMarkedConcat 0 228 2 25
      33167894845 408813771344 441981666189
      endpointMark0At228 totalAt230 (by decide)
  have totalAt226 : markedEndpointPart 0 226 29 = 475325959708 :=
    certifiedMarkedConcat 0 226 2 27
      33344293519 441981666189 475325959708
      endpointMark0At226 totalAt228 (by decide)
  have totalAt224 : markedEndpointPart 0 224 31 = 508872345981 :=
    certifiedMarkedConcat 0 224 2 29
      33546386273 475325959708 508872345981
      endpointMark0At224 totalAt226 (by decide)
  have totalAt222 : markedEndpointPart 0 222 33 = 542867677847 :=
    certifiedMarkedConcat 0 222 2 31
      33995331866 508872345981 542867677847
      endpointMark0At222 totalAt224 (by decide)
  have totalAt220 : markedEndpointPart 0 220 35 = 577646387481 :=
    certifiedMarkedConcat 0 220 2 33
      34778709634 542867677847 577646387481
      endpointMark0At220 totalAt222 (by decide)
  have totalAt218 : markedEndpointPart 0 218 37 = 613471672251 :=
    certifiedMarkedConcat 0 218 2 35
      35825284770 577646387481 613471672251
      endpointMark0At218 totalAt220 (by decide)
  have totalAt216 : markedEndpointPart 0 216 39 = 650428564569 :=
    certifiedMarkedConcat 0 216 2 37
      36956892318 613471672251 650428564569
      endpointMark0At216 totalAt218 (by decide)
  have totalAt214 : markedEndpointPart 0 214 41 = 688566949586 :=
    certifiedMarkedConcat 0 214 2 39
      38138385017 650428564569 688566949586
      endpointMark0At214 totalAt216 (by decide)
  have totalAt212 : markedEndpointPart 0 212 43 = 727832278356 :=
    certifiedMarkedConcat 0 212 2 41
      39265328770 688566949586 727832278356
      endpointMark0At212 totalAt214 (by decide)
  have totalAt210 : markedEndpointPart 0 210 45 = 768211467107 :=
    certifiedMarkedConcat 0 210 2 43
      40379188751 727832278356 768211467107
      endpointMark0At210 totalAt212 (by decide)
  have totalAt208 : markedEndpointPart 0 208 47 = 809634316419 :=
    certifiedMarkedConcat 0 208 2 45
      41422849312 768211467107 809634316419
      endpointMark0At208 totalAt210 (by decide)
  have totalAt206 : markedEndpointPart 0 206 49 = 852106135239 :=
    certifiedMarkedConcat 0 206 2 47
      42471818820 809634316419 852106135239
      endpointMark0At206 totalAt208 (by decide)
  have totalAt204 : markedEndpointPart 0 204 51 = 895593295173 :=
    certifiedMarkedConcat 0 204 2 49
      43487159934 852106135239 895593295173
      endpointMark0At204 totalAt206 (by decide)
  have totalAt202 : markedEndpointPart 0 202 53 = 940138623574 :=
    certifiedMarkedConcat 0 202 2 51
      44545328401 895593295173 940138623574
      endpointMark0At202 totalAt204 (by decide)
  have totalAt200 : markedEndpointPart 0 200 55 = 985712403852 :=
    certifiedMarkedConcat 0 200 2 53
      45573780278 940138623574 985712403852
      endpointMark0At200 totalAt202 (by decide)
  have totalAt198 : markedEndpointPart 0 198 57 = 1032355048449 :=
    certifiedMarkedConcat 0 198 2 55
      46642644597 985712403852 1032355048449
      endpointMark0At198 totalAt200 (by decide)
  have totalAt196 : markedEndpointPart 0 196 59 = 1079899765533 :=
    certifiedMarkedConcat 0 196 2 57
      47544717084 1032355048449 1079899765533
      endpointMark0At196 totalAt198 (by decide)
  have totalAt194 : markedEndpointPart 0 194 61 = 1128491479534 :=
    certifiedMarkedConcat 0 194 2 59
      48591714001 1079899765533 1128491479534
      endpointMark0At194 totalAt196 (by decide)
  have totalAt192 : markedEndpointPart 0 192 63 = 1178120960026 :=
    certifiedMarkedConcat 0 192 2 61
      49629480492 1128491479534 1178120960026
      endpointMark0At192 totalAt194 (by decide)
  have totalAt190 : markedEndpointPart 0 190 65 = 1228761584007 :=
    certifiedMarkedConcat 0 190 2 63
      50640623981 1178120960026 1228761584007
      endpointMark0At190 totalAt192 (by decide)
  have totalAt188 : markedEndpointPart 0 188 67 = 1280497082547 :=
    certifiedMarkedConcat 0 188 2 65
      51735498540 1228761584007 1280497082547
      endpointMark0At188 totalAt190 (by decide)
  have totalAt186 : markedEndpointPart 0 186 69 = 1333224465765 :=
    certifiedMarkedConcat 0 186 2 67
      52727383218 1280497082547 1333224465765
      endpointMark0At186 totalAt188 (by decide)
  have totalAt184 : markedEndpointPart 0 184 71 = 1387043097932 :=
    certifiedMarkedConcat 0 184 2 69
      53818632167 1333224465765 1387043097932
      endpointMark0At184 totalAt186 (by decide)
  have totalAt182 : markedEndpointPart 0 182 73 = 1441943919546 :=
    certifiedMarkedConcat 0 182 2 71
      54900821614 1387043097932 1441943919546
      endpointMark0At182 totalAt184 (by decide)
  have totalAt180 : markedEndpointPart 0 180 75 = 1497895035452 :=
    certifiedMarkedConcat 0 180 2 73
      55951115906 1441943919546 1497895035452
      endpointMark0At180 totalAt182 (by decide)
  have totalAt178 : markedEndpointPart 0 178 77 = 1554953514643 :=
    certifiedMarkedConcat 0 178 2 75
      57058479191 1497895035452 1554953514643
      endpointMark0At178 totalAt180 (by decide)
  have totalAt176 : markedEndpointPart 0 176 79 = 1613092552473 :=
    certifiedMarkedConcat 0 176 2 77
      58139037830 1554953514643 1613092552473
      endpointMark0At176 totalAt178 (by decide)
  have totalAt174 : markedEndpointPart 0 174 81 = 1672388973671 :=
    certifiedMarkedConcat 0 174 2 79
      59296421198 1613092552473 1672388973671
      endpointMark0At174 totalAt176 (by decide)
  have totalAt172 : markedEndpointPart 0 172 83 = 1732778716110 :=
    certifiedMarkedConcat 0 172 2 81
      60389742439 1672388973671 1732778716110
      endpointMark0At172 totalAt174 (by decide)
  have totalAt170 : markedEndpointPart 0 170 85 = 1794333991844 :=
    certifiedMarkedConcat 0 170 2 83
      61555275734 1732778716110 1794333991844
      endpointMark0At170 totalAt172 (by decide)
  have totalAt168 : markedEndpointPart 0 168 87 = 1857073681308 :=
    certifiedMarkedConcat 0 168 2 85
      62739689464 1794333991844 1857073681308
      endpointMark0At168 totalAt170 (by decide)
  have totalAt166 : markedEndpointPart 0 166 89 = 1920962219756 :=
    certifiedMarkedConcat 0 166 2 87
      63888538448 1857073681308 1920962219756
      endpointMark0At166 totalAt168 (by decide)
  have totalAt164 : markedEndpointPart 0 164 91 = 1986103835502 :=
    certifiedMarkedConcat 0 164 2 89
      65141615746 1920962219756 1986103835502
      endpointMark0At164 totalAt166 (by decide)
  have totalAt162 : markedEndpointPart 0 162 93 = 2052408273157 :=
    certifiedMarkedConcat 0 162 2 91
      66304437655 1986103835502 2052408273157
      endpointMark0At162 totalAt164 (by decide)
  have totalAt160 : markedEndpointPart 0 160 95 = 2119981464074 :=
    certifiedMarkedConcat 0 160 2 93
      67573190917 2052408273157 2119981464074
      endpointMark0At160 totalAt162 (by decide)
  have totalAt158 : markedEndpointPart 0 158 97 = 2188826492455 :=
    certifiedMarkedConcat 0 158 2 95
      68845028381 2119981464074 2188826492455
      endpointMark0At158 totalAt160 (by decide)
  have totalAt156 : markedEndpointPart 0 156 99 = 2258927406166 :=
    certifiedMarkedConcat 0 156 2 97
      70100913711 2188826492455 2258927406166
      endpointMark0At156 totalAt158 (by decide)
  have totalAt154 : markedEndpointPart 0 154 101 = 2330350752416 :=
    certifiedMarkedConcat 0 154 2 99
      71423346250 2258927406166 2330350752416
      endpointMark0At154 totalAt156 (by decide)
  have totalAt152 : markedEndpointPart 0 152 103 = 2403085215323 :=
    certifiedMarkedConcat 0 152 2 101
      72734462907 2330350752416 2403085215323
      endpointMark0At152 totalAt154 (by decide)
  have totalAt150 : markedEndpointPart 0 150 105 = 2477197768353 :=
    certifiedMarkedConcat 0 150 2 103
      74112553030 2403085215323 2477197768353
      endpointMark0At150 totalAt152 (by decide)
  have totalAt148 : markedEndpointPart 0 148 107 = 2552565850155 :=
    certifiedMarkedConcat 0 148 2 105
      75368081802 2477197768353 2552565850155
      endpointMark0At148 totalAt150 (by decide)
  have totalAt146 : markedEndpointPart 0 146 109 = 2629011533921 :=
    certifiedMarkedConcat 0 146 2 107
      76445683766 2552565850155 2629011533921
      endpointMark0At146 totalAt148 (by decide)
  have totalAt144 : markedEndpointPart 0 144 111 = 2706517763243 :=
    certifiedMarkedConcat 0 144 2 109
      77506229322 2629011533921 2706517763243
      endpointMark0At144 totalAt146 (by decide)
  have totalAt142 : markedEndpointPart 0 142 113 = 2785012865449 :=
    certifiedMarkedConcat 0 142 2 111
      78495102206 2706517763243 2785012865449
      endpointMark0At142 totalAt144 (by decide)
  have totalAt140 : markedEndpointPart 0 140 115 = 2864594141285 :=
    certifiedMarkedConcat 0 140 2 113
      79581275836 2785012865449 2864594141285
      endpointMark0At140 totalAt142 (by decide)
  have totalAt138 : markedEndpointPart 0 138 117 = 2945215932313 :=
    certifiedMarkedConcat 0 138 2 115
      80621791028 2864594141285 2945215932313
      endpointMark0At138 totalAt140 (by decide)
  have totalAt136 : markedEndpointPart 0 136 119 = 3026988703248 :=
    certifiedMarkedConcat 0 136 2 117
      81772770935 2945215932313 3026988703248
      endpointMark0At136 totalAt138 (by decide)
  have totalAt134 : markedEndpointPart 0 134 121 = 3109872471107 :=
    certifiedMarkedConcat 0 134 2 119
      82883767859 3026988703248 3109872471107
      endpointMark0At134 totalAt136 (by decide)
  have totalAt132 : markedEndpointPart 0 132 123 = 3193979958184 :=
    certifiedMarkedConcat 0 132 2 121
      84107487077 3109872471107 3193979958184
      endpointMark0At132 totalAt134 (by decide)
  have totalAt130 : markedEndpointPart 0 130 125 = 3279265474854 :=
    certifiedMarkedConcat 0 130 2 123
      85285516670 3193979958184 3279265474854
      endpointMark0At130 totalAt132 (by decide)
  have totalAt128 : markedEndpointPart 0 128 127 = 3365845943183 :=
    certifiedMarkedConcat 0 128 2 125
      86580468329 3279265474854 3365845943183
      endpointMark0At128 totalAt130 (by decide)
  have totalAt126 : markedEndpointPart 0 126 129 = 3453730227728 :=
    certifiedMarkedConcat 0 126 2 127
      87884284545 3365845943183 3453730227728
      endpointMark0At126 totalAt128 (by decide)
  have totalAt124 : markedEndpointPart 0 124 131 = 3543090142076 :=
    certifiedMarkedConcat 0 124 2 129
      89359914348 3453730227728 3543090142076
      endpointMark0At124 totalAt126 (by decide)
  have totalAt122 : markedEndpointPart 0 122 133 = 3634013189018 :=
    certifiedMarkedConcat 0 122 2 131
      90923046942 3543090142076 3634013189018
      endpointMark0At122 totalAt124 (by decide)
  have totalAt120 : markedEndpointPart 0 120 135 = 3726622933960 :=
    certifiedMarkedConcat 0 120 2 133
      92609744942 3634013189018 3726622933960
      endpointMark0At120 totalAt122 (by decide)
  have totalAt118 : markedEndpointPart 0 118 137 = 3821057883326 :=
    certifiedMarkedConcat 0 118 2 135
      94434949366 3726622933960 3821057883326
      endpointMark0At118 totalAt120 (by decide)
  have totalAt116 : markedEndpointPart 0 116 139 = 3917407976581 :=
    certifiedMarkedConcat 0 116 2 137
      96350093255 3821057883326 3917407976581
      endpointMark0At116 totalAt118 (by decide)
  have totalAt114 : markedEndpointPart 0 114 141 = 4015836658433 :=
    certifiedMarkedConcat 0 114 2 139
      98428681852 3917407976581 4015836658433
      endpointMark0At114 totalAt116 (by decide)
  have totalAt112 : markedEndpointPart 0 112 143 = 4116418402484 :=
    certifiedMarkedConcat 0 112 2 141
      100581744051 4015836658433 4116418402484
      endpointMark0At112 totalAt114 (by decide)
  have totalAt110 : markedEndpointPart 0 110 145 = 4219316515082 :=
    certifiedMarkedConcat 0 110 2 143
      102898112598 4116418402484 4219316515082
      endpointMark0At110 totalAt112 (by decide)
  have totalAt108 : markedEndpointPart 0 108 147 = 4324642233843 :=
    certifiedMarkedConcat 0 108 2 145
      105325718761 4219316515082 4324642233843
      endpointMark0At108 totalAt110 (by decide)
  have totalAt106 : markedEndpointPart 0 106 149 = 4432550396972 :=
    certifiedMarkedConcat 0 106 2 147
      107908163129 4324642233843 4432550396972
      endpointMark0At106 totalAt108 (by decide)
  have totalAt104 : markedEndpointPart 0 104 151 = 4543162136840 :=
    certifiedMarkedConcat 0 104 2 149
      110611739868 4432550396972 4543162136840
      endpointMark0At104 totalAt106 (by decide)
  have totalAt102 : markedEndpointPart 0 102 153 = 4656619202616 :=
    certifiedMarkedConcat 0 102 2 151
      113457065776 4543162136840 4656619202616
      endpointMark0At102 totalAt104 (by decide)
  have totalAt100 : markedEndpointPart 0 100 155 = 4773098073963 :=
    certifiedMarkedConcat 0 100 2 153
      116478871347 4656619202616 4773098073963
      endpointMark0At100 totalAt102 (by decide)
  have totalAt98 : markedEndpointPart 0 98 157 = 4892724548701 :=
    certifiedMarkedConcat 0 98 2 155
      119626474738 4773098073963 4892724548701
      endpointMark0At98 totalAt100 (by decide)
  have totalAt96 : markedEndpointPart 0 96 159 = 5015686485139 :=
    certifiedMarkedConcat 0 96 2 157
      122961936438 4892724548701 5015686485139
      endpointMark0At96 totalAt98 (by decide)
  have totalAt94 : markedEndpointPart 0 94 161 = 5142142961695 :=
    certifiedMarkedConcat 0 94 2 159
      126456476556 5015686485139 5142142961695
      endpointMark0At94 totalAt96 (by decide)
  have totalAt92 : markedEndpointPart 0 92 163 = 5272289388634 :=
    certifiedMarkedConcat 0 92 2 161
      130146426939 5142142961695 5272289388634
      endpointMark0At92 totalAt94 (by decide)
  have totalAt90 : markedEndpointPart 0 90 165 = 5406304622739 :=
    certifiedMarkedConcat 0 90 2 163
      134015234105 5272289388634 5406304622739
      endpointMark0At90 totalAt92 (by decide)
  have totalAt88 : markedEndpointPart 0 88 167 = 5544390982473 :=
    certifiedMarkedConcat 0 88 2 165
      138086359734 5406304622739 5544390982473
      endpointMark0At88 totalAt90 (by decide)
  have totalAt86 : markedEndpointPart 0 86 169 = 5686796710731 :=
    certifiedMarkedConcat 0 86 2 167
      142405728258 5544390982473 5686796710731
      endpointMark0At86 totalAt88 (by decide)
  have totalAt84 : markedEndpointPart 0 84 171 = 5833741758515 :=
    certifiedMarkedConcat 0 84 2 169
      146945047784 5686796710731 5833741758515
      endpointMark0At84 totalAt86 (by decide)
  have totalAt82 : markedEndpointPart 0 82 173 = 5985516667408 :=
    certifiedMarkedConcat 0 82 2 171
      151774908893 5833741758515 5985516667408
      endpointMark0At82 totalAt84 (by decide)
  have totalAt80 : markedEndpointPart 0 80 175 = 6142437911532 :=
    certifiedMarkedConcat 0 80 2 173
      156921244124 5985516667408 6142437911532
      endpointMark0At80 totalAt82 (by decide)
  have totalAt78 : markedEndpointPart 0 78 177 = 6304808129959 :=
    certifiedMarkedConcat 0 78 2 175
      162370218427 6142437911532 6304808129959
      endpointMark0At78 totalAt80 (by decide)
  have totalAt76 : markedEndpointPart 0 76 179 = 6472937408952 :=
    certifiedMarkedConcat 0 76 2 177
      168129278993 6304808129959 6472937408952
      endpointMark0At76 totalAt78 (by decide)
  have totalAt74 : markedEndpointPart 0 74 181 = 6647144858011 :=
    certifiedMarkedConcat 0 74 2 179
      174207449059 6472937408952 6647144858011
      endpointMark0At74 totalAt76 (by decide)
  have totalAt72 : markedEndpointPart 0 72 183 = 6827769646153 :=
    certifiedMarkedConcat 0 72 2 181
      180624788142 6647144858011 6827769646153
      endpointMark0At72 totalAt74 (by decide)
  have totalAt70 : markedEndpointPart 0 70 185 = 7015177084939 :=
    certifiedMarkedConcat 0 70 2 183
      187407438786 6827769646153 7015177084939
      endpointMark0At70 totalAt72 (by decide)
  have totalAt68 : markedEndpointPart 0 68 187 = 7209763306794 :=
    certifiedMarkedConcat 0 68 2 185
      194586221855 7015177084939 7209763306794
      endpointMark0At68 totalAt70 (by decide)
  have totalAt66 : markedEndpointPart 0 66 189 = 7411959564413 :=
    certifiedMarkedConcat 0 66 2 187
      202196257619 7209763306794 7411959564413
      endpointMark0At66 totalAt68 (by decide)
  have totalAt64 : markedEndpointPart 0 64 191 = 7622236784407 :=
    certifiedMarkedConcat 0 64 2 189
      210277219994 7411959564413 7622236784407
      endpointMark0At64 totalAt66 (by decide)
  have totalAt62 : markedEndpointPart 0 62 193 = 7841110694137 :=
    certifiedMarkedConcat 0 62 2 191
      218873909730 7622236784407 7841110694137
      endpointMark0At62 totalAt64 (by decide)
  have totalAt60 : markedEndpointPart 0 60 195 = 8069147732033 :=
    certifiedMarkedConcat 0 60 2 193
      228037037896 7841110694137 8069147732033
      endpointMark0At60 totalAt62 (by decide)
  have totalAt58 : markedEndpointPart 0 58 197 = 8306971951563 :=
    certifiedMarkedConcat 0 58 2 195
      237824219530 8069147732033 8306971951563
      endpointMark0At58 totalAt60 (by decide)
  exact (markedEndpoint_whole 0).symm.trans totalAt58

private theorem endpointPairTotal0 : analyticPairWord 0 ⟨0, by decide⟩=144249605837 := by
  have totalAt396 : pairEndpointPart 0 ⟨0, by decide⟩ 396 17 = 1943820859 :=
    endpointPair0At396
  have totalAt378 : pairEndpointPart 0 ⟨0, by decide⟩ 378 35 = 8613032355 :=
    (pairEndpoint_split 0 ⟨0, by decide⟩ 378 18 17).trans
      ((congrArg₂ (fun x y : ℤ => x+y) endpointPair0At378 totalAt396).trans (by decide))
  have totalAt360 : pairEndpointPart 0 ⟨0, by decide⟩ 360 53 = 10675793066 :=
    (pairEndpoint_split 0 ⟨0, by decide⟩ 360 18 35).trans
      ((congrArg₂ (fun x y : ℤ => x+y) endpointPair0At360 totalAt378).trans (by decide))
  have totalAt342 : pairEndpointPart 0 ⟨0, by decide⟩ 342 71 = 17608364003 :=
    (pairEndpoint_split 0 ⟨0, by decide⟩ 342 18 53).trans
      ((congrArg₂ (fun x y : ℤ => x+y) endpointPair0At342 totalAt360).trans (by decide))
  have totalAt324 : pairEndpointPart 0 ⟨0, by decide⟩ 324 89 = 20688062946 :=
    (pairEndpoint_split 0 ⟨0, by decide⟩ 324 18 71).trans
      ((congrArg₂ (fun x y : ℤ => x+y) endpointPair0At324 totalAt342).trans (by decide))
  have totalAt306 : pairEndpointPart 0 ⟨0, by decide⟩ 306 107 = 27033617218 :=
    (pairEndpoint_split 0 ⟨0, by decide⟩ 306 18 89).trans
      ((congrArg₂ (fun x y : ℤ => x+y) endpointPair0At306 totalAt324).trans (by decide))
  have totalAt288 : pairEndpointPart 0 ⟨0, by decide⟩ 288 125 = 32425168992 :=
    (pairEndpoint_split 0 ⟨0, by decide⟩ 288 18 107).trans
      ((congrArg₂ (fun x y : ℤ => x+y) endpointPair0At288 totalAt306).trans (by decide))
  have totalAt270 : pairEndpointPart 0 ⟨0, by decide⟩ 270 143 = 36895547523 :=
    (pairEndpoint_split 0 ⟨0, by decide⟩ 270 18 125).trans
      ((congrArg₂ (fun x y : ℤ => x+y) endpointPair0At270 totalAt288).trans (by decide))
  have totalAt252 : pairEndpointPart 0 ⟨0, by decide⟩ 252 161 = 46505784639 :=
    (pairEndpoint_split 0 ⟨0, by decide⟩ 252 18 143).trans
      ((congrArg₂ (fun x y : ℤ => x+y) endpointPair0At252 totalAt270).trans (by decide))
  have totalAt234 : pairEndpointPart 0 ⟨0, by decide⟩ 234 179 = 49172661744 :=
    (pairEndpoint_split 0 ⟨0, by decide⟩ 234 18 161).trans
      ((congrArg₂ (fun x y : ℤ => x+y) endpointPair0At234 totalAt252).trans (by decide))
  have totalAt216 : pairEndpointPart 0 ⟨0, by decide⟩ 216 197 = 56190070363 :=
    (pairEndpoint_split 0 ⟨0, by decide⟩ 216 18 179).trans
      ((congrArg₂ (fun x y : ℤ => x+y) endpointPair0At216 totalAt234).trans (by decide))
  have totalAt198 : pairEndpointPart 0 ⟨0, by decide⟩ 198 215 = 63933511133 :=
    (pairEndpoint_split 0 ⟨0, by decide⟩ 198 18 197).trans
      ((congrArg₂ (fun x y : ℤ => x+y) endpointPair0At198 totalAt216).trans (by decide))
  have totalAt180 : pairEndpointPart 0 ⟨0, by decide⟩ 180 233 = 67641075931 :=
    (pairEndpoint_split 0 ⟨0, by decide⟩ 180 18 215).trans
      ((congrArg₂ (fun x y : ℤ => x+y) endpointPair0At180 totalAt198).trans (by decide))
  have totalAt162 : pairEndpointPart 0 ⟨0, by decide⟩ 162 251 = 76715631315 :=
    (pairEndpoint_split 0 ⟨0, by decide⟩ 162 18 233).trans
      ((congrArg₂ (fun x y : ℤ => x+y) endpointPair0At162 totalAt180).trans (by decide))
  have totalAt144 : pairEndpointPart 0 ⟨0, by decide⟩ 144 269 = 82478761183 :=
    (pairEndpoint_split 0 ⟨0, by decide⟩ 144 18 251).trans
      ((congrArg₂ (fun x y : ℤ => x+y) endpointPair0At144 totalAt162).trans (by decide))
  have totalAt126 : pairEndpointPart 0 ⟨0, by decide⟩ 126 287 = 87762885522 :=
    (pairEndpoint_split 0 ⟨0, by decide⟩ 126 18 269).trans
      ((congrArg₂ (fun x y : ℤ => x+y) endpointPair0At126 totalAt144).trans (by decide))
  have totalAt108 : pairEndpointPart 0 ⟨0, by decide⟩ 108 305 = 98657473655 :=
    (pairEndpoint_split 0 ⟨0, by decide⟩ 108 18 287).trans
      ((congrArg₂ (fun x y : ℤ => x+y) endpointPair0At108 totalAt126).trans (by decide))
  have totalAt90 : pairEndpointPart 0 ⟨0, by decide⟩ 90 323 = 102483247957 :=
    (pairEndpoint_split 0 ⟨0, by decide⟩ 90 18 305).trans
      ((congrArg₂ (fun x y : ℤ => x+y) endpointPair0At90 totalAt108).trans (by decide))
  have totalAt72 : pairEndpointPart 0 ⟨0, by decide⟩ 72 341 = 108823485982 :=
    (pairEndpoint_split 0 ⟨0, by decide⟩ 72 18 323).trans
      ((congrArg₂ (fun x y : ℤ => x+y) endpointPair0At72 totalAt90).trans (by decide))
  have totalAt54 : pairEndpointPart 0 ⟨0, by decide⟩ 54 359 = 120980804801 :=
    (pairEndpoint_split 0 ⟨0, by decide⟩ 54 18 341).trans
      ((congrArg₂ (fun x y : ℤ => x+y) endpointPair0At54 totalAt72).trans (by decide))
  have totalAt36 : pairEndpointPart 0 ⟨0, by decide⟩ 36 377 = 123925539992 :=
    (pairEndpoint_split 0 ⟨0, by decide⟩ 36 18 359).trans
      ((congrArg₂ (fun x y : ℤ => x+y) endpointPair0At36 totalAt54).trans (by decide))
  have totalAt18 : pairEndpointPart 0 ⟨0, by decide⟩ 18 395 = 131093007069 :=
    (pairEndpoint_split 0 ⟨0, by decide⟩ 18 18 377).trans
      ((congrArg₂ (fun x y : ℤ => x+y) endpointPair0At18 totalAt36).trans (by decide))
  have totalAt0 : pairEndpointPart 0 ⟨0, by decide⟩ 0 413 = 144249605837 :=
    (pairEndpoint_split 0 ⟨0, by decide⟩ 0 18 395).trans
      ((congrArg₂ (fun x y : ℤ => x+y) endpointPair0At0 totalAt18).trans (by decide))
  exact (pairEndpoint_whole 0 ⟨0, by decide⟩).symm.trans totalAt0

private theorem checkedCost0 : signedEndpointCost 0 ⟨0, by decide⟩=8978994580298600 := by
  change (1100:ℤ)*((analyticMarkedFor packedPower 0:ℤ)-analyticPairWord 0 ⟨0, by decide⟩)=8978994580298600
  exact (congrArg₂ (fun mark : ℕ => fun refund : ℤ => (1100:ℤ)*((mark:ℤ)-refund))
    endpointMarkTotal0 endpointPairTotal0).trans (by decide)

private theorem endpointMarkTotal8 : analyticMarkedFor packedPower 8=8305336676958 := by
  have totalAt254 : markedEndpointPart 8 254 1 = 16314331201 :=
    endpointMark8At254
  have totalAt250 : markedEndpointPart 8 250 5 = 81819439510 :=
    certifiedMarkedConcat 8 250 4 1
      65505108309 16314331201 81819439510
      endpointMark8At250 totalAt254 (by decide)
  have totalAt246 : markedEndpointPart 8 246 9 = 146888173825 :=
    certifiedMarkedConcat 8 246 4 5
      65068734315 81819439510 146888173825
      endpointMark8At246 totalAt250 (by decide)
  have totalAt242 : markedEndpointPart 8 242 13 = 212019286130 :=
    certifiedMarkedConcat 8 242 4 9
      65131112305 146888173825 212019286130
      endpointMark8At242 totalAt246 (by decide)
  have totalAt238 : markedEndpointPart 8 238 17 = 277074439395 :=
    certifiedMarkedConcat 8 238 4 13
      65055153265 212019286130 277074439395
      endpointMark8At238 totalAt242 (by decide)
  have totalAt236 : markedEndpointPart 8 236 19 = 309750953735 :=
    certifiedMarkedConcat 8 236 2 17
      32676514340 277074439395 309750953735
      endpointMark8At236 totalAt238 (by decide)
  have totalAt234 : markedEndpointPart 8 234 21 = 342571752301 :=
    certifiedMarkedConcat 8 234 2 19
      32820798566 309750953735 342571752301
      endpointMark8At234 totalAt236 (by decide)
  have totalAt232 : markedEndpointPart 8 232 23 = 375460430228 :=
    certifiedMarkedConcat 8 232 2 21
      32888677927 342571752301 375460430228
      endpointMark8At232 totalAt234 (by decide)
  have totalAt230 : markedEndpointPart 8 230 25 = 408438766465 :=
    certifiedMarkedConcat 8 230 2 23
      32978336237 375460430228 408438766465
      endpointMark8At230 totalAt232 (by decide)
  have totalAt228 : markedEndpointPart 8 228 27 = 441526575479 :=
    certifiedMarkedConcat 8 228 2 25
      33087809014 408438766465 441526575479
      endpointMark8At228 totalAt230 (by decide)
  have totalAt226 : markedEndpointPart 8 226 29 = 474752679241 :=
    certifiedMarkedConcat 8 226 2 27
      33226103762 441526575479 474752679241
      endpointMark8At226 totalAt228 (by decide)
  have totalAt224 : markedEndpointPart 8 224 31 = 508323883139 :=
    certifiedMarkedConcat 8 224 2 29
      33571203898 474752679241 508323883139
      endpointMark8At224 totalAt226 (by decide)
  have totalAt222 : markedEndpointPart 8 222 33 = 542459177973 :=
    certifiedMarkedConcat 8 222 2 31
      34135294834 508323883139 542459177973
      endpointMark8At222 totalAt224 (by decide)
  have totalAt220 : markedEndpointPart 8 220 35 = 577424844163 :=
    certifiedMarkedConcat 8 220 2 33
      34965666190 542459177973 577424844163
      endpointMark8At220 totalAt222 (by decide)
  have totalAt218 : markedEndpointPart 8 218 37 = 613438836485 :=
    certifiedMarkedConcat 8 218 2 35
      36013992322 577424844163 613438836485
      endpointMark8At218 totalAt220 (by decide)
  have totalAt216 : markedEndpointPart 8 216 39 = 650620473714 :=
    certifiedMarkedConcat 8 216 2 37
      37181637229 613438836485 650620473714
      endpointMark8At216 totalAt218 (by decide)
  have totalAt214 : markedEndpointPart 8 214 41 = 688991927108 :=
    certifiedMarkedConcat 8 214 2 39
      38371453394 650620473714 688991927108
      endpointMark8At214 totalAt216 (by decide)
  have totalAt212 : markedEndpointPart 8 212 43 = 728438961987 :=
    certifiedMarkedConcat 8 212 2 41
      39447034879 688991927108 728438961987
      endpointMark8At212 totalAt214 (by decide)
  have totalAt210 : markedEndpointPart 8 210 45 = 768950968560 :=
    certifiedMarkedConcat 8 210 2 43
      40512006573 728438961987 768950968560
      endpointMark8At210 totalAt212 (by decide)
  have totalAt208 : markedEndpointPart 8 208 47 = 810490802678 :=
    certifiedMarkedConcat 8 208 2 45
      41539834118 768950968560 810490802678
      endpointMark8At208 totalAt210 (by decide)
  have totalAt206 : markedEndpointPart 8 206 49 = 853151783008 :=
    certifiedMarkedConcat 8 206 2 47
      42660980330 810490802678 853151783008
      endpointMark8At206 totalAt208 (by decide)
  have totalAt204 : markedEndpointPart 8 204 51 = 896738505593 :=
    certifiedMarkedConcat 8 204 2 49
      43586722585 853151783008 896738505593
      endpointMark8At204 totalAt206 (by decide)
  have totalAt202 : markedEndpointPart 8 202 53 = 941367176846 :=
    certifiedMarkedConcat 8 202 2 51
      44628671253 896738505593 941367176846
      endpointMark8At202 totalAt204 (by decide)
  have totalAt200 : markedEndpointPart 8 200 55 = 987023127895 :=
    certifiedMarkedConcat 8 200 2 53
      45655951049 941367176846 987023127895
      endpointMark8At200 totalAt202 (by decide)
  have totalAt198 : markedEndpointPart 8 198 57 = 1033639284345 :=
    certifiedMarkedConcat 8 198 2 55
      46616156450 987023127895 1033639284345
      endpointMark8At198 totalAt200 (by decide)
  have totalAt196 : markedEndpointPart 8 196 59 = 1081300594177 :=
    certifiedMarkedConcat 8 196 2 57
      47661309832 1033639284345 1081300594177
      endpointMark8At196 totalAt198 (by decide)
  have totalAt194 : markedEndpointPart 8 194 61 = 1129913057021 :=
    certifiedMarkedConcat 8 194 2 59
      48612462844 1081300594177 1129913057021
      endpointMark8At194 totalAt196 (by decide)
  have totalAt192 : markedEndpointPart 8 192 63 = 1179567922346 :=
    certifiedMarkedConcat 8 192 2 61
      49654865325 1129913057021 1179567922346
      endpointMark8At192 totalAt194 (by decide)
  have totalAt190 : markedEndpointPart 8 190 65 = 1230250217545 :=
    certifiedMarkedConcat 8 190 2 63
      50682295199 1179567922346 1230250217545
      endpointMark8At190 totalAt192 (by decide)
  have totalAt188 : markedEndpointPart 8 188 67 = 1281919958536 :=
    certifiedMarkedConcat 8 188 2 65
      51669740991 1230250217545 1281919958536
      endpointMark8At188 totalAt190 (by decide)
  have totalAt186 : markedEndpointPart 8 186 69 = 1334708174726 :=
    certifiedMarkedConcat 8 186 2 67
      52788216190 1281919958536 1334708174726
      endpointMark8At186 totalAt188 (by decide)
  have totalAt184 : markedEndpointPart 8 184 71 = 1388488625386 :=
    certifiedMarkedConcat 8 184 2 69
      53780450660 1334708174726 1388488625386
      endpointMark8At184 totalAt186 (by decide)
  have totalAt182 : markedEndpointPart 8 182 73 = 1443355042505 :=
    certifiedMarkedConcat 8 182 2 71
      54866417119 1388488625386 1443355042505
      endpointMark8At182 totalAt184 (by decide)
  have totalAt180 : markedEndpointPart 8 180 75 = 1499293889032 :=
    certifiedMarkedConcat 8 180 2 73
      55938846527 1443355042505 1499293889032
      endpointMark8At180 totalAt182 (by decide)
  have totalAt178 : markedEndpointPart 8 178 77 = 1556343101671 :=
    certifiedMarkedConcat 8 178 2 75
      57049212639 1499293889032 1556343101671
      endpointMark8At178 totalAt180 (by decide)
  have totalAt176 : markedEndpointPart 8 176 79 = 1614493389223 :=
    certifiedMarkedConcat 8 176 2 77
      58150287552 1556343101671 1614493389223
      endpointMark8At176 totalAt178 (by decide)
  have totalAt174 : markedEndpointPart 8 174 81 = 1673696742132 :=
    certifiedMarkedConcat 8 174 2 79
      59203352909 1614493389223 1673696742132
      endpointMark8At174 totalAt176 (by decide)
  have totalAt172 : markedEndpointPart 8 172 83 = 1734119150721 :=
    certifiedMarkedConcat 8 172 2 81
      60422408589 1673696742132 1734119150721
      endpointMark8At172 totalAt174 (by decide)
  have totalAt170 : markedEndpointPart 8 170 85 = 1795611693591 :=
    certifiedMarkedConcat 8 170 2 83
      61492542870 1734119150721 1795611693591
      endpointMark8At170 totalAt172 (by decide)
  have totalAt168 : markedEndpointPart 8 168 87 = 1858290286106 :=
    certifiedMarkedConcat 8 168 2 85
      62678592515 1795611693591 1858290286106
      endpointMark8At168 totalAt170 (by decide)
  have totalAt166 : markedEndpointPart 8 166 89 = 1922143525605 :=
    certifiedMarkedConcat 8 166 2 87
      63853239499 1858290286106 1922143525605
      endpointMark8At166 totalAt168 (by decide)
  have totalAt164 : markedEndpointPart 8 164 91 = 1987136554388 :=
    certifiedMarkedConcat 8 164 2 89
      64993028783 1922143525605 1987136554388
      endpointMark8At164 totalAt166 (by decide)
  have totalAt162 : markedEndpointPart 8 162 93 = 2053430611881 :=
    certifiedMarkedConcat 8 162 2 91
      66294057493 1987136554388 2053430611881
      endpointMark8At162 totalAt164 (by decide)
  have totalAt160 : markedEndpointPart 8 160 95 = 2120890014626 :=
    certifiedMarkedConcat 8 160 2 93
      67459402745 2053430611881 2120890014626
      endpointMark8At160 totalAt162 (by decide)
  have totalAt158 : markedEndpointPart 8 158 97 = 2189629362042 :=
    certifiedMarkedConcat 8 158 2 95
      68739347416 2120890014626 2189629362042
      endpointMark8At158 totalAt160 (by decide)
  have totalAt156 : markedEndpointPart 8 156 99 = 2259647890122 :=
    certifiedMarkedConcat 8 156 2 97
      70018528080 2189629362042 2259647890122
      endpointMark8At156 totalAt158 (by decide)
  have totalAt154 : markedEndpointPart 8 154 101 = 2330996430119 :=
    certifiedMarkedConcat 8 154 2 99
      71348539997 2259647890122 2330996430119
      endpointMark8At154 totalAt156 (by decide)
  have totalAt152 : markedEndpointPart 8 152 103 = 2403676974961 :=
    certifiedMarkedConcat 8 152 2 101
      72680544842 2330996430119 2403676974961
      endpointMark8At152 totalAt154 (by decide)
  have totalAt150 : markedEndpointPart 8 150 105 = 2477633690268 :=
    certifiedMarkedConcat 8 150 2 103
      73956715307 2403676974961 2477633690268
      endpointMark8At150 totalAt152 (by decide)
  have totalAt148 : markedEndpointPart 8 148 107 = 2552806759319 :=
    certifiedMarkedConcat 8 148 2 105
      75173069051 2477633690268 2552806759319
      endpointMark8At148 totalAt150 (by decide)
  have totalAt146 : markedEndpointPart 8 146 109 = 2629107270563 :=
    certifiedMarkedConcat 8 146 2 107
      76300511244 2552806759319 2629107270563
      endpointMark8At146 totalAt148 (by decide)
  have totalAt144 : markedEndpointPart 8 144 111 = 2706323746185 :=
    certifiedMarkedConcat 8 144 2 109
      77216475622 2629107270563 2706323746185
      endpointMark8At144 totalAt146 (by decide)
  have totalAt142 : markedEndpointPart 8 142 113 = 2784642715870 :=
    certifiedMarkedConcat 8 142 2 111
      78318969685 2706323746185 2784642715870
      endpointMark8At142 totalAt144 (by decide)
  have totalAt140 : markedEndpointPart 8 140 115 = 2863919572445 :=
    certifiedMarkedConcat 8 140 2 113
      79276856575 2784642715870 2863919572445
      endpointMark8At140 totalAt142 (by decide)
  have totalAt138 : markedEndpointPart 8 138 117 = 2944355881399 :=
    certifiedMarkedConcat 8 138 2 115
      80436308954 2863919572445 2944355881399
      endpointMark8At138 totalAt140 (by decide)
  have totalAt136 : markedEndpointPart 8 136 119 = 3025816942793 :=
    certifiedMarkedConcat 8 136 2 117
      81461061394 2944355881399 3025816942793
      endpointMark8At136 totalAt138 (by decide)
  have totalAt134 : markedEndpointPart 8 134 121 = 3108505492059 :=
    certifiedMarkedConcat 8 134 2 119
      82688549266 3025816942793 3108505492059
      endpointMark8At134 totalAt136 (by decide)
  have totalAt132 : markedEndpointPart 8 132 123 = 3192290471246 :=
    certifiedMarkedConcat 8 132 2 121
      83784979187 3108505492059 3192290471246
      endpointMark8At132 totalAt134 (by decide)
  have totalAt130 : markedEndpointPart 8 130 125 = 3277372575484 :=
    certifiedMarkedConcat 8 130 2 123
      85082104238 3192290471246 3277372575484
      endpointMark8At130 totalAt132 (by decide)
  have totalAt128 : markedEndpointPart 8 128 127 = 3363632262846 :=
    certifiedMarkedConcat 8 128 2 125
      86259687362 3277372575484 3363632262846
      endpointMark8At128 totalAt130 (by decide)
  have totalAt126 : markedEndpointPart 8 126 129 = 3451323543085 :=
    certifiedMarkedConcat 8 126 2 127
      87691280239 3363632262846 3451323543085
      endpointMark8At126 totalAt128 (by decide)
  have totalAt124 : markedEndpointPart 8 124 131 = 3540494678869 :=
    certifiedMarkedConcat 8 124 2 129
      89171135784 3451323543085 3540494678869
      endpointMark8At124 totalAt126 (by decide)
  have totalAt122 : markedEndpointPart 8 122 133 = 3631243028253 :=
    certifiedMarkedConcat 8 122 2 131
      90748349384 3540494678869 3631243028253
      endpointMark8At122 totalAt124 (by decide)
  have totalAt120 : markedEndpointPart 8 120 135 = 3723771874881 :=
    certifiedMarkedConcat 8 120 2 133
      92528846628 3631243028253 3723771874881
      endpointMark8At120 totalAt122 (by decide)
  have totalAt118 : markedEndpointPart 8 118 137 = 3818049542252 :=
    certifiedMarkedConcat 8 118 2 135
      94277667371 3723771874881 3818049542252
      endpointMark8At118 totalAt120 (by decide)
  have totalAt116 : markedEndpointPart 8 116 139 = 3914331361446 :=
    certifiedMarkedConcat 8 116 2 137
      96281819194 3818049542252 3914331361446
      endpointMark8At116 totalAt118 (by decide)
  have totalAt114 : markedEndpointPart 8 114 141 = 4012619287758 :=
    certifiedMarkedConcat 8 114 2 139
      98287926312 3914331361446 4012619287758
      endpointMark8At114 totalAt116 (by decide)
  have totalAt112 : markedEndpointPart 8 112 143 = 4113144850736 :=
    certifiedMarkedConcat 8 112 2 141
      100525562978 4012619287758 4113144850736
      endpointMark8At112 totalAt114 (by decide)
  have totalAt110 : markedEndpointPart 8 110 145 = 4215989563921 :=
    certifiedMarkedConcat 8 110 2 143
      102844713185 4113144850736 4215989563921
      endpointMark8At110 totalAt112 (by decide)
  have totalAt108 : markedEndpointPart 8 108 147 = 4321270670358 :=
    certifiedMarkedConcat 8 108 2 145
      105281106437 4215989563921 4321270670358
      endpointMark8At108 totalAt110 (by decide)
  have totalAt106 : markedEndpointPart 8 106 149 = 4429136887239 :=
    certifiedMarkedConcat 8 106 2 147
      107866216881 4321270670358 4429136887239
      endpointMark8At106 totalAt108 (by decide)
  have totalAt104 : markedEndpointPart 8 104 151 = 4539715085197 :=
    certifiedMarkedConcat 8 104 2 149
      110578197958 4429136887239 4539715085197
      endpointMark8At104 totalAt106 (by decide)
  have totalAt102 : markedEndpointPart 8 102 153 = 4653198519585 :=
    certifiedMarkedConcat 8 102 2 151
      113483434388 4539715085197 4653198519585
      endpointMark8At102 totalAt104 (by decide)
  have totalAt100 : markedEndpointPart 8 100 155 = 4769654440831 :=
    certifiedMarkedConcat 8 100 2 153
      116455921246 4653198519585 4769654440831
      endpointMark8At100 totalAt102 (by decide)
  have totalAt98 : markedEndpointPart 8 98 157 = 4889315123930 :=
    certifiedMarkedConcat 8 98 2 155
      119660683099 4769654440831 4889315123930
      endpointMark8At98 totalAt100 (by decide)
  have totalAt96 : markedEndpointPart 8 96 159 = 5012312769539 :=
    certifiedMarkedConcat 8 96 2 157
      122997645609 4889315123930 5012312769539
      endpointMark8At96 totalAt98 (by decide)
  have totalAt94 : markedEndpointPart 8 94 161 = 5138811000896 :=
    certifiedMarkedConcat 8 94 2 159
      126498231357 5012312769539 5138811000896
      endpointMark8At94 totalAt96 (by decide)
  have totalAt92 : markedEndpointPart 8 92 163 = 5269000613316 :=
    certifiedMarkedConcat 8 92 2 161
      130189612420 5138811000896 5269000613316
      endpointMark8At92 totalAt94 (by decide)
  have totalAt90 : markedEndpointPart 8 90 165 = 5403064735125 :=
    certifiedMarkedConcat 8 90 2 163
      134064121809 5269000613316 5403064735125
      endpointMark8At90 totalAt92 (by decide)
  have totalAt88 : markedEndpointPart 8 88 167 = 5541240114544 :=
    certifiedMarkedConcat 8 88 2 165
      138175379419 5403064735125 5541240114544
      endpointMark8At88 totalAt90 (by decide)
  have totalAt86 : markedEndpointPart 8 86 169 = 5683692860616 :=
    certifiedMarkedConcat 8 86 2 167
      142452746072 5541240114544 5683692860616
      endpointMark8At86 totalAt88 (by decide)
  have totalAt84 : markedEndpointPart 8 84 171 = 5830707341383 :=
    certifiedMarkedConcat 8 84 2 169
      147014480767 5683692860616 5830707341383
      endpointMark8At84 totalAt86 (by decide)
  have totalAt82 : markedEndpointPart 8 82 173 = 5982578564680 :=
    certifiedMarkedConcat 8 82 2 171
      151871223297 5830707341383 5982578564680
      endpointMark8At82 totalAt84 (by decide)
  have totalAt80 : markedEndpointPart 8 80 175 = 6139591754914 :=
    certifiedMarkedConcat 8 80 2 173
      157013190234 5982578564680 6139591754914
      endpointMark8At80 totalAt82 (by decide)
  have totalAt78 : markedEndpointPart 8 78 177 = 6302068416648 :=
    certifiedMarkedConcat 8 78 2 175
      162476661734 6139591754914 6302068416648
      endpointMark8At78 totalAt80 (by decide)
  have totalAt76 : markedEndpointPart 8 76 179 = 6470309257617 :=
    certifiedMarkedConcat 8 76 2 177
      168240840969 6302068416648 6470309257617
      endpointMark8At76 totalAt78 (by decide)
  have totalAt74 : markedEndpointPart 8 74 181 = 6644629684622 :=
    certifiedMarkedConcat 8 74 2 179
      174320427005 6470309257617 6644629684622
      endpointMark8At74 totalAt76 (by decide)
  have totalAt72 : markedEndpointPart 8 72 183 = 6825367419365 :=
    certifiedMarkedConcat 8 72 2 181
      180737734743 6644629684622 6825367419365
      endpointMark8At72 totalAt74 (by decide)
  have totalAt70 : markedEndpointPart 8 70 185 = 7012887221908 :=
    certifiedMarkedConcat 8 70 2 183
      187519802543 6825367419365 7012887221908
      endpointMark8At70 totalAt72 (by decide)
  have totalAt68 : markedEndpointPart 8 68 187 = 7207585002566 :=
    certifiedMarkedConcat 8 68 2 185
      194697780658 7012887221908 7207585002566
      endpointMark8At68 totalAt70 (by decide)
  have totalAt66 : markedEndpointPart 8 66 189 = 7409891911486 :=
    certifiedMarkedConcat 8 66 2 187
      202306908920 7207585002566 7409891911486
      endpointMark8At66 totalAt68 (by decide)
  have totalAt64 : markedEndpointPart 8 64 191 = 7620278812107 :=
    certifiedMarkedConcat 8 64 2 189
      210386900621 7409891911486 7620278812107
      endpointMark8At64 totalAt66 (by decide)
  have totalAt62 : markedEndpointPart 8 62 193 = 7839261379220 :=
    certifiedMarkedConcat 8 62 2 191
      218982567113 7620278812107 7839261379220
      endpointMark8At62 totalAt64 (by decide)
  have totalAt60 : markedEndpointPart 8 60 195 = 8067406001231 :=
    certifiedMarkedConcat 8 60 2 193
      228144622011 7839261379220 8067406001231
      endpointMark8At60 totalAt62 (by decide)
  have totalAt58 : markedEndpointPart 8 58 197 = 8305336676958 :=
    certifiedMarkedConcat 8 58 2 195
      237930675727 8067406001231 8305336676958
      endpointMark8At58 totalAt60 (by decide)
  exact (markedEndpoint_whole 8).symm.trans totalAt58

private theorem endpointPairTotal8 : analyticPairWord 0 ⟨4, by decide⟩=147449697103 := by
  have totalAt396 : pairEndpointPart 0 ⟨4, by decide⟩ 396 17 = 2087218597 :=
    endpointPair8At396
  have totalAt378 : pairEndpointPart 0 ⟨4, by decide⟩ 378 35 = 8855828003 :=
    (pairEndpoint_split 0 ⟨4, by decide⟩ 378 18 17).trans
      ((congrArg₂ (fun x y : ℤ => x+y) endpointPair8At378 totalAt396).trans (by decide))
  have totalAt360 : pairEndpointPart 0 ⟨4, by decide⟩ 360 53 = 11122501789 :=
    (pairEndpoint_split 0 ⟨4, by decide⟩ 360 18 35).trans
      ((congrArg₂ (fun x y : ℤ => x+y) endpointPair8At360 totalAt378).trans (by decide))
  have totalAt342 : pairEndpointPart 0 ⟨4, by decide⟩ 342 71 = 18177677668 :=
    (pairEndpoint_split 0 ⟨4, by decide⟩ 342 18 53).trans
      ((congrArg₂ (fun x y : ℤ => x+y) endpointPair8At342 totalAt360).trans (by decide))
  have totalAt324 : pairEndpointPart 0 ⟨4, by decide⟩ 324 89 = 21387130823 :=
    (pairEndpoint_split 0 ⟨4, by decide⟩ 324 18 71).trans
      ((congrArg₂ (fun x y : ℤ => x+y) endpointPair8At324 totalAt342).trans (by decide))
  have totalAt306 : pairEndpointPart 0 ⟨4, by decide⟩ 306 107 = 27877179434 :=
    (pairEndpoint_split 0 ⟨4, by decide⟩ 306 18 89).trans
      ((congrArg₂ (fun x y : ℤ => x+y) endpointPair8At306 totalAt324).trans (by decide))
  have totalAt288 : pairEndpointPart 0 ⟨4, by decide⟩ 288 125 = 33386347580 :=
    (pairEndpoint_split 0 ⟨4, by decide⟩ 288 18 107).trans
      ((congrArg₂ (fun x y : ℤ => x+y) endpointPair8At288 totalAt306).trans (by decide))
  have totalAt270 : pairEndpointPart 0 ⟨4, by decide⟩ 270 143 = 38054008298 :=
    (pairEndpoint_split 0 ⟨4, by decide⟩ 270 18 125).trans
      ((congrArg₂ (fun x y : ℤ => x+y) endpointPair8At270 totalAt288).trans (by decide))
  have totalAt252 : pairEndpointPart 0 ⟨4, by decide⟩ 252 161 = 47744430551 :=
    (pairEndpoint_split 0 ⟨4, by decide⟩ 252 18 143).trans
      ((congrArg₂ (fun x y : ℤ => x+y) endpointPair8At252 totalAt270).trans (by decide))
  have totalAt234 : pairEndpointPart 0 ⟨4, by decide⟩ 234 179 = 50555457469 :=
    (pairEndpoint_split 0 ⟨4, by decide⟩ 234 18 161).trans
      ((congrArg₂ (fun x y : ℤ => x+y) endpointPair8At234 totalAt252).trans (by decide))
  have totalAt216 : pairEndpointPart 0 ⟨4, by decide⟩ 216 197 = 57730770976 :=
    (pairEndpoint_split 0 ⟨4, by decide⟩ 216 18 179).trans
      ((congrArg₂ (fun x y : ℤ => x+y) endpointPair8At216 totalAt234).trans (by decide))
  have totalAt198 : pairEndpointPart 0 ⟨4, by decide⟩ 198 215 = 65566512152 :=
    (pairEndpoint_split 0 ⟨4, by decide⟩ 198 18 197).trans
      ((congrArg₂ (fun x y : ℤ => x+y) endpointPair8At198 totalAt216).trans (by decide))
  have totalAt180 : pairEndpointPart 0 ⟨4, by decide⟩ 180 233 = 69476730192 :=
    (pairEndpoint_split 0 ⟨4, by decide⟩ 180 18 215).trans
      ((congrArg₂ (fun x y : ℤ => x+y) endpointPair8At180 totalAt198).trans (by decide))
  have totalAt162 : pairEndpointPart 0 ⟨4, by decide⟩ 162 251 = 78688338640 :=
    (pairEndpoint_split 0 ⟨4, by decide⟩ 162 18 233).trans
      ((congrArg₂ (fun x y : ℤ => x+y) endpointPair8At162 totalAt180).trans (by decide))
  have totalAt144 : pairEndpointPart 0 ⟨4, by decide⟩ 144 269 = 84555977174 :=
    (pairEndpoint_split 0 ⟨4, by decide⟩ 144 18 251).trans
      ((congrArg₂ (fun x y : ℤ => x+y) endpointPair8At144 totalAt162).trans (by decide))
  have totalAt126 : pairEndpointPart 0 ⟨4, by decide⟩ 126 287 = 89998392156 :=
    (pairEndpoint_split 0 ⟨4, by decide⟩ 126 18 269).trans
      ((congrArg₂ (fun x y : ℤ => x+y) endpointPair8At126 totalAt144).trans (by decide))
  have totalAt108 : pairEndpointPart 0 ⟨4, by decide⟩ 108 305 = 101000508496 :=
    (pairEndpoint_split 0 ⟨4, by decide⟩ 108 18 287).trans
      ((congrArg₂ (fun x y : ℤ => x+y) endpointPair8At108 totalAt126).trans (by decide))
  have totalAt90 : pairEndpointPart 0 ⟨4, by decide⟩ 90 323 = 105004672643 :=
    (pairEndpoint_split 0 ⟨4, by decide⟩ 90 18 305).trans
      ((congrArg₂ (fun x y : ℤ => x+y) endpointPair8At90 totalAt108).trans (by decide))
  have totalAt72 : pairEndpointPart 0 ⟨4, by decide⟩ 72 341 = 111536535103 :=
    (pairEndpoint_split 0 ⟨4, by decide⟩ 72 18 323).trans
      ((congrArg₂ (fun x y : ℤ => x+y) endpointPair8At72 totalAt90).trans (by decide))
  have totalAt54 : pairEndpointPart 0 ⟨4, by decide⟩ 54 359 = 123777416507 :=
    (pairEndpoint_split 0 ⟨4, by decide⟩ 54 18 341).trans
      ((congrArg₂ (fun x y : ℤ => x+y) endpointPair8At54 totalAt72).trans (by decide))
  have totalAt36 : pairEndpointPart 0 ⟨4, by decide⟩ 36 377 = 126867152332 :=
    (pairEndpoint_split 0 ⟨4, by decide⟩ 36 18 359).trans
      ((congrArg₂ (fun x y : ℤ => x+y) endpointPair8At36 totalAt54).trans (by decide))
  have totalAt18 : pairEndpointPart 0 ⟨4, by decide⟩ 18 395 = 134196616936 :=
    (pairEndpoint_split 0 ⟨4, by decide⟩ 18 18 377).trans
      ((congrArg₂ (fun x y : ℤ => x+y) endpointPair8At18 totalAt36).trans (by decide))
  have totalAt0 : pairEndpointPart 0 ⟨4, by decide⟩ 0 413 = 147449697103 :=
    (pairEndpoint_split 0 ⟨4, by decide⟩ 0 18 395).trans
      ((congrArg₂ (fun x y : ℤ => x+y) endpointPair8At0 totalAt18).trans (by decide))
  exact (pairEndpoint_whole 0 ⟨4, by decide⟩).symm.trans totalAt0

private theorem checkedCost8 : signedEndpointCost 0 ⟨4, by decide⟩=9006307225759920 := by
  change (1104:ℤ)*((analyticMarkedFor packedPower 8:ℤ)-analyticPairWord 0 ⟨4, by decide⟩)=9006307225759920
  exact (congrArg₂ (fun mark : ℕ => fun refund : ℤ => (1104:ℤ)*((mark:ℤ)-refund))
    endpointMarkTotal8 endpointPairTotal8).trans (by decide)

private theorem endpointMarkTotal1 : analyticMarkedFor packedPower 1=8300216728083 := by
  have totalAt254 : markedEndpointPart 1 254 1 = 16254500720 :=
    endpointMark1At254
  have totalAt250 : markedEndpointPart 1 250 5 = 81192970355 :=
    certifiedMarkedConcat 1 250 4 1
      64938469635 16254500720 81192970355
      endpointMark1At250 totalAt254 (by decide)
  have totalAt246 : markedEndpointPart 1 246 9 = 146053569067 :=
    certifiedMarkedConcat 1 246 4 5
      64860598712 81192970355 146053569067
      endpointMark1At246 totalAt250 (by decide)
  have totalAt242 : markedEndpointPart 1 242 13 = 210874340504 :=
    certifiedMarkedConcat 1 242 4 9
      64820771437 146053569067 210874340504
      endpointMark1At242 totalAt246 (by decide)
  have totalAt238 : markedEndpointPart 1 238 17 = 275857626030 :=
    certifiedMarkedConcat 1 238 4 13
      64983285526 210874340504 275857626030
      endpointMark1At238 totalAt242 (by decide)
  have totalAt236 : markedEndpointPart 1 236 19 = 308462541515 :=
    certifiedMarkedConcat 1 236 2 17
      32604915485 275857626030 308462541515
      endpointMark1At236 totalAt238 (by decide)
  have totalAt234 : markedEndpointPart 1 234 21 = 341148467364 :=
    certifiedMarkedConcat 1 234 2 19
      32685925849 308462541515 341148467364
      endpointMark1At234 totalAt236 (by decide)
  have totalAt232 : markedEndpointPart 1 232 23 = 373942410340 :=
    certifiedMarkedConcat 1 232 2 21
      32793942976 341148467364 373942410340
      endpointMark1At232 totalAt234 (by decide)
  have totalAt230 : markedEndpointPart 1 230 25 = 406862018833 :=
    certifiedMarkedConcat 1 230 2 23
      32919608493 373942410340 406862018833
      endpointMark1At230 totalAt232 (by decide)
  have totalAt228 : markedEndpointPart 1 228 27 = 439919336141 :=
    certifiedMarkedConcat 1 228 2 25
      33057317308 406862018833 439919336141
      endpointMark1At228 totalAt230 (by decide)
  have totalAt226 : markedEndpointPart 1 226 29 = 473151210069 :=
    certifiedMarkedConcat 1 226 2 27
      33231873928 439919336141 473151210069
      endpointMark1At226 totalAt228 (by decide)
  have totalAt224 : markedEndpointPart 1 224 31 = 506612696858 :=
    certifiedMarkedConcat 1 224 2 29
      33461486789 473151210069 506612696858
      endpointMark1At224 totalAt226 (by decide)
  have totalAt222 : markedEndpointPart 1 222 33 = 540545517939 :=
    certifiedMarkedConcat 1 222 2 31
      33932821081 506612696858 540545517939
      endpointMark1At222 totalAt224 (by decide)
  have totalAt220 : markedEndpointPart 1 220 35 = 575272339700 :=
    certifiedMarkedConcat 1 220 2 33
      34726821761 540545517939 575272339700
      endpointMark1At220 totalAt222 (by decide)
  have totalAt218 : markedEndpointPart 1 218 37 = 611048095695 :=
    certifiedMarkedConcat 1 218 2 35
      35775755995 575272339700 611048095695
      endpointMark1At218 totalAt220 (by decide)
  have totalAt216 : markedEndpointPart 1 216 39 = 647962421928 :=
    certifiedMarkedConcat 1 216 2 37
      36914326233 611048095695 647962421928
      endpointMark1At216 totalAt218 (by decide)
  have totalAt214 : markedEndpointPart 1 214 41 = 686060420274 :=
    certifiedMarkedConcat 1 214 2 39
      38097998346 647962421928 686060420274
      endpointMark1At214 totalAt216 (by decide)
  have totalAt212 : markedEndpointPart 1 212 43 = 725278070436 :=
    certifiedMarkedConcat 1 212 2 41
      39217650162 686060420274 725278070436
      endpointMark1At212 totalAt214 (by decide)
  have totalAt210 : markedEndpointPart 1 210 45 = 765602586434 :=
    certifiedMarkedConcat 1 210 2 43
      40324515998 725278070436 765602586434
      endpointMark1At210 totalAt212 (by decide)
  have totalAt208 : markedEndpointPart 1 208 47 = 806969171448 :=
    certifiedMarkedConcat 1 208 2 45
      41366585014 765602586434 806969171448
      endpointMark1At208 totalAt210 (by decide)
  have totalAt206 : markedEndpointPart 1 206 49 = 849397181225 :=
    certifiedMarkedConcat 1 206 2 47
      42428009777 806969171448 849397181225
      endpointMark1At206 totalAt208 (by decide)
  have totalAt204 : markedEndpointPart 1 204 51 = 892827317522 :=
    certifiedMarkedConcat 1 204 2 49
      43430136297 849397181225 892827317522
      endpointMark1At204 totalAt206 (by decide)
  have totalAt202 : markedEndpointPart 1 202 53 = 937314125019 :=
    certifiedMarkedConcat 1 202 2 51
      44486807497 892827317522 937314125019
      endpointMark1At202 totalAt204 (by decide)
  have totalAt200 : markedEndpointPart 1 200 55 = 982830255370 :=
    certifiedMarkedConcat 1 200 2 53
      45516130351 937314125019 982830255370
      endpointMark1At200 totalAt202 (by decide)
  have totalAt198 : markedEndpointPart 1 198 57 = 1029398990992 :=
    certifiedMarkedConcat 1 198 2 55
      46568735622 982830255370 1029398990992
      endpointMark1At198 totalAt200 (by decide)
  have totalAt196 : markedEndpointPart 1 196 59 = 1076893339879 :=
    certifiedMarkedConcat 1 196 2 57
      47494348887 1029398990992 1076893339879
      endpointMark1At196 totalAt198 (by decide)
  have totalAt194 : markedEndpointPart 1 194 61 = 1125420437650 :=
    certifiedMarkedConcat 1 194 2 59
      48527097771 1076893339879 1125420437650
      endpointMark1At194 totalAt196 (by decide)
  have totalAt192 : markedEndpointPart 1 192 63 = 1174986963285 :=
    certifiedMarkedConcat 1 192 2 61
      49566525635 1125420437650 1174986963285
      endpointMark1At192 totalAt194 (by decide)
  have totalAt190 : markedEndpointPart 1 190 65 = 1225568151415 :=
    certifiedMarkedConcat 1 190 2 63
      50581188130 1174986963285 1225568151415
      endpointMark1At190 totalAt192 (by decide)
  have totalAt188 : markedEndpointPart 1 188 67 = 1277228010451 :=
    certifiedMarkedConcat 1 188 2 65
      51659859036 1225568151415 1277228010451
      endpointMark1At188 totalAt190 (by decide)
  have totalAt186 : markedEndpointPart 1 186 69 = 1329900731665 :=
    certifiedMarkedConcat 1 186 2 67
      52672721214 1277228010451 1329900731665
      endpointMark1At186 totalAt188 (by decide)
  have totalAt184 : markedEndpointPart 1 184 71 = 1383649807096 :=
    certifiedMarkedConcat 1 184 2 69
      53749075431 1329900731665 1383649807096
      endpointMark1At184 totalAt186 (by decide)
  have totalAt182 : markedEndpointPart 1 182 73 = 1438482482819 :=
    certifiedMarkedConcat 1 182 2 71
      54832675723 1383649807096 1438482482819
      endpointMark1At182 totalAt184 (by decide)
  have totalAt180 : markedEndpointPart 1 180 75 = 1494369794788 :=
    certifiedMarkedConcat 1 180 2 73
      55887311969 1438482482819 1494369794788
      endpointMark1At180 totalAt182 (by decide)
  have totalAt178 : markedEndpointPart 1 178 77 = 1551365686462 :=
    certifiedMarkedConcat 1 178 2 75
      56995891674 1494369794788 1551365686462
      endpointMark1At178 totalAt180 (by decide)
  have totalAt176 : markedEndpointPart 1 176 79 = 1609446181416 :=
    certifiedMarkedConcat 1 176 2 77
      58080494954 1551365686462 1609446181416
      endpointMark1At176 totalAt178 (by decide)
  have totalAt174 : markedEndpointPart 1 174 81 = 1668668204236 :=
    certifiedMarkedConcat 1 174 2 79
      59222022820 1609446181416 1668668204236
      endpointMark1At174 totalAt176 (by decide)
  have totalAt172 : markedEndpointPart 1 172 83 = 1729004252958 :=
    certifiedMarkedConcat 1 172 2 81
      60336048722 1668668204236 1729004252958
      endpointMark1At172 totalAt174 (by decide)
  have totalAt170 : markedEndpointPart 1 170 85 = 1790491404741 :=
    certifiedMarkedConcat 1 170 2 83
      61487151783 1729004252958 1790491404741
      endpointMark1At170 totalAt172 (by decide)
  have totalAt168 : markedEndpointPart 1 168 87 = 1853163877536 :=
    certifiedMarkedConcat 1 168 2 85
      62672472795 1790491404741 1853163877536
      endpointMark1At168 totalAt170 (by decide)
  have totalAt166 : markedEndpointPart 1 166 89 = 1916990003615 :=
    certifiedMarkedConcat 1 166 2 87
      63826126079 1853163877536 1916990003615
      endpointMark1At166 totalAt168 (by decide)
  have totalAt164 : markedEndpointPart 1 164 91 = 1982051822727 :=
    certifiedMarkedConcat 1 164 2 89
      65061819112 1916990003615 1982051822727
      endpointMark1At164 totalAt166 (by decide)
  have totalAt162 : markedEndpointPart 1 162 93 = 2048299095584 :=
    certifiedMarkedConcat 1 162 2 91
      66247272857 1982051822727 2048299095584
      endpointMark1At162 totalAt164 (by decide)
  have totalAt160 : markedEndpointPart 1 160 95 = 2115799322929 :=
    certifiedMarkedConcat 1 160 2 93
      67500227345 2048299095584 2115799322929
      endpointMark1At160 totalAt162 (by decide)
  have totalAt158 : markedEndpointPart 1 158 97 = 2184573256932 :=
    certifiedMarkedConcat 1 158 2 95
      68773934003 2115799322929 2184573256932
      endpointMark1At158 totalAt160 (by decide)
  have totalAt156 : markedEndpointPart 1 156 99 = 2254607407305 :=
    certifiedMarkedConcat 1 156 2 97
      70034150373 2184573256932 2254607407305
      endpointMark1At156 totalAt158 (by decide)
  have totalAt154 : markedEndpointPart 1 154 101 = 2325965777844 :=
    certifiedMarkedConcat 1 154 2 99
      71358370539 2254607407305 2325965777844
      endpointMark1At154 totalAt156 (by decide)
  have totalAt152 : markedEndpointPart 1 152 103 = 2398639155917 :=
    certifiedMarkedConcat 1 152 2 101
      72673378073 2325965777844 2398639155917
      endpointMark1At152 totalAt154 (by decide)
  have totalAt150 : markedEndpointPart 1 150 105 = 2472674950133 :=
    certifiedMarkedConcat 1 150 2 103
      74035794216 2398639155917 2472674950133
      endpointMark1At150 totalAt152 (by decide)
  have totalAt148 : markedEndpointPart 1 148 107 = 2547960601366 :=
    certifiedMarkedConcat 1 148 2 105
      75285651233 2472674950133 2547960601366
      endpointMark1At148 totalAt150 (by decide)
  have totalAt146 : markedEndpointPart 1 146 109 = 2624332518084 :=
    certifiedMarkedConcat 1 146 2 107
      76371916718 2547960601366 2624332518084
      endpointMark1At146 totalAt148 (by decide)
  have totalAt144 : markedEndpointPart 1 144 111 = 2701742704673 :=
    certifiedMarkedConcat 1 144 2 109
      77410186589 2624332518084 2701742704673
      endpointMark1At144 totalAt146 (by decide)
  have totalAt142 : markedEndpointPart 1 142 113 = 2780160643279 :=
    certifiedMarkedConcat 1 142 2 111
      78417938606 2701742704673 2780160643279
      endpointMark1At142 totalAt144 (by decide)
  have totalAt140 : markedEndpointPart 1 140 115 = 2859645084841 :=
    certifiedMarkedConcat 1 140 2 113
      79484441562 2780160643279 2859645084841
      endpointMark1At140 totalAt142 (by decide)
  have totalAt138 : markedEndpointPart 1 138 117 = 2940189800503 :=
    certifiedMarkedConcat 1 138 2 115
      80544715662 2859645084841 2940189800503
      endpointMark1At138 totalAt140 (by decide)
  have totalAt136 : markedEndpointPart 1 136 119 = 3021866192045 :=
    certifiedMarkedConcat 1 136 2 117
      81676391542 2940189800503 3021866192045
      endpointMark1At136 totalAt138 (by decide)
  have totalAt134 : markedEndpointPart 1 134 121 = 3104672868287 :=
    certifiedMarkedConcat 1 134 2 119
      82806676242 3021866192045 3104672868287
      endpointMark1At134 totalAt136 (by decide)
  have totalAt132 : markedEndpointPart 1 132 123 = 3188683721343 :=
    certifiedMarkedConcat 1 132 2 121
      84010853056 3104672868287 3188683721343
      endpointMark1At132 totalAt134 (by decide)
  have totalAt130 : markedEndpointPart 1 130 125 = 3273892228194 :=
    certifiedMarkedConcat 1 130 2 123
      85208506851 3188683721343 3273892228194
      endpointMark1At130 totalAt132 (by decide)
  have totalAt128 : markedEndpointPart 1 128 127 = 3360377646604 :=
    certifiedMarkedConcat 1 128 2 125
      86485418410 3273892228194 3360377646604
      endpointMark1At128 totalAt130 (by decide)
  have totalAt126 : markedEndpointPart 1 126 129 = 3448187812582 :=
    certifiedMarkedConcat 1 126 2 127
      87810165978 3360377646604 3448187812582
      endpointMark1At126 totalAt128 (by decide)
  have totalAt124 : markedEndpointPart 1 124 131 = 3537474788408 :=
    certifiedMarkedConcat 1 124 2 129
      89286975826 3448187812582 3537474788408
      endpointMark1At124 totalAt126 (by decide)
  have totalAt122 : markedEndpointPart 1 122 133 = 3628327649052 :=
    certifiedMarkedConcat 1 122 2 131
      90852860644 3537474788408 3628327649052
      endpointMark1At122 totalAt124 (by decide)
  have totalAt120 : markedEndpointPart 1 120 135 = 3720882577343 :=
    certifiedMarkedConcat 1 120 2 133
      92554928291 3628327649052 3720882577343
      endpointMark1At120 totalAt122 (by decide)
  have totalAt118 : markedEndpointPart 1 118 137 = 3815250960949 :=
    certifiedMarkedConcat 1 118 2 135
      94368383606 3720882577343 3815250960949
      endpointMark1At118 totalAt120 (by decide)
  have totalAt116 : markedEndpointPart 1 116 139 = 3911549033872 :=
    certifiedMarkedConcat 1 116 2 137
      96298072923 3815250960949 3911549033872
      endpointMark1At116 totalAt118 (by decide)
  have totalAt114 : markedEndpointPart 1 114 141 = 4009914486704 :=
    certifiedMarkedConcat 1 114 2 139
      98365452832 3911549033872 4009914486704
      endpointMark1At114 totalAt116 (by decide)
  have totalAt112 : markedEndpointPart 1 112 143 = 4110446790287 :=
    certifiedMarkedConcat 1 112 2 141
      100532303583 4009914486704 4110446790287
      endpointMark1At112 totalAt114 (by decide)
  have totalAt110 : markedEndpointPart 1 110 145 = 4213296196022 :=
    certifiedMarkedConcat 1 110 2 143
      102849405735 4110446790287 4213296196022
      endpointMark1At110 totalAt112 (by decide)
  have totalAt108 : markedEndpointPart 1 108 147 = 4318574864855 :=
    certifiedMarkedConcat 1 108 2 145
      105278668833 4213296196022 4318574864855
      endpointMark1At108 totalAt110 (by decide)
  have totalAt106 : markedEndpointPart 1 106 149 = 4426436646586 :=
    certifiedMarkedConcat 1 106 2 147
      107861781731 4318574864855 4426436646586
      endpointMark1At106 totalAt108 (by decide)
  have totalAt104 : markedEndpointPart 1 104 151 = 4537003559964 :=
    certifiedMarkedConcat 1 104 2 149
      110566913378 4426436646586 4537003559964
      endpointMark1At104 totalAt106 (by decide)
  have totalAt102 : markedEndpointPart 1 102 153 = 4650425567303 :=
    certifiedMarkedConcat 1 102 2 151
      113422007339 4537003559964 4650425567303
      endpointMark1At102 totalAt104 (by decide)
  have totalAt100 : markedEndpointPart 1 100 155 = 4766861685836 :=
    certifiedMarkedConcat 1 100 2 153
      116436118533 4650425567303 4766861685836
      endpointMark1At100 totalAt102 (by decide)
  have totalAt98 : markedEndpointPart 1 98 157 = 4886454710956 :=
    certifiedMarkedConcat 1 98 2 155
      119593025120 4766861685836 4886454710956
      endpointMark1At98 totalAt100 (by decide)
  have totalAt96 : markedEndpointPart 1 96 159 = 5009383588196 :=
    certifiedMarkedConcat 1 96 2 157
      122928877240 4886454710956 5009383588196
      endpointMark1At96 totalAt98 (by decide)
  have totalAt94 : markedEndpointPart 1 94 161 = 5135808118853 :=
    certifiedMarkedConcat 1 94 2 159
      126424530657 5009383588196 5135808118853
      endpointMark1At94 totalAt96 (by decide)
  have totalAt92 : markedEndpointPart 1 92 163 = 5265922953922 :=
    certifiedMarkedConcat 1 92 2 161
      130114835069 5135808118853 5265922953922
      endpointMark1At92 totalAt94 (by decide)
  have totalAt90 : markedEndpointPart 1 90 165 = 5399907631711 :=
    certifiedMarkedConcat 1 90 2 163
      133984677789 5265922953922 5399907631711
      endpointMark1At90 totalAt92 (by decide)
  have totalAt88 : markedEndpointPart 1 88 167 = 5537969961770 :=
    certifiedMarkedConcat 1 88 2 165
      138062330059 5399907631711 5537969961770
      endpointMark1At88 totalAt90 (by decide)
  have totalAt86 : markedEndpointPart 1 86 169 = 5680345063096 :=
    certifiedMarkedConcat 1 86 2 167
      142375101326 5537969961770 5680345063096
      endpointMark1At86 totalAt88 (by decide)
  have totalAt84 : markedEndpointPart 1 84 171 = 5827263054875 :=
    certifiedMarkedConcat 1 84 2 169
      146917991779 5680345063096 5827263054875
      endpointMark1At84 totalAt86 (by decide)
  have totalAt82 : markedEndpointPart 1 82 173 = 5979015071121 :=
    certifiedMarkedConcat 1 82 2 171
      151752016246 5827263054875 5979015071121
      endpointMark1At82 totalAt84 (by decide)
  have totalAt80 : markedEndpointPart 1 80 175 = 6135912461215 :=
    certifiedMarkedConcat 1 80 2 173
      156897390094 5979015071121 6135912461215
      endpointMark1At80 totalAt82 (by decide)
  have totalAt78 : markedEndpointPart 1 78 177 = 6298261119530 :=
    certifiedMarkedConcat 1 78 2 175
      162348658315 6135912461215 6298261119530
      endpointMark1At78 totalAt80 (by decide)
  have totalAt76 : markedEndpointPart 1 76 179 = 6466369664717 :=
    certifiedMarkedConcat 1 76 2 177
      168108545187 6298261119530 6466369664717
      endpointMark1At76 totalAt78 (by decide)
  have totalAt74 : markedEndpointPart 1 74 181 = 6640556623356 :=
    certifiedMarkedConcat 1 74 2 179
      174186958639 6466369664717 6640556623356
      endpointMark1At74 totalAt76 (by decide)
  have totalAt72 : markedEndpointPart 1 72 183 = 6821160937615 :=
    certifiedMarkedConcat 1 72 2 181
      180604314259 6640556623356 6821160937615
      endpointMark1At72 totalAt74 (by decide)
  have totalAt70 : markedEndpointPart 1 70 185 = 7008547832074 :=
    certifiedMarkedConcat 1 70 2 183
      187386894459 6821160937615 7008547832074
      endpointMark1At70 totalAt72 (by decide)
  have totalAt68 : markedEndpointPart 1 68 187 = 7203113402550 :=
    certifiedMarkedConcat 1 68 2 185
      194565570476 7008547832074 7203113402550
      endpointMark1At68 totalAt70 (by decide)
  have totalAt66 : markedEndpointPart 1 66 189 = 7405288885086 :=
    certifiedMarkedConcat 1 66 2 187
      202175482536 7203113402550 7405288885086
      endpointMark1At66 totalAt68 (by decide)
  have totalAt64 : markedEndpointPart 1 64 191 = 7615545195566 :=
    certifiedMarkedConcat 1 64 2 189
      210256310480 7405288885086 7615545195566
      endpointMark1At64 totalAt66 (by decide)
  have totalAt62 : markedEndpointPart 1 62 193 = 7834398050501 :=
    certifiedMarkedConcat 1 62 2 191
      218852854935 7615545195566 7834398050501
      endpointMark1At62 totalAt64 (by decide)
  have totalAt60 : markedEndpointPart 1 60 195 = 8062413880487 :=
    certifiedMarkedConcat 1 60 2 193
      228015829986 7834398050501 8062413880487
      endpointMark1At60 totalAt62 (by decide)
  have totalAt58 : markedEndpointPart 1 58 197 = 8300216728083 :=
    certifiedMarkedConcat 1 58 2 195
      237802847596 8062413880487 8300216728083
      endpointMark1At58 totalAt60 (by decide)
  exact (markedEndpoint_whole 1).symm.trans totalAt58

private theorem endpointPairTotal1 : analyticPairWord 1 ⟨0, by decide⟩=144951562485 := by
  have totalAt396 : pairEndpointPart 1 ⟨0, by decide⟩ 396 17 = 1969985435 :=
    endpointPair1At396
  have totalAt378 : pairEndpointPart 1 ⟨0, by decide⟩ 378 35 = 8663544186 :=
    (pairEndpoint_split 1 ⟨0, by decide⟩ 378 18 17).trans
      ((congrArg₂ (fun x y : ℤ => x+y) endpointPair1At378 totalAt396).trans (by decide))
  have totalAt360 : pairEndpointPart 1 ⟨0, by decide⟩ 360 53 = 10762647092 :=
    (pairEndpoint_split 1 ⟨0, by decide⟩ 360 18 35).trans
      ((congrArg₂ (fun x y : ℤ => x+y) endpointPair1At360 totalAt378).trans (by decide))
  have totalAt342 : pairEndpointPart 1 ⟨0, by decide⟩ 342 71 = 17723744383 :=
    (pairEndpoint_split 1 ⟨0, by decide⟩ 342 18 53).trans
      ((congrArg₂ (fun x y : ℤ => x+y) endpointPair1At342 totalAt360).trans (by decide))
  have totalAt324 : pairEndpointPart 1 ⟨0, by decide⟩ 324 89 = 20828636645 :=
    (pairEndpoint_split 1 ⟨0, by decide⟩ 324 18 71).trans
      ((congrArg₂ (fun x y : ℤ => x+y) endpointPair1At324 totalAt342).trans (by decide))
  have totalAt306 : pairEndpointPart 1 ⟨0, by decide⟩ 306 107 = 27205751651 :=
    (pairEndpoint_split 1 ⟨0, by decide⟩ 306 18 89).trans
      ((congrArg₂ (fun x y : ℤ => x+y) endpointPair1At306 totalAt324).trans (by decide))
  have totalAt288 : pairEndpointPart 1 ⟨0, by decide⟩ 288 125 = 32623042744 :=
    (pairEndpoint_split 1 ⟨0, by decide⟩ 288 18 107).trans
      ((congrArg₂ (fun x y : ℤ => x+y) endpointPair1At288 totalAt306).trans (by decide))
  have totalAt270 : pairEndpointPart 1 ⟨0, by decide⟩ 270 143 = 37131617720 :=
    (pairEndpoint_split 1 ⟨0, by decide⟩ 270 18 125).trans
      ((congrArg₂ (fun x y : ℤ => x+y) endpointPair1At270 totalAt288).trans (by decide))
  have totalAt252 : pairEndpointPart 1 ⟨0, by decide⟩ 252 161 = 46766318783 :=
    (pairEndpoint_split 1 ⟨0, by decide⟩ 252 18 143).trans
      ((congrArg₂ (fun x y : ℤ => x+y) endpointPair1At252 totalAt270).trans (by decide))
  have totalAt234 : pairEndpointPart 1 ⟨0, by decide⟩ 234 179 = 49460369903 :=
    (pairEndpoint_split 1 ⟨0, by decide⟩ 234 18 161).trans
      ((congrArg₂ (fun x y : ℤ => x+y) endpointPair1At234 totalAt252).trans (by decide))
  have totalAt216 : pairEndpointPart 1 ⟨0, by decide⟩ 216 197 = 56512400307 :=
    (pairEndpoint_split 1 ⟨0, by decide⟩ 216 18 179).trans
      ((congrArg₂ (fun x y : ℤ => x+y) endpointPair1At216 totalAt234).trans (by decide))
  have totalAt198 : pairEndpointPart 1 ⟨0, by decide⟩ 198 215 = 64280049784 :=
    (pairEndpoint_split 1 ⟨0, by decide⟩ 198 18 197).trans
      ((congrArg₂ (fun x y : ℤ => x+y) endpointPair1At198 totalAt216).trans (by decide))
  have totalAt180 : pairEndpointPart 1 ⟨0, by decide⟩ 180 233 = 68025851119 :=
    (pairEndpoint_split 1 ⟨0, by decide⟩ 180 18 215).trans
      ((congrArg₂ (fun x y : ℤ => x+y) endpointPair1At180 totalAt198).trans (by decide))
  have totalAt162 : pairEndpointPart 1 ⟨0, by decide⟩ 162 251 = 77133874659 :=
    (pairEndpoint_split 1 ⟨0, by decide⟩ 162 18 233).trans
      ((congrArg₂ (fun x y : ℤ => x+y) endpointPair1At162 totalAt180).trans (by decide))
  have totalAt144 : pairEndpointPart 1 ⟨0, by decide⟩ 144 269 = 82921028096 :=
    (pairEndpoint_split 1 ⟨0, by decide⟩ 144 18 251).trans
      ((congrArg₂ (fun x y : ℤ => x+y) endpointPair1At144 totalAt162).trans (by decide))
  have totalAt126 : pairEndpointPart 1 ⟨0, by decide⟩ 126 287 = 88237950112 :=
    (pairEndpoint_split 1 ⟨0, by decide⟩ 126 18 269).trans
      ((congrArg₂ (fun x y : ℤ => x+y) endpointPair1At126 totalAt144).trans (by decide))
  have totalAt108 : pairEndpointPart 1 ⟨0, by decide⟩ 108 305 = 99163106823 :=
    (pairEndpoint_split 1 ⟨0, by decide⟩ 108 18 287).trans
      ((congrArg₂ (fun x y : ℤ => x+y) endpointPair1At108 totalAt126).trans (by decide))
  have totalAt90 : pairEndpointPart 1 ⟨0, by decide⟩ 90 323 = 103023012186 :=
    (pairEndpoint_split 1 ⟨0, by decide⟩ 90 18 305).trans
      ((congrArg₂ (fun x y : ℤ => x+y) endpointPair1At90 totalAt108).trans (by decide))
  have totalAt72 : pairEndpointPart 1 ⟨0, by decide⟩ 72 341 = 109402829389 :=
    (pairEndpoint_split 1 ⟨0, by decide⟩ 72 18 323).trans
      ((congrArg₂ (fun x y : ℤ => x+y) endpointPair1At72 totalAt90).trans (by decide))
  have totalAt54 : pairEndpointPart 1 ⟨0, by decide⟩ 54 359 = 121588134889 :=
    (pairEndpoint_split 1 ⟨0, by decide⟩ 54 18 341).trans
      ((congrArg₂ (fun x y : ℤ => x+y) endpointPair1At54 totalAt72).trans (by decide))
  have totalAt36 : pairEndpointPart 1 ⟨0, by decide⟩ 36 377 = 124560585419 :=
    (pairEndpoint_split 1 ⟨0, by decide⟩ 36 18 359).trans
      ((congrArg₂ (fun x y : ℤ => x+y) endpointPair1At36 totalAt54).trans (by decide))
  have totalAt18 : pairEndpointPart 1 ⟨0, by decide⟩ 18 395 = 131763723286 :=
    (pairEndpoint_split 1 ⟨0, by decide⟩ 18 18 377).trans
      ((congrArg₂ (fun x y : ℤ => x+y) endpointPair1At18 totalAt36).trans (by decide))
  have totalAt0 : pairEndpointPart 1 ⟨0, by decide⟩ 0 413 = 144951562485 :=
    (pairEndpoint_split 1 ⟨0, by decide⟩ 0 18 395).trans
      ((congrArg₂ (fun x y : ℤ => x+y) endpointPair1At0 totalAt18).trans (by decide))
  exact (pairEndpoint_whole 1 ⟨0, by decide⟩).symm.trans totalAt0

private theorem checkedCost1 : signedEndpointCost 1 ⟨0, by decide⟩=8970791682157800 := by
  change (1100:ℤ)*((analyticMarkedFor packedPower 1:ℤ)-analyticPairWord 1 ⟨0, by decide⟩)=8970791682157800
  exact (congrArg₂ (fun mark : ℕ => fun refund : ℤ => (1100:ℤ)*((mark:ℤ)-refund))
    endpointMarkTotal1 endpointPairTotal1).trans (by decide)

private theorem endpointMarkTotal7 : analyticMarkedFor packedPower 7=8299284190377 := by
  have totalAt254 : markedEndpointPart 7 254 1 = 16210931443 :=
    endpointMark7At254
  have totalAt250 : markedEndpointPart 7 250 5 = 81306708263 :=
    certifiedMarkedConcat 7 250 4 1
      65095776820 16210931443 81306708263
      endpointMark7At250 totalAt254 (by decide)
  have totalAt246 : markedEndpointPart 7 246 9 = 146062281617 :=
    certifiedMarkedConcat 7 246 4 5
      64755573354 81306708263 146062281617
      endpointMark7At246 totalAt250 (by decide)
  have totalAt242 : markedEndpointPart 7 242 13 = 210908599444 :=
    certifiedMarkedConcat 7 242 4 9
      64846317827 146062281617 210908599444
      endpointMark7At242 totalAt246 (by decide)
  have totalAt238 : markedEndpointPart 7 238 17 = 275736752902 :=
    certifiedMarkedConcat 7 238 4 13
      64828153458 210908599444 275736752902
      endpointMark7At238 totalAt242 (by decide)
  have totalAt236 : markedEndpointPart 7 236 19 = 308305033862 :=
    certifiedMarkedConcat 7 236 2 17
      32568280960 275736752902 308305033862
      endpointMark7At236 totalAt238 (by decide)
  have totalAt234 : markedEndpointPart 7 234 21 = 341015830502 :=
    certifiedMarkedConcat 7 234 2 19
      32710796640 308305033862 341015830502
      endpointMark7At234 totalAt236 (by decide)
  have totalAt232 : markedEndpointPart 7 232 23 = 373803890653 :=
    certifiedMarkedConcat 7 232 2 21
      32788060151 341015830502 373803890653
      endpointMark7At232 totalAt234 (by decide)
  have totalAt230 : markedEndpointPart 7 230 25 = 406690043339 :=
    certifiedMarkedConcat 7 230 2 23
      32886152686 373803890653 406690043339
      endpointMark7At230 totalAt232 (by decide)
  have totalAt228 : markedEndpointPart 7 228 27 = 439692827936 :=
    certifiedMarkedConcat 7 228 2 25
      33002784597 406690043339 439692827936
      endpointMark7At228 totalAt230 (by decide)
  have totalAt226 : markedEndpointPart 7 226 29 = 472841601038 :=
    certifiedMarkedConcat 7 226 2 27
      33148773102 439692827936 472841601038
      endpointMark7At226 totalAt228 (by decide)
  have totalAt224 : markedEndpointPart 7 224 31 = 506325874250 :=
    certifiedMarkedConcat 7 224 2 29
      33484273212 472841601038 506325874250
      endpointMark7At224 totalAt226 (by decide)
  have totalAt222 : markedEndpointPart 7 222 33 = 540366668149 :=
    certifiedMarkedConcat 7 222 2 31
      34040793899 506325874250 540366668149
      endpointMark7At222 totalAt224 (by decide)
  have totalAt220 : markedEndpointPart 7 220 35 = 575236006526 :=
    certifiedMarkedConcat 7 220 2 33
      34869338377 540366668149 575236006526
      endpointMark7At220 totalAt222 (by decide)
  have totalAt218 : markedEndpointPart 7 218 37 = 611155303999 :=
    certifiedMarkedConcat 7 218 2 35
      35919297473 575236006526 611155303999
      endpointMark7At218 totalAt220 (by decide)
  have totalAt216 : markedEndpointPart 7 216 39 = 648239869971 :=
    certifiedMarkedConcat 7 216 2 37
      37084565972 611155303999 648239869971
      endpointMark7At216 totalAt218 (by decide)
  have totalAt214 : markedEndpointPart 7 214 41 = 686514265403 :=
    certifiedMarkedConcat 7 214 2 39
      38274395432 648239869971 686514265403
      endpointMark7At214 totalAt216 (by decide)
  have totalAt212 : markedEndpointPart 7 212 43 = 725870084476 :=
    certifiedMarkedConcat 7 212 2 41
      39355819073 686514265403 725870084476
      endpointMark7At212 totalAt214 (by decide)
  have totalAt210 : markedEndpointPart 7 210 45 = 766296406279 :=
    certifiedMarkedConcat 7 210 2 43
      40426321803 725870084476 766296406279
      endpointMark7At210 totalAt212 (by decide)
  have totalAt208 : markedEndpointPart 7 208 47 = 807753006020 :=
    certifiedMarkedConcat 7 208 2 45
      41456599741 766296406279 807753006020
      endpointMark7At208 totalAt210 (by decide)
  have totalAt206 : markedEndpointPart 7 206 49 = 850324700546 :=
    certifiedMarkedConcat 7 206 2 47
      42571694526 807753006020 850324700546
      endpointMark7At206 totalAt208 (by decide)
  have totalAt204 : markedEndpointPart 7 204 51 = 893831815457 :=
    certifiedMarkedConcat 7 204 2 49
      43507114911 850324700546 893831815457
      endpointMark7At204 totalAt206 (by decide)
  have totalAt202 : markedEndpointPart 7 202 53 = 938383457505 :=
    certifiedMarkedConcat 7 202 2 51
      44551642048 893831815457 938383457505
      endpointMark7At202 totalAt204 (by decide)
  have totalAt200 : markedEndpointPart 7 200 55 = 983963486281 :=
    certifiedMarkedConcat 7 200 2 53
      45580028776 938383457505 983963486281
      endpointMark7At200 totalAt202 (by decide)
  have totalAt198 : markedEndpointPart 7 198 57 = 1030515184522 :=
    certifiedMarkedConcat 7 198 2 55
      46551698241 983963486281 1030515184522
      endpointMark7At198 totalAt200 (by decide)
  have totalAt196 : markedEndpointPart 7 196 59 = 1078099027721 :=
    certifiedMarkedConcat 7 196 2 57
      47583843199 1030515184522 1078099027721
      endpointMark7At196 totalAt198 (by decide)
  have totalAt194 : markedEndpointPart 7 194 61 = 1126644221849 :=
    certifiedMarkedConcat 7 194 2 59
      48545194128 1078099027721 1126644221849
      endpointMark7At194 totalAt196 (by decide)
  have totalAt192 : markedEndpointPart 7 192 63 = 1176232248978 :=
    certifiedMarkedConcat 7 192 2 61
      49588027129 1126644221849 1176232248978
      endpointMark7At192 totalAt194 (by decide)
  have totalAt190 : markedEndpointPart 7 190 65 = 1226847018362 :=
    certifiedMarkedConcat 7 190 2 63
      50614769384 1176232248978 1226847018362
      endpointMark7At190 totalAt192 (by decide)
  have totalAt188 : markedEndpointPart 7 188 67 = 1278460434304 :=
    certifiedMarkedConcat 7 188 2 65
      51613415942 1226847018362 1278460434304
      endpointMark7At188 totalAt190 (by decide)
  have totalAt186 : markedEndpointPart 7 186 69 = 1331180925219 :=
    certifiedMarkedConcat 7 186 2 67
      52720490915 1278460434304 1331180925219
      endpointMark7At186 totalAt188 (by decide)
  have totalAt184 : markedEndpointPart 7 184 71 = 1384904009183 :=
    certifiedMarkedConcat 7 184 2 69
      53723083964 1331180925219 1384904009183
      endpointMark7At184 totalAt186 (by decide)
  have totalAt182 : markedEndpointPart 7 182 73 = 1439713465472 :=
    certifiedMarkedConcat 7 182 2 71
      54809456289 1384904009183 1439713465472
      endpointMark7At182 totalAt184 (by decide)
  have totalAt180 : markedEndpointPart 7 180 75 = 1495593999742 :=
    certifiedMarkedConcat 7 180 2 73
      55880534270 1439713465472 1495593999742
      endpointMark7At180 totalAt182 (by decide)
  have totalAt178 : markedEndpointPart 7 178 77 = 1552585319820 :=
    certifiedMarkedConcat 7 178 2 75
      56991320078 1495593999742 1552585319820
      endpointMark7At178 totalAt180 (by decide)
  have totalAt176 : markedEndpointPart 7 176 79 = 1610676482088 :=
    certifiedMarkedConcat 7 176 2 77
      58091162268 1552585319820 1610676482088
      endpointMark7At176 totalAt178 (by decide)
  have totalAt174 : markedEndpointPart 7 174 81 = 1669831460245 :=
    certifiedMarkedConcat 7 174 2 79
      59154978157 1610676482088 1669831460245
      endpointMark7At174 totalAt176 (by decide)
  have totalAt172 : markedEndpointPart 7 172 83 = 1730194061753 :=
    certifiedMarkedConcat 7 172 2 81
      60362601508 1669831460245 1730194061753
      endpointMark7At172 totalAt174 (by decide)
  have totalAt170 : markedEndpointPart 7 170 85 = 1791636687351 :=
    certifiedMarkedConcat 7 170 2 83
      61442625598 1730194061753 1791636687351
      endpointMark7At170 totalAt172 (by decide)
  have totalAt168 : markedEndpointPart 7 168 87 = 1854265827726 :=
    certifiedMarkedConcat 7 168 2 85
      62629140375 1791636687351 1854265827726
      endpointMark7At168 totalAt170 (by decide)
  have totalAt166 : markedEndpointPart 7 166 89 = 1918067799658 :=
    certifiedMarkedConcat 7 166 2 87
      63801971932 1854265827726 1918067799658
      endpointMark7At166 totalAt168 (by decide)
  have totalAt164 : markedEndpointPart 7 164 91 = 1983021070236 :=
    certifiedMarkedConcat 7 164 2 89
      64953270578 1918067799658 1983021070236
      endpointMark7At164 totalAt166 (by decide)
  have totalAt162 : markedEndpointPart 7 162 93 = 2049262691036 :=
    certifiedMarkedConcat 7 162 2 91
      66241620800 1983021070236 2049262691036
      endpointMark7At162 totalAt164 (by decide)
  have totalAt160 : markedEndpointPart 7 160 95 = 2116680221482 :=
    certifiedMarkedConcat 7 160 2 93
      67417530446 2049262691036 2116680221482
      endpointMark7At160 totalAt162 (by decide)
  have totalAt158 : markedEndpointPart 7 158 97 = 2185377475413 :=
    certifiedMarkedConcat 7 158 2 95
      68697253931 2116680221482 2185377475413
      endpointMark7At158 totalAt160 (by decide)
  have totalAt156 : markedEndpointPart 7 156 99 = 2255352264442 :=
    certifiedMarkedConcat 7 156 2 97
      69974789029 2185377475413 2255352264442
      endpointMark7At156 totalAt158 (by decide)
  have totalAt154 : markedEndpointPart 7 154 101 = 2326656890825 :=
    certifiedMarkedConcat 7 154 2 99
      71304626383 2255352264442 2326656890825
      endpointMark7At154 totalAt156 (by decide)
  have totalAt152 : markedEndpointPart 7 152 103 = 2399292060493 :=
    certifiedMarkedConcat 7 152 2 101
      72635169668 2326656890825 2399292060493
      endpointMark7At152 totalAt154 (by decide)
  have totalAt150 : markedEndpointPart 7 150 105 = 2473213719775 :=
    certifiedMarkedConcat 7 150 2 103
      73921659282 2399292060493 2473213719775
      endpointMark7At150 totalAt152 (by decide)
  have totalAt148 : markedEndpointPart 7 148 107 = 2548356053240 :=
    certifiedMarkedConcat 7 148 2 105
      75142333465 2473213719775 2548356053240
      endpointMark7At148 totalAt150 (by decide)
  have totalAt146 : markedEndpointPart 7 146 109 = 2624621745243 :=
    certifiedMarkedConcat 7 146 2 107
      76265692003 2548356053240 2624621745243
      endpointMark7At146 totalAt148 (by decide)
  have totalAt144 : markedEndpointPart 7 144 111 = 2701818003098 :=
    certifiedMarkedConcat 7 144 2 109
      77196257855 2624621745243 2701818003098
      endpointMark7At144 totalAt146 (by decide)
  have totalAt142 : markedEndpointPart 7 142 113 = 2780106604198 :=
    certifiedMarkedConcat 7 142 2 111
      78288601100 2701818003098 2780106604198
      endpointMark7At142 totalAt144 (by decide)
  have totalAt140 : markedEndpointPart 7 140 115 = 2859366127205 :=
    certifiedMarkedConcat 7 140 2 113
      79259523007 2780106604198 2859366127205
      endpointMark7At140 totalAt142 (by decide)
  have totalAt138 : markedEndpointPart 7 138 117 = 2939774458553 :=
    certifiedMarkedConcat 7 138 2 115
      80408331348 2859366127205 2939774458553
      endpointMark7At138 totalAt140 (by decide)
  have totalAt136 : markedEndpointPart 7 136 119 = 3021220396148 :=
    certifiedMarkedConcat 7 136 2 117
      81445937595 2939774458553 3021220396148
      endpointMark7At136 totalAt138 (by decide)
  have totalAt134 : markedEndpointPart 7 134 121 = 3103883344856 :=
    certifiedMarkedConcat 7 134 2 119
      82662948708 3021220396148 3103883344856
      endpointMark7At134 totalAt136 (by decide)
  have totalAt132 : markedEndpointPart 7 132 123 = 3187655615410 :=
    certifiedMarkedConcat 7 132 2 121
      83772270554 3103883344856 3187655615410
      endpointMark7At132 totalAt134 (by decide)
  have totalAt130 : markedEndpointPart 7 130 125 = 3272714221918 :=
    certifiedMarkedConcat 7 130 2 123
      85058606508 3187655615410 3272714221918
      endpointMark7At130 totalAt132 (by decide)
  have totalAt128 : markedEndpointPart 7 128 127 = 3358962285328 :=
    certifiedMarkedConcat 7 128 2 125
      86248063410 3272714221918 3358962285328
      endpointMark7At128 totalAt130 (by decide)
  have totalAt126 : markedEndpointPart 7 126 129 = 3446630252268 :=
    certifiedMarkedConcat 7 126 2 127
      87667966940 3358962285328 3446630252268
      endpointMark7At126 totalAt128 (by decide)
  have totalAt124 : markedEndpointPart 7 124 131 = 3535778162760 :=
    certifiedMarkedConcat 7 124 2 129
      89147910492 3446630252268 3535778162760
      endpointMark7At124 totalAt126 (by decide)
  have totalAt122 : markedEndpointPart 7 122 133 = 3626502424613 :=
    certifiedMarkedConcat 7 122 2 131
      90724261853 3535778162760 3626502424613
      endpointMark7At122 totalAt124 (by decide)
  have totalAt120 : markedEndpointPart 7 120 135 = 3718998612502 :=
    certifiedMarkedConcat 7 120 2 133
      92496187889 3626502424613 3718998612502
      endpointMark7At120 totalAt122 (by decide)
  have totalAt118 : markedEndpointPart 7 118 137 = 3813251341877 :=
    certifiedMarkedConcat 7 118 2 135
      94252729375 3718998612502 3813251341877
      endpointMark7At118 totalAt120 (by decide)
  have totalAt116 : markedEndpointPart 7 116 139 = 3909500050114 :=
    certifiedMarkedConcat 7 116 2 137
      96248708237 3813251341877 3909500050114
      endpointMark7At116 totalAt118 (by decide)
  have totalAt114 : markedEndpointPart 7 114 141 = 4007762134649 :=
    certifiedMarkedConcat 7 114 2 139
      98262084535 3909500050114 4007762134649
      endpointMark7At114 totalAt116 (by decide)
  have totalAt112 : markedEndpointPart 7 112 143 = 4108254060176 :=
    certifiedMarkedConcat 7 112 2 141
      100491925527 4007762134649 4108254060176
      endpointMark7At112 totalAt114 (by decide)
  have totalAt110 : markedEndpointPart 7 110 145 = 4211065147915 :=
    certifiedMarkedConcat 7 110 2 143
      102811087739 4108254060176 4211065147915
      endpointMark7At110 totalAt112 (by decide)
  have totalAt108 : markedEndpointPart 7 108 147 = 4316312038552 :=
    certifiedMarkedConcat 7 108 2 145
      105246890637 4211065147915 4316312038552
      endpointMark7At108 totalAt110 (by decide)
  have totalAt106 : markedEndpointPart 7 106 149 = 4424144017428 :=
    certifiedMarkedConcat 7 106 2 147
      107831978876 4316312038552 4424144017428
      endpointMark7At106 totalAt108 (by decide)
  have totalAt104 : markedEndpointPart 7 104 151 = 4534687382860 :=
    certifiedMarkedConcat 7 104 2 149
      110543365432 4424144017428 4534687382860
      endpointMark7At104 totalAt106 (by decide)
  have totalAt102 : markedEndpointPart 7 102 153 = 4648130460573 :=
    certifiedMarkedConcat 7 102 2 151
      113443077713 4534687382860 4648130460573
      endpointMark7At102 totalAt104 (by decide)
  have totalAt100 : markedEndpointPart 7 100 155 = 4764550909542 :=
    certifiedMarkedConcat 7 100 2 153
      116420448969 4648130460573 4764550909542
      endpointMark7At100 totalAt102 (by decide)
  have totalAt98 : markedEndpointPart 7 98 157 = 4884170832360 :=
    certifiedMarkedConcat 7 98 2 155
      119619922818 4764550909542 4884170832360
      endpointMark7At98 totalAt100 (by decide)
  have totalAt96 : markedEndpointPart 7 96 159 = 5007127720745 :=
    certifiedMarkedConcat 7 96 2 157
      122956888385 4884170832360 5007127720745
      endpointMark7At96 totalAt98 (by decide)
  have totalAt94 : markedEndpointPart 7 94 161 = 5133584761075 :=
    certifiedMarkedConcat 7 94 2 159
      126457040330 5007127720745 5133584761075
      endpointMark7At94 totalAt96 (by decide)
  have totalAt92 : markedEndpointPart 7 92 163 = 5263733167288 :=
    certifiedMarkedConcat 7 92 2 161
      130148406213 5133584761075 5263733167288
      endpointMark7At92 totalAt94 (by decide)
  have totalAt90 : markedEndpointPart 7 90 165 = 5397755660557 :=
    certifiedMarkedConcat 7 90 2 163
      134022493269 5263733167288 5397755660557
      endpointMark7At90 totalAt92 (by decide)
  have totalAt88 : markedEndpointPart 7 88 167 = 5535885693469 :=
    certifiedMarkedConcat 7 88 2 165
      138130032912 5397755660557 5535885693469
      endpointMark7At88 totalAt90 (by decide)
  have totalAt86 : markedEndpointPart 7 86 169 = 5678297201815 :=
    certifiedMarkedConcat 7 86 2 167
      142411508346 5535885693469 5678297201815
      endpointMark7At86 totalAt88 (by decide)
  have totalAt84 : markedEndpointPart 7 84 171 = 5825268313306 :=
    certifiedMarkedConcat 7 84 2 169
      146971111491 5678297201815 5825268313306
      endpointMark7At84 totalAt86 (by decide)
  have totalAt82 : markedEndpointPart 7 82 173 = 5977093520091 :=
    certifiedMarkedConcat 7 82 2 171
      151825206785 5825268313306 5977093520091
      endpointMark7At82 totalAt84 (by decide)
  have totalAt80 : markedEndpointPart 7 80 175 = 6134060925011 :=
    certifiedMarkedConcat 7 80 2 173
      156967404920 5977093520091 6134060925011
      endpointMark7At80 totalAt82 (by decide)
  have totalAt78 : markedEndpointPart 7 78 177 = 6296490412178 :=
    certifiedMarkedConcat 7 78 2 175
      162429487167 6134060925011 6296490412178
      endpointMark7At78 totalAt80 (by decide)
  have totalAt76 : markedEndpointPart 7 76 179 = 6464683605255 :=
    certifiedMarkedConcat 7 76 2 177
      168193193077 6296490412178 6464683605255
      endpointMark7At76 totalAt78 (by decide)
  have totalAt74 : markedEndpointPart 7 74 181 = 6638956268221 :=
    certifiedMarkedConcat 7 74 2 179
      174272662966 6464683605255 6638956268221
      endpointMark7At74 totalAt76 (by decide)
  have totalAt72 : markedEndpointPart 7 72 183 = 6819646263447 :=
    certifiedMarkedConcat 7 72 2 181
      180689995226 6638956268221 6819646263447
      endpointMark7At72 totalAt74 (by decide)
  have totalAt70 : markedEndpointPart 7 70 185 = 7007118405170 :=
    certifiedMarkedConcat 7 70 2 183
      187472141723 6819646263447 7007118405170
      endpointMark7At70 totalAt72 (by decide)
  have totalAt68 : markedEndpointPart 7 68 187 = 7201768623845 :=
    certifiedMarkedConcat 7 68 2 185
      194650218675 7007118405170 7201768623845
      endpointMark7At68 totalAt70 (by decide)
  have totalAt66 : markedEndpointPart 7 66 189 = 7404028078802 :=
    certifiedMarkedConcat 7 66 2 187
      202259454957 7201768623845 7404028078802
      endpointMark7At66 totalAt68 (by decide)
  have totalAt64 : markedEndpointPart 7 64 191 = 7614367637689 :=
    certifiedMarkedConcat 7 64 2 189
      210339558887 7404028078802 7614367637689
      endpointMark7At64 totalAt66 (by decide)
  have totalAt62 : markedEndpointPart 7 62 193 = 7833302978983 :=
    certifiedMarkedConcat 7 62 2 191
      218935341294 7614367637689 7833302978983
      endpointMark7At62 totalAt64 (by decide)
  have totalAt60 : markedEndpointPart 7 60 195 = 8061400495752 :=
    certifiedMarkedConcat 7 60 2 193
      228097516769 7833302978983 8061400495752
      endpointMark7At60 totalAt62 (by decide)
  have totalAt58 : markedEndpointPart 7 58 197 = 8299284190377 :=
    certifiedMarkedConcat 7 58 2 195
      237883694625 8061400495752 8299284190377
      endpointMark7At58 totalAt60 (by decide)
  exact (markedEndpoint_whole 7).symm.trans totalAt58

private theorem endpointPairTotal7 : analyticPairWord 1 ⟨3, by decide⟩=147337306587 := by
  have totalAt396 : pairEndpointPart 1 ⟨3, by decide⟩ 396 17 = 2076851188 :=
    endpointPair7At396
  have totalAt378 : pairEndpointPart 1 ⟨3, by decide⟩ 378 35 = 8844519104 :=
    (pairEndpoint_split 1 ⟨3, by decide⟩ 378 18 17).trans
      ((congrArg₂ (fun x y : ℤ => x+y) endpointPair7At378 totalAt396).trans (by decide))
  have totalAt360 : pairEndpointPart 1 ⟨3, by decide⟩ 360 53 = 11095581211 :=
    (pairEndpoint_split 1 ⟨3, by decide⟩ 360 18 35).trans
      ((congrArg₂ (fun x y : ℤ => x+y) endpointPair7At360 totalAt378).trans (by decide))
  have totalAt342 : pairEndpointPart 1 ⟨3, by decide⟩ 342 71 = 18148088439 :=
    (pairEndpoint_split 1 ⟨3, by decide⟩ 342 18 53).trans
      ((congrArg₂ (fun x y : ℤ => x+y) endpointPair7At342 totalAt360).trans (by decide))
  have totalAt324 : pairEndpointPart 1 ⟨3, by decide⟩ 324 89 = 21349715064 :=
    (pairEndpoint_split 1 ⟨3, by decide⟩ 324 18 71).trans
      ((congrArg₂ (fun x y : ℤ => x+y) endpointPair7At324 totalAt342).trans (by decide))
  have totalAt306 : pairEndpointPart 1 ⟨3, by decide⟩ 306 107 = 27834523005 :=
    (pairEndpoint_split 1 ⟨3, by decide⟩ 306 18 89).trans
      ((congrArg₂ (fun x y : ℤ => x+y) endpointPair7At306 totalAt324).trans (by decide))
  have totalAt288 : pairEndpointPart 1 ⟨3, by decide⟩ 288 125 = 33339538234 :=
    (pairEndpoint_split 1 ⟨3, by decide⟩ 288 18 107).trans
      ((congrArg₂ (fun x y : ℤ => x+y) endpointPair7At288 totalAt306).trans (by decide))
  have totalAt270 : pairEndpointPart 1 ⟨3, by decide⟩ 270 143 = 37995121946 :=
    (pairEndpoint_split 1 ⟨3, by decide⟩ 270 18 125).trans
      ((congrArg₂ (fun x y : ℤ => x+y) endpointPair7At270 totalAt288).trans (by decide))
  have totalAt252 : pairEndpointPart 1 ⟨3, by decide⟩ 252 161 = 47689658105 :=
    (pairEndpoint_split 1 ⟨3, by decide⟩ 252 18 143).trans
      ((congrArg₂ (fun x y : ℤ => x+y) endpointPair7At252 totalAt270).trans (by decide))
  have totalAt234 : pairEndpointPart 1 ⟨3, by decide⟩ 234 179 = 50491153943 :=
    (pairEndpoint_split 1 ⟨3, by decide⟩ 234 18 161).trans
      ((congrArg₂ (fun x y : ℤ => x+y) endpointPair7At234 totalAt252).trans (by decide))
  have totalAt216 : pairEndpointPart 1 ⟨3, by decide⟩ 216 197 = 57660875613 :=
    (pairEndpoint_split 1 ⟨3, by decide⟩ 216 18 179).trans
      ((congrArg₂ (fun x y : ℤ => x+y) endpointPair7At216 totalAt234).trans (by decide))
  have totalAt198 : pairEndpointPart 1 ⟨3, by decide⟩ 198 215 = 65497406640 :=
    (pairEndpoint_split 1 ⟨3, by decide⟩ 198 18 197).trans
      ((congrArg₂ (fun x y : ℤ => x+y) endpointPair7At198 totalAt216).trans (by decide))
  have totalAt180 : pairEndpointPart 1 ⟨3, by decide⟩ 180 233 = 69394223198 :=
    (pairEndpoint_split 1 ⟨3, by decide⟩ 180 18 215).trans
      ((congrArg₂ (fun x y : ℤ => x+y) endpointPair7At180 totalAt198).trans (by decide))
  have totalAt162 : pairEndpointPart 1 ⟨3, by decide⟩ 162 251 = 78604430318 :=
    (pairEndpoint_split 1 ⟨3, by decide⟩ 162 18 233).trans
      ((congrArg₂ (fun x y : ℤ => x+y) endpointPair7At162 totalAt180).trans (by decide))
  have totalAt144 : pairEndpointPart 1 ⟨3, by decide⟩ 144 269 = 84469533314 :=
    (pairEndpoint_split 1 ⟨3, by decide⟩ 144 18 251).trans
      ((congrArg₂ (fun x y : ℤ => x+y) endpointPair7At144 totalAt162).trans (by decide))
  have totalAt126 : pairEndpointPart 1 ⟨3, by decide⟩ 126 287 = 89904438650 :=
    (pairEndpoint_split 1 ⟨3, by decide⟩ 126 18 269).trans
      ((congrArg₂ (fun x y : ℤ => x+y) endpointPair7At126 totalAt144).trans (by decide))
  have totalAt108 : pairEndpointPart 1 ⟨3, by decide⟩ 108 305 = 100909811946 :=
    (pairEndpoint_split 1 ⟨3, by decide⟩ 108 18 287).trans
      ((congrArg₂ (fun x y : ℤ => x+y) endpointPair7At108 totalAt126).trans (by decide))
  have totalAt90 : pairEndpointPart 1 ⟨3, by decide⟩ 90 323 = 104902683336 :=
    (pairEndpoint_split 1 ⟨3, by decide⟩ 90 18 305).trans
      ((congrArg₂ (fun x y : ℤ => x+y) endpointPair7At90 totalAt108).trans (by decide))
  have totalAt72 : pairEndpointPart 1 ⟨3, by decide⟩ 72 341 = 111425325029 :=
    (pairEndpoint_split 1 ⟨3, by decide⟩ 72 18 323).trans
      ((congrArg₂ (fun x y : ℤ => x+y) endpointPair7At72 totalAt90).trans (by decide))
  have totalAt54 : pairEndpointPart 1 ⟨3, by decide⟩ 54 359 = 123673013495 :=
    (pairEndpoint_split 1 ⟨3, by decide⟩ 54 18 341).trans
      ((congrArg₂ (fun x y : ℤ => x+y) endpointPair7At54 totalAt72).trans (by decide))
  have totalAt36 : pairEndpointPart 1 ⟨3, by decide⟩ 36 377 = 126753554815 :=
    (pairEndpoint_split 1 ⟨3, by decide⟩ 36 18 359).trans
      ((congrArg₂ (fun x y : ℤ => x+y) endpointPair7At36 totalAt54).trans (by decide))
  have totalAt18 : pairEndpointPart 1 ⟨3, by decide⟩ 18 395 = 134077452617 :=
    (pairEndpoint_split 1 ⟨3, by decide⟩ 18 18 377).trans
      ((congrArg₂ (fun x y : ℤ => x+y) endpointPair7At18 totalAt36).trans (by decide))
  have totalAt0 : pairEndpointPart 1 ⟨3, by decide⟩ 0 413 = 147337306587 :=
    (pairEndpoint_split 1 ⟨3, by decide⟩ 0 18 395).trans
      ((congrArg₂ (fun x y : ℤ => x+y) endpointPair7At0 totalAt18).trans (by decide))
  exact (pairEndpoint_whole 1 ⟨3, by decide⟩).symm.trans totalAt0

private theorem checkedCost7 : signedEndpointCost 1 ⟨3, by decide⟩=8991597412820370 := by
  change (1103:ℤ)*((analyticMarkedFor packedPower 7:ℤ)-analyticPairWord 1 ⟨3, by decide⟩)=8991597412820370
  exact (congrArg₂ (fun mark : ℕ => fun refund : ℤ => (1103:ℤ)*((mark:ℤ)-refund))
    endpointMarkTotal7 endpointPairTotal7).trans (by decide)

theorem verified {n : ℕ} (lo : 2^2251 ≤ (n^2+2*n)^4) (hi : (n^2+2*n)^4 < 2^2260) : HoldsAt n :=
  of_four_signed_costs checkedCost0.le checkedCost8.le checkedCost1.le checkedCost7.le lo hi

def intervalStop : ℕ := 10989394778343770250329775194768820061718132929403692613803124731042190707558310208536

set_option exponentiation.threshold 10000000 in
theorem holdsAt_interval {n : ℕ} (lo : 5038659722056769564407594827256231967320206878056303560351297121359977905529696358098 ≤ n) (hi : n < intervalStop) : HoldsAt n := by
  have monotone {x y : ℕ} (h : x ≤ y) : (x^2+2*x)^4 ≤ (y^2+2*y)^4 :=
    Nat.pow_le_pow_left (Nat.add_le_add (Nat.pow_le_pow_left h 2) (Nat.mul_le_mul_left 2 h)) 4
  have first : 2^2251 ≤ ((5038659722056769564407594827256231967320206878056303560351297121359977905529696358098:ℕ)^2+2*(5038659722056769564407594827256231967320206878056303560351297121359977905529696358098:ℕ))^4 := by decide +kernel
  have last : ((10989394778343770250329775194768820061718132929403692613803124731042190707558310208535:ℕ)^2+2*10989394778343770250329775194768820061718132929403692613803124731042190707558310208535)^4 < 2^2260 := by decide +kernel
  have inside : n ≤ 10989394778343770250329775194768820061718132929403692613803124731042190707558310208535 := Nat.le_of_lt_succ hi
  exact verified (first.trans (monotone lo)) ((monotone inside).trans_lt last)

#print axioms verified
#print axioms holdsAt_interval

end OppermannP2.AdaptiveD9CompactBand2251Through2260
