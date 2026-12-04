import OppermannP2.Analytic.AdaptiveD9CompactBand2168Through2183.EndpointChunks.Mark52
import OppermannP2.Analytic.AdaptiveD9CompactBand2168Through2183.EndpointChunks.Mark64
import OppermannP2.Analytic.AdaptiveD9CompactBand2168Through2183.EndpointChunks.Mark72
import OppermannP2.Analytic.AdaptiveD9CompactBand2168Through2183.EndpointChunks.Mark80
import OppermannP2.Analytic.AdaptiveD9CompactBand2168Through2183.EndpointChunks.Mark88
import OppermannP2.Analytic.AdaptiveD9CompactBand2168Through2183.EndpointChunks.Mark96
import OppermannP2.Analytic.AdaptiveD9CompactBand2168Through2183.EndpointChunks.Mark104
import OppermannP2.Analytic.AdaptiveD9CompactBand2168Through2183.EndpointChunks.Mark112
import OppermannP2.Analytic.AdaptiveD9CompactBand2168Through2183.EndpointChunks.Mark120
import OppermannP2.Analytic.AdaptiveD9CompactBand2168Through2183.EndpointChunks.Mark128
import OppermannP2.Analytic.AdaptiveD9CompactBand2168Through2183.EndpointChunks.Mark140
import OppermannP2.Analytic.AdaptiveD9CompactBand2168Through2183.EndpointChunks.Mark156
import OppermannP2.Analytic.AdaptiveD9CompactBand2168Through2183.EndpointChunks.Mark164
import OppermannP2.Analytic.AdaptiveD9CompactBand2168Through2183.EndpointChunks.Mark172
import OppermannP2.Analytic.AdaptiveD9CompactBand2168Through2183.EndpointChunks.Mark180
import OppermannP2.Analytic.AdaptiveD9CompactBand2168Through2183.EndpointChunks.Mark188
import OppermannP2.Analytic.AdaptiveD9CompactBand2168Through2183.EndpointChunks.Mark196
import OppermannP2.Analytic.AdaptiveD9CompactBand2168Through2183.EndpointChunks.Mark204
import OppermannP2.Analytic.AdaptiveD9CompactBand2168Through2183.EndpointChunks.Mark212
import OppermannP2.Analytic.AdaptiveD9CompactBand2168Through2183.EndpointChunks.Mark220
import OppermannP2.Analytic.AdaptiveD9CompactBand2168Through2183.EndpointChunks.Mark228
import OppermannP2.Analytic.AdaptiveD9CompactBand2168Through2183.EndpointChunks.Pair0
import OppermannP2.Analytic.AdaptiveD9CompactBand2168Through2183.EndpointChunks.Pair72
import OppermannP2.Analytic.AdaptiveD9CompactBand2168Through2183.EndpointChunks.Pair144
import OppermannP2.Analytic.AdaptiveD9CompactBand2168Through2183.EndpointChunks.Pair216
import OppermannP2.Analytic.AdaptiveD9CompactBand2168Through2183.EndpointChunks.Pair288
import OppermannP2.Analytic.AdaptiveD9CompactBand2168Through2183.EndpointChunks.Pair360
import OppermannP2.Analytic.AdaptiveD9CompactBand2168Through2183.EndpointChunks.Pair432
import OppermannP2.Analytic.AdaptiveD9CompactBand2168Through2183.EndpointChunks.Pair504
import OppermannP2.Analytic.AdaptiveD9CompactBand2168Through2183.EndpointChunks.Pair576
import OppermannP2.Analytic.AdaptiveD9CompactBand2168Through2183.EndpointChunks.Pair648

/-! Generated integer endpoint certificate. -/

namespace OppermannP2.AdaptiveD9CompactBand2168Through2183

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

private theorem endpointMarkTotal0 : analyticMarkedFor packedPower 0=8420430020277 := by
  have totalAt240 : markedEndpointPart 0 240 2 = 32915149194 :=
    endpointMark0At240
  have totalAt236 : markedEndpointPart 0 236 6 = 98503728118 :=
    certifiedMarkedConcat 0 236 4 2
      65588578924 32915149194 98503728118
      endpointMark0At236 totalAt240 (by decide)
  have totalAt232 : markedEndpointPart 0 232 10 = 163858253571 :=
    certifiedMarkedConcat 0 232 4 6
      65354525453 98503728118 163858253571
      endpointMark0At232 totalAt236 (by decide)
  have totalAt228 : markedEndpointPart 0 228 14 = 229217885112 :=
    certifiedMarkedConcat 0 228 4 10
      65359631541 163858253571 229217885112
      endpointMark0At228 totalAt232 (by decide)
  have totalAt226 : markedEndpointPart 0 226 16 = 261978589486 :=
    certifiedMarkedConcat 0 226 2 14
      32760704374 229217885112 261978589486
      endpointMark0At226 totalAt228 (by decide)
  have totalAt224 : markedEndpointPart 0 224 18 = 294797801532 :=
    certifiedMarkedConcat 0 224 2 16
      32819212046 261978589486 294797801532
      endpointMark0At224 totalAt226 (by decide)
  have totalAt222 : markedEndpointPart 0 222 20 = 327702452906 :=
    certifiedMarkedConcat 0 222 2 18
      32904651374 294797801532 327702452906
      endpointMark0At222 totalAt224 (by decide)
  have totalAt220 : markedEndpointPart 0 220 22 = 360716357141 :=
    certifiedMarkedConcat 0 220 2 20
      33013904235 327702452906 360716357141
      endpointMark0At220 totalAt222 (by decide)
  have totalAt218 : markedEndpointPart 0 218 24 = 393865964891 :=
    certifiedMarkedConcat 0 218 2 22
      33149607750 360716357141 393865964891
      endpointMark0At218 totalAt220 (by decide)
  have totalAt216 : markedEndpointPart 0 216 26 = 427206489908 :=
    certifiedMarkedConcat 0 216 2 24
      33340525017 393865964891 427206489908
      endpointMark0At216 totalAt218 (by decide)
  have totalAt214 : markedEndpointPart 0 214 28 = 460904511345 :=
    certifiedMarkedConcat 0 214 2 26
      33698021437 427206489908 460904511345
      endpointMark0At214 totalAt216 (by decide)
  have totalAt212 : markedEndpointPart 0 212 30 = 495296283391 :=
    certifiedMarkedConcat 0 212 2 28
      34391772046 460904511345 495296283391
      endpointMark0At212 totalAt214 (by decide)
  have totalAt210 : markedEndpointPart 0 210 32 = 530696314919 :=
    certifiedMarkedConcat 0 210 2 30
      35400031528 495296283391 530696314919
      endpointMark0At210 totalAt212 (by decide)
  have totalAt208 : markedEndpointPart 0 208 34 = 567227855045 :=
    certifiedMarkedConcat 0 208 2 32
      36531540126 530696314919 567227855045
      endpointMark0At208 totalAt210 (by decide)
  have totalAt206 : markedEndpointPart 0 206 36 = 604954287348 :=
    certifiedMarkedConcat 0 206 2 34
      37726432303 567227855045 604954287348
      endpointMark0At206 totalAt208 (by decide)
  have totalAt204 : markedEndpointPart 0 204 38 = 643843766011 :=
    certifiedMarkedConcat 0 204 2 36
      38889478663 604954287348 643843766011
      endpointMark0At204 totalAt206 (by decide)
  have totalAt202 : markedEndpointPart 0 202 40 = 683863282623 :=
    certifiedMarkedConcat 0 202 2 38
      40019516612 643843766011 683863282623
      endpointMark0At202 totalAt204 (by decide)
  have totalAt200 : markedEndpointPart 0 200 42 = 724961023701 :=
    certifiedMarkedConcat 0 200 2 40
      41097741078 683863282623 724961023701
      endpointMark0At200 totalAt202 (by decide)
  have totalAt198 : markedEndpointPart 0 198 44 = 767144224150 :=
    certifiedMarkedConcat 0 198 2 42
      42183200449 724961023701 767144224150
      endpointMark0At198 totalAt200 (by decide)
  have totalAt196 : markedEndpointPart 0 196 46 = 810344289660 :=
    certifiedMarkedConcat 0 196 2 44
      43200065510 767144224150 810344289660
      endpointMark0At196 totalAt198 (by decide)
  have totalAt194 : markedEndpointPart 0 194 48 = 854608923180 :=
    certifiedMarkedConcat 0 194 2 46
      44264633520 810344289660 854608923180
      endpointMark0At194 totalAt196 (by decide)
  have totalAt192 : markedEndpointPart 0 192 50 = 899926772636 :=
    certifiedMarkedConcat 0 192 2 48
      45317849456 854608923180 899926772636
      endpointMark0At192 totalAt194 (by decide)
  have totalAt190 : markedEndpointPart 0 190 52 = 946405150247 :=
    certifiedMarkedConcat 0 190 2 50
      46478377611 899926772636 946405150247
      endpointMark0At190 totalAt192 (by decide)
  have totalAt188 : markedEndpointPart 0 188 54 = 993750824998 :=
    certifiedMarkedConcat 0 188 2 52
      47345674751 946405150247 993750824998
      endpointMark0At188 totalAt190 (by decide)
  have totalAt186 : markedEndpointPart 0 186 56 = 1042147186319 :=
    certifiedMarkedConcat 0 186 2 54
      48396361321 993750824998 1042147186319
      endpointMark0At186 totalAt188 (by decide)
  have totalAt184 : markedEndpointPart 0 184 58 = 1091607226515 :=
    certifiedMarkedConcat 0 184 2 56
      49460040196 1042147186319 1091607226515
      endpointMark0At184 totalAt186 (by decide)
  have totalAt182 : markedEndpointPart 0 182 60 = 1142100198024 :=
    certifiedMarkedConcat 0 182 2 58
      50492971509 1091607226515 1142100198024
      endpointMark0At182 totalAt184 (by decide)
  have totalAt180 : markedEndpointPart 0 180 62 = 1193694209113 :=
    certifiedMarkedConcat 0 180 2 60
      51594011089 1142100198024 1193694209113
      endpointMark0At180 totalAt182 (by decide)
  have totalAt178 : markedEndpointPart 0 178 64 = 1246325232466 :=
    certifiedMarkedConcat 0 178 2 62
      52631023353 1193694209113 1246325232466
      endpointMark0At178 totalAt180 (by decide)
  have totalAt176 : markedEndpointPart 0 176 66 = 1300056280567 :=
    certifiedMarkedConcat 0 176 2 64
      53731048101 1246325232466 1300056280567
      endpointMark0At176 totalAt178 (by decide)
  have totalAt174 : markedEndpointPart 0 174 68 = 1354874109930 :=
    certifiedMarkedConcat 0 174 2 66
      54817829363 1300056280567 1354874109930
      endpointMark0At174 totalAt176 (by decide)
  have totalAt172 : markedEndpointPart 0 172 70 = 1410796253097 :=
    certifiedMarkedConcat 0 172 2 68
      55922143167 1354874109930 1410796253097
      endpointMark0At172 totalAt174 (by decide)
  have totalAt170 : markedEndpointPart 0 170 72 = 1467861022144 :=
    certifiedMarkedConcat 0 170 2 70
      57064769047 1410796253097 1467861022144
      endpointMark0At170 totalAt172 (by decide)
  have totalAt168 : markedEndpointPart 0 168 74 = 1526035038686 :=
    certifiedMarkedConcat 0 168 2 72
      58174016542 1467861022144 1526035038686
      endpointMark0At168 totalAt170 (by decide)
  have totalAt166 : markedEndpointPart 0 166 76 = 1585388011121 :=
    certifiedMarkedConcat 0 166 2 74
      59352972435 1526035038686 1585388011121
      endpointMark0At166 totalAt168 (by decide)
  have totalAt164 : markedEndpointPart 0 164 78 = 1645882481592 :=
    certifiedMarkedConcat 0 164 2 76
      60494470471 1585388011121 1645882481592
      endpointMark0At164 totalAt166 (by decide)
  have totalAt162 : markedEndpointPart 0 162 80 = 1707567723079 :=
    certifiedMarkedConcat 0 162 2 78
      61685241487 1645882481592 1707567723079
      endpointMark0At162 totalAt164 (by decide)
  have totalAt160 : markedEndpointPart 0 160 82 = 1770467910624 :=
    certifiedMarkedConcat 0 160 2 80
      62900187545 1707567723079 1770467910624
      endpointMark0At160 totalAt162 (by decide)
  have totalAt158 : markedEndpointPart 0 158 84 = 1834567416210 :=
    certifiedMarkedConcat 0 158 2 82
      64099505586 1770467910624 1834567416210
      endpointMark0At158 totalAt160 (by decide)
  have totalAt156 : markedEndpointPart 0 156 86 = 1899941862775 :=
    certifiedMarkedConcat 0 156 2 84
      65374446565 1834567416210 1899941862775
      endpointMark0At156 totalAt158 (by decide)
  have totalAt152 : markedEndpointPart 0 152 90 = 2034447869426 :=
    certifiedMarkedConcat 0 152 4 86
      134506006651 1899941862775 2034447869426
      endpointMark0At152 totalAt156 (by decide)
  have totalAt148 : markedEndpointPart 0 148 94 = 2174209780972 :=
    certifiedMarkedConcat 0 148 4 90
      139761911546 2034447869426 2174209780972
      endpointMark0At148 totalAt152 (by decide)
  have totalAt144 : markedEndpointPart 0 144 98 = 2319403239496 :=
    certifiedMarkedConcat 0 144 4 94
      145193458524 2174209780972 2319403239496
      endpointMark0At144 totalAt148 (by decide)
  have totalAt140 : markedEndpointPart 0 140 102 = 2469617000459 :=
    certifiedMarkedConcat 0 140 4 98
      150213760963 2319403239496 2469617000459
      endpointMark0At140 totalAt144 (by decide)
  have totalAt136 : markedEndpointPart 0 136 106 = 2624076563061 :=
    certifiedMarkedConcat 0 136 4 102
      154459562602 2469617000459 2624076563061
      endpointMark0At136 totalAt140 (by decide)
  have totalAt132 : markedEndpointPart 0 132 110 = 2782849282715 :=
    certifiedMarkedConcat 0 132 4 106
      158772719654 2624076563061 2782849282715
      endpointMark0At132 totalAt136 (by decide)
  have totalAt130 : markedEndpointPart 0 130 112 = 2863924711296 :=
    certifiedMarkedConcat 0 130 2 110
      81075428581 2782849282715 2863924711296
      endpointMark0At130 totalAt132 (by decide)
  have totalAt128 : markedEndpointPart 0 128 114 = 2946258270696 :=
    certifiedMarkedConcat 0 128 2 112
      82333559400 2863924711296 2946258270696
      endpointMark0At128 totalAt130 (by decide)
  have totalAt126 : markedEndpointPart 0 126 116 = 3029941432762 :=
    certifiedMarkedConcat 0 126 2 114
      83683162066 2946258270696 3029941432762
      endpointMark0At126 totalAt128 (by decide)
  have totalAt124 : markedEndpointPart 0 124 118 = 3115125129581 :=
    certifiedMarkedConcat 0 124 2 116
      85183696819 3029941432762 3115125129581
      endpointMark0At124 totalAt126 (by decide)
  have totalAt122 : markedEndpointPart 0 122 120 = 3201901339523 :=
    certifiedMarkedConcat 0 122 2 118
      86776209942 3115125129581 3201901339523
      endpointMark0At122 totalAt124 (by decide)
  have totalAt120 : markedEndpointPart 0 120 122 = 3290397330509 :=
    certifiedMarkedConcat 0 120 2 120
      88495990986 3201901339523 3290397330509
      endpointMark0At120 totalAt122 (by decide)
  have totalAt118 : markedEndpointPart 0 118 124 = 3380748163505 :=
    certifiedMarkedConcat 0 118 2 122
      90350832996 3290397330509 3380748163505
      endpointMark0At118 totalAt120 (by decide)
  have totalAt116 : markedEndpointPart 0 116 126 = 3473050079759 :=
    certifiedMarkedConcat 0 116 2 124
      92301916254 3380748163505 3473050079759
      endpointMark0At116 totalAt118 (by decide)
  have totalAt114 : markedEndpointPart 0 114 128 = 3567450125348 :=
    certifiedMarkedConcat 0 114 2 126
      94400045589 3473050079759 3567450125348
      endpointMark0At114 totalAt116 (by decide)
  have totalAt112 : markedEndpointPart 0 112 130 = 3664054189615 :=
    certifiedMarkedConcat 0 112 2 128
      96604064267 3567450125348 3664054189615
      endpointMark0At112 totalAt114 (by decide)
  have totalAt110 : markedEndpointPart 0 110 132 = 3763002839637 :=
    certifiedMarkedConcat 0 110 2 130
      98948650022 3664054189615 3763002839637
      endpointMark0At110 totalAt112 (by decide)
  have totalAt108 : markedEndpointPart 0 108 134 = 3864424522539 :=
    certifiedMarkedConcat 0 108 2 132
      101421682902 3763002839637 3864424522539
      endpointMark0At108 totalAt110 (by decide)
  have totalAt106 : markedEndpointPart 0 106 136 = 3968450120965 :=
    certifiedMarkedConcat 0 106 2 134
      104025598426 3864424522539 3968450120965
      endpointMark0At106 totalAt108 (by decide)
  have totalAt104 : markedEndpointPart 0 104 138 = 4075233272192 :=
    certifiedMarkedConcat 0 104 2 136
      106783151227 3968450120965 4075233272192
      endpointMark0At104 totalAt106 (by decide)
  have totalAt102 : markedEndpointPart 0 102 140 = 4184898896496 :=
    certifiedMarkedConcat 0 102 2 138
      109665624304 4075233272192 4184898896496
      endpointMark0At102 totalAt104 (by decide)
  have totalAt100 : markedEndpointPart 0 100 142 = 4297615271249 :=
    certifiedMarkedConcat 0 100 2 140
      112716374753 4184898896496 4297615271249
      endpointMark0At100 totalAt102 (by decide)
  have totalAt98 : markedEndpointPart 0 98 144 = 4413526945758 :=
    certifiedMarkedConcat 0 98 2 142
      115911674509 4297615271249 4413526945758
      endpointMark0At98 totalAt100 (by decide)
  have totalAt96 : markedEndpointPart 0 96 146 = 4532805070713 :=
    certifiedMarkedConcat 0 96 2 144
      119278124955 4413526945758 4532805070713
      endpointMark0At96 totalAt98 (by decide)
  have totalAt94 : markedEndpointPart 0 94 148 = 4655623005743 :=
    certifiedMarkedConcat 0 94 2 146
      122817935030 4532805070713 4655623005743
      endpointMark0At94 totalAt96 (by decide)
  have totalAt92 : markedEndpointPart 0 92 150 = 4782156347949 :=
    certifiedMarkedConcat 0 92 2 148
      126533342206 4655623005743 4782156347949
      endpointMark0At92 totalAt94 (by decide)
  have totalAt90 : markedEndpointPart 0 90 152 = 4912604534899 :=
    certifiedMarkedConcat 0 90 2 150
      130448186950 4782156347949 4912604534899
      endpointMark0At90 totalAt92 (by decide)
  have totalAt88 : markedEndpointPart 0 88 154 = 5047160849242 :=
    certifiedMarkedConcat 0 88 2 152
      134556314343 4912604534899 5047160849242
      endpointMark0At88 totalAt90 (by decide)
  have totalAt86 : markedEndpointPart 0 86 156 = 5186049007702 :=
    certifiedMarkedConcat 0 86 2 154
      138888158460 5047160849242 5186049007702
      endpointMark0At86 totalAt88 (by decide)
  have totalAt84 : markedEndpointPart 0 84 158 = 5329489651446 :=
    certifiedMarkedConcat 0 84 2 156
      143440643744 5186049007702 5329489651446
      endpointMark0At84 totalAt86 (by decide)
  have totalAt82 : markedEndpointPart 0 82 160 = 5477736942397 :=
    certifiedMarkedConcat 0 82 2 158
      148247290951 5329489651446 5477736942397
      endpointMark0At82 totalAt84 (by decide)
  have totalAt80 : markedEndpointPart 0 80 162 = 5631062463425 :=
    certifiedMarkedConcat 0 80 2 160
      153325521028 5477736942397 5631062463425
      endpointMark0At80 totalAt82 (by decide)
  have totalAt78 : markedEndpointPart 0 78 164 = 5789775946699 :=
    certifiedMarkedConcat 0 78 2 162
      158713483274 5631062463425 5789775946699
      endpointMark0At78 totalAt80 (by decide)
  have totalAt76 : markedEndpointPart 0 76 166 = 5954207397608 :=
    certifiedMarkedConcat 0 76 2 164
      164431450909 5789775946699 5954207397608
      endpointMark0At76 totalAt78 (by decide)
  have totalAt74 : markedEndpointPart 0 74 168 = 6124695700918 :=
    certifiedMarkedConcat 0 74 2 166
      170488303310 5954207397608 6124695700918
      endpointMark0At74 totalAt76 (by decide)
  have totalAt72 : markedEndpointPart 0 72 170 = 6301592679707 :=
    certifiedMarkedConcat 0 72 2 168
      176896978789 6124695700918 6301592679707
      endpointMark0At72 totalAt74 (by decide)
  have totalAt70 : markedEndpointPart 0 70 172 = 6485260969887 :=
    certifiedMarkedConcat 0 70 2 170
      183668290180 6301592679707 6485260969887
      endpointMark0At70 totalAt72 (by decide)
  have totalAt68 : markedEndpointPart 0 68 174 = 6676097706806 :=
    certifiedMarkedConcat 0 68 2 172
      190836736919 6485260969887 6676097706806
      endpointMark0At68 totalAt70 (by decide)
  have totalAt66 : markedEndpointPart 0 66 176 = 6874533948847 :=
    certifiedMarkedConcat 0 66 2 174
      198436242041 6676097706806 6874533948847
      endpointMark0At66 totalAt68 (by decide)
  have totalAt64 : markedEndpointPart 0 64 178 = 7081039916741 :=
    certifiedMarkedConcat 0 64 2 176
      206505967894 6874533948847 7081039916741
      endpointMark0At64 totalAt66 (by decide)
  have totalAt62 : markedEndpointPart 0 62 180 = 7296124769415 :=
    certifiedMarkedConcat 0 62 2 178
      215084852674 7081039916741 7296124769415
      endpointMark0At62 totalAt64 (by decide)
  have totalAt60 : markedEndpointPart 0 60 182 = 7520359157275 :=
    certifiedMarkedConcat 0 60 2 180
      224234387860 7296124769415 7520359157275
      endpointMark0At60 totalAt62 (by decide)
  have totalAt56 : markedEndpointPart 0 56 186 = 7998833345222 :=
    certifiedMarkedConcat 0 56 4 182
      478474187947 7520359157275 7998833345222
      endpointMark0At56 totalAt60 (by decide)
  have totalAt52 : markedEndpointPart 0 52 190 = 8420430020277 :=
    certifiedMarkedConcat 0 52 4 186
      421596675055 7998833345222 8420430020277
      endpointMark0At52 totalAt56 (by decide)
  exact (markedEndpoint_whole 0).symm.trans totalAt52

private theorem endpointPairTotal0 : analyticPairWord 0 ⟨0, by decide⟩=270131787295 := by
  have totalAt684 : pairEndpointPart 0 ⟨0, by decide⟩ 684 16 = 1742172157 :=
    endpointPair0At684
  have totalAt666 : pairEndpointPart 0 ⟨0, by decide⟩ 666 34 = 5103722486 :=
    (pairEndpoint_split 0 ⟨0, by decide⟩ 666 18 16).trans
      ((congrArg₂ (fun x y : ℤ => x+y) endpointPair0At666 totalAt684).trans (by decide))
  have totalAt648 : pairEndpointPart 0 ⟨0, by decide⟩ 648 52 = 10074159946 :=
    (pairEndpoint_split 0 ⟨0, by decide⟩ 648 18 34).trans
      ((congrArg₂ (fun x y : ℤ => x+y) endpointPair0At648 totalAt666).trans (by decide))
  have totalAt630 : pairEndpointPart 0 ⟨0, by decide⟩ 630 70 = 12518759674 :=
    (pairEndpoint_split 0 ⟨0, by decide⟩ 630 18 52).trans
      ((congrArg₂ (fun x y : ℤ => x+y) endpointPair0At630 totalAt648).trans (by decide))
  have totalAt612 : pairEndpointPart 0 ⟨0, by decide⟩ 612 88 = 18318342164 :=
    (pairEndpoint_split 0 ⟨0, by decide⟩ 612 18 70).trans
      ((congrArg₂ (fun x y : ℤ => x+y) endpointPair0At612 totalAt630).trans (by decide))
  have totalAt594 : pairEndpointPart 0 ⟨0, by decide⟩ 594 106 = 21529175463 :=
    (pairEndpoint_split 0 ⟨0, by decide⟩ 594 18 88).trans
      ((congrArg₂ (fun x y : ℤ => x+y) endpointPair0At594 totalAt612).trans (by decide))
  have totalAt576 : pairEndpointPart 0 ⟨0, by decide⟩ 576 124 = 28030436423 :=
    (pairEndpoint_split 0 ⟨0, by decide⟩ 576 18 106).trans
      ((congrArg₂ (fun x y : ℤ => x+y) endpointPair0At576 totalAt594).trans (by decide))
  have totalAt558 : pairEndpointPart 0 ⟨0, by decide⟩ 558 142 = 31397409312 :=
    (pairEndpoint_split 0 ⟨0, by decide⟩ 558 18 124).trans
      ((congrArg₂ (fun x y : ℤ => x+y) endpointPair0At558 totalAt576).trans (by decide))
  have totalAt540 : pairEndpointPart 0 ⟨0, by decide⟩ 540 160 = 39840461605 :=
    (pairEndpoint_split 0 ⟨0, by decide⟩ 540 18 142).trans
      ((congrArg₂ (fun x y : ℤ => x+y) endpointPair0At540 totalAt558).trans (by decide))
  have totalAt522 : pairEndpointPart 0 ⟨0, by decide⟩ 522 178 = 42533215145 :=
    (pairEndpoint_split 0 ⟨0, by decide⟩ 522 18 160).trans
      ((congrArg₂ (fun x y : ℤ => x+y) endpointPair0At522 totalAt540).trans (by decide))
  have totalAt504 : pairEndpointPart 0 ⟨0, by decide⟩ 504 196 = 50800175778 :=
    (pairEndpoint_split 0 ⟨0, by decide⟩ 504 18 178).trans
      ((congrArg₂ (fun x y : ℤ => x+y) endpointPair0At504 totalAt522).trans (by decide))
  have totalAt486 : pairEndpointPart 0 ⟨0, by decide⟩ 486 214 = 55399351431 :=
    (pairEndpoint_split 0 ⟨0, by decide⟩ 486 18 196).trans
      ((congrArg₂ (fun x y : ℤ => x+y) endpointPair0At486 totalAt504).trans (by decide))
  have totalAt468 : pairEndpointPart 0 ⟨0, by decide⟩ 468 232 = 61482182440 :=
    (pairEndpoint_split 0 ⟨0, by decide⟩ 468 18 214).trans
      ((congrArg₂ (fun x y : ℤ => x+y) endpointPair0At468 totalAt486).trans (by decide))
  have totalAt450 : pairEndpointPart 0 ⟨0, by decide⟩ 450 250 = 71459187137 :=
    (pairEndpoint_split 0 ⟨0, by decide⟩ 450 18 232).trans
      ((congrArg₂ (fun x y : ℤ => x+y) endpointPair0At450 totalAt468).trans (by decide))
  have totalAt432 : pairEndpointPart 0 ⟨0, by decide⟩ 432 268 = 74754255148 :=
    (pairEndpoint_split 0 ⟨0, by decide⟩ 432 18 250).trans
      ((congrArg₂ (fun x y : ℤ => x+y) endpointPair0At432 totalAt450).trans (by decide))
  have totalAt414 : pairEndpointPart 0 ⟨0, by decide⟩ 414 286 = 83745751371 :=
    (pairEndpoint_split 0 ⟨0, by decide⟩ 414 18 268).trans
      ((congrArg₂ (fun x y : ℤ => x+y) endpointPair0At414 totalAt432).trans (by decide))
  have totalAt396 : pairEndpointPart 0 ⟨0, by decide⟩ 396 304 = 92089458565 :=
    (pairEndpoint_split 0 ⟨0, by decide⟩ 396 18 286).trans
      ((congrArg₂ (fun x y : ℤ => x+y) endpointPair0At396 totalAt414).trans (by decide))
  have totalAt378 : pairEndpointPart 0 ⟨0, by decide⟩ 378 322 = 96714581682 :=
    (pairEndpoint_split 0 ⟨0, by decide⟩ 378 18 304).trans
      ((congrArg₂ (fun x y : ℤ => x+y) endpointPair0At378 totalAt396).trans (by decide))
  have totalAt360 : pairEndpointPart 0 ⟨0, by decide⟩ 360 340 = 107399359305 :=
    (pairEndpoint_split 0 ⟨0, by decide⟩ 360 18 322).trans
      ((congrArg₂ (fun x y : ℤ => x+y) endpointPair0At360 totalAt378).trans (by decide))
  have totalAt342 : pairEndpointPart 0 ⟨0, by decide⟩ 342 358 = 115832315298 :=
    (pairEndpoint_split 0 ⟨0, by decide⟩ 342 18 340).trans
      ((congrArg₂ (fun x y : ℤ => x+y) endpointPair0At342 totalAt360).trans (by decide))
  have totalAt324 : pairEndpointPart 0 ⟨0, by decide⟩ 324 376 = 120647589261 :=
    (pairEndpoint_split 0 ⟨0, by decide⟩ 324 18 358).trans
      ((congrArg₂ (fun x y : ℤ => x+y) endpointPair0At324 totalAt342).trans (by decide))
  have totalAt306 : pairEndpointPart 0 ⟨0, by decide⟩ 306 394 = 131554304573 :=
    (pairEndpoint_split 0 ⟨0, by decide⟩ 306 18 376).trans
      ((congrArg₂ (fun x y : ℤ => x+y) endpointPair0At306 totalAt324).trans (by decide))
  have totalAt288 : pairEndpointPart 0 ⟨0, by decide⟩ 288 412 = 141174160872 :=
    (pairEndpoint_split 0 ⟨0, by decide⟩ 288 18 394).trans
      ((congrArg₂ (fun x y : ℤ => x+y) endpointPair0At288 totalAt306).trans (by decide))
  have totalAt270 : pairEndpointPart 0 ⟨0, by decide⟩ 270 430 = 145892687825 :=
    (pairEndpoint_split 0 ⟨0, by decide⟩ 270 18 412).trans
      ((congrArg₂ (fun x y : ℤ => x+y) endpointPair0At270 totalAt288).trans (by decide))
  have totalAt252 : pairEndpointPart 0 ⟨0, by decide⟩ 252 448 = 156623232625 :=
    (pairEndpoint_split 0 ⟨0, by decide⟩ 252 18 430).trans
      ((congrArg₂ (fun x y : ℤ => x+y) endpointPair0At252 totalAt270).trans (by decide))
  have totalAt234 : pairEndpointPart 0 ⟨0, by decide⟩ 234 466 = 168093423778 :=
    (pairEndpoint_split 0 ⟨0, by decide⟩ 234 18 448).trans
      ((congrArg₂ (fun x y : ℤ => x+y) endpointPair0At234 totalAt252).trans (by decide))
  have totalAt216 : pairEndpointPart 0 ⟨0, by decide⟩ 216 484 = 172126734410 :=
    (pairEndpoint_split 0 ⟨0, by decide⟩ 216 18 466).trans
      ((congrArg₂ (fun x y : ℤ => x+y) endpointPair0At216 totalAt234).trans (by decide))
  have totalAt198 : pairEndpointPart 0 ⟨0, by decide⟩ 198 502 = 181980036352 :=
    (pairEndpoint_split 0 ⟨0, by decide⟩ 198 18 484).trans
      ((congrArg₂ (fun x y : ℤ => x+y) endpointPair0At198 totalAt216).trans (by decide))
  have totalAt180 : pairEndpointPart 0 ⟨0, by decide⟩ 180 520 = 196949587264 :=
    (pairEndpoint_split 0 ⟨0, by decide⟩ 180 18 502).trans
      ((congrArg₂ (fun x y : ℤ => x+y) endpointPair0At180 totalAt198).trans (by decide))
  have totalAt162 : pairEndpointPart 0 ⟨0, by decide⟩ 162 538 = 200034525245 :=
    (pairEndpoint_split 0 ⟨0, by decide⟩ 162 18 520).trans
      ((congrArg₂ (fun x y : ℤ => x+y) endpointPair0At162 totalAt180).trans (by decide))
  have totalAt144 : pairEndpointPart 0 ⟨0, by decide⟩ 144 556 = 208710982908 :=
    (pairEndpoint_split 0 ⟨0, by decide⟩ 144 18 538).trans
      ((congrArg₂ (fun x y : ℤ => x+y) endpointPair0At144 totalAt162).trans (by decide))
  have totalAt126 : pairEndpointPart 0 ⟨0, by decide⟩ 126 574 = 224531951125 :=
    (pairEndpoint_split 0 ⟨0, by decide⟩ 126 18 556).trans
      ((congrArg₂ (fun x y : ℤ => x+y) endpointPair0At126 totalAt144).trans (by decide))
  have totalAt108 : pairEndpointPart 0 ⟨0, by decide⟩ 108 592 = 229585944778 :=
    (pairEndpoint_split 0 ⟨0, by decide⟩ 108 18 574).trans
      ((congrArg₂ (fun x y : ℤ => x+y) endpointPair0At108 totalAt126).trans (by decide))
  have totalAt90 : pairEndpointPart 0 ⟨0, by decide⟩ 90 610 = 236520589955 :=
    (pairEndpoint_split 0 ⟨0, by decide⟩ 90 18 592).trans
      ((congrArg₂ (fun x y : ℤ => x+y) endpointPair0At90 totalAt108).trans (by decide))
  have totalAt72 : pairEndpointPart 0 ⟨0, by decide⟩ 72 628 = 250027747816 :=
    (pairEndpoint_split 0 ⟨0, by decide⟩ 72 18 610).trans
      ((congrArg₂ (fun x y : ℤ => x+y) endpointPair0At72 totalAt90).trans (by decide))
  have totalAt54 : pairEndpointPart 0 ⟨0, by decide⟩ 54 646 = 261177288539 :=
    (pairEndpoint_split 0 ⟨0, by decide⟩ 54 18 628).trans
      ((congrArg₂ (fun x y : ℤ => x+y) endpointPair0At54 totalAt72).trans (by decide))
  have totalAt36 : pairEndpointPart 0 ⟨0, by decide⟩ 36 664 = 262457155593 :=
    (pairEndpoint_split 0 ⟨0, by decide⟩ 36 18 646).trans
      ((congrArg₂ (fun x y : ℤ => x+y) endpointPair0At36 totalAt54).trans (by decide))
  have totalAt18 : pairEndpointPart 0 ⟨0, by decide⟩ 18 682 = 265286642590 :=
    (pairEndpoint_split 0 ⟨0, by decide⟩ 18 18 664).trans
      ((congrArg₂ (fun x y : ℤ => x+y) endpointPair0At18 totalAt36).trans (by decide))
  have totalAt0 : pairEndpointPart 0 ⟨0, by decide⟩ 0 700 = 270131787295 :=
    (pairEndpoint_split 0 ⟨0, by decide⟩ 0 18 682).trans
      ((congrArg₂ (fun x y : ℤ => x+y) endpointPair0At0 totalAt18).trans (by decide))
  exact (pairEndpoint_whole 0 ⟨0, by decide⟩).symm.trans totalAt0

private theorem checkedCost0 : signedEndpointCost 0 ⟨0, by decide⟩=8647466425193902 := by
  change (1061:ℤ)*((analyticMarkedFor packedPower 0:ℤ)-analyticPairWord 0 ⟨0, by decide⟩)=8647466425193902
  exact (congrArg₂ (fun mark : ℕ => fun refund : ℤ => (1061:ℤ)*((mark:ℤ)-refund))
    endpointMarkTotal0 endpointPairTotal0).trans (by decide)

private theorem endpointMarkTotal14 : analyticMarkedFor packedPower 14=8437048200547 := by
  have totalAt240 : markedEndpointPart 14 240 2 = 33462283988 :=
    endpointMark14At240
  have totalAt236 : markedEndpointPart 14 236 6 = 99527025822 :=
    certifiedMarkedConcat 14 236 4 2
      66064741834 33462283988 99527025822
      endpointMark14At236 totalAt240 (by decide)
  have totalAt232 : markedEndpointPart 14 232 10 = 165711037195 :=
    certifiedMarkedConcat 14 232 4 6
      66184011373 99527025822 165711037195
      endpointMark14At232 totalAt236 (by decide)
  have totalAt228 : markedEndpointPart 14 228 14 = 231475514270 :=
    certifiedMarkedConcat 14 228 4 10
      65764477075 165711037195 231475514270
      endpointMark14At228 totalAt232 (by decide)
  have totalAt226 : markedEndpointPart 14 226 16 = 264311178741 :=
    certifiedMarkedConcat 14 226 2 14
      32835664471 231475514270 264311178741
      endpointMark14At226 totalAt228 (by decide)
  have totalAt224 : markedEndpointPart 14 224 18 = 297472300764 :=
    certifiedMarkedConcat 14 224 2 16
      33161122023 264311178741 297472300764
      endpointMark14At224 totalAt226 (by decide)
  have totalAt222 : markedEndpointPart 14 222 20 = 330650227741 :=
    certifiedMarkedConcat 14 222 2 18
      33177926977 297472300764 330650227741
      endpointMark14At222 totalAt224 (by decide)
  have totalAt220 : markedEndpointPart 14 220 22 = 363875429984 :=
    certifiedMarkedConcat 14 220 2 20
      33225202243 330650227741 363875429984
      endpointMark14At220 totalAt222 (by decide)
  have totalAt218 : markedEndpointPart 14 218 24 = 397175984176 :=
    certifiedMarkedConcat 14 218 2 22
      33300554192 363875429984 397175984176
      endpointMark14At218 totalAt220 (by decide)
  have totalAt216 : markedEndpointPart 14 216 26 = 430724998814 :=
    certifiedMarkedConcat 14 216 2 24
      33549014638 397175984176 430724998814
      endpointMark14At216 totalAt218 (by decide)
  have totalAt214 : markedEndpointPart 14 214 28 = 464720712211 :=
    certifiedMarkedConcat 14 214 2 26
      33995713397 430724998814 464720712211
      endpointMark14At214 totalAt216 (by decide)
  have totalAt212 : markedEndpointPart 14 212 30 = 499533130818 :=
    certifiedMarkedConcat 14 212 2 28
      34812418607 464720712211 499533130818
      endpointMark14At212 totalAt214 (by decide)
  have totalAt210 : markedEndpointPart 14 210 32 = 535383734726 :=
    certifiedMarkedConcat 14 210 2 30
      35850603908 499533130818 535383734726
      endpointMark14At210 totalAt212 (by decide)
  have totalAt208 : markedEndpointPart 14 208 34 = 572430240141 :=
    certifiedMarkedConcat 14 208 2 32
      37046505415 535383734726 572430240141
      endpointMark14At208 totalAt210 (by decide)
  have totalAt206 : markedEndpointPart 14 206 36 = 610693636235 :=
    certifiedMarkedConcat 14 206 2 34
      38263396094 572430240141 610693636235
      endpointMark14At206 totalAt208 (by decide)
  have totalAt204 : markedEndpointPart 14 204 38 = 650030592444 :=
    certifiedMarkedConcat 14 204 2 36
      39336956209 610693636235 650030592444
      endpointMark14At204 totalAt206 (by decide)
  have totalAt202 : markedEndpointPart 14 202 40 = 690430588254 :=
    certifiedMarkedConcat 14 202 2 38
      40399995810 650030592444 690430588254
      endpointMark14At202 totalAt204 (by decide)
  have totalAt200 : markedEndpointPart 14 200 42 = 731870053904 :=
    certifiedMarkedConcat 14 200 2 40
      41439465650 690430588254 731870053904
      endpointMark14At200 totalAt202 (by decide)
  have totalAt198 : markedEndpointPart 14 198 44 = 774360740285 :=
    certifiedMarkedConcat 14 198 2 42
      42490686381 731870053904 774360740285
      endpointMark14At198 totalAt200 (by decide)
  have totalAt196 : markedEndpointPart 14 196 46 = 817869238353 :=
    certifiedMarkedConcat 14 196 2 44
      43508498068 774360740285 817869238353
      endpointMark14At196 totalAt198 (by decide)
  have totalAt194 : markedEndpointPart 14 194 48 = 862425974126 :=
    certifiedMarkedConcat 14 194 2 46
      44556735773 817869238353 862425974126
      endpointMark14At194 totalAt196 (by decide)
  have totalAt192 : markedEndpointPart 14 192 50 = 908025328212 :=
    certifiedMarkedConcat 14 192 2 48
      45599354086 862425974126 908025328212
      endpointMark14At192 totalAt194 (by decide)
  have totalAt190 : markedEndpointPart 14 190 52 = 954580762046 :=
    certifiedMarkedConcat 14 190 2 50
      46555433834 908025328212 954580762046
      endpointMark14At190 totalAt192 (by decide)
  have totalAt188 : markedEndpointPart 14 188 54 = 1002244914204 :=
    certifiedMarkedConcat 14 188 2 52
      47664152158 954580762046 1002244914204
      endpointMark14At188 totalAt190 (by decide)
  have totalAt186 : markedEndpointPart 14 186 56 = 1050825721434 :=
    certifiedMarkedConcat 14 186 2 54
      48580807230 1002244914204 1050825721434
      endpointMark14At186 totalAt188 (by decide)
  have totalAt184 : markedEndpointPart 14 184 58 = 1100470212473 :=
    certifiedMarkedConcat 14 184 2 56
      49644491039 1050825721434 1100470212473
      endpointMark14At184 totalAt186 (by decide)
  have totalAt182 : markedEndpointPart 14 182 60 = 1151171452942 :=
    certifiedMarkedConcat 14 182 2 58
      50701240469 1100470212473 1151171452942
      endpointMark14At182 totalAt184 (by decide)
  have totalAt180 : markedEndpointPart 14 180 62 = 1202821423715 :=
    certifiedMarkedConcat 14 180 2 60
      51649970773 1151171452942 1202821423715
      endpointMark14At180 totalAt182 (by decide)
  have totalAt178 : markedEndpointPart 14 178 64 = 1255683389822 :=
    certifiedMarkedConcat 14 178 2 62
      52861966107 1202821423715 1255683389822
      endpointMark14At178 totalAt180 (by decide)
  have totalAt176 : markedEndpointPart 14 176 66 = 1309504658745 :=
    certifiedMarkedConcat 14 176 2 64
      53821268923 1255683389822 1309504658745
      endpointMark14At176 totalAt178 (by decide)
  have totalAt174 : markedEndpointPart 14 174 68 = 1364573886305 :=
    certifiedMarkedConcat 14 174 2 66
      55069227560 1309504658745 1364573886305
      endpointMark14At174 totalAt176 (by decide)
  have totalAt172 : markedEndpointPart 14 172 70 = 1420617675293 :=
    certifiedMarkedConcat 14 172 2 68
      56043788988 1364573886305 1420617675293
      endpointMark14At172 totalAt174 (by decide)
  have totalAt170 : markedEndpointPart 14 170 72 = 1477803046361 :=
    certifiedMarkedConcat 14 170 2 70
      57185371068 1420617675293 1477803046361
      endpointMark14At170 totalAt172 (by decide)
  have totalAt168 : markedEndpointPart 14 168 74 = 1536128128576 :=
    certifiedMarkedConcat 14 168 2 72
      58325082215 1477803046361 1536128128576
      endpointMark14At168 totalAt170 (by decide)
  have totalAt166 : markedEndpointPart 14 166 76 = 1595479409700 :=
    certifiedMarkedConcat 14 166 2 74
      59351281124 1536128128576 1595479409700
      endpointMark14At166 totalAt168 (by decide)
  have totalAt164 : markedEndpointPart 14 164 78 = 1656151323574 :=
    certifiedMarkedConcat 14 164 2 76
      60671913874 1595479409700 1656151323574
      endpointMark14At164 totalAt166 (by decide)
  have totalAt162 : markedEndpointPart 14 162 80 = 1717873479256 :=
    certifiedMarkedConcat 14 162 2 78
      61722155682 1656151323574 1717873479256
      endpointMark14At162 totalAt164 (by decide)
  have totalAt160 : markedEndpointPart 14 160 82 = 1780819310239 :=
    certifiedMarkedConcat 14 160 2 80
      62945830983 1717873479256 1780819310239
      endpointMark14At160 totalAt162 (by decide)
  have totalAt158 : markedEndpointPart 14 158 84 = 1844991558944 :=
    certifiedMarkedConcat 14 158 2 82
      64172248705 1780819310239 1844991558944
      endpointMark14At158 totalAt160 (by decide)
  have totalAt156 : markedEndpointPart 14 156 86 = 1910281131321 :=
    certifiedMarkedConcat 14 156 2 84
      65289572377 1844991558944 1910281131321
      endpointMark14At156 totalAt158 (by decide)
  have totalAt152 : markedEndpointPart 14 152 90 = 2044851860931 :=
    certifiedMarkedConcat 14 152 4 86
      134570729610 1910281131321 2044851860931
      endpointMark14At152 totalAt156 (by decide)
  have totalAt148 : markedEndpointPart 14 148 94 = 2184582134403 :=
    certifiedMarkedConcat 14 148 4 90
      139730273472 2044851860931 2184582134403
      endpointMark14At148 totalAt152 (by decide)
  have totalAt144 : markedEndpointPart 14 144 98 = 2329826325199 :=
    certifiedMarkedConcat 14 144 4 94
      145244190796 2184582134403 2329826325199
      endpointMark14At144 totalAt148 (by decide)
  have totalAt140 : markedEndpointPart 14 140 102 = 2479775785097 :=
    certifiedMarkedConcat 14 140 4 98
      149949459898 2329826325199 2479775785097
      endpointMark14At140 totalAt144 (by decide)
  have totalAt136 : markedEndpointPart 14 136 106 = 2633811326048 :=
    certifiedMarkedConcat 14 136 4 102
      154035540951 2479775785097 2633811326048
      endpointMark14At136 totalAt140 (by decide)
  have totalAt132 : markedEndpointPart 14 132 110 = 2792121071572 :=
    certifiedMarkedConcat 14 132 4 106
      158309745524 2633811326048 2792121071572
      endpointMark14At132 totalAt136 (by decide)
  have totalAt130 : markedEndpointPart 14 130 112 = 2873048042194 :=
    certifiedMarkedConcat 14 130 2 110
      80926970622 2792121071572 2873048042194
      endpointMark14At130 totalAt132 (by decide)
  have totalAt128 : markedEndpointPart 14 128 114 = 2955240305366 :=
    certifiedMarkedConcat 14 128 2 112
      82192263172 2873048042194 2955240305366
      endpointMark14At128 totalAt130 (by decide)
  have totalAt126 : markedEndpointPart 14 126 116 = 3038801493364 :=
    certifiedMarkedConcat 14 126 2 114
      83561187998 2955240305366 3038801493364
      endpointMark14At126 totalAt128 (by decide)
  have totalAt124 : markedEndpointPart 14 124 118 = 3123870171700 :=
    certifiedMarkedConcat 14 124 2 116
      85068678336 3038801493364 3123870171700
      endpointMark14At124 totalAt126 (by decide)
  have totalAt122 : markedEndpointPart 14 122 120 = 3210549862665 :=
    certifiedMarkedConcat 14 122 2 118
      86679690965 3123870171700 3210549862665
      endpointMark14At122 totalAt124 (by decide)
  have totalAt120 : markedEndpointPart 14 120 122 = 3299074454461 :=
    certifiedMarkedConcat 14 120 2 120
      88524591796 3210549862665 3299074454461
      endpointMark14At120 totalAt122 (by decide)
  have totalAt118 : markedEndpointPart 14 118 124 = 3389353230209 :=
    certifiedMarkedConcat 14 118 2 122
      90278775748 3299074454461 3389353230209
      endpointMark14At118 totalAt120 (by decide)
  have totalAt116 : markedEndpointPart 14 116 126 = 3481701242446 :=
    certifiedMarkedConcat 14 116 2 124
      92348012237 3389353230209 3481701242446
      endpointMark14At116 totalAt118 (by decide)
  have totalAt114 : markedEndpointPart 14 114 128 = 3576151515721 :=
    certifiedMarkedConcat 14 114 2 126
      94450273275 3481701242446 3576151515721
      endpointMark14At114 totalAt116 (by decide)
  have totalAt112 : markedEndpointPart 14 112 130 = 3672818766677 :=
    certifiedMarkedConcat 14 112 2 128
      96667250956 3576151515721 3672818766677
      endpointMark14At112 totalAt114 (by decide)
  have totalAt110 : markedEndpointPart 14 110 132 = 3771917085991 :=
    certifiedMarkedConcat 14 110 2 130
      99098319314 3672818766677 3771917085991
      endpointMark14At110 totalAt112 (by decide)
  have totalAt108 : markedEndpointPart 14 108 134 = 3873418512688 :=
    certifiedMarkedConcat 14 108 2 132
      101501426697 3771917085991 3873418512688
      endpointMark14At108 totalAt110 (by decide)
  have totalAt106 : markedEndpointPart 14 106 136 = 3977605716201 :=
    certifiedMarkedConcat 14 106 2 134
      104187203513 3873418512688 3977605716201
      endpointMark14At106 totalAt108 (by decide)
  have totalAt104 : markedEndpointPart 14 104 138 = 4084484603141 :=
    certifiedMarkedConcat 14 104 2 136
      106878886940 3977605716201 4084484603141
      endpointMark14At104 totalAt106 (by decide)
  have totalAt102 : markedEndpointPart 14 102 140 = 4194323505153 :=
    certifiedMarkedConcat 14 102 2 138
      109838902012 4084484603141 4194323505153
      endpointMark14At102 totalAt104 (by decide)
  have totalAt100 : markedEndpointPart 14 100 142 = 4307215892756 :=
    certifiedMarkedConcat 14 100 2 140
      112892387603 4194323505153 4307215892756
      endpointMark14At100 totalAt102 (by decide)
  have totalAt98 : markedEndpointPart 14 98 144 = 4423312556834 :=
    certifiedMarkedConcat 14 98 2 142
      116096664078 4307215892756 4423312556834
      endpointMark14At98 totalAt100 (by decide)
  have totalAt96 : markedEndpointPart 14 96 146 = 4542833081021 :=
    certifiedMarkedConcat 14 96 2 144
      119520524187 4423312556834 4542833081021
      endpointMark14At96 totalAt98 (by decide)
  have totalAt94 : markedEndpointPart 14 94 148 = 4665848247734 :=
    certifiedMarkedConcat 14 94 2 146
      123015166713 4542833081021 4665848247734
      endpointMark14At94 totalAt96 (by decide)
  have totalAt92 : markedEndpointPart 14 92 150 = 4792633023047 :=
    certifiedMarkedConcat 14 92 2 148
      126784775313 4665848247734 4792633023047
      endpointMark14At92 totalAt94 (by decide)
  have totalAt90 : markedEndpointPart 14 90 152 = 4923334829056 :=
    certifiedMarkedConcat 14 90 2 150
      130701806009 4792633023047 4923334829056
      endpointMark14At90 totalAt92 (by decide)
  have totalAt88 : markedEndpointPart 14 88 154 = 5058151019139 :=
    certifiedMarkedConcat 14 88 2 152
      134816190083 4923334829056 5058151019139
      endpointMark14At88 totalAt90 (by decide)
  have totalAt86 : markedEndpointPart 14 86 156 = 5197300861467 :=
    certifiedMarkedConcat 14 86 2 154
      139149842328 5058151019139 5197300861467
      endpointMark14At86 totalAt88 (by decide)
  have totalAt84 : markedEndpointPart 14 84 158 = 5341007788096 :=
    certifiedMarkedConcat 14 84 2 156
      143706926629 5197300861467 5341007788096
      endpointMark14At84 totalAt86 (by decide)
  have totalAt82 : markedEndpointPart 14 82 160 = 5489551145070 :=
    certifiedMarkedConcat 14 82 2 158
      148543356974 5341007788096 5489551145070
      endpointMark14At82 totalAt84 (by decide)
  have totalAt80 : markedEndpointPart 14 80 162 = 5643190295577 :=
    certifiedMarkedConcat 14 80 2 160
      153639150507 5489551145070 5643190295577
      endpointMark14At80 totalAt82 (by decide)
  have totalAt78 : markedEndpointPart 14 78 164 = 5802207295026 :=
    certifiedMarkedConcat 14 78 2 162
      159016999449 5643190295577 5802207295026
      endpointMark14At78 totalAt80 (by decide)
  have totalAt76 : markedEndpointPart 14 76 166 = 5966971248529 :=
    certifiedMarkedConcat 14 76 2 164
      164763953503 5802207295026 5966971248529
      endpointMark14At76 totalAt78 (by decide)
  have totalAt74 : markedEndpointPart 14 74 168 = 6137803166520 :=
    certifiedMarkedConcat 14 74 2 166
      170831917991 5966971248529 6137803166520
      endpointMark14At74 totalAt76 (by decide)
  have totalAt72 : markedEndpointPart 14 72 170 = 6315011270175 :=
    certifiedMarkedConcat 14 72 2 168
      177208103655 6137803166520 6315011270175
      endpointMark14At72 totalAt74 (by decide)
  have totalAt70 : markedEndpointPart 14 70 172 = 6498992144921 :=
    certifiedMarkedConcat 14 70 2 170
      183980874746 6315011270175 6498992144921
      endpointMark14At70 totalAt72 (by decide)
  have totalAt68 : markedEndpointPart 14 68 174 = 6690141549674 :=
    certifiedMarkedConcat 14 68 2 172
      191149404753 6498992144921 6690141549674
      endpointMark14At68 totalAt70 (by decide)
  have totalAt66 : markedEndpointPart 14 66 176 = 6888890017680 :=
    certifiedMarkedConcat 14 66 2 174
      198748468006 6690141549674 6888890017680
      endpointMark14At66 totalAt68 (by decide)
  have totalAt64 : markedEndpointPart 14 64 178 = 7095707561573 :=
    certifiedMarkedConcat 14 64 2 176
      206817543893 6888890017680 7095707561573
      endpointMark14At64 totalAt66 (by decide)
  have totalAt62 : markedEndpointPart 14 62 180 = 7311139800637 :=
    certifiedMarkedConcat 14 62 2 178
      215432239064 7095707561573 7311139800637
      endpointMark14At62 totalAt64 (by decide)
  have totalAt60 : markedEndpointPart 14 60 182 = 7535720936043 :=
    certifiedMarkedConcat 14 60 2 180
      224581135406 7311139800637 7535720936043
      endpointMark14At60 totalAt62 (by decide)
  have totalAt56 : markedEndpointPart 14 56 186 = 8014886563091 :=
    certifiedMarkedConcat 14 56 4 182
      479165627048 7535720936043 8014886563091
      endpointMark14At56 totalAt60 (by decide)
  have totalAt52 : markedEndpointPart 14 52 190 = 8437048200547 :=
    certifiedMarkedConcat 14 52 4 186
      422161637456 8014886563091 8437048200547
      endpointMark14At52 totalAt56 (by decide)
  exact (markedEndpoint_whole 14).symm.trans totalAt52

private theorem endpointPairTotal14 : analyticPairWord 0 ⟨7, by decide⟩=278361088901 := by
  have totalAt684 : pairEndpointPart 0 ⟨7, by decide⟩ 684 16 = 1984762624 :=
    endpointPair14At684
  have totalAt666 : pairEndpointPart 0 ⟨7, by decide⟩ 666 34 = 5591393158 :=
    (pairEndpoint_split 0 ⟨7, by decide⟩ 666 18 16).trans
      ((congrArg₂ (fun x y : ℤ => x+y) endpointPair14At666 totalAt684).trans (by decide))
  have totalAt648 : pairEndpointPart 0 ⟨7, by decide⟩ 648 52 = 10776048123 :=
    (pairEndpoint_split 0 ⟨7, by decide⟩ 648 18 34).trans
      ((congrArg₂ (fun x y : ℤ => x+y) endpointPair14At648 totalAt666).trans (by decide))
  have totalAt630 : pairEndpointPart 0 ⟨7, by decide⟩ 630 70 = 13490021251 :=
    (pairEndpoint_split 0 ⟨7, by decide⟩ 630 18 52).trans
      ((congrArg₂ (fun x y : ℤ => x+y) endpointPair14At630 totalAt648).trans (by decide))
  have totalAt612 : pairEndpointPart 0 ⟨7, by decide⟩ 612 88 = 19538026799 :=
    (pairEndpoint_split 0 ⟨7, by decide⟩ 612 18 70).trans
      ((congrArg₂ (fun x y : ℤ => x+y) endpointPair14At612 totalAt630).trans (by decide))
  have totalAt594 : pairEndpointPart 0 ⟨7, by decide⟩ 594 106 = 22952381910 :=
    (pairEndpoint_split 0 ⟨7, by decide⟩ 594 18 88).trans
      ((congrArg₂ (fun x y : ℤ => x+y) endpointPair14At594 totalAt612).trans (by decide))
  have totalAt576 : pairEndpointPart 0 ⟨7, by decide⟩ 576 124 = 29665296895 :=
    (pairEndpoint_split 0 ⟨7, by decide⟩ 576 18 106).trans
      ((congrArg₂ (fun x y : ℤ => x+y) endpointPair14At576 totalAt594).trans (by decide))
  have totalAt558 : pairEndpointPart 0 ⟨7, by decide⟩ 558 142 = 33308953738 :=
    (pairEndpoint_split 0 ⟨7, by decide⟩ 558 18 124).trans
      ((congrArg₂ (fun x y : ℤ => x+y) endpointPair14At558 totalAt576).trans (by decide))
  have totalAt540 : pairEndpointPart 0 ⟨7, by decide⟩ 540 160 = 41969615814 :=
    (pairEndpoint_split 0 ⟨7, by decide⟩ 540 18 142).trans
      ((congrArg₂ (fun x y : ℤ => x+y) endpointPair14At540 totalAt558).trans (by decide))
  have totalAt522 : pairEndpointPart 0 ⟨7, by decide⟩ 522 178 = 44862257429 :=
    (pairEndpoint_split 0 ⟨7, by decide⟩ 522 18 160).trans
      ((congrArg₂ (fun x y : ℤ => x+y) endpointPair14At522 totalAt540).trans (by decide))
  have totalAt504 : pairEndpointPart 0 ⟨7, by decide⟩ 504 196 = 53348945757 :=
    (pairEndpoint_split 0 ⟨7, by decide⟩ 504 18 178).trans
      ((congrArg₂ (fun x y : ℤ => x+y) endpointPair14At504 totalAt522).trans (by decide))
  have totalAt486 : pairEndpointPart 0 ⟨7, by decide⟩ 486 214 = 58163138009 :=
    (pairEndpoint_split 0 ⟨7, by decide⟩ 486 18 196).trans
      ((congrArg₂ (fun x y : ℤ => x+y) endpointPair14At486 totalAt504).trans (by decide))
  have totalAt468 : pairEndpointPart 0 ⟨7, by decide⟩ 468 232 = 64528716887 :=
    (pairEndpoint_split 0 ⟨7, by decide⟩ 468 18 214).trans
      ((congrArg₂ (fun x y : ℤ => x+y) endpointPair14At468 totalAt486).trans (by decide))
  have totalAt450 : pairEndpointPart 0 ⟨7, by decide⟩ 450 250 = 74688307516 :=
    (pairEndpoint_split 0 ⟨7, by decide⟩ 450 18 232).trans
      ((congrArg₂ (fun x y : ℤ => x+y) endpointPair14At450 totalAt468).trans (by decide))
  have totalAt432 : pairEndpointPart 0 ⟨7, by decide⟩ 432 268 = 78186429054 :=
    (pairEndpoint_split 0 ⟨7, by decide⟩ 432 18 250).trans
      ((congrArg₂ (fun x y : ℤ => x+y) endpointPair14At432 totalAt450).trans (by decide))
  have totalAt414 : pairEndpointPart 0 ⟨7, by decide⟩ 414 286 = 87405604658 :=
    (pairEndpoint_split 0 ⟨7, by decide⟩ 414 18 268).trans
      ((congrArg₂ (fun x y : ℤ => x+y) endpointPair14At414 totalAt432).trans (by decide))
  have totalAt396 : pairEndpointPart 0 ⟨7, by decide⟩ 396 304 = 95922239730 :=
    (pairEndpoint_split 0 ⟨7, by decide⟩ 396 18 286).trans
      ((congrArg₂ (fun x y : ℤ => x+y) endpointPair14At396 totalAt414).trans (by decide))
  have totalAt378 : pairEndpointPart 0 ⟨7, by decide⟩ 378 322 = 100828199360 :=
    (pairEndpoint_split 0 ⟨7, by decide⟩ 378 18 304).trans
      ((congrArg₂ (fun x y : ℤ => x+y) endpointPair14At378 totalAt396).trans (by decide))
  have totalAt360 : pairEndpointPart 0 ⟨7, by decide⟩ 360 340 = 111763428047 :=
    (pairEndpoint_split 0 ⟨7, by decide⟩ 360 18 322).trans
      ((congrArg₂ (fun x y : ℤ => x+y) endpointPair14At360 totalAt378).trans (by decide))
  have totalAt342 : pairEndpointPart 0 ⟨7, by decide⟩ 342 358 = 120367070470 :=
    (pairEndpoint_split 0 ⟨7, by decide⟩ 342 18 340).trans
      ((congrArg₂ (fun x y : ℤ => x+y) endpointPair14At342 totalAt360).trans (by decide))
  have totalAt324 : pairEndpointPart 0 ⟨7, by decide⟩ 324 376 = 125393327333 :=
    (pairEndpoint_split 0 ⟨7, by decide⟩ 324 18 358).trans
      ((congrArg₂ (fun x y : ℤ => x+y) endpointPair14At324 totalAt342).trans (by decide))
  have totalAt306 : pairEndpointPart 0 ⟨7, by decide⟩ 306 394 = 136533617237 :=
    (pairEndpoint_split 0 ⟨7, by decide⟩ 306 18 376).trans
      ((congrArg₂ (fun x y : ℤ => x+y) endpointPair14At306 totalAt324).trans (by decide))
  have totalAt288 : pairEndpointPart 0 ⟨7, by decide⟩ 288 412 = 146322341284 :=
    (pairEndpoint_split 0 ⟨7, by decide⟩ 288 18 394).trans
      ((congrArg₂ (fun x y : ℤ => x+y) endpointPair14At288 totalAt306).trans (by decide))
  have totalAt270 : pairEndpointPart 0 ⟨7, by decide⟩ 270 430 = 151322201719 :=
    (pairEndpoint_split 0 ⟨7, by decide⟩ 270 18 412).trans
      ((congrArg₂ (fun x y : ℤ => x+y) endpointPair14At270 totalAt288).trans (by decide))
  have totalAt252 : pairEndpointPart 0 ⟨7, by decide⟩ 252 448 = 162306916351 :=
    (pairEndpoint_split 0 ⟨7, by decide⟩ 252 18 430).trans
      ((congrArg₂ (fun x y : ℤ => x+y) endpointPair14At252 totalAt270).trans (by decide))
  have totalAt234 : pairEndpointPart 0 ⟨7, by decide⟩ 234 466 = 173955457711 :=
    (pairEndpoint_split 0 ⟨7, by decide⟩ 234 18 448).trans
      ((congrArg₂ (fun x y : ℤ => x+y) endpointPair14At234 totalAt252).trans (by decide))
  have totalAt216 : pairEndpointPart 0 ⟨7, by decide⟩ 216 484 = 178208813686 :=
    (pairEndpoint_split 0 ⟨7, by decide⟩ 216 18 466).trans
      ((congrArg₂ (fun x y : ℤ => x+y) endpointPair14At216 totalAt234).trans (by decide))
  have totalAt198 : pairEndpointPart 0 ⟨7, by decide⟩ 198 502 = 188292761528 :=
    (pairEndpoint_split 0 ⟨7, by decide⟩ 198 18 484).trans
      ((congrArg₂ (fun x y : ℤ => x+y) endpointPair14At198 totalAt216).trans (by decide))
  have totalAt180 : pairEndpointPart 0 ⟨7, by decide⟩ 180 520 = 203436641480 :=
    (pairEndpoint_split 0 ⟨7, by decide⟩ 180 18 502).trans
      ((congrArg₂ (fun x y : ℤ => x+y) endpointPair14At180 totalAt198).trans (by decide))
  have totalAt162 : pairEndpointPart 0 ⟨7, by decide⟩ 162 538 = 206796594305 :=
    (pairEndpoint_split 0 ⟨7, by decide⟩ 162 18 520).trans
      ((congrArg₂ (fun x y : ℤ => x+y) endpointPair14At162 totalAt180).trans (by decide))
  have totalAt144 : pairEndpointPart 0 ⟨7, by decide⟩ 144 556 = 215749035162 :=
    (pairEndpoint_split 0 ⟨7, by decide⟩ 144 18 538).trans
      ((congrArg₂ (fun x y : ℤ => x+y) endpointPair14At144 totalAt162).trans (by decide))
  have totalAt126 : pairEndpointPart 0 ⟨7, by decide⟩ 126 574 = 231757811211 :=
    (pairEndpoint_split 0 ⟨7, by decide⟩ 126 18 556).trans
      ((congrArg₂ (fun x y : ℤ => x+y) endpointPair14At126 totalAt144).trans (by decide))
  have totalAt108 : pairEndpointPart 0 ⟨7, by decide⟩ 108 592 = 237059190240 :=
    (pairEndpoint_split 0 ⟨7, by decide⟩ 108 18 574).trans
      ((congrArg₂ (fun x y : ℤ => x+y) endpointPair14At108 totalAt126).trans (by decide))
  have totalAt90 : pairEndpointPart 0 ⟨7, by decide⟩ 90 610 = 244216028995 :=
    (pairEndpoint_split 0 ⟨7, by decide⟩ 90 18 592).trans
      ((congrArg₂ (fun x y : ℤ => x+y) endpointPair14At90 totalAt108).trans (by decide))
  have totalAt72 : pairEndpointPart 0 ⟨7, by decide⟩ 72 628 = 257964438274 :=
    (pairEndpoint_split 0 ⟨7, by decide⟩ 72 18 610).trans
      ((congrArg₂ (fun x y : ℤ => x+y) endpointPair14At72 totalAt90).trans (by decide))
  have totalAt54 : pairEndpointPart 0 ⟨7, by decide⟩ 54 646 = 269222113383 :=
    (pairEndpoint_split 0 ⟨7, by decide⟩ 54 18 628).trans
      ((congrArg₂ (fun x y : ℤ => x+y) endpointPair14At54 totalAt72).trans (by decide))
  have totalAt36 : pairEndpointPart 0 ⟨7, by decide⟩ 36 664 = 270574433886 :=
    (pairEndpoint_split 0 ⟨7, by decide⟩ 36 18 646).trans
      ((congrArg₂ (fun x y : ℤ => x+y) endpointPair14At36 totalAt54).trans (by decide))
  have totalAt18 : pairEndpointPart 0 ⟨7, by decide⟩ 18 682 = 273473423889 :=
    (pairEndpoint_split 0 ⟨7, by decide⟩ 18 18 664).trans
      ((congrArg₂ (fun x y : ℤ => x+y) endpointPair14At18 totalAt36).trans (by decide))
  have totalAt0 : pairEndpointPart 0 ⟨7, by decide⟩ 0 700 = 278361088901 :=
    (pairEndpoint_split 0 ⟨7, by decide⟩ 0 18 682).trans
      ((congrArg₂ (fun x y : ℤ => x+y) endpointPair14At0 totalAt18).trans (by decide))
  exact (pairEndpoint_whole 0 ⟨7, by decide⟩).symm.trans totalAt0

private theorem checkedCost14 : signedEndpointCost 0 ⟨7, by decide⟩=8713477835237928 := by
  change (1068:ℤ)*((analyticMarkedFor packedPower 14:ℤ)-analyticPairWord 0 ⟨7, by decide⟩)=8713477835237928
  exact (congrArg₂ (fun mark : ℕ => fun refund : ℤ => (1068:ℤ)*((mark:ℤ)-refund))
    endpointMarkTotal14 endpointPairTotal14).trans (by decide)

private theorem endpointMarkTotal1 : analyticMarkedFor packedPower 1=8414913964673 := by
  have totalAt240 : markedEndpointPart 1 240 2 = 32736772883 :=
    endpointMark1At240
  have totalAt236 : markedEndpointPart 1 236 6 = 97957245415 :=
    certifiedMarkedConcat 1 236 4 2
      65220472532 32736772883 97957245415
      endpointMark1At236 totalAt240 (by decide)
  have totalAt232 : markedEndpointPart 1 232 10 = 163043451605 :=
    certifiedMarkedConcat 1 232 4 6
      65086206190 97957245415 163043451605
      endpointMark1At232 totalAt236 (by decide)
  have totalAt228 : markedEndpointPart 1 228 14 = 228132035348 :=
    certifiedMarkedConcat 1 228 4 10
      65088583743 163043451605 228132035348
      endpointMark1At228 totalAt232 (by decide)
  have totalAt226 : markedEndpointPart 1 226 16 = 260756390559 :=
    certifiedMarkedConcat 1 226 2 14
      32624355211 228132035348 260756390559
      endpointMark1At226 totalAt228 (by decide)
  have totalAt224 : markedEndpointPart 1 224 18 = 293477552392 :=
    certifiedMarkedConcat 1 224 2 16
      32721161833 260756390559 293477552392
      endpointMark1At224 totalAt226 (by decide)
  have totalAt222 : markedEndpointPart 1 222 20 = 326283451707 :=
    certifiedMarkedConcat 1 222 2 18
      32805899315 293477552392 326283451707
      endpointMark1At222 totalAt224 (by decide)
  have totalAt220 : markedEndpointPart 1 220 22 = 359197937532 :=
    certifiedMarkedConcat 1 220 2 20
      32914485825 326283451707 359197937532
      endpointMark1At220 totalAt222 (by decide)
  have totalAt218 : markedEndpointPart 1 218 24 = 392247059016 :=
    certifiedMarkedConcat 1 218 2 22
      33049121484 359197937532 392247059016
      endpointMark1At218 totalAt220 (by decide)
  have totalAt216 : markedEndpointPart 1 216 26 = 425499121931 :=
    certifiedMarkedConcat 1 216 2 24
      33252062915 392247059016 425499121931
      endpointMark1At216 totalAt218 (by decide)
  have totalAt214 : markedEndpointPart 1 214 28 = 459124207023 :=
    certifiedMarkedConcat 1 214 2 26
      33625085092 425499121931 459124207023
      endpointMark1At214 totalAt216 (by decide)
  have totalAt212 : markedEndpointPart 1 212 30 = 493461488869 :=
    certifiedMarkedConcat 1 212 2 28
      34337281846 459124207023 493461488869
      endpointMark1At212 totalAt214 (by decide)
  have totalAt210 : markedEndpointPart 1 210 32 = 528813583639 :=
    certifiedMarkedConcat 1 210 2 30
      35352094770 493461488869 528813583639
      endpointMark1At210 totalAt212 (by decide)
  have totalAt208 : markedEndpointPart 1 208 34 = 565306039560 :=
    certifiedMarkedConcat 1 208 2 32
      36492455921 528813583639 565306039560
      endpointMark1At208 totalAt210 (by decide)
  have totalAt206 : markedEndpointPart 1 206 36 = 602996947028 :=
    certifiedMarkedConcat 1 206 2 34
      37690907468 565306039560 602996947028
      endpointMark1At206 totalAt208 (by decide)
  have totalAt204 : markedEndpointPart 1 204 38 = 641842374045 :=
    certifiedMarkedConcat 1 204 2 36
      38845427017 602996947028 641842374045
      endpointMark1At204 totalAt206 (by decide)
  have totalAt202 : markedEndpointPart 1 202 40 = 681811428399 :=
    certifiedMarkedConcat 1 202 2 38
      39969054354 641842374045 681811428399
      endpointMark1At202 totalAt204 (by decide)
  have totalAt200 : markedEndpointPart 1 200 42 = 722855555689 :=
    certifiedMarkedConcat 1 200 2 40
      41044127290 681811428399 722855555689
      endpointMark1At200 totalAt202 (by decide)
  have totalAt198 : markedEndpointPart 1 198 44 = 764982636913 :=
    certifiedMarkedConcat 1 198 2 42
      42127081224 722855555689 764982636913
      endpointMark1At198 totalAt200 (by decide)
  have totalAt196 : markedEndpointPart 1 196 46 = 808127653771 :=
    certifiedMarkedConcat 1 196 2 44
      43145016858 764982636913 808127653771
      endpointMark1At196 totalAt198 (by decide)
  have totalAt194 : markedEndpointPart 1 194 48 = 852336751576 :=
    certifiedMarkedConcat 1 194 2 46
      44209097805 808127653771 852336751576
      endpointMark1At194 totalAt196 (by decide)
  have totalAt192 : markedEndpointPart 1 192 50 = 897599307289 :=
    certifiedMarkedConcat 1 192 2 48
      45262555713 852336751576 897599307289
      endpointMark1At192 totalAt194 (by decide)
  have totalAt190 : markedEndpointPart 1 190 52 = 944001551304 :=
    certifiedMarkedConcat 1 190 2 50
      46402244015 897599307289 944001551304
      endpointMark1At190 totalAt192 (by decide)
  have totalAt188 : markedEndpointPart 1 188 54 = 991298145990 :=
    certifiedMarkedConcat 1 188 2 52
      47296594686 944001551304 991298145990
      endpointMark1At188 totalAt190 (by decide)
  have totalAt186 : markedEndpointPart 1 186 56 = 1039631993593 :=
    certifiedMarkedConcat 1 186 2 54
      48333847603 991298145990 1039631993593
      endpointMark1At186 totalAt188 (by decide)
  have totalAt184 : markedEndpointPart 1 184 58 = 1089030670842 :=
    certifiedMarkedConcat 1 184 2 56
      49398677249 1039631993593 1089030670842
      endpointMark1At184 totalAt186 (by decide)
  have totalAt182 : markedEndpointPart 1 182 60 = 1139466016666 :=
    certifiedMarkedConcat 1 182 2 58
      50435345824 1089030670842 1139466016666
      endpointMark1At182 totalAt184 (by decide)
  have totalAt180 : markedEndpointPart 1 180 62 = 1190986852754 :=
    certifiedMarkedConcat 1 180 2 60
      51520836088 1139466016666 1190986852754
      endpointMark1At180 totalAt182 (by decide)
  have totalAt178 : markedEndpointPart 1 178 64 = 1243564926240 :=
    certifiedMarkedConcat 1 178 2 62
      52578073486 1190986852754 1243564926240
      endpointMark1At178 totalAt180 (by decide)
  have totalAt176 : markedEndpointPart 1 176 66 = 1297228659706 :=
    certifiedMarkedConcat 1 176 2 64
      53663733466 1243564926240 1297228659706
      endpointMark1At176 totalAt178 (by decide)
  have totalAt174 : markedEndpointPart 1 174 68 = 1351997816811 :=
    certifiedMarkedConcat 1 174 2 66
      54769157105 1297228659706 1351997816811
      endpointMark1At174 totalAt176 (by decide)
  have totalAt172 : markedEndpointPart 1 172 70 = 1407858084194 :=
    certifiedMarkedConcat 1 172 2 68
      55860267383 1351997816811 1407858084194
      endpointMark1At172 totalAt174 (by decide)
  have totalAt170 : markedEndpointPart 1 170 72 = 1464861819084 :=
    certifiedMarkedConcat 1 170 2 70
      57003734890 1407858084194 1464861819084
      endpointMark1At170 totalAt172 (by decide)
  have totalAt168 : markedEndpointPart 1 168 74 = 1522979116245 :=
    certifiedMarkedConcat 1 168 2 72
      58117297161 1464861819084 1522979116245
      endpointMark1At168 totalAt170 (by decide)
  have totalAt166 : markedEndpointPart 1 166 76 = 1582259515403 :=
    certifiedMarkedConcat 1 166 2 74
      59280399158 1522979116245 1582259515403
      endpointMark1At166 totalAt168 (by decide)
  have totalAt164 : markedEndpointPart 1 164 78 = 1642701950574 :=
    certifiedMarkedConcat 1 164 2 76
      60442435171 1582259515403 1642701950574
      endpointMark1At164 totalAt166 (by decide)
  have totalAt162 : markedEndpointPart 1 162 80 = 1704320613986 :=
    certifiedMarkedConcat 1 162 2 78
      61618663412 1642701950574 1704320613986
      endpointMark1At162 totalAt164 (by decide)
  have totalAt160 : markedEndpointPart 1 160 82 = 1767156037964 :=
    certifiedMarkedConcat 1 160 2 80
      62835423978 1704320613986 1767156037964
      endpointMark1At160 totalAt162 (by decide)
  have totalAt158 : markedEndpointPart 1 158 84 = 1831194613475 :=
    certifiedMarkedConcat 1 158 2 82
      64038575511 1767156037964 1831194613475
      endpointMark1At158 totalAt160 (by decide)
  have totalAt156 : markedEndpointPart 1 156 86 = 1896491609477 :=
    certifiedMarkedConcat 1 156 2 84
      65296996002 1831194613475 1896491609477
      endpointMark1At156 totalAt158 (by decide)
  have totalAt152 : markedEndpointPart 1 152 90 = 2030870826064 :=
    certifiedMarkedConcat 1 152 4 86
      134379216587 1896491609477 2030870826064
      endpointMark1At152 totalAt156 (by decide)
  have totalAt148 : markedEndpointPart 1 148 94 = 2170498429879 :=
    certifiedMarkedConcat 1 148 4 90
      139627603815 2030870826064 2170498429879
      endpointMark1At148 totalAt152 (by decide)
  have totalAt144 : markedEndpointPart 1 144 98 = 2315569536876 :=
    certifiedMarkedConcat 1 144 4 94
      145071106997 2170498429879 2315569536876
      endpointMark1At144 totalAt148 (by decide)
  have totalAt140 : markedEndpointPart 1 140 102 = 2465629871161 :=
    certifiedMarkedConcat 1 140 4 98
      150060334285 2315569536876 2465629871161
      endpointMark1At140 totalAt144 (by decide)
  have totalAt136 : markedEndpointPart 1 136 106 = 2619922806742 :=
    certifiedMarkedConcat 1 136 4 102
      154292935581 2465629871161 2619922806742
      endpointMark1At136 totalAt140 (by decide)
  have totalAt132 : markedEndpointPart 1 132 110 = 2778528593761 :=
    certifiedMarkedConcat 1 132 4 106
      158605787019 2619922806742 2778528593761
      endpointMark1At132 totalAt136 (by decide)
  have totalAt130 : markedEndpointPart 1 130 112 = 2859530999400 :=
    certifiedMarkedConcat 1 130 2 110
      81002405639 2778528593761 2859530999400
      endpointMark1At130 totalAt132 (by decide)
  have totalAt128 : markedEndpointPart 1 128 114 = 2941793148193 :=
    certifiedMarkedConcat 1 128 2 112
      82262148793 2859530999400 2941793148193
      endpointMark1At128 totalAt130 (by decide)
  have totalAt126 : markedEndpointPart 1 126 116 = 3025407728712 :=
    certifiedMarkedConcat 1 126 2 114
      83614580519 2941793148193 3025407728712
      endpointMark1At126 totalAt128 (by decide)
  have totalAt124 : markedEndpointPart 1 124 118 = 3110524279605 :=
    certifiedMarkedConcat 1 124 2 116
      85116550893 3025407728712 3110524279605
      endpointMark1At124 totalAt126 (by decide)
  have totalAt122 : markedEndpointPart 1 122 120 = 3197235952278 :=
    certifiedMarkedConcat 1 122 2 118
      86711672673 3110524279605 3197235952278
      endpointMark1At122 totalAt124 (by decide)
  have totalAt120 : markedEndpointPart 1 120 122 = 3285681694153 :=
    certifiedMarkedConcat 1 120 2 120
      88445741875 3197235952278 3285681694153
      endpointMark1At120 totalAt122 (by decide)
  have totalAt118 : markedEndpointPart 1 118 124 = 3375971692787 :=
    certifiedMarkedConcat 1 118 2 122
      90289998634 3285681694153 3375971692787
      endpointMark1At118 totalAt120 (by decide)
  have totalAt116 : markedEndpointPart 1 116 126 = 3468226221109 :=
    certifiedMarkedConcat 1 116 2 124
      92254528322 3375971692787 3468226221109
      endpointMark1At116 totalAt118 (by decide)
  have totalAt114 : markedEndpointPart 1 114 128 = 3562579725185 :=
    certifiedMarkedConcat 1 114 2 126
      94353504076 3468226221109 3562579725185
      endpointMark1At114 totalAt116 (by decide)
  have totalAt112 : markedEndpointPart 1 112 130 = 3659139051840 :=
    certifiedMarkedConcat 1 112 2 128
      96559326655 3562579725185 3659139051840
      endpointMark1At112 totalAt114 (by decide)
  have totalAt110 : markedEndpointPart 1 110 132 = 3758052819037 :=
    certifiedMarkedConcat 1 110 2 130
      98913767197 3659139051840 3758052819037
      endpointMark1At110 totalAt112 (by decide)
  have totalAt108 : markedEndpointPart 1 108 134 = 3859432219640 :=
    certifiedMarkedConcat 1 108 2 132
      101379400603 3758052819037 3859432219640
      endpointMark1At108 totalAt110 (by decide)
  have totalAt106 : markedEndpointPart 1 106 136 = 3963424837237 :=
    certifiedMarkedConcat 1 106 2 134
      103992617597 3859432219640 3963424837237
      endpointMark1At106 totalAt108 (by decide)
  have totalAt104 : markedEndpointPart 1 104 138 = 4070167989435 :=
    certifiedMarkedConcat 1 104 2 136
      106743152198 3963424837237 4070167989435
      endpointMark1At104 totalAt106 (by decide)
  have totalAt102 : markedEndpointPart 1 102 140 = 4179802402749 :=
    certifiedMarkedConcat 1 102 2 138
      109634413314 4070167989435 4179802402749
      endpointMark1At102 totalAt104 (by decide)
  have totalAt100 : markedEndpointPart 1 100 142 = 4292488067549 :=
    certifiedMarkedConcat 1 100 2 140
      112685664800 4179802402749 4292488067549
      endpointMark1At100 totalAt102 (by decide)
  have totalAt98 : markedEndpointPart 1 98 144 = 4408370249516 :=
    certifiedMarkedConcat 1 98 2 142
      115882181967 4292488067549 4408370249516
      endpointMark1At98 totalAt100 (by decide)
  have totalAt96 : markedEndpointPart 1 96 146 = 4527625423678 :=
    certifiedMarkedConcat 1 96 2 144
      119255174162 4408370249516 4527625423678
      endpointMark1At96 totalAt98 (by decide)
  have totalAt94 : markedEndpointPart 1 94 148 = 4650415644528 :=
    certifiedMarkedConcat 1 94 2 146
      122790220850 4527625423678 4650415644528
      endpointMark1At94 totalAt96 (by decide)
  have totalAt92 : markedEndpointPart 1 92 150 = 4776927409843 :=
    certifiedMarkedConcat 1 92 2 148
      126511765315 4650415644528 4776927409843
      endpointMark1At92 totalAt94 (by decide)
  have totalAt90 : markedEndpointPart 1 90 152 = 4907354401426 :=
    certifiedMarkedConcat 1 90 2 150
      130426991583 4776927409843 4907354401426
      endpointMark1At90 totalAt92 (by decide)
  have totalAt88 : markedEndpointPart 1 88 154 = 5041890354634 :=
    certifiedMarkedConcat 1 88 2 152
      134535953208 4907354401426 5041890354634
      endpointMark1At88 totalAt90 (by decide)
  have totalAt86 : markedEndpointPart 1 86 156 = 5180758453318 :=
    certifiedMarkedConcat 1 86 2 154
      138868098684 5041890354634 5180758453318
      endpointMark1At86 totalAt88 (by decide)
  have totalAt84 : markedEndpointPart 1 84 158 = 5324179638402 :=
    certifiedMarkedConcat 1 84 2 156
      143421185084 5180758453318 5324179638402
      endpointMark1At84 totalAt86 (by decide)
  have totalAt82 : markedEndpointPart 1 82 160 = 5472410759919 :=
    certifiedMarkedConcat 1 82 2 158
      148231121517 5324179638402 5472410759919
      endpointMark1At82 totalAt84 (by decide)
  have totalAt80 : markedEndpointPart 1 80 162 = 5625722042573 :=
    certifiedMarkedConcat 1 80 2 160
      153311282654 5472410759919 5625722042573
      endpointMark1At80 totalAt82 (by decide)
  have totalAt78 : markedEndpointPart 1 78 164 = 5784419855169 :=
    certifiedMarkedConcat 1 78 2 162
      158697812596 5625722042573 5784419855169
      endpointMark1At78 totalAt80 (by decide)
  have totalAt76 : markedEndpointPart 1 76 166 = 5948838775243 :=
    certifiedMarkedConcat 1 76 2 164
      164418920074 5784419855169 5948838775243
      endpointMark1At76 totalAt78 (by decide)
  have totalAt74 : markedEndpointPart 1 74 168 = 6119315755390 :=
    certifiedMarkedConcat 1 74 2 166
      170476980147 5948838775243 6119315755390
      endpointMark1At74 totalAt76 (by decide)
  have totalAt72 : markedEndpointPart 1 72 170 = 6296197568125 :=
    certifiedMarkedConcat 1 72 2 168
      176881812735 6119315755390 6296197568125
      endpointMark1At72 totalAt74 (by decide)
  have totalAt70 : markedEndpointPart 1 70 172 = 6479850864976 :=
    certifiedMarkedConcat 1 70 2 170
      183653296851 6296197568125 6479850864976
      endpointMark1At70 totalAt72 (by decide)
  have totalAt68 : markedEndpointPart 1 68 174 = 6670672635474 :=
    certifiedMarkedConcat 1 68 2 172
      190821770498 6479850864976 6670672635474
      endpointMark1At68 totalAt70 (by decide)
  have totalAt66 : markedEndpointPart 1 66 176 = 6869093879683 :=
    certifiedMarkedConcat 1 66 2 174
      198421244209 6670672635474 6869093879683
      endpointMark1At66 totalAt68 (by decide)
  have totalAt64 : markedEndpointPart 1 64 178 = 7075584796017 :=
    certifiedMarkedConcat 1 64 2 176
      206490916334 6869093879683 7075584796017
      endpointMark1At64 totalAt66 (by decide)
  have totalAt62 : markedEndpointPart 1 62 180 = 7290658841756 :=
    certifiedMarkedConcat 1 62 2 178
      215074045739 7075584796017 7290658841756
      endpointMark1At62 totalAt64 (by decide)
  have totalAt60 : markedEndpointPart 1 60 182 = 7514882368985 :=
    certifiedMarkedConcat 1 60 2 180
      224223527229 7290658841756 7514882368985
      endpointMark1At60 totalAt62 (by decide)
  have totalAt56 : markedEndpointPart 1 56 186 = 7993334656797 :=
    certifiedMarkedConcat 1 56 4 182
      478452287812 7514882368985 7993334656797
      endpointMark1At56 totalAt60 (by decide)
  have totalAt52 : markedEndpointPart 1 52 190 = 8414913964673 :=
    certifiedMarkedConcat 1 52 4 186
      421579307876 7993334656797 8414913964673
      endpointMark1At52 totalAt56 (by decide)
  exact (markedEndpoint_whole 1).symm.trans totalAt52

private theorem endpointPairTotal1 : analyticPairWord 1 ⟨0, by decide⟩=271395485534 := by
  have totalAt684 : pairEndpointPart 1 ⟨0, by decide⟩ 684 16 = 1772673342 :=
    endpointPair1At684
  have totalAt666 : pairEndpointPart 1 ⟨0, by decide⟩ 666 34 = 5166767951 :=
    (pairEndpoint_split 1 ⟨0, by decide⟩ 666 18 16).trans
      ((congrArg₂ (fun x y : ℤ => x+y) endpointPair1At666 totalAt684).trans (by decide))
  have totalAt648 : pairEndpointPart 1 ⟨0, by decide⟩ 648 52 = 10167881809 :=
    (pairEndpoint_split 1 ⟨0, by decide⟩ 648 18 34).trans
      ((congrArg₂ (fun x y : ℤ => x+y) endpointPair1At648 totalAt666).trans (by decide))
  have totalAt630 : pairEndpointPart 1 ⟨0, by decide⟩ 630 70 = 12646925582 :=
    (pairEndpoint_split 1 ⟨0, by decide⟩ 630 18 52).trans
      ((congrArg₂ (fun x y : ℤ => x+y) endpointPair1At630 totalAt648).trans (by decide))
  have totalAt612 : pairEndpointPart 1 ⟨0, by decide⟩ 612 88 = 18482083490 :=
    (pairEndpoint_split 1 ⟨0, by decide⟩ 612 18 70).trans
      ((congrArg₂ (fun x y : ℤ => x+y) endpointPair1At612 totalAt630).trans (by decide))
  have totalAt594 : pairEndpointPart 1 ⟨0, by decide⟩ 594 106 = 21720454095 :=
    (pairEndpoint_split 1 ⟨0, by decide⟩ 594 18 88).trans
      ((congrArg₂ (fun x y : ℤ => x+y) endpointPair1At594 totalAt612).trans (by decide))
  have totalAt576 : pairEndpointPart 1 ⟨0, by decide⟩ 576 124 = 28253716997 :=
    (pairEndpoint_split 1 ⟨0, by decide⟩ 576 18 106).trans
      ((congrArg₂ (fun x y : ℤ => x+y) endpointPair1At576 totalAt594).trans (by decide))
  have totalAt558 : pairEndpointPart 1 ⟨0, by decide⟩ 558 142 = 31657023916 :=
    (pairEndpoint_split 1 ⟨0, by decide⟩ 558 18 124).trans
      ((congrArg₂ (fun x y : ℤ => x+y) endpointPair1At558 totalAt576).trans (by decide))
  have totalAt540 : pairEndpointPart 1 ⟨0, by decide⟩ 540 160 = 40134855526 :=
    (pairEndpoint_split 1 ⟨0, by decide⟩ 540 18 142).trans
      ((congrArg₂ (fun x y : ℤ => x+y) endpointPair1At540 totalAt558).trans (by decide))
  have totalAt522 : pairEndpointPart 1 ⟨0, by decide⟩ 522 178 = 42854163311 :=
    (pairEndpoint_split 1 ⟨0, by decide⟩ 522 18 160).trans
      ((congrArg₂ (fun x y : ℤ => x+y) endpointPair1At522 totalAt540).trans (by decide))
  have totalAt504 : pairEndpointPart 1 ⟨0, by decide⟩ 504 196 = 51156023085 :=
    (pairEndpoint_split 1 ⟨0, by decide⟩ 504 18 178).trans
      ((congrArg₂ (fun x y : ℤ => x+y) endpointPair1At504 totalAt522).trans (by decide))
  have totalAt486 : pairEndpointPart 1 ⟨0, by decide⟩ 486 214 = 55785512670 :=
    (pairEndpoint_split 1 ⟨0, by decide⟩ 486 18 196).trans
      ((congrArg₂ (fun x y : ℤ => x+y) endpointPair1At486 totalAt504).trans (by decide))
  have totalAt468 : pairEndpointPart 1 ⟨0, by decide⟩ 468 232 = 61908362719 :=
    (pairEndpoint_split 1 ⟨0, by decide⟩ 468 18 214).trans
      ((congrArg₂ (fun x y : ℤ => x+y) endpointPair1At468 totalAt486).trans (by decide))
  have totalAt450 : pairEndpointPart 1 ⟨0, by decide⟩ 450 250 = 71917594144 :=
    (pairEndpoint_split 1 ⟨0, by decide⟩ 450 18 232).trans
      ((congrArg₂ (fun x y : ℤ => x+y) endpointPair1At450 totalAt468).trans (by decide))
  have totalAt432 : pairEndpointPart 1 ⟨0, by decide⟩ 432 268 = 75240287494 :=
    (pairEndpoint_split 1 ⟨0, by decide⟩ 432 18 250).trans
      ((congrArg₂ (fun x y : ℤ => x+y) endpointPair1At432 totalAt450).trans (by decide))
  have totalAt414 : pairEndpointPart 1 ⟨0, by decide⟩ 414 286 = 84268433209 :=
    (pairEndpoint_split 1 ⟨0, by decide⟩ 414 18 268).trans
      ((congrArg₂ (fun x y : ℤ => x+y) endpointPair1At414 totalAt432).trans (by decide))
  have totalAt396 : pairEndpointPart 1 ⟨0, by decide⟩ 396 304 = 92641417879 :=
    (pairEndpoint_split 1 ⟨0, by decide⟩ 396 18 286).trans
      ((congrArg₂ (fun x y : ℤ => x+y) endpointPair1At396 totalAt414).trans (by decide))
  have totalAt378 : pairEndpointPart 1 ⟨0, by decide⟩ 378 322 = 97304787881 :=
    (pairEndpoint_split 1 ⟨0, by decide⟩ 378 18 304).trans
      ((congrArg₂ (fun x y : ℤ => x+y) endpointPair1At378 totalAt396).trans (by decide))
  have totalAt360 : pairEndpointPart 1 ⟨0, by decide⟩ 360 340 = 108030684564 :=
    (pairEndpoint_split 1 ⟨0, by decide⟩ 360 18 322).trans
      ((congrArg₂ (fun x y : ℤ => x+y) endpointPair1At360 totalAt378).trans (by decide))
  have totalAt342 : pairEndpointPart 1 ⟨0, by decide⟩ 342 358 = 116492710388 :=
    (pairEndpoint_split 1 ⟨0, by decide⟩ 342 18 340).trans
      ((congrArg₂ (fun x y : ℤ => x+y) endpointPair1At342 totalAt360).trans (by decide))
  have totalAt324 : pairEndpointPart 1 ⟨0, by decide⟩ 324 376 = 121338255191 :=
    (pairEndpoint_split 1 ⟨0, by decide⟩ 324 18 358).trans
      ((congrArg₂ (fun x y : ℤ => x+y) endpointPair1At324 totalAt342).trans (by decide))
  have totalAt306 : pairEndpointPart 1 ⟨0, by decide⟩ 306 394 = 132284371805 :=
    (pairEndpoint_split 1 ⟨0, by decide⟩ 306 18 376).trans
      ((congrArg₂ (fun x y : ℤ => x+y) endpointPair1At306 totalAt324).trans (by decide))
  have totalAt288 : pairEndpointPart 1 ⟨0, by decide⟩ 288 412 = 141934358917 :=
    (pairEndpoint_split 1 ⟨0, by decide⟩ 288 18 394).trans
      ((congrArg₂ (fun x y : ℤ => x+y) endpointPair1At288 totalAt306).trans (by decide))
  have totalAt270 : pairEndpointPart 1 ⟨0, by decide⟩ 270 430 = 146691330290 :=
    (pairEndpoint_split 1 ⟨0, by decide⟩ 270 18 412).trans
      ((congrArg₂ (fun x y : ℤ => x+y) endpointPair1At270 totalAt288).trans (by decide))
  have totalAt252 : pairEndpointPart 1 ⟨0, by decide⟩ 252 448 = 157463550801 :=
    (pairEndpoint_split 1 ⟨0, by decide⟩ 252 18 430).trans
      ((congrArg₂ (fun x y : ℤ => x+y) endpointPair1At252 totalAt270).trans (by decide))
  have totalAt234 : pairEndpointPart 1 ⟨0, by decide⟩ 234 466 = 168966975251 :=
    (pairEndpoint_split 1 ⟨0, by decide⟩ 234 18 448).trans
      ((congrArg₂ (fun x y : ℤ => x+y) endpointPair1At234 totalAt252).trans (by decide))
  have totalAt216 : pairEndpointPart 1 ⟨0, by decide⟩ 216 484 = 173030785936 :=
    (pairEndpoint_split 1 ⟨0, by decide⟩ 216 18 466).trans
      ((congrArg₂ (fun x y : ℤ => x+y) endpointPair1At216 totalAt234).trans (by decide))
  have totalAt198 : pairEndpointPart 1 ⟨0, by decide⟩ 198 502 = 182922124442 :=
    (pairEndpoint_split 1 ⟨0, by decide⟩ 198 18 484).trans
      ((congrArg₂ (fun x y : ℤ => x+y) endpointPair1At198 totalAt216).trans (by decide))
  have totalAt180 : pairEndpointPart 1 ⟨0, by decide⟩ 180 520 = 197928204586 :=
    (pairEndpoint_split 1 ⟨0, by decide⟩ 180 18 502).trans
      ((congrArg₂ (fun x y : ℤ => x+y) endpointPair1At180 totalAt198).trans (by decide))
  have totalAt162 : pairEndpointPart 1 ⟨0, by decide⟩ 162 538 = 201049029061 :=
    (pairEndpoint_split 1 ⟨0, by decide⟩ 162 18 520).trans
      ((congrArg₂ (fun x y : ℤ => x+y) endpointPair1At162 totalAt180).trans (by decide))
  have totalAt144 : pairEndpointPart 1 ⟨0, by decide⟩ 144 556 = 209767649071 :=
    (pairEndpoint_split 1 ⟨0, by decide⟩ 144 18 538).trans
      ((congrArg₂ (fun x y : ℤ => x+y) endpointPair1At144 totalAt162).trans (by decide))
  have totalAt126 : pairEndpointPart 1 ⟨0, by decide⟩ 126 574 = 225627774632 :=
    (pairEndpoint_split 1 ⟨0, by decide⟩ 126 18 556).trans
      ((congrArg₂ (fun x y : ℤ => x+y) endpointPair1At126 totalAt144).trans (by decide))
  have totalAt108 : pairEndpointPart 1 ⟨0, by decide⟩ 108 592 = 230716393406 :=
    (pairEndpoint_split 1 ⟨0, by decide⟩ 108 18 574).trans
      ((congrArg₂ (fun x y : ℤ => x+y) endpointPair1At108 totalAt126).trans (by decide))
  have totalAt90 : pairEndpointPart 1 ⟨0, by decide⟩ 90 610 = 237685049344 :=
    (pairEndpoint_split 1 ⟨0, by decide⟩ 90 18 592).trans
      ((congrArg₂ (fun x y : ℤ => x+y) endpointPair1At90 totalAt108).trans (by decide))
  have totalAt72 : pairEndpointPart 1 ⟨0, by decide⟩ 72 628 = 251235357186 :=
    (pairEndpoint_split 1 ⟨0, by decide⟩ 72 18 610).trans
      ((congrArg₂ (fun x y : ℤ => x+y) endpointPair1At72 totalAt90).trans (by decide))
  have totalAt54 : pairEndpointPart 1 ⟨0, by decide⟩ 54 646 = 262409505375 :=
    (pairEndpoint_split 1 ⟨0, by decide⟩ 54 18 628).trans
      ((congrArg₂ (fun x y : ℤ => x+y) endpointPair1At54 totalAt72).trans (by decide))
  have totalAt36 : pairEndpointPart 1 ⟨0, by decide⟩ 36 664 = 263699361047 :=
    (pairEndpoint_split 1 ⟨0, by decide⟩ 36 18 646).trans
      ((congrArg₂ (fun x y : ℤ => x+y) endpointPair1At36 totalAt54).trans (by decide))
  have totalAt18 : pairEndpointPart 1 ⟨0, by decide⟩ 18 682 = 266540158611 :=
    (pairEndpoint_split 1 ⟨0, by decide⟩ 18 18 664).trans
      ((congrArg₂ (fun x y : ℤ => x+y) endpointPair1At18 totalAt36).trans (by decide))
  have totalAt0 : pairEndpointPart 1 ⟨0, by decide⟩ 0 700 = 271395485534 :=
    (pairEndpoint_split 1 ⟨0, by decide⟩ 0 18 682).trans
      ((congrArg₂ (fun x y : ℤ => x+y) endpointPair1At0 totalAt18).trans (by decide))
  exact (pairEndpoint_whole 1 ⟨0, by decide⟩).symm.trans totalAt0

private theorem checkedCost1 : signedEndpointCost 1 ⟨0, by decide⟩=8640273106366479 := by
  change (1061:ℤ)*((analyticMarkedFor packedPower 1:ℤ)-analyticPairWord 1 ⟨0, by decide⟩)=8640273106366479
  exact (congrArg₂ (fun mark : ℕ => fun refund : ℤ => (1061:ℤ)*((mark:ℤ)-refund))
    endpointMarkTotal1 endpointPairTotal1).trans (by decide)

private theorem endpointMarkTotal13 : analyticMarkedFor packedPower 13=8429797025947 := by
  have totalAt240 : markedEndpointPart 13 240 2 = 33231646920 :=
    endpointMark13At240
  have totalAt236 : markedEndpointPart 13 236 6 = 98911730518 :=
    certifiedMarkedConcat 13 236 4 2
      65680083598 33231646920 98911730518
      endpointMark13At236 totalAt240 (by decide)
  have totalAt232 : markedEndpointPart 13 232 10 = 164745875961 :=
    certifiedMarkedConcat 13 232 4 6
      65834145443 98911730518 164745875961
      endpointMark13At232 totalAt236 (by decide)
  have totalAt228 : markedEndpointPart 13 228 14 = 230217919267 :=
    certifiedMarkedConcat 13 228 4 10
      65472043306 164745875961 230217919267
      endpointMark13At228 totalAt232 (by decide)
  have totalAt226 : markedEndpointPart 13 226 16 = 262924607090 :=
    certifiedMarkedConcat 13 226 2 14
      32706687823 230217919267 262924607090
      endpointMark13At226 totalAt228 (by decide)
  have totalAt224 : markedEndpointPart 13 224 18 = 295952007556 :=
    certifiedMarkedConcat 13 224 2 16
      33027400466 262924607090 295952007556
      endpointMark13At224 totalAt226 (by decide)
  have totalAt222 : markedEndpointPart 13 222 20 = 329005296673 :=
    certifiedMarkedConcat 13 222 2 18
      33053289117 295952007556 329005296673
      endpointMark13At222 totalAt224 (by decide)
  have totalAt220 : markedEndpointPart 13 220 22 = 362114033659 :=
    certifiedMarkedConcat 13 220 2 20
      33108736986 329005296673 362114033659
      endpointMark13At220 totalAt222 (by decide)
  have totalAt218 : markedEndpointPart 13 218 24 = 395305700003 :=
    certifiedMarkedConcat 13 218 2 22
      33191666344 362114033659 395305700003
      endpointMark13At218 totalAt220 (by decide)
  have totalAt216 : markedEndpointPart 13 216 26 = 428747986563 :=
    certifiedMarkedConcat 13 216 2 24
      33442286560 395305700003 428747986563
      endpointMark13At216 totalAt218 (by decide)
  have totalAt214 : markedEndpointPart 13 214 28 = 462637452100 :=
    certifiedMarkedConcat 13 214 2 26
      33889465537 428747986563 462637452100
      endpointMark13At214 totalAt216 (by decide)
  have totalAt212 : markedEndpointPart 13 212 30 = 497341758013 :=
    certifiedMarkedConcat 13 212 2 28
      34704305913 462637452100 497341758013
      endpointMark13At212 totalAt214 (by decide)
  have totalAt210 : markedEndpointPart 13 210 32 = 533085288510 :=
    certifiedMarkedConcat 13 210 2 30
      35743530497 497341758013 533085288510
      endpointMark13At210 totalAt212 (by decide)
  have totalAt208 : markedEndpointPart 13 208 34 = 570023268392 :=
    certifiedMarkedConcat 13 208 2 32
      36937979882 533085288510 570023268392
      endpointMark13At208 totalAt210 (by decide)
  have totalAt206 : markedEndpointPart 13 206 36 = 608178170389 :=
    certifiedMarkedConcat 13 206 2 34
      38154901997 570023268392 608178170389
      endpointMark13At206 totalAt208 (by decide)
  have totalAt204 : markedEndpointPart 13 204 38 = 647411740618 :=
    certifiedMarkedConcat 13 204 2 36
      39233570229 608178170389 647411740618
      endpointMark13At204 totalAt206 (by decide)
  have totalAt202 : markedEndpointPart 13 202 40 = 687712280448 :=
    certifiedMarkedConcat 13 202 2 38
      40300539830 647411740618 687712280448
      endpointMark13At202 totalAt204 (by decide)
  have totalAt200 : markedEndpointPart 13 200 42 = 729055068625 :=
    certifiedMarkedConcat 13 200 2 40
      41342788177 687712280448 729055068625
      endpointMark13At200 totalAt202 (by decide)
  have totalAt198 : markedEndpointPart 13 198 44 = 771451716699 :=
    certifiedMarkedConcat 13 198 2 42
      42396648074 729055068625 771451716699
      endpointMark13At198 totalAt200 (by decide)
  have totalAt196 : markedEndpointPart 13 196 46 = 814867137968 :=
    certifiedMarkedConcat 13 196 2 44
      43415421269 771451716699 814867137968
      endpointMark13At196 totalAt198 (by decide)
  have totalAt194 : markedEndpointPart 13 194 48 = 859332659206 :=
    certifiedMarkedConcat 13 194 2 46
      44465521238 814867137968 859332659206
      endpointMark13At194 totalAt196 (by decide)
  have totalAt192 : markedEndpointPart 13 192 50 = 904842454715 :=
    certifiedMarkedConcat 13 192 2 48
      45509795509 859332659206 904842454715
      endpointMark13At192 totalAt194 (by decide)
  have totalAt190 : markedEndpointPart 13 190 52 = 951318586781 :=
    certifiedMarkedConcat 13 190 2 50
      46476132066 904842454715 951318586781
      endpointMark13At190 totalAt192 (by decide)
  have totalAt188 : markedEndpointPart 13 188 54 = 998893605416 :=
    certifiedMarkedConcat 13 188 2 52
      47575018635 951318586781 998893605416
      endpointMark13At188 totalAt190 (by decide)
  have totalAt186 : markedEndpointPart 13 186 56 = 1047392298486 :=
    certifiedMarkedConcat 13 186 2 54
      48498693070 998893605416 1047392298486
      endpointMark13At186 totalAt188 (by decide)
  have totalAt184 : markedEndpointPart 13 184 58 = 1096955688714 :=
    certifiedMarkedConcat 13 184 2 56
      49563390228 1047392298486 1096955688714
      endpointMark13At184 totalAt186 (by decide)
  have totalAt182 : markedEndpointPart 13 182 60 = 1147575787190 :=
    certifiedMarkedConcat 13 182 2 58
      50620098476 1096955688714 1147575787190
      endpointMark13At182 totalAt184 (by decide)
  have totalAt180 : markedEndpointPart 13 180 62 = 1199152315683 :=
    certifiedMarkedConcat 13 180 2 60
      51576528493 1147575787190 1199152315683
      endpointMark13At180 totalAt182 (by decide)
  have totalAt178 : markedEndpointPart 13 178 64 = 1251934076469 :=
    certifiedMarkedConcat 13 178 2 62
      52781760786 1199152315683 1251934076469
      endpointMark13At178 totalAt180 (by decide)
  have totalAt176 : markedEndpointPart 13 176 66 = 1305682267103 :=
    certifiedMarkedConcat 13 176 2 64
      53748190634 1251934076469 1305682267103
      endpointMark13At176 totalAt178 (by decide)
  have totalAt174 : markedEndpointPart 13 174 68 = 1360672202848 :=
    certifiedMarkedConcat 13 174 2 66
      54989935745 1305682267103 1360672202848
      endpointMark13At174 totalAt176 (by decide)
  have totalAt172 : markedEndpointPart 13 172 70 = 1416643306180 :=
    certifiedMarkedConcat 13 172 2 68
      55971103332 1360672202848 1416643306180
      endpointMark13At172 totalAt174 (by decide)
  have totalAt170 : markedEndpointPart 13 170 72 = 1473756879670 :=
    certifiedMarkedConcat 13 170 2 70
      57113573490 1416643306180 1473756879670
      endpointMark13At170 totalAt172 (by decide)
  have totalAt168 : markedEndpointPart 13 168 74 = 1532009690457 :=
    certifiedMarkedConcat 13 168 2 72
      58252810787 1473756879670 1532009690457
      endpointMark13At168 totalAt170 (by decide)
  have totalAt166 : markedEndpointPart 13 166 76 = 1591296194673 :=
    certifiedMarkedConcat 13 166 2 74
      59286504216 1532009690457 1591296194673
      endpointMark13At166 totalAt168 (by decide)
  have totalAt164 : markedEndpointPart 13 164 78 = 1651896279112 :=
    certifiedMarkedConcat 13 164 2 76
      60600084439 1591296194673 1651896279112
      endpointMark13At164 totalAt166 (by decide)
  have totalAt162 : markedEndpointPart 13 162 80 = 1713553535678 :=
    certifiedMarkedConcat 13 162 2 78
      61657256566 1651896279112 1713553535678
      endpointMark13At162 totalAt164 (by decide)
  have totalAt160 : markedEndpointPart 13 160 82 = 1776434839572 :=
    certifiedMarkedConcat 13 160 2 80
      62881303894 1713553535678 1776434839572
      endpointMark13At160 totalAt162 (by decide)
  have totalAt158 : markedEndpointPart 13 158 84 = 1840542137157 :=
    certifiedMarkedConcat 13 158 2 82
      64107297585 1776434839572 1840542137157
      endpointMark13At158 totalAt160 (by decide)
  have totalAt156 : markedEndpointPart 13 156 86 = 1905774338915 :=
    certifiedMarkedConcat 13 156 2 84
      65232201758 1840542137157 1905774338915
      endpointMark13At156 totalAt158 (by decide)
  have totalAt152 : markedEndpointPart 13 152 90 = 2040222205234 :=
    certifiedMarkedConcat 13 152 4 86
      134447866319 1905774338915 2040222205234
      endpointMark13At152 totalAt156 (by decide)
  have totalAt148 : markedEndpointPart 13 148 94 = 2179836528430 :=
    certifiedMarkedConcat 13 148 4 90
      139614323196 2040222205234 2179836528430
      endpointMark13At148 totalAt152 (by decide)
  have totalAt144 : markedEndpointPart 13 144 98 = 2324963769544 :=
    certifiedMarkedConcat 13 144 4 94
      145127241114 2179836528430 2324963769544
      endpointMark13At144 totalAt148 (by decide)
  have totalAt140 : markedEndpointPart 13 140 102 = 2474813055103 :=
    certifiedMarkedConcat 13 140 4 98
      149849285559 2324963769544 2474813055103
      endpointMark13At140 totalAt144 (by decide)
  have totalAt136 : markedEndpointPart 13 136 106 = 2628759093675 :=
    certifiedMarkedConcat 13 136 4 102
      153946038572 2474813055103 2628759093675
      endpointMark13At136 totalAt140 (by decide)
  have totalAt132 : markedEndpointPart 13 132 110 = 2786984520023 :=
    certifiedMarkedConcat 13 132 4 106
      158225426348 2628759093675 2786984520023
      endpointMark13At132 totalAt136 (by decide)
  have totalAt130 : markedEndpointPart 13 130 112 = 2867866924160 :=
    certifiedMarkedConcat 13 130 2 110
      80882404137 2786984520023 2867866924160
      endpointMark13At130 totalAt132 (by decide)
  have totalAt128 : markedEndpointPart 13 128 114 = 2950015043828 :=
    certifiedMarkedConcat 13 128 2 112
      82148119668 2867866924160 2950015043828
      endpointMark13At128 totalAt130 (by decide)
  have totalAt126 : markedEndpointPart 13 126 116 = 3033531901883 :=
    certifiedMarkedConcat 13 126 2 114
      83516858055 2950015043828 3033531901883
      endpointMark13At126 totalAt128 (by decide)
  have totalAt124 : markedEndpointPart 13 124 118 = 3118556547721 :=
    certifiedMarkedConcat 13 124 2 116
      85024645838 3033531901883 3118556547721
      endpointMark13At124 totalAt126 (by decide)
  have totalAt122 : markedEndpointPart 13 122 120 = 3205191936995 :=
    certifiedMarkedConcat 13 122 2 118
      86635389274 3118556547721 3205191936995
      endpointMark13At122 totalAt124 (by decide)
  have totalAt120 : markedEndpointPart 13 120 122 = 3293667296525 :=
    certifiedMarkedConcat 13 120 2 120
      88475359530 3205191936995 3293667296525
      endpointMark13At120 totalAt122 (by decide)
  have totalAt118 : markedEndpointPart 13 118 124 = 3383901636797 :=
    certifiedMarkedConcat 13 118 2 122
      90234340272 3293667296525 3383901636797
      endpointMark13At118 totalAt120 (by decide)
  have totalAt116 : markedEndpointPart 13 116 126 = 3476200513250 :=
    certifiedMarkedConcat 13 116 2 124
      92298876453 3383901636797 3476200513250
      endpointMark13At116 totalAt118 (by decide)
  have totalAt114 : markedEndpointPart 13 114 128 = 3570601830955 :=
    certifiedMarkedConcat 13 114 2 126
      94401317705 3476200513250 3570601830955
      endpointMark13At114 totalAt116 (by decide)
  have totalAt112 : markedEndpointPart 13 112 130 = 3667219909726 :=
    certifiedMarkedConcat 13 112 2 128
      96618078771 3570601830955 3667219909726
      endpointMark13At112 totalAt114 (by decide)
  have totalAt110 : markedEndpointPart 13 110 132 = 3766265627436 :=
    certifiedMarkedConcat 13 110 2 130
      99045717710 3667219909726 3766265627436
      endpointMark13At110 totalAt112 (by decide)
  have totalAt108 : markedEndpointPart 13 108 134 = 3867717745493 :=
    certifiedMarkedConcat 13 108 2 132
      101452118057 3766265627436 3867717745493
      endpointMark13At108 totalAt110 (by decide)
  have totalAt106 : markedEndpointPart 13 106 136 = 3971852368185 :=
    certifiedMarkedConcat 13 106 2 134
      104134622692 3867717745493 3971852368185
      endpointMark13At106 totalAt108 (by decide)
  have totalAt104 : markedEndpointPart 13 104 138 = 4078681733425 :=
    certifiedMarkedConcat 13 104 2 136
      106829365240 3971852368185 4078681733425
      endpointMark13At104 totalAt106 (by decide)
  have totalAt102 : markedEndpointPart 13 102 140 = 4188467992552 :=
    certifiedMarkedConcat 13 102 2 138
      109786259127 4078681733425 4188467992552
      endpointMark13At102 totalAt104 (by decide)
  have totalAt100 : markedEndpointPart 13 100 142 = 4301307804531 :=
    certifiedMarkedConcat 13 100 2 140
      112839811979 4188467992552 4301307804531
      endpointMark13At100 totalAt102 (by decide)
  have totalAt98 : markedEndpointPart 13 98 144 = 4417351701196 :=
    certifiedMarkedConcat 13 98 2 142
      116043896665 4301307804531 4417351701196
      endpointMark13At98 totalAt100 (by decide)
  have totalAt96 : markedEndpointPart 13 96 146 = 4536817167079 :=
    certifiedMarkedConcat 13 96 2 144
      119465465883 4417351701196 4536817167079
      endpointMark13At96 totalAt98 (by decide)
  have totalAt94 : markedEndpointPart 13 94 148 = 4659779393209 :=
    certifiedMarkedConcat 13 94 2 146
      122962226130 4536817167079 4659779393209
      endpointMark13At94 totalAt96 (by decide)
  have totalAt92 : markedEndpointPart 13 92 150 = 4786509038197 :=
    certifiedMarkedConcat 13 92 2 148
      126729644988 4659779393209 4786509038197
      endpointMark13At92 totalAt94 (by decide)
  have totalAt90 : markedEndpointPart 13 90 152 = 4917155744645 :=
    certifiedMarkedConcat 13 90 2 150
      130646706448 4786509038197 4917155744645
      endpointMark13At90 totalAt92 (by decide)
  have totalAt88 : markedEndpointPart 13 88 154 = 5051916688766 :=
    certifiedMarkedConcat 13 88 2 152
      134760944121 4917155744645 5051916688766
      endpointMark13At88 totalAt90 (by decide)
  have totalAt86 : markedEndpointPart 13 86 156 = 5191011302323 :=
    certifiedMarkedConcat 13 86 2 154
      139094613557 5051916688766 5191011302323
      endpointMark13At86 totalAt88 (by decide)
  have totalAt84 : markedEndpointPart 13 84 158 = 5334662889496 :=
    certifiedMarkedConcat 13 84 2 156
      143651587173 5191011302323 5334662889496
      endpointMark13At84 totalAt86 (by decide)
  have totalAt82 : markedEndpointPart 13 82 160 = 5483149659143 :=
    certifiedMarkedConcat 13 82 2 158
      148486769647 5334662889496 5483149659143
      endpointMark13At82 totalAt84 (by decide)
  have totalAt80 : markedEndpointPart 13 80 162 = 5636731484262 :=
    certifiedMarkedConcat 13 80 2 160
      153581825119 5483149659143 5636731484262
      endpointMark13At80 totalAt82 (by decide)
  have totalAt78 : markedEndpointPart 13 78 164 = 5795691434389 :=
    certifiedMarkedConcat 13 78 2 162
      158959950127 5636731484262 5795691434389
      endpointMark13At78 totalAt80 (by decide)
  have totalAt76 : markedEndpointPart 13 76 166 = 5960397080966 :=
    certifiedMarkedConcat 13 76 2 164
      164705646577 5795691434389 5960397080966
      endpointMark13At76 totalAt78 (by decide)
  have totalAt74 : markedEndpointPart 13 74 168 = 6131170218917 :=
    certifiedMarkedConcat 13 74 2 166
      170773137951 5960397080966 6131170218917
      endpointMark13At74 totalAt76 (by decide)
  have totalAt72 : markedEndpointPart 13 72 170 = 6308320798778 :=
    certifiedMarkedConcat 13 72 2 168
      177150579861 6131170218917 6308320798778
      endpointMark13At72 totalAt74 (by decide)
  have totalAt70 : markedEndpointPart 13 70 172 = 6492244102543 :=
    certifiedMarkedConcat 13 70 2 170
      183923303765 6308320798778 6492244102543
      endpointMark13At70 totalAt72 (by decide)
  have totalAt68 : markedEndpointPart 13 68 174 = 6683335950924 :=
    certifiedMarkedConcat 13 68 2 172
      191091848381 6492244102543 6683335950924
      endpointMark13At68 totalAt70 (by decide)
  have totalAt66 : markedEndpointPart 13 66 176 = 6882026899255 :=
    certifiedMarkedConcat 13 66 2 174
      198690948331 6683335950924 6882026899255
      endpointMark13At66 totalAt68 (by decide)
  have totalAt64 : markedEndpointPart 13 64 178 = 7088786968799 :=
    certifiedMarkedConcat 13 64 2 176
      206760069544 6882026899255 7088786968799
      endpointMark13At64 totalAt66 (by decide)
  have totalAt62 : markedEndpointPart 13 62 180 = 7304160372004 :=
    certifiedMarkedConcat 13 62 2 178
      215373403205 7088786968799 7304160372004
      endpointMark13At62 totalAt64 (by decide)
  have totalAt60 : markedEndpointPart 13 60 182 = 7528682714947 :=
    certifiedMarkedConcat 13 60 2 180
      224522342943 7304160372004 7528682714947
      endpointMark13At60 totalAt62 (by decide)
  have totalAt56 : markedEndpointPart 13 56 186 = 8007730892163 :=
    certifiedMarkedConcat 13 56 4 182
      479048177216 7528682714947 8007730892163
      endpointMark13At56 totalAt60 (by decide)
  have totalAt52 : markedEndpointPart 13 52 190 = 8429797025947 :=
    certifiedMarkedConcat 13 52 4 186
      422066133784 8007730892163 8429797025947
      endpointMark13At52 totalAt56 (by decide)
  exact (markedEndpoint_whole 13).symm.trans totalAt52

private theorem endpointPairTotal13 : analyticPairWord 1 ⟨6, by decide⟩=278367585647 := by
  have totalAt684 : pairEndpointPart 1 ⟨6, by decide⟩ 684 16 = 1977786623 :=
    endpointPair13At684
  have totalAt666 : pairEndpointPart 1 ⟨6, by decide⟩ 666 34 = 5579203103 :=
    (pairEndpoint_split 1 ⟨6, by decide⟩ 666 18 16).trans
      ((congrArg₂ (fun x y : ℤ => x+y) endpointPair13At666 totalAt684).trans (by decide))
  have totalAt648 : pairEndpointPart 1 ⟨6, by decide⟩ 648 52 = 10761677718 :=
    (pairEndpoint_split 1 ⟨6, by decide⟩ 648 18 34).trans
      ((congrArg₂ (fun x y : ℤ => x+y) endpointPair13At648 totalAt666).trans (by decide))
  have totalAt630 : pairEndpointPart 1 ⟨6, by decide⟩ 630 70 = 13468513088 :=
    (pairEndpoint_split 1 ⟨6, by decide⟩ 630 18 52).trans
      ((congrArg₂ (fun x y : ℤ => x+y) endpointPair13At630 totalAt648).trans (by decide))
  have totalAt612 : pairEndpointPart 1 ⟨6, by decide⟩ 612 88 = 19513962972 :=
    (pairEndpoint_split 1 ⟨6, by decide⟩ 612 18 70).trans
      ((congrArg₂ (fun x y : ℤ => x+y) endpointPair13At612 totalAt630).trans (by decide))
  have totalAt594 : pairEndpointPart 1 ⟨6, by decide⟩ 594 106 = 22924575207 :=
    (pairEndpoint_split 1 ⟨6, by decide⟩ 594 18 88).trans
      ((congrArg₂ (fun x y : ℤ => x+y) endpointPair13At594 totalAt612).trans (by decide))
  have totalAt576 : pairEndpointPart 1 ⟨6, by decide⟩ 576 124 = 29637078440 :=
    (pairEndpoint_split 1 ⟨6, by decide⟩ 576 18 106).trans
      ((congrArg₂ (fun x y : ℤ => x+y) endpointPair13At576 totalAt594).trans (by decide))
  have totalAt558 : pairEndpointPart 1 ⟨6, by decide⟩ 558 142 = 33274459927 :=
    (pairEndpoint_split 1 ⟨6, by decide⟩ 558 18 124).trans
      ((congrArg₂ (fun x y : ℤ => x+y) endpointPair13At558 totalAt576).trans (by decide))
  have totalAt540 : pairEndpointPart 1 ⟨6, by decide⟩ 540 160 = 41936694215 :=
    (pairEndpoint_split 1 ⟨6, by decide⟩ 540 18 142).trans
      ((congrArg₂ (fun x y : ℤ => x+y) endpointPair13At540 totalAt558).trans (by decide))
  have totalAt522 : pairEndpointPart 1 ⟨6, by decide⟩ 522 178 = 44825157052 :=
    (pairEndpoint_split 1 ⟨6, by decide⟩ 522 18 160).trans
      ((congrArg₂ (fun x y : ℤ => x+y) endpointPair13At522 totalAt540).trans (by decide))
  have totalAt504 : pairEndpointPart 1 ⟨6, by decide⟩ 504 196 = 53313225099 :=
    (pairEndpoint_split 1 ⟨6, by decide⟩ 504 18 178).trans
      ((congrArg₂ (fun x y : ℤ => x+y) endpointPair13At504 totalAt522).trans (by decide))
  have totalAt486 : pairEndpointPart 1 ⟨6, by decide⟩ 486 214 = 58124709135 :=
    (pairEndpoint_split 1 ⟨6, by decide⟩ 486 18 196).trans
      ((congrArg₂ (fun x y : ℤ => x+y) endpointPair13At486 totalAt504).trans (by decide))
  have totalAt468 : pairEndpointPart 1 ⟨6, by decide⟩ 468 232 = 64486946074 :=
    (pairEndpoint_split 1 ⟨6, by decide⟩ 468 18 214).trans
      ((congrArg₂ (fun x y : ℤ => x+y) endpointPair13At468 totalAt486).trans (by decide))
  have totalAt450 : pairEndpointPart 1 ⟨6, by decide⟩ 450 250 = 74651047092 :=
    (pairEndpoint_split 1 ⟨6, by decide⟩ 450 18 232).trans
      ((congrArg₂ (fun x y : ℤ => x+y) endpointPair13At450 totalAt468).trans (by decide))
  have totalAt432 : pairEndpointPart 1 ⟨6, by decide⟩ 432 268 = 78145629491 :=
    (pairEndpoint_split 1 ⟨6, by decide⟩ 432 18 250).trans
      ((congrArg₂ (fun x y : ℤ => x+y) endpointPair13At432 totalAt450).trans (by decide))
  have totalAt414 : pairEndpointPart 1 ⟨6, by decide⟩ 414 286 = 87366760534 :=
    (pairEndpoint_split 1 ⟨6, by decide⟩ 414 18 268).trans
      ((congrArg₂ (fun x y : ℤ => x+y) endpointPair13At414 totalAt432).trans (by decide))
  have totalAt396 : pairEndpointPart 1 ⟨6, by decide⟩ 396 304 = 95886370041 :=
    (pairEndpoint_split 1 ⟨6, by decide⟩ 396 18 286).trans
      ((congrArg₂ (fun x y : ℤ => x+y) endpointPair13At396 totalAt414).trans (by decide))
  have totalAt378 : pairEndpointPart 1 ⟨6, by decide⟩ 378 322 = 100787468617 :=
    (pairEndpoint_split 1 ⟨6, by decide⟩ 378 18 304).trans
      ((congrArg₂ (fun x y : ℤ => x+y) endpointPair13At378 totalAt396).trans (by decide))
  have totalAt360 : pairEndpointPart 1 ⟨6, by decide⟩ 360 340 = 111725668633 :=
    (pairEndpoint_split 1 ⟨6, by decide⟩ 360 18 322).trans
      ((congrArg₂ (fun x y : ℤ => x+y) endpointPair13At360 totalAt378).trans (by decide))
  have totalAt342 : pairEndpointPart 1 ⟨6, by decide⟩ 342 358 = 120332426826 :=
    (pairEndpoint_split 1 ⟨6, by decide⟩ 342 18 340).trans
      ((congrArg₂ (fun x y : ℤ => x+y) endpointPair13At342 totalAt360).trans (by decide))
  have totalAt324 : pairEndpointPart 1 ⟨6, by decide⟩ 324 376 = 125356688297 :=
    (pairEndpoint_split 1 ⟨6, by decide⟩ 324 18 358).trans
      ((congrArg₂ (fun x y : ℤ => x+y) endpointPair13At324 totalAt342).trans (by decide))
  have totalAt306 : pairEndpointPart 1 ⟨6, by decide⟩ 306 394 = 136500872904 :=
    (pairEndpoint_split 1 ⟨6, by decide⟩ 306 18 376).trans
      ((congrArg₂ (fun x y : ℤ => x+y) endpointPair13At306 totalAt324).trans (by decide))
  have totalAt288 : pairEndpointPart 1 ⟨6, by decide⟩ 288 412 = 146294116059 :=
    (pairEndpoint_split 1 ⟨6, by decide⟩ 288 18 394).trans
      ((congrArg₂ (fun x y : ℤ => x+y) endpointPair13At288 totalAt306).trans (by decide))
  have totalAt270 : pairEndpointPart 1 ⟨6, by decide⟩ 270 430 = 151289273070 :=
    (pairEndpoint_split 1 ⟨6, by decide⟩ 270 18 412).trans
      ((congrArg₂ (fun x y : ℤ => x+y) endpointPair13At270 totalAt288).trans (by decide))
  have totalAt252 : pairEndpointPart 1 ⟨6, by decide⟩ 252 448 = 162276982527 :=
    (pairEndpoint_split 1 ⟨6, by decide⟩ 252 18 430).trans
      ((congrArg₂ (fun x y : ℤ => x+y) endpointPair13At252 totalAt270).trans (by decide))
  have totalAt234 : pairEndpointPart 1 ⟨6, by decide⟩ 234 466 = 173931742884 :=
    (pairEndpoint_split 1 ⟨6, by decide⟩ 234 18 448).trans
      ((congrArg₂ (fun x y : ℤ => x+y) endpointPair13At234 totalAt252).trans (by decide))
  have totalAt216 : pairEndpointPart 1 ⟨6, by decide⟩ 216 484 = 178181912915 :=
    (pairEndpoint_split 1 ⟨6, by decide⟩ 216 18 466).trans
      ((congrArg₂ (fun x y : ℤ => x+y) endpointPair13At216 totalAt234).trans (by decide))
  have totalAt198 : pairEndpointPart 1 ⟨6, by decide⟩ 198 502 = 188268852372 :=
    (pairEndpoint_split 1 ⟨6, by decide⟩ 198 18 484).trans
      ((congrArg₂ (fun x y : ℤ => x+y) endpointPair13At198 totalAt216).trans (by decide))
  have totalAt180 : pairEndpointPart 1 ⟨6, by decide⟩ 180 520 = 203423058614 :=
    (pairEndpoint_split 1 ⟨6, by decide⟩ 180 18 502).trans
      ((congrArg₂ (fun x y : ℤ => x+y) endpointPair13At180 totalAt198).trans (by decide))
  have totalAt162 : pairEndpointPart 1 ⟨6, by decide⟩ 162 538 = 206776653747 :=
    (pairEndpoint_split 1 ⟨6, by decide⟩ 162 18 520).trans
      ((congrArg₂ (fun x y : ℤ => x+y) endpointPair13At162 totalAt180).trans (by decide))
  have totalAt144 : pairEndpointPart 1 ⟨6, by decide⟩ 144 556 = 215729167075 :=
    (pairEndpoint_split 1 ⟨6, by decide⟩ 144 18 538).trans
      ((congrArg₂ (fun x y : ℤ => x+y) endpointPair13At144 totalAt162).trans (by decide))
  have totalAt126 : pairEndpointPart 1 ⟨6, by decide⟩ 126 574 = 231748896229 :=
    (pairEndpoint_split 1 ⟨6, by decide⟩ 126 18 556).trans
      ((congrArg₂ (fun x y : ℤ => x+y) endpointPair13At126 totalAt144).trans (by decide))
  have totalAt108 : pairEndpointPart 1 ⟨6, by decide⟩ 108 592 = 237046942917 :=
    (pairEndpoint_split 1 ⟨6, by decide⟩ 108 18 574).trans
      ((congrArg₂ (fun x y : ℤ => x+y) endpointPair13At108 totalAt126).trans (by decide))
  have totalAt90 : pairEndpointPart 1 ⟨6, by decide⟩ 90 610 = 244203974019 :=
    (pairEndpoint_split 1 ⟨6, by decide⟩ 90 18 592).trans
      ((congrArg₂ (fun x y : ℤ => x+y) endpointPair13At90 totalAt108).trans (by decide))
  have totalAt72 : pairEndpointPart 1 ⟨6, by decide⟩ 72 628 = 257959008817 :=
    (pairEndpoint_split 1 ⟨6, by decide⟩ 72 18 610).trans
      ((congrArg₂ (fun x y : ℤ => x+y) endpointPair13At72 totalAt90).trans (by decide))
  have totalAt54 : pairEndpointPart 1 ⟨6, by decide⟩ 54 646 = 269225124271 :=
    (pairEndpoint_split 1 ⟨6, by decide⟩ 54 18 628).trans
      ((congrArg₂ (fun x y : ℤ => x+y) endpointPair13At54 totalAt72).trans (by decide))
  have totalAt36 : pairEndpointPart 1 ⟨6, by decide⟩ 36 664 = 270576338611 :=
    (pairEndpoint_split 1 ⟨6, by decide⟩ 36 18 646).trans
      ((congrArg₂ (fun x y : ℤ => x+y) endpointPair13At36 totalAt54).trans (by decide))
  have totalAt18 : pairEndpointPart 1 ⟨6, by decide⟩ 18 682 = 273476068609 :=
    (pairEndpoint_split 1 ⟨6, by decide⟩ 18 18 664).trans
      ((congrArg₂ (fun x y : ℤ => x+y) endpointPair13At18 totalAt36).trans (by decide))
  have totalAt0 : pairEndpointPart 1 ⟨6, by decide⟩ 0 700 = 278367585647 :=
    (pairEndpoint_split 1 ⟨6, by decide⟩ 0 18 682).trans
      ((congrArg₂ (fun x y : ℤ => x+y) endpointPair13At0 totalAt18).trans (by decide))
  exact (pairEndpoint_whole 1 ⟨6, by decide⟩).symm.trans totalAt0

private theorem checkedCost13 : signedEndpointCost 1 ⟨6, by decide⟩=8697575212800100 := by
  change (1067:ℤ)*((analyticMarkedFor packedPower 13:ℤ)-analyticPairWord 1 ⟨6, by decide⟩)=8697575212800100
  exact (congrArg₂ (fun mark : ℕ => fun refund : ℤ => (1067:ℤ)*((mark:ℤ)-refund))
    endpointMarkTotal13 endpointPairTotal13).trans (by decide)

theorem verified {n : ℕ} (lo : 2^2168 ≤ (n^2+2*n)^4) (hi : (n^2+2*n)^4 < 2^2183) : HoldsAt n :=
  of_four_signed_costs checkedCost0.le checkedCost14.le checkedCost1.le checkedCost13.le lo hi

def intervalStop : ℕ := 13917462724835416107011575945638446661671005797865160995712126129558915109275133553

set_option exponentiation.threshold 10000000 in
theorem holdsAt_interval {n : ℕ} (lo : 2^271 ≤ n) (hi : n < intervalStop) : HoldsAt n := by
  have monotone {x y : ℕ} (h : x ≤ y) : (x^2+2*x)^4 ≤ (y^2+2*y)^4 :=
    Nat.pow_le_pow_left (Nat.add_le_add (Nat.pow_le_pow_left h 2) (Nat.mul_le_mul_left 2 h)) 4
  have first : 2^2168 ≤ ((2^271:ℕ)^2+2*(2^271:ℕ))^4 := by decide +kernel
  have last : ((13917462724835416107011575945638446661671005797865160995712126129558915109275133552:ℕ)^2+2*13917462724835416107011575945638446661671005797865160995712126129558915109275133552)^4 < 2^2183 := by decide +kernel
  have inside : n ≤ 13917462724835416107011575945638446661671005797865160995712126129558915109275133552 := Nat.le_of_lt_succ hi
  exact verified (first.trans (monotone lo)) ((monotone inside).trans_lt last)

#print axioms verified
#print axioms holdsAt_interval

end OppermannP2.AdaptiveD9CompactBand2168Through2183
