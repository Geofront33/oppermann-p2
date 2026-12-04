import OppermannP2.Analytic.AdaptiveD9CompactBand2153Through2168.EndpointChunks.Mark52
import OppermannP2.Analytic.AdaptiveD9CompactBand2153Through2168.EndpointChunks.Mark64
import OppermannP2.Analytic.AdaptiveD9CompactBand2153Through2168.EndpointChunks.Mark72
import OppermannP2.Analytic.AdaptiveD9CompactBand2153Through2168.EndpointChunks.Mark80
import OppermannP2.Analytic.AdaptiveD9CompactBand2153Through2168.EndpointChunks.Mark88
import OppermannP2.Analytic.AdaptiveD9CompactBand2153Through2168.EndpointChunks.Mark96
import OppermannP2.Analytic.AdaptiveD9CompactBand2153Through2168.EndpointChunks.Mark104
import OppermannP2.Analytic.AdaptiveD9CompactBand2153Through2168.EndpointChunks.Mark112
import OppermannP2.Analytic.AdaptiveD9CompactBand2153Through2168.EndpointChunks.Mark120
import OppermannP2.Analytic.AdaptiveD9CompactBand2153Through2168.EndpointChunks.Mark136
import OppermannP2.Analytic.AdaptiveD9CompactBand2153Through2168.EndpointChunks.Mark152
import OppermannP2.Analytic.AdaptiveD9CompactBand2153Through2168.EndpointChunks.Mark168
import OppermannP2.Analytic.AdaptiveD9CompactBand2153Through2168.EndpointChunks.Mark176
import OppermannP2.Analytic.AdaptiveD9CompactBand2153Through2168.EndpointChunks.Mark184
import OppermannP2.Analytic.AdaptiveD9CompactBand2153Through2168.EndpointChunks.Mark192
import OppermannP2.Analytic.AdaptiveD9CompactBand2153Through2168.EndpointChunks.Mark200
import OppermannP2.Analytic.AdaptiveD9CompactBand2153Through2168.EndpointChunks.Mark208
import OppermannP2.Analytic.AdaptiveD9CompactBand2153Through2168.EndpointChunks.Mark216
import OppermannP2.Analytic.AdaptiveD9CompactBand2153Through2168.EndpointChunks.Mark224
import OppermannP2.Analytic.AdaptiveD9CompactBand2153Through2168.EndpointChunks.Mark240
import OppermannP2.Analytic.AdaptiveD9CompactBand2153Through2168.EndpointChunks.Pair0
import OppermannP2.Analytic.AdaptiveD9CompactBand2153Through2168.EndpointChunks.Pair72
import OppermannP2.Analytic.AdaptiveD9CompactBand2153Through2168.EndpointChunks.Pair144
import OppermannP2.Analytic.AdaptiveD9CompactBand2153Through2168.EndpointChunks.Pair216
import OppermannP2.Analytic.AdaptiveD9CompactBand2153Through2168.EndpointChunks.Pair288
import OppermannP2.Analytic.AdaptiveD9CompactBand2153Through2168.EndpointChunks.Pair360
import OppermannP2.Analytic.AdaptiveD9CompactBand2153Through2168.EndpointChunks.Pair432
import OppermannP2.Analytic.AdaptiveD9CompactBand2153Through2168.EndpointChunks.Pair504
import OppermannP2.Analytic.AdaptiveD9CompactBand2153Through2168.EndpointChunks.Pair576
import OppermannP2.Analytic.AdaptiveD9CompactBand2153Through2168.EndpointChunks.Pair648

/-! Generated integer endpoint certificate. -/

namespace OppermannP2.AdaptiveD9CompactBand2153Through2168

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

private theorem endpointMarkTotal0 : analyticMarkedFor packedPower 0=8422222973834 := by
  have totalAt240 : markedEndpointPart 0 240 1 = 16587140419 :=
    endpointMark0At240
  have totalAt236 : markedEndpointPart 0 236 5 = 82683994131 :=
    certifiedMarkedConcat 0 236 4 1
      66096853712 16587140419 82683994131
      endpointMark0At236 totalAt240 (by decide)
  have totalAt232 : markedEndpointPart 0 232 9 = 148545497496 :=
    certifiedMarkedConcat 0 232 4 5
      65861503365 82683994131 148545497496
      endpointMark0At232 totalAt236 (by decide)
  have totalAt228 : markedEndpointPart 0 228 13 = 214338504782 :=
    certifiedMarkedConcat 0 228 4 9
      65793007286 148545497496 214338504782
      endpointMark0At228 totalAt232 (by decide)
  have totalAt224 : markedEndpointPart 0 224 17 = 280271414269 :=
    certifiedMarkedConcat 0 224 4 13
      65932909487 214338504782 280271414269
      endpointMark0At224 totalAt228 (by decide)
  have totalAt222 : markedEndpointPart 0 222 19 = 313363956857 :=
    certifiedMarkedConcat 0 222 2 17
      33092542588 280271414269 313363956857
      endpointMark0At222 totalAt224 (by decide)
  have totalAt220 : markedEndpointPart 0 220 21 = 346555276638 :=
    certifiedMarkedConcat 0 220 2 19
      33191319781 313363956857 346555276638
      endpointMark0At220 totalAt222 (by decide)
  have totalAt218 : markedEndpointPart 0 218 23 = 379859553818 :=
    certifiedMarkedConcat 0 218 2 21
      33304277180 346555276638 379859553818
      endpointMark0At218 totalAt220 (by decide)
  have totalAt216 : markedEndpointPart 0 216 25 = 413306102794 :=
    certifiedMarkedConcat 0 216 2 23
      33446548976 379859553818 413306102794
      endpointMark0At216 totalAt218 (by decide)
  have totalAt214 : markedEndpointPart 0 214 27 = 446976252100 :=
    certifiedMarkedConcat 0 214 2 25
      33670149306 413306102794 446976252100
      endpointMark0At214 totalAt216 (by decide)
  have totalAt212 : markedEndpointPart 0 212 29 = 481081794999 :=
    certifiedMarkedConcat 0 212 2 27
      34105542899 446976252100 481081794999
      endpointMark0At212 totalAt214 (by decide)
  have totalAt210 : markedEndpointPart 0 210 31 = 515983543033 :=
    certifiedMarkedConcat 0 210 2 29
      34901748034 481081794999 515983543033
      endpointMark0At210 totalAt212 (by decide)
  have totalAt208 : markedEndpointPart 0 208 33 = 551933048061 :=
    certifiedMarkedConcat 0 208 2 31
      35949505028 515983543033 551933048061
      endpointMark0At208 totalAt210 (by decide)
  have totalAt206 : markedEndpointPart 0 206 35 = 589067886198 :=
    certifiedMarkedConcat 0 206 2 33
      37134838137 551933048061 589067886198
      endpointMark0At206 totalAt208 (by decide)
  have totalAt204 : markedEndpointPart 0 204 37 = 627419568345 :=
    certifiedMarkedConcat 0 204 2 35
      38351682147 589067886198 627419568345
      endpointMark0At204 totalAt206 (by decide)
  have totalAt202 : markedEndpointPart 0 202 39 = 666951759551 :=
    certifiedMarkedConcat 0 202 2 37
      39532191206 627419568345 666951759551
      endpointMark0At202 totalAt204 (by decide)
  have totalAt200 : markedEndpointPart 0 200 41 = 707592016029 :=
    certifiedMarkedConcat 0 200 2 39
      40640256478 666951759551 707592016029
      endpointMark0At200 totalAt202 (by decide)
  have totalAt198 : markedEndpointPart 0 198 43 = 749367339328 :=
    certifiedMarkedConcat 0 198 2 41
      41775323299 707592016029 749367339328
      endpointMark0At198 totalAt200 (by decide)
  have totalAt196 : markedEndpointPart 0 196 45 = 792206253183 :=
    certifiedMarkedConcat 0 196 2 43
      42838913855 749367339328 792206253183
      endpointMark0At196 totalAt198 (by decide)
  have totalAt194 : markedEndpointPart 0 194 47 = 836116063665 :=
    certifiedMarkedConcat 0 194 2 45
      43909810482 792206253183 836116063665
      endpointMark0At194 totalAt196 (by decide)
  have totalAt192 : markedEndpointPart 0 192 49 = 881070228264 :=
    certifiedMarkedConcat 0 192 2 47
      44954164599 836116063665 881070228264
      endpointMark0At192 totalAt194 (by decide)
  have totalAt190 : markedEndpointPart 0 190 51 = 927146970088 :=
    certifiedMarkedConcat 0 190 2 49
      46076741824 881070228264 927146970088
      endpointMark0At190 totalAt192 (by decide)
  have totalAt188 : markedEndpointPart 0 188 53 = 974355641679 :=
    certifiedMarkedConcat 0 188 2 51
      47208671591 927146970088 974355641679
      endpointMark0At188 totalAt190 (by decide)
  have totalAt186 : markedEndpointPart 0 186 55 = 1022460945779 :=
    certifiedMarkedConcat 0 186 2 53
      48105304100 974355641679 1022460945779
      endpointMark0At186 totalAt188 (by decide)
  have totalAt184 : markedEndpointPart 0 184 57 = 1071643656486 :=
    certifiedMarkedConcat 0 184 2 55
      49182710707 1022460945779 1071643656486
      endpointMark0At184 totalAt186 (by decide)
  have totalAt182 : markedEndpointPart 0 182 59 = 1121879799198 :=
    certifiedMarkedConcat 0 182 2 57
      50236142712 1071643656486 1121879799198
      endpointMark0At182 totalAt184 (by decide)
  have totalAt180 : markedEndpointPart 0 180 61 = 1173213385745 :=
    certifiedMarkedConcat 0 180 2 59
      51333586547 1121879799198 1173213385745
      endpointMark0At180 totalAt182 (by decide)
  have totalAt178 : markedEndpointPart 0 178 63 = 1225619864599 :=
    certifiedMarkedConcat 0 178 2 61
      52406478854 1173213385745 1225619864599
      endpointMark0At178 totalAt180 (by decide)
  have totalAt176 : markedEndpointPart 0 176 65 = 1279123144434 :=
    certifiedMarkedConcat 0 176 2 63
      53503279835 1225619864599 1279123144434
      endpointMark0At176 totalAt178 (by decide)
  have totalAt174 : markedEndpointPart 0 174 67 = 1333750756367 :=
    certifiedMarkedConcat 0 174 2 65
      54627611933 1279123144434 1333750756367
      endpointMark0At174 totalAt176 (by decide)
  have totalAt172 : markedEndpointPart 0 172 69 = 1389475958547 :=
    certifiedMarkedConcat 0 172 2 67
      55725202180 1333750756367 1389475958547
      endpointMark0At172 totalAt174 (by decide)
  have totalAt170 : markedEndpointPart 0 170 71 = 1446360422216 :=
    certifiedMarkedConcat 0 170 2 69
      56884463669 1389475958547 1446360422216
      endpointMark0At170 totalAt172 (by decide)
  have totalAt168 : markedEndpointPart 0 168 73 = 1504366828400 :=
    certifiedMarkedConcat 0 168 2 71
      58006406184 1446360422216 1504366828400
      endpointMark0At168 totalAt170 (by decide)
  have totalAt164 : markedEndpointPart 0 164 77 = 1623911279665 :=
    certifiedMarkedConcat 0 164 4 73
      119544451265 1504366828400 1623911279665
      endpointMark0At164 totalAt168 (by decide)
  have totalAt160 : markedEndpointPart 0 160 81 = 1748233223052 :=
    certifiedMarkedConcat 0 160 4 77
      124321943387 1623911279665 1748233223052
      endpointMark0At160 totalAt164 (by decide)
  have totalAt156 : markedEndpointPart 0 156 85 = 1877455374787 :=
    certifiedMarkedConcat 0 156 4 81
      129222151735 1748233223052 1877455374787
      endpointMark0At156 totalAt160 (by decide)
  have totalAt152 : markedEndpointPart 0 152 89 = 2011763647910 :=
    certifiedMarkedConcat 0 152 4 85
      134308273123 1877455374787 2011763647910
      endpointMark0At152 totalAt156 (by decide)
  have totalAt148 : markedEndpointPart 0 148 93 = 2151357409875 :=
    certifiedMarkedConcat 0 148 4 89
      139593761965 2011763647910 2151357409875
      endpointMark0At148 totalAt152 (by decide)
  have totalAt144 : markedEndpointPart 0 144 97 = 2296444094771 :=
    certifiedMarkedConcat 0 144 4 93
      145086684896 2151357409875 2296444094771
      endpointMark0At144 totalAt148 (by decide)
  have totalAt140 : markedEndpointPart 0 140 101 = 2446862327901 :=
    certifiedMarkedConcat 0 140 4 97
      150418233130 2296444094771 2446862327901
      endpointMark0At140 totalAt144 (by decide)
  have totalAt136 : markedEndpointPart 0 136 105 = 2601705293740 :=
    certifiedMarkedConcat 0 136 4 101
      154842965839 2446862327901 2601705293740
      endpointMark0At136 totalAt140 (by decide)
  have totalAt132 : markedEndpointPart 0 132 109 = 2760890676480 :=
    certifiedMarkedConcat 0 132 4 105
      159185382740 2601705293740 2760890676480
      endpointMark0At132 totalAt136 (by decide)
  have totalAt128 : markedEndpointPart 0 128 113 = 2924677473908 :=
    certifiedMarkedConcat 0 128 4 109
      163786797428 2760890676480 2924677473908
      endpointMark0At128 totalAt132 (by decide)
  have totalAt124 : markedEndpointPart 0 124 117 = 3093744246968 :=
    certifiedMarkedConcat 0 124 4 113
      169066773060 2924677473908 3093744246968
      endpointMark0At124 totalAt128 (by decide)
  have totalAt120 : markedEndpointPart 0 120 121 = 3269065931828 :=
    certifiedMarkedConcat 0 120 4 117
      175321684860 3093744246968 3269065931828
      endpointMark0At120 totalAt124 (by decide)
  have totalAt118 : markedEndpointPart 0 118 123 = 3359379659275 :=
    certifiedMarkedConcat 0 118 2 121
      90313727447 3269065931828 3359379659275
      endpointMark0At118 totalAt120 (by decide)
  have totalAt116 : markedEndpointPart 0 116 125 = 3451624572214 :=
    certifiedMarkedConcat 0 116 2 123
      92244912939 3359379659275 3451624572214
      endpointMark0At116 totalAt118 (by decide)
  have totalAt114 : markedEndpointPart 0 114 127 = 3545924050400 :=
    certifiedMarkedConcat 0 114 2 125
      94299478186 3451624572214 3545924050400
      endpointMark0At114 totalAt116 (by decide)
  have totalAt112 : markedEndpointPart 0 112 129 = 3642420269215 :=
    certifiedMarkedConcat 0 112 2 127
      96496218815 3545924050400 3642420269215
      endpointMark0At112 totalAt114 (by decide)
  have totalAt110 : markedEndpointPart 0 110 131 = 3741219693875 :=
    certifiedMarkedConcat 0 110 2 129
      98799424660 3642420269215 3741219693875
      endpointMark0At110 totalAt112 (by decide)
  have totalAt108 : markedEndpointPart 0 108 133 = 3842477303186 :=
    certifiedMarkedConcat 0 108 2 131
      101257609311 3741219693875 3842477303186
      endpointMark0At108 totalAt110 (by decide)
  have totalAt106 : markedEndpointPart 0 106 135 = 3946313076501 :=
    certifiedMarkedConcat 0 106 2 133
      103835773315 3842477303186 3946313076501
      endpointMark0At106 totalAt108 (by decide)
  have totalAt104 : markedEndpointPart 0 104 137 = 4052878763068 :=
    certifiedMarkedConcat 0 104 2 135
      106565686567 3946313076501 4052878763068
      endpointMark0At104 totalAt106 (by decide)
  have totalAt102 : markedEndpointPart 0 102 139 = 4162319144154 :=
    certifiedMarkedConcat 0 102 2 137
      109440381086 4052878763068 4162319144154
      endpointMark0At102 totalAt104 (by decide)
  have totalAt100 : markedEndpointPart 0 100 141 = 4274781302307 :=
    certifiedMarkedConcat 0 100 2 139
      112462158153 4162319144154 4274781302307
      endpointMark0At100 totalAt102 (by decide)
  have totalAt98 : markedEndpointPart 0 98 143 = 4390436733664 :=
    certifiedMarkedConcat 0 98 2 141
      115655431357 4274781302307 4390436733664
      endpointMark0At98 totalAt100 (by decide)
  have totalAt96 : markedEndpointPart 0 96 145 = 4509432356192 :=
    certifiedMarkedConcat 0 96 2 143
      118995622528 4390436733664 4509432356192
      endpointMark0At96 totalAt98 (by decide)
  have totalAt94 : markedEndpointPart 0 94 147 = 4631957523960 :=
    certifiedMarkedConcat 0 94 2 145
      122525167768 4509432356192 4631957523960
      endpointMark0At94 totalAt96 (by decide)
  have totalAt92 : markedEndpointPart 0 92 149 = 4758183376343 :=
    certifiedMarkedConcat 0 92 2 147
      126225852383 4631957523960 4758183376343
      endpointMark0At92 totalAt94 (by decide)
  have totalAt90 : markedEndpointPart 0 90 151 = 4888307383616 :=
    certifiedMarkedConcat 0 90 2 149
      130124007273 4758183376343 4888307383616
      endpointMark0At90 totalAt92 (by decide)
  have totalAt88 : markedEndpointPart 0 88 153 = 5022534271895 :=
    certifiedMarkedConcat 0 88 2 151
      134226888279 4888307383616 5022534271895
      endpointMark0At88 totalAt90 (by decide)
  have totalAt86 : markedEndpointPart 0 86 155 = 5161072849465 :=
    certifiedMarkedConcat 0 86 2 153
      138538577570 5022534271895 5161072849465
      endpointMark0At86 totalAt88 (by decide)
  have totalAt84 : markedEndpointPart 0 84 157 = 5304160036469 :=
    certifiedMarkedConcat 0 84 2 155
      143087187004 5161072849465 5304160036469
      endpointMark0At84 totalAt86 (by decide)
  have totalAt82 : markedEndpointPart 0 82 159 = 5452035672807 :=
    certifiedMarkedConcat 0 82 2 157
      147875636338 5304160036469 5452035672807
      endpointMark0At82 totalAt84 (by decide)
  have totalAt80 : markedEndpointPart 0 80 161 = 5604976986966 :=
    certifiedMarkedConcat 0 80 2 159
      152941314159 5452035672807 5604976986966
      endpointMark0At80 totalAt82 (by decide)
  have totalAt78 : markedEndpointPart 0 78 163 = 5763287691545 :=
    certifiedMarkedConcat 0 78 2 161
      158310704579 5604976986966 5763287691545
      endpointMark0At78 totalAt80 (by decide)
  have totalAt76 : markedEndpointPart 0 76 165 = 5927302020324 :=
    certifiedMarkedConcat 0 76 2 163
      164014328779 5763287691545 5927302020324
      endpointMark0At76 totalAt78 (by decide)
  have totalAt74 : markedEndpointPart 0 74 167 = 6097368767959 :=
    certifiedMarkedConcat 0 74 2 165
      170066747635 5927302020324 6097368767959
      endpointMark0At74 totalAt76 (by decide)
  have totalAt72 : markedEndpointPart 0 72 169 = 6273834219792 :=
    certifiedMarkedConcat 0 72 2 167
      176465451833 6097368767959 6273834219792
      endpointMark0At72 totalAt74 (by decide)
  have totalAt70 : markedEndpointPart 0 70 171 = 6457069285656 :=
    certifiedMarkedConcat 0 70 2 169
      183235065864 6273834219792 6457069285656
      endpointMark0At70 totalAt72 (by decide)
  have totalAt68 : markedEndpointPart 0 68 173 = 6647471855123 :=
    certifiedMarkedConcat 0 68 2 171
      190402569467 6457069285656 6647471855123
      endpointMark0At68 totalAt70 (by decide)
  have totalAt66 : markedEndpointPart 0 66 175 = 6845473303062 :=
    certifiedMarkedConcat 0 66 2 173
      198001447939 6647471855123 6845473303062
      endpointMark0At66 totalAt68 (by decide)
  have totalAt64 : markedEndpointPart 0 64 177 = 7051543995554 :=
    certifiedMarkedConcat 0 64 2 175
      206070692492 6845473303062 7051543995554
      endpointMark0At64 totalAt66 (by decide)
  have totalAt62 : markedEndpointPart 0 62 179 = 7266198784849 :=
    certifiedMarkedConcat 0 62 2 177
      214654789295 7051543995554 7266198784849
      endpointMark0At62 totalAt64 (by decide)
  have totalAt60 : markedEndpointPart 0 60 181 = 7490003053492 :=
    certifiedMarkedConcat 0 60 2 179
      223804268643 7266198784849 7490003053492
      endpointMark0At60 totalAt62 (by decide)
  have totalAt56 : markedEndpointPart 0 56 185 = 7967617010163 :=
    certifiedMarkedConcat 0 56 4 181
      477613956671 7490003053492 7967617010163
      endpointMark0At56 totalAt60 (by decide)
  have totalAt52 : markedEndpointPart 0 52 189 = 8422222973834 :=
    certifiedMarkedConcat 0 52 4 185
      454605963671 7967617010163 8422222973834
      endpointMark0At52 totalAt56 (by decide)
  exact (markedEndpoint_whole 0).symm.trans totalAt52

private theorem endpointPairTotal0 : analyticPairWord 0 ⟨0, by decide⟩=276565759029 := by
  have totalAt684 : pairEndpointPart 0 ⟨0, by decide⟩ 684 1 = 5425664 :=
    endpointPair0At684
  have totalAt666 : pairEndpointPart 0 ⟨0, by decide⟩ 666 19 = 2622858515 :=
    (pairEndpoint_split 0 ⟨0, by decide⟩ 666 18 1).trans
      ((congrArg₂ (fun x y : ℤ => x+y) endpointPair0At666 totalAt684).trans (by decide))
  have totalAt648 : pairEndpointPart 0 ⟨0, by decide⟩ 648 37 = 5419789589 :=
    (pairEndpoint_split 0 ⟨0, by decide⟩ 648 18 19).trans
      ((congrArg₂ (fun x y : ℤ => x+y) endpointPair0At648 totalAt666).trans (by decide))
  have totalAt630 : pairEndpointPart 0 ⟨0, by decide⟩ 630 55 = 9508038366 :=
    (pairEndpoint_split 0 ⟨0, by decide⟩ 630 18 37).trans
      ((congrArg₂ (fun x y : ℤ => x+y) endpointPair0At630 totalAt648).trans (by decide))
  have totalAt612 : pairEndpointPart 0 ⟨0, by decide⟩ 612 73 = 13576177218 :=
    (pairEndpoint_split 0 ⟨0, by decide⟩ 612 18 55).trans
      ((congrArg₂ (fun x y : ℤ => x+y) endpointPair0At612 totalAt630).trans (by decide))
  have totalAt594 : pairEndpointPart 0 ⟨0, by decide⟩ 594 91 = 17167148852 :=
    (pairEndpoint_split 0 ⟨0, by decide⟩ 594 18 73).trans
      ((congrArg₂ (fun x y : ℤ => x+y) endpointPair0At594 totalAt612).trans (by decide))
  have totalAt576 : pairEndpointPart 0 ⟨0, by decide⟩ 576 109 = 22951385691 :=
    (pairEndpoint_split 0 ⟨0, by decide⟩ 576 18 91).trans
      ((congrArg₂ (fun x y : ℤ => x+y) endpointPair0At576 totalAt594).trans (by decide))
  have totalAt558 : pairEndpointPart 0 ⟨0, by decide⟩ 558 127 = 26514725240 :=
    (pairEndpoint_split 0 ⟨0, by decide⟩ 558 18 109).trans
      ((congrArg₂ (fun x y : ℤ => x+y) endpointPair0At558 totalAt576).trans (by decide))
  have totalAt540 : pairEndpointPart 0 ⟨0, by decide⟩ 540 145 = 33131385789 :=
    (pairEndpoint_split 0 ⟨0, by decide⟩ 540 18 127).trans
      ((congrArg₂ (fun x y : ℤ => x+y) endpointPair0At540 totalAt558).trans (by decide))
  have totalAt522 : pairEndpointPart 0 ⟨0, by decide⟩ 522 163 = 37249312145 :=
    (pairEndpoint_split 0 ⟨0, by decide⟩ 522 18 145).trans
      ((congrArg₂ (fun x y : ℤ => x+y) endpointPair0At522 totalAt540).trans (by decide))
  have totalAt504 : pairEndpointPart 0 ⟨0, by decide⟩ 504 181 = 43363735405 :=
    (pairEndpoint_split 0 ⟨0, by decide⟩ 504 18 163).trans
      ((congrArg₂ (fun x y : ℤ => x+y) endpointPair0At504 totalAt522).trans (by decide))
  have totalAt486 : pairEndpointPart 0 ⟨0, by decide⟩ 486 199 = 50033322629 :=
    (pairEndpoint_split 0 ⟨0, by decide⟩ 486 18 181).trans
      ((congrArg₂ (fun x y : ℤ => x+y) endpointPair0At486 totalAt504).trans (by decide))
  have totalAt468 : pairEndpointPart 0 ⟨0, by decide⟩ 468 217 = 54753649317 :=
    (pairEndpoint_split 0 ⟨0, by decide⟩ 468 18 199).trans
      ((congrArg₂ (fun x y : ℤ => x+y) endpointPair0At468 totalAt486).trans (by decide))
  have totalAt450 : pairEndpointPart 0 ⟨0, by decide⟩ 450 235 = 65740029028 :=
    (pairEndpoint_split 0 ⟨0, by decide⟩ 450 18 217).trans
      ((congrArg₂ (fun x y : ℤ => x+y) endpointPair0At450 totalAt468).trans (by decide))
  have totalAt432 : pairEndpointPart 0 ⟨0, by decide⟩ 432 253 = 68023143077 :=
    (pairEndpoint_split 0 ⟨0, by decide⟩ 432 18 235).trans
      ((congrArg₂ (fun x y : ℤ => x+y) endpointPair0At432 totalAt450).trans (by decide))
  have totalAt414 : pairEndpointPart 0 ⟨0, by decide⟩ 414 271 = 75859602509 :=
    (pairEndpoint_split 0 ⟨0, by decide⟩ 414 18 253).trans
      ((congrArg₂ (fun x y : ℤ => x+y) endpointPair0At414 totalAt432).trans (by decide))
  have totalAt396 : pairEndpointPart 0 ⟨0, by decide⟩ 396 289 = 85189667656 :=
    (pairEndpoint_split 0 ⟨0, by decide⟩ 396 18 271).trans
      ((congrArg₂ (fun x y : ℤ => x+y) endpointPair0At396 totalAt414).trans (by decide))
  have totalAt378 : pairEndpointPart 0 ⟨0, by decide⟩ 378 307 = 89373219395 :=
    (pairEndpoint_split 0 ⟨0, by decide⟩ 378 18 289).trans
      ((congrArg₂ (fun x y : ℤ => x+y) endpointPair0At378 totalAt396).trans (by decide))
  have totalAt360 : pairEndpointPart 0 ⟨0, by decide⟩ 360 325 = 99633444313 :=
    (pairEndpoint_split 0 ⟨0, by decide⟩ 360 18 307).trans
      ((congrArg₂ (fun x y : ℤ => x+y) endpointPair0At360 totalAt378).trans (by decide))
  have totalAt342 : pairEndpointPart 0 ⟨0, by decide⟩ 342 343 = 108018153380 :=
    (pairEndpoint_split 0 ⟨0, by decide⟩ 342 18 325).trans
      ((congrArg₂ (fun x y : ℤ => x+y) endpointPair0At342 totalAt360).trans (by decide))
  have totalAt324 : pairEndpointPart 0 ⟨0, by decide⟩ 324 361 = 112984873723 :=
    (pairEndpoint_split 0 ⟨0, by decide⟩ 324 18 343).trans
      ((congrArg₂ (fun x y : ℤ => x+y) endpointPair0At324 totalAt342).trans (by decide))
  have totalAt306 : pairEndpointPart 0 ⟨0, by decide⟩ 306 379 = 124254809107 :=
    (pairEndpoint_split 0 ⟨0, by decide⟩ 306 18 361).trans
      ((congrArg₂ (fun x y : ℤ => x+y) endpointPair0At306 totalAt324).trans (by decide))
  have totalAt288 : pairEndpointPart 0 ⟨0, by decide⟩ 288 397 = 134235616213 :=
    (pairEndpoint_split 0 ⟨0, by decide⟩ 288 18 379).trans
      ((congrArg₂ (fun x y : ℤ => x+y) endpointPair0At288 totalAt306).trans (by decide))
  have totalAt270 : pairEndpointPart 0 ⟨0, by decide⟩ 270 415 = 139108572907 :=
    (pairEndpoint_split 0 ⟨0, by decide⟩ 270 18 397).trans
      ((congrArg₂ (fun x y : ℤ => x+y) endpointPair0At270 totalAt288).trans (by decide))
  have totalAt252 : pairEndpointPart 0 ⟨0, by decide⟩ 252 433 = 150191769978 :=
    (pairEndpoint_split 0 ⟨0, by decide⟩ 252 18 415).trans
      ((congrArg₂ (fun x y : ℤ => x+y) endpointPair0At252 totalAt270).trans (by decide))
  have totalAt234 : pairEndpointPart 0 ⟨0, by decide⟩ 234 451 = 162085441830 :=
    (pairEndpoint_split 0 ⟨0, by decide⟩ 234 18 433).trans
      ((congrArg₂ (fun x y : ℤ => x+y) endpointPair0At234 totalAt252).trans (by decide))
  have totalAt216 : pairEndpointPart 0 ⟨0, by decide⟩ 216 469 = 166246682101 :=
    (pairEndpoint_split 0 ⟨0, by decide⟩ 216 18 451).trans
      ((congrArg₂ (fun x y : ℤ => x+y) endpointPair0At216 totalAt234).trans (by decide))
  have totalAt198 : pairEndpointPart 0 ⟨0, by decide⟩ 198 487 = 176405547917 :=
    (pairEndpoint_split 0 ⟨0, by decide⟩ 198 18 469).trans
      ((congrArg₂ (fun x y : ℤ => x+y) endpointPair0At198 totalAt216).trans (by decide))
  have totalAt180 : pairEndpointPart 0 ⟨0, by decide⟩ 180 505 = 191903335401 :=
    (pairEndpoint_split 0 ⟨0, by decide⟩ 180 18 487).trans
      ((congrArg₂ (fun x y : ℤ => x+y) endpointPair0At180 totalAt198).trans (by decide))
  have totalAt162 : pairEndpointPart 0 ⟨0, by decide⟩ 162 523 = 195094789771 :=
    (pairEndpoint_split 0 ⟨0, by decide⟩ 162 18 505).trans
      ((congrArg₂ (fun x y : ℤ => x+y) endpointPair0At162 totalAt180).trans (by decide))
  have totalAt144 : pairEndpointPart 0 ⟨0, by decide⟩ 144 541 = 204037552799 :=
    (pairEndpoint_split 0 ⟨0, by decide⟩ 144 18 523).trans
      ((congrArg₂ (fun x y : ℤ => x+y) endpointPair0At144 totalAt162).trans (by decide))
  have totalAt126 : pairEndpointPart 0 ⟨0, by decide⟩ 126 559 = 220389847566 :=
    (pairEndpoint_split 0 ⟨0, by decide⟩ 126 18 541).trans
      ((congrArg₂ (fun x y : ℤ => x+y) endpointPair0At126 totalAt144).trans (by decide))
  have totalAt108 : pairEndpointPart 0 ⟨0, by decide⟩ 108 577 = 225638285974 :=
    (pairEndpoint_split 0 ⟨0, by decide⟩ 108 18 559).trans
      ((congrArg₂ (fun x y : ℤ => x+y) endpointPair0At108 totalAt126).trans (by decide))
  have totalAt90 : pairEndpointPart 0 ⟨0, by decide⟩ 90 595 = 232772340254 :=
    (pairEndpoint_split 0 ⟨0, by decide⟩ 90 18 577).trans
      ((congrArg₂ (fun x y : ℤ => x+y) endpointPair0At90 totalAt108).trans (by decide))
  have totalAt72 : pairEndpointPart 0 ⟨0, by decide⟩ 72 613 = 246703923828 :=
    (pairEndpoint_split 0 ⟨0, by decide⟩ 72 18 595).trans
      ((congrArg₂ (fun x y : ℤ => x+y) endpointPair0At72 totalAt90).trans (by decide))
  have totalAt54 : pairEndpointPart 0 ⟨0, by decide⟩ 54 631 = 258380372358 :=
    (pairEndpoint_split 0 ⟨0, by decide⟩ 54 18 613).trans
      ((congrArg₂ (fun x y : ℤ => x+y) endpointPair0At54 totalAt72).trans (by decide))
  have totalAt36 : pairEndpointPart 0 ⟨0, by decide⟩ 36 649 = 260979697071 :=
    (pairEndpoint_split 0 ⟨0, by decide⟩ 36 18 631).trans
      ((congrArg₂ (fun x y : ℤ => x+y) endpointPair0At36 totalAt54).trans (by decide))
  have totalAt18 : pairEndpointPart 0 ⟨0, by decide⟩ 18 667 = 266720031221 :=
    (pairEndpoint_split 0 ⟨0, by decide⟩ 18 18 649).trans
      ((congrArg₂ (fun x y : ℤ => x+y) endpointPair0At18 totalAt36).trans (by decide))
  have totalAt0 : pairEndpointPart 0 ⟨0, by decide⟩ 0 685 = 276565759029 :=
    (pairEndpoint_split 0 ⟨0, by decide⟩ 0 18 667).trans
      ((congrArg₂ (fun x y : ℤ => x+y) endpointPair0At0 totalAt18).trans (by decide))
  exact (pairEndpoint_whole 0 ⟨0, by decide⟩).symm.trans totalAt0

private theorem checkedCost0 : signedEndpointCost 0 ⟨0, by decide⟩=8577377047189665 := by
  change (1053:ℤ)*((analyticMarkedFor packedPower 0:ℤ)-analyticPairWord 0 ⟨0, by decide⟩)=8577377047189665
  exact (congrArg₂ (fun mark : ℕ => fun refund : ℤ => (1053:ℤ)*((mark:ℤ)-refund))
    endpointMarkTotal0 endpointPairTotal0).trans (by decide)

private theorem endpointMarkTotal14 : analyticMarkedFor packedPower 14=8439724821140 := by
  have totalAt240 : markedEndpointPart 14 240 1 = 16722643858 :=
    endpointMark14At240
  have totalAt236 : markedEndpointPart 14 236 5 = 83960480368 :=
    certifiedMarkedConcat 14 236 4 1
      67237836510 16722643858 83960480368
      endpointMark14At236 totalAt240 (by decide)
  have totalAt232 : markedEndpointPart 14 232 9 = 150249118502 :=
    certifiedMarkedConcat 14 232 4 5
      66288638134 83960480368 150249118502
      endpointMark14At232 totalAt236 (by decide)
  have totalAt228 : markedEndpointPart 14 228 13 = 216838732520 :=
    certifiedMarkedConcat 14 228 4 9
      66589614018 150249118502 216838732520
      endpointMark14At228 totalAt232 (by decide)
  have totalAt224 : markedEndpointPart 14 224 17 = 283206659160 :=
    certifiedMarkedConcat 14 224 4 13
      66367926640 216838732520 283206659160
      endpointMark14At224 totalAt228 (by decide)
  have totalAt222 : markedEndpointPart 14 222 19 = 316395782505 :=
    certifiedMarkedConcat 14 222 2 17
      33189123345 283206659160 316395782505
      endpointMark14At222 totalAt224 (by decide)
  have totalAt220 : markedEndpointPart 14 220 21 = 349934553393 :=
    certifiedMarkedConcat 14 220 2 19
      33538770888 316395782505 349934553393
      endpointMark14At220 totalAt222 (by decide)
  have totalAt218 : markedEndpointPart 14 218 23 = 383523906817 :=
    certifiedMarkedConcat 14 218 2 21
      33589353424 349934553393 383523906817
      endpointMark14At218 totalAt220 (by decide)
  have totalAt216 : markedEndpointPart 14 216 25 = 417193330587 :=
    certifiedMarkedConcat 14 216 2 23
      33669423770 383523906817 417193330587
      endpointMark14At216 totalAt218 (by decide)
  have totalAt214 : markedEndpointPart 14 214 27 = 451126875329 :=
    certifiedMarkedConcat 14 214 2 25
      33933544742 417193330587 451126875329
      endpointMark14At214 totalAt216 (by decide)
  have totalAt212 : markedEndpointPart 14 212 29 = 485541953371 :=
    certifiedMarkedConcat 14 212 2 27
      34415078042 451126875329 485541953371
      endpointMark14At212 totalAt214 (by decide)
  have totalAt210 : markedEndpointPart 14 210 31 = 520820907743 :=
    certifiedMarkedConcat 14 210 2 29
      35278954372 485541953371 520820907743
      endpointMark14At210 totalAt212 (by decide)
  have totalAt208 : markedEndpointPart 14 208 33 = 557282575987 :=
    certifiedMarkedConcat 14 208 2 31
      36461668244 520820907743 557282575987
      endpointMark14At208 totalAt210 (by decide)
  have totalAt206 : markedEndpointPart 14 206 35 = 594970540627 :=
    certifiedMarkedConcat 14 206 2 33
      37687964640 557282575987 594970540627
      endpointMark14At206 totalAt208 (by decide)
  have totalAt204 : markedEndpointPart 14 204 37 = 633774367019 :=
    certifiedMarkedConcat 14 204 2 35
      38803826392 594970540627 633774367019
      endpointMark14At204 totalAt206 (by decide)
  have totalAt202 : markedEndpointPart 14 202 39 = 673664397300 :=
    certifiedMarkedConcat 14 202 2 37
      39890030281 633774367019 673664397300
      endpointMark14At202 totalAt204 (by decide)
  have totalAt200 : markedEndpointPart 14 200 41 = 714747898543 :=
    certifiedMarkedConcat 14 200 2 39
      41083501243 673664397300 714747898543
      endpointMark14At200 totalAt202 (by decide)
  have totalAt198 : markedEndpointPart 14 198 43 = 756774390747 :=
    certifiedMarkedConcat 14 198 2 41
      42026492204 714747898543 756774390747
      endpointMark14At198 totalAt200 (by decide)
  have totalAt196 : markedEndpointPart 14 196 45 = 799988241014 :=
    certifiedMarkedConcat 14 196 2 43
      43213850267 756774390747 799988241014
      endpointMark14At196 totalAt198 (by decide)
  have totalAt194 : markedEndpointPart 14 194 47 = 844119971135 :=
    certifiedMarkedConcat 14 194 2 45
      44131730121 799988241014 844119971135
      endpointMark14At194 totalAt196 (by decide)
  have totalAt192 : markedEndpointPart 14 192 49 = 889438702624 :=
    certifiedMarkedConcat 14 192 2 47
      45318731489 844119971135 889438702624
      endpointMark14At192 totalAt194 (by decide)
  have totalAt190 : markedEndpointPart 14 190 51 = 935703621485 :=
    certifiedMarkedConcat 14 190 2 49
      46264918861 889438702624 935703621485
      endpointMark14At190 totalAt192 (by decide)
  have totalAt188 : markedEndpointPart 14 188 53 = 983062285969 :=
    certifiedMarkedConcat 14 188 2 51
      47358664484 935703621485 983062285969
      endpointMark14At188 totalAt190 (by decide)
  have totalAt186 : markedEndpointPart 14 186 55 = 1031414859446 :=
    certifiedMarkedConcat 14 186 2 53
      48352573477 983062285969 1031414859446
      endpointMark14At186 totalAt188 (by decide)
  have totalAt184 : markedEndpointPart 14 184 57 = 1080847166454 :=
    certifiedMarkedConcat 14 184 2 55
      49432307008 1031414859446 1080847166454
      endpointMark14At184 totalAt186 (by decide)
  have totalAt182 : markedEndpointPart 14 182 59 = 1131349941420 :=
    certifiedMarkedConcat 14 182 2 57
      50502774966 1080847166454 1131349941420
      endpointMark14At182 totalAt184 (by decide)
  have totalAt180 : markedEndpointPart 14 180 61 = 1182806809198 :=
    certifiedMarkedConcat 14 180 2 59
      51456867778 1131349941420 1182806809198
      endpointMark14At180 totalAt182 (by decide)
  have totalAt178 : markedEndpointPart 14 178 63 = 1235498394884 :=
    certifiedMarkedConcat 14 178 2 61
      52691585686 1182806809198 1235498394884
      endpointMark14At178 totalAt180 (by decide)
  have totalAt176 : markedEndpointPart 14 176 65 = 1289154331967 :=
    certifiedMarkedConcat 14 176 2 63
      53655937083 1235498394884 1289154331967
      endpointMark14At176 totalAt178 (by decide)
  have totalAt174 : markedEndpointPart 14 174 67 = 1343936136824 :=
    certifiedMarkedConcat 14 174 2 65
      54781804857 1289154331967 1343936136824
      endpointMark14At174 totalAt176 (by decide)
  have totalAt172 : markedEndpointPart 14 172 69 = 1399840950628 :=
    certifiedMarkedConcat 14 172 2 67
      55904813804 1343936136824 1399840950628
      endpointMark14At172 totalAt174 (by decide)
  have totalAt170 : markedEndpointPart 14 170 71 = 1456754404398 :=
    certifiedMarkedConcat 14 170 2 69
      56913453770 1399840950628 1456754404398
      endpointMark14At170 totalAt172 (by decide)
  have totalAt168 : markedEndpointPart 14 168 73 = 1514965627181 :=
    certifiedMarkedConcat 14 168 2 71
      58211222783 1456754404398 1514965627181
      endpointMark14At168 totalAt170 (by decide)
  have totalAt164 : markedEndpointPart 14 164 77 = 1634641705975 :=
    certifiedMarkedConcat 14 164 4 73
      119676078794 1514965627181 1634641705975
      endpointMark14At164 totalAt168 (by decide)
  have totalAt160 : markedEndpointPart 14 160 81 = 1758998990839 :=
    certifiedMarkedConcat 14 160 4 77
      124357284864 1634641705975 1758998990839
      endpointMark14At160 totalAt164 (by decide)
  have totalAt156 : markedEndpointPart 14 156 85 = 1888331680962 :=
    certifiedMarkedConcat 14 156 4 81
      129332690123 1758998990839 1888331680962
      endpointMark14At156 totalAt160 (by decide)
  have totalAt152 : markedEndpointPart 14 152 89 = 2022818321973 :=
    certifiedMarkedConcat 14 152 4 85
      134486641011 1888331680962 2022818321973
      endpointMark14At152 totalAt156 (by decide)
  have totalAt148 : markedEndpointPart 14 148 93 = 2162498071350 :=
    certifiedMarkedConcat 14 148 4 89
      139679749377 2022818321973 2162498071350
      endpointMark14At148 totalAt152 (by decide)
  have totalAt144 : markedEndpointPart 14 144 97 = 2307576008973 :=
    certifiedMarkedConcat 14 144 4 93
      145077937623 2162498071350 2307576008973
      endpointMark14At144 totalAt148 (by decide)
  have totalAt140 : markedEndpointPart 14 140 101 = 2457970085221 :=
    certifiedMarkedConcat 14 140 4 97
      150394076248 2307576008973 2457970085221
      endpointMark14At140 totalAt144 (by decide)
  have totalAt136 : markedEndpointPart 14 136 105 = 2612516903242 :=
    certifiedMarkedConcat 14 136 4 101
      154546818021 2457970085221 2612516903242
      endpointMark14At136 totalAt140 (by decide)
  have totalAt132 : markedEndpointPart 14 132 109 = 2771354350606 :=
    certifiedMarkedConcat 14 132 4 105
      158837447364 2612516903242 2771354350606
      endpointMark14At132 totalAt136 (by decide)
  have totalAt128 : markedEndpointPart 14 128 113 = 2934780668060 :=
    certifiedMarkedConcat 14 128 4 109
      163426317454 2771354350606 2934780668060
      endpointMark14At128 totalAt132 (by decide)
  have totalAt124 : markedEndpointPart 14 124 117 = 3103541952174 :=
    certifiedMarkedConcat 14 124 4 113
      168761284114 2934780668060 3103541952174
      endpointMark14At124 totalAt128 (by decide)
  have totalAt120 : markedEndpointPart 14 120 121 = 3278746607569 :=
    certifiedMarkedConcat 14 120 4 117
      175204655395 3103541952174 3278746607569
      endpointMark14At120 totalAt124 (by decide)
  have totalAt118 : markedEndpointPart 14 118 123 = 3369126492847 :=
    certifiedMarkedConcat 14 118 2 121
      90379885278 3278746607569 3369126492847
      endpointMark14At118 totalAt120 (by decide)
  have totalAt116 : markedEndpointPart 14 116 125 = 3461343795698 :=
    certifiedMarkedConcat 14 116 2 123
      92217302851 3369126492847 3461343795698
      endpointMark14At116 totalAt118 (by decide)
  have totalAt114 : markedEndpointPart 14 114 127 = 3555725339157 :=
    certifiedMarkedConcat 14 114 2 125
      94381543459 3461343795698 3555725339157
      endpointMark14At114 totalAt116 (by decide)
  have totalAt112 : markedEndpointPart 14 112 129 = 3652215537698 :=
    certifiedMarkedConcat 14 112 2 127
      96490198541 3555725339157 3652215537698
      endpointMark14At112 totalAt114 (by decide)
  have totalAt110 : markedEndpointPart 14 110 131 = 3751112593126 :=
    certifiedMarkedConcat 14 110 2 129
      98897055428 3652215537698 3751112593126
      endpointMark14At110 totalAt112 (by decide)
  have totalAt108 : markedEndpointPart 14 108 133 = 3852471519848 :=
    certifiedMarkedConcat 14 108 2 131
      101358926722 3751112593126 3852471519848
      endpointMark14At108 totalAt110 (by decide)
  have totalAt106 : markedEndpointPart 14 106 135 = 3956420045626 :=
    certifiedMarkedConcat 14 106 2 133
      103948525778 3852471519848 3956420045626
      endpointMark14At106 totalAt108 (by decide)
  have totalAt104 : markedEndpointPart 14 104 137 = 4063174449695 :=
    certifiedMarkedConcat 14 104 2 135
      106754404069 3956420045626 4063174449695
      endpointMark14At104 totalAt106 (by decide)
  have totalAt102 : markedEndpointPart 14 102 139 = 4172742235457 :=
    certifiedMarkedConcat 14 102 2 137
      109567785762 4063174449695 4172742235457
      endpointMark14At102 totalAt104 (by decide)
  have totalAt100 : markedEndpointPart 14 100 141 = 4285403759477 :=
    certifiedMarkedConcat 14 100 2 139
      112661524020 4172742235457 4285403759477
      endpointMark14At100 totalAt102 (by decide)
  have totalAt98 : markedEndpointPart 14 98 143 = 4401200767046 :=
    certifiedMarkedConcat 14 98 2 141
      115797007569 4285403759477 4401200767046
      endpointMark14At98 totalAt100 (by decide)
  have totalAt96 : markedEndpointPart 14 96 145 = 4520406169074 :=
    certifiedMarkedConcat 14 96 2 143
      119205402028 4401200767046 4520406169074
      endpointMark14At96 totalAt98 (by decide)
  have totalAt94 : markedEndpointPart 14 94 147 = 4643143602623 :=
    certifiedMarkedConcat 14 94 2 145
      122737433549 4520406169074 4643143602623
      endpointMark14At94 totalAt96 (by decide)
  have totalAt92 : markedEndpointPart 14 92 149 = 4769589380091 :=
    certifiedMarkedConcat 14 92 2 147
      126445777468 4643143602623 4769589380091
      endpointMark14At92 totalAt94 (by decide)
  have totalAt90 : markedEndpointPart 14 90 151 = 4899983768446 :=
    certifiedMarkedConcat 14 90 2 149
      130394388355 4769589380091 4899983768446
      endpointMark14At90 totalAt92 (by decide)
  have totalAt88 : markedEndpointPart 14 88 153 = 5034441168570 :=
    certifiedMarkedConcat 14 88 2 151
      134457400124 4899983768446 5034441168570
      endpointMark14At88 totalAt90 (by decide)
  have totalAt86 : markedEndpointPart 14 86 155 = 5173257718642 :=
    certifiedMarkedConcat 14 86 2 153
      138816550072 5034441168570 5173257718642
      endpointMark14At86 totalAt88 (by decide)
  have totalAt84 : markedEndpointPart 14 84 157 = 5316623527305 :=
    certifiedMarkedConcat 14 84 2 155
      143365808663 5173257718642 5316623527305
      endpointMark14At84 totalAt86 (by decide)
  have totalAt82 : markedEndpointPart 14 82 159 = 5464779089286 :=
    certifiedMarkedConcat 14 82 2 157
      148155561981 5316623527305 5464779089286
      endpointMark14At82 totalAt84 (by decide)
  have totalAt80 : markedEndpointPart 14 80 161 = 5618023613357 :=
    certifiedMarkedConcat 14 80 2 159
      153244524071 5464779089286 5618023613357
      endpointMark14At80 totalAt82 (by decide)
  have totalAt78 : markedEndpointPart 14 78 163 = 5776636580106 :=
    certifiedMarkedConcat 14 78 2 161
      158612966749 5618023613357 5776636580106
      endpointMark14At78 totalAt80 (by decide)
  have totalAt76 : markedEndpointPart 14 76 165 = 5940990559429 :=
    certifiedMarkedConcat 14 76 2 163
      164353979323 5776636580106 5940990559429
      endpointMark14At76 totalAt78 (by decide)
  have totalAt74 : markedEndpointPart 14 74 167 = 6111375967583 :=
    certifiedMarkedConcat 14 74 2 165
      170385408154 5940990559429 6111375967583
      endpointMark14At74 totalAt76 (by decide)
  have totalAt72 : markedEndpointPart 14 72 169 = 6288166839989 :=
    certifiedMarkedConcat 14 72 2 167
      176790872406 6111375967583 6288166839989
      endpointMark14At72 totalAt74 (by decide)
  have totalAt70 : markedEndpointPart 14 70 171 = 6471729491128 :=
    certifiedMarkedConcat 14 70 2 169
      183562651139 6288166839989 6471729491128
      endpointMark14At70 totalAt72 (by decide)
  have totalAt68 : markedEndpointPart 14 68 173 = 6662460002991 :=
    certifiedMarkedConcat 14 68 2 171
      190730511863 6471729491128 6662460002991
      endpointMark14At68 totalAt70 (by decide)
  have totalAt66 : markedEndpointPart 14 66 175 = 6860789060707 :=
    certifiedMarkedConcat 14 66 2 173
      198329057716 6662460002991 6860789060707
      endpointMark14At66 totalAt68 (by decide)
  have totalAt64 : markedEndpointPart 14 64 177 = 7067186762579 :=
    certifiedMarkedConcat 14 64 2 175
      206397701872 6860789060707 7067186762579
      endpointMark14At64 totalAt66 (by decide)
  have totalAt62 : markedEndpointPart 14 62 179 = 7282167845272 :=
    certifiedMarkedConcat 14 62 2 177
      214981082693 7067186762579 7282167845272
      endpointMark14At62 totalAt64 (by decide)
  have totalAt60 : markedEndpointPart 14 60 181 = 7506297625621 :=
    certifiedMarkedConcat 14 60 2 179
      224129780349 7282167845272 7506297625621
      endpointMark14At60 totalAt62 (by decide)
  have totalAt56 : markedEndpointPart 14 56 185 = 7984560069270 :=
    certifiedMarkedConcat 14 56 4 181
      478262443649 7506297625621 7984560069270
      endpointMark14At56 totalAt60 (by decide)
  have totalAt52 : markedEndpointPart 14 52 189 = 8439724821140 :=
    certifiedMarkedConcat 14 52 4 185
      455164751870 7984560069270 8439724821140
      endpointMark14At52 totalAt56 (by decide)
  exact (markedEndpoint_whole 14).symm.trans totalAt52

private theorem endpointPairTotal14 : analyticPairWord 0 ⟨7, by decide⟩=285111771828 := by
  have totalAt684 : pairEndpointPart 0 ⟨7, by decide⟩ 684 1 = 19948341 :=
    endpointPair14At684
  have totalAt666 : pairEndpointPart 0 ⟨7, by decide⟩ 666 19 = 2896886063 :=
    (pairEndpoint_split 0 ⟨7, by decide⟩ 666 18 1).trans
      ((congrArg₂ (fun x y : ℤ => x+y) endpointPair14At666 totalAt684).trans (by decide))
  have totalAt648 : pairEndpointPart 0 ⟨7, by decide⟩ 648 37 = 5933576134 :=
    (pairEndpoint_split 0 ⟨7, by decide⟩ 648 18 19).trans
      ((congrArg₂ (fun x y : ℤ => x+y) endpointPair14At648 totalAt666).trans (by decide))
  have totalAt630 : pairEndpointPart 0 ⟨7, by decide⟩ 630 55 = 10241026633 :=
    (pairEndpoint_split 0 ⟨7, by decide⟩ 630 18 37).trans
      ((congrArg₂ (fun x y : ℤ => x+y) endpointPair14At630 totalAt648).trans (by decide))
  have totalAt612 : pairEndpointPart 0 ⟨7, by decide⟩ 612 73 = 14574249086 :=
    (pairEndpoint_split 0 ⟨7, by decide⟩ 612 18 55).trans
      ((congrArg₂ (fun x y : ℤ => x+y) endpointPair14At612 totalAt630).trans (by decide))
  have totalAt594 : pairEndpointPart 0 ⟨7, by decide⟩ 594 91 = 18436802414 :=
    (pairEndpoint_split 0 ⟨7, by decide⟩ 594 18 73).trans
      ((congrArg₂ (fun x y : ℤ => x+y) endpointPair14At594 totalAt612).trans (by decide))
  have totalAt576 : pairEndpointPart 0 ⟨7, by decide⟩ 576 109 = 24425396849 :=
    (pairEndpoint_split 0 ⟨7, by decide⟩ 576 18 91).trans
      ((congrArg₂ (fun x y : ℤ => x+y) endpointPair14At576 totalAt594).trans (by decide))
  have totalAt558 : pairEndpointPart 0 ⟨7, by decide⟩ 558 127 = 28227200039 :=
    (pairEndpoint_split 0 ⟨7, by decide⟩ 558 18 109).trans
      ((congrArg₂ (fun x y : ℤ => x+y) endpointPair14At558 totalAt576).trans (by decide))
  have totalAt540 : pairEndpointPart 0 ⟨7, by decide⟩ 540 145 = 35119029559 :=
    (pairEndpoint_split 0 ⟨7, by decide⟩ 540 18 127).trans
      ((congrArg₂ (fun x y : ℤ => x+y) endpointPair14At540 totalAt558).trans (by decide))
  have totalAt522 : pairEndpointPart 0 ⟨7, by decide⟩ 522 163 = 39486699279 :=
    (pairEndpoint_split 0 ⟨7, by decide⟩ 522 18 145).trans
      ((congrArg₂ (fun x y : ℤ => x+y) endpointPair14At522 totalAt540).trans (by decide))
  have totalAt504 : pairEndpointPart 0 ⟨7, by decide⟩ 504 181 = 45805985826 :=
    (pairEndpoint_split 0 ⟨7, by decide⟩ 504 18 163).trans
      ((congrArg₂ (fun x y : ℤ => x+y) endpointPair14At504 totalAt522).trans (by decide))
  have totalAt486 : pairEndpointPart 0 ⟨7, by decide⟩ 486 199 = 52680640956 :=
    (pairEndpoint_split 0 ⟨7, by decide⟩ 486 18 181).trans
      ((congrArg₂ (fun x y : ℤ => x+y) endpointPair14At486 totalAt504).trans (by decide))
  have totalAt468 : pairEndpointPart 0 ⟨7, by decide⟩ 468 217 = 57665957753 :=
    (pairEndpoint_split 0 ⟨7, by decide⟩ 468 18 199).trans
      ((congrArg₂ (fun x y : ℤ => x+y) endpointPair14At468 totalAt486).trans (by decide))
  have totalAt450 : pairEndpointPart 0 ⟨7, by decide⟩ 450 235 = 68876788359 :=
    (pairEndpoint_split 0 ⟨7, by decide⟩ 450 18 217).trans
      ((congrArg₂ (fun x y : ℤ => x+y) endpointPair14At450 totalAt468).trans (by decide))
  have totalAt432 : pairEndpointPart 0 ⟨7, by decide⟩ 432 253 = 71418738344 :=
    (pairEndpoint_split 0 ⟨7, by decide⟩ 432 18 235).trans
      ((congrArg₂ (fun x y : ℤ => x+y) endpointPair14At432 totalAt450).trans (by decide))
  have totalAt414 : pairEndpointPart 0 ⟨7, by decide⟩ 414 271 = 79466856423 :=
    (pairEndpoint_split 0 ⟨7, by decide⟩ 414 18 253).trans
      ((congrArg₂ (fun x y : ℤ => x+y) endpointPair14At414 totalAt432).trans (by decide))
  have totalAt396 : pairEndpointPart 0 ⟨7, by decide⟩ 396 289 = 88976288928 :=
    (pairEndpoint_split 0 ⟨7, by decide⟩ 396 18 271).trans
      ((congrArg₂ (fun x y : ℤ => x+y) endpointPair14At396 totalAt414).trans (by decide))
  have totalAt378 : pairEndpointPart 0 ⟨7, by decide⟩ 378 307 = 93421794435 :=
    (pairEndpoint_split 0 ⟨7, by decide⟩ 378 18 289).trans
      ((congrArg₂ (fun x y : ℤ => x+y) endpointPair14At378 totalAt396).trans (by decide))
  have totalAt360 : pairEndpointPart 0 ⟨7, by decide⟩ 360 325 = 103967421228 :=
    (pairEndpoint_split 0 ⟨7, by decide⟩ 360 18 307).trans
      ((congrArg₂ (fun x y : ℤ => x+y) endpointPair14At360 totalAt378).trans (by decide))
  have totalAt342 : pairEndpointPart 0 ⟨7, by decide⟩ 342 343 = 112558959696 :=
    (pairEndpoint_split 0 ⟨7, by decide⟩ 342 18 325).trans
      ((congrArg₂ (fun x y : ℤ => x+y) endpointPair14At342 totalAt360).trans (by decide))
  have totalAt324 : pairEndpointPart 0 ⟨7, by decide⟩ 324 361 = 117747280685 :=
    (pairEndpoint_split 0 ⟨7, by decide⟩ 324 18 343).trans
      ((congrArg₂ (fun x y : ℤ => x+y) endpointPair14At324 totalAt342).trans (by decide))
  have totalAt306 : pairEndpointPart 0 ⟨7, by decide⟩ 306 379 = 129240649774 :=
    (pairEndpoint_split 0 ⟨7, by decide⟩ 306 18 361).trans
      ((congrArg₂ (fun x y : ℤ => x+y) endpointPair14At306 totalAt324).trans (by decide))
  have totalAt288 : pairEndpointPart 0 ⟨7, by decide⟩ 288 397 = 139383001323 :=
    (pairEndpoint_split 0 ⟨7, by decide⟩ 288 18 379).trans
      ((congrArg₂ (fun x y : ℤ => x+y) endpointPair14At288 totalAt306).trans (by decide))
  have totalAt270 : pairEndpointPart 0 ⟨7, by decide⟩ 270 415 = 144521156171 :=
    (pairEndpoint_split 0 ⟨7, by decide⟩ 270 18 397).trans
      ((congrArg₂ (fun x y : ℤ => x+y) endpointPair14At270 totalAt288).trans (by decide))
  have totalAt252 : pairEndpointPart 0 ⟨7, by decide⟩ 252 433 = 155886582719 :=
    (pairEndpoint_split 0 ⟨7, by decide⟩ 252 18 415).trans
      ((congrArg₂ (fun x y : ℤ => x+y) endpointPair14At252 totalAt270).trans (by decide))
  have totalAt234 : pairEndpointPart 0 ⟨7, by decide⟩ 234 451 = 167979389765 :=
    (pairEndpoint_split 0 ⟨7, by decide⟩ 234 18 433).trans
      ((congrArg₂ (fun x y : ℤ => x+y) endpointPair14At234 totalAt252).trans (by decide))
  have totalAt216 : pairEndpointPart 0 ⟨7, by decide⟩ 216 469 = 172392099811 :=
    (pairEndpoint_split 0 ⟨7, by decide⟩ 216 18 451).trans
      ((congrArg₂ (fun x y : ℤ => x+y) endpointPair14At216 totalAt234).trans (by decide))
  have totalAt198 : pairEndpointPart 0 ⟨7, by decide⟩ 198 487 = 182771337831 :=
    (pairEndpoint_split 0 ⟨7, by decide⟩ 198 18 469).trans
      ((congrArg₂ (fun x y : ℤ => x+y) endpointPair14At198 totalAt216).trans (by decide))
  have totalAt180 : pairEndpointPart 0 ⟨7, by decide⟩ 180 505 = 198438213313 :=
    (pairEndpoint_split 0 ⟨7, by decide⟩ 180 18 487).trans
      ((congrArg₂ (fun x y : ℤ => x+y) endpointPair14At180 totalAt198).trans (by decide))
  have totalAt162 : pairEndpointPart 0 ⟨7, by decide⟩ 162 523 = 201887998732 :=
    (pairEndpoint_split 0 ⟨7, by decide⟩ 162 18 505).trans
      ((congrArg₂ (fun x y : ℤ => x+y) endpointPair14At162 totalAt180).trans (by decide))
  have totalAt144 : pairEndpointPart 0 ⟨7, by decide⟩ 144 541 = 211111076998 :=
    (pairEndpoint_split 0 ⟨7, by decide⟩ 144 18 523).trans
      ((congrArg₂ (fun x y : ℤ => x+y) endpointPair14At144 totalAt162).trans (by decide))
  have totalAt126 : pairEndpointPart 0 ⟨7, by decide⟩ 126 559 = 227684169197 :=
    (pairEndpoint_split 0 ⟨7, by decide⟩ 126 18 541).trans
      ((congrArg₂ (fun x y : ℤ => x+y) endpointPair14At126 totalAt144).trans (by decide))
  have totalAt108 : pairEndpointPart 0 ⟨7, by decide⟩ 108 577 = 233218498137 :=
    (pairEndpoint_split 0 ⟨7, by decide⟩ 108 18 559).trans
      ((congrArg₂ (fun x y : ℤ => x+y) endpointPair14At108 totalAt126).trans (by decide))
  have totalAt90 : pairEndpointPart 0 ⟨7, by decide⟩ 90 595 = 240574617747 :=
    (pairEndpoint_split 0 ⟨7, by decide⟩ 90 18 577).trans
      ((congrArg₂ (fun x y : ℤ => x+y) endpointPair14At90 totalAt108).trans (by decide))
  have totalAt72 : pairEndpointPart 0 ⟨7, by decide⟩ 72 613 = 254737876793 :=
    (pairEndpoint_split 0 ⟨7, by decide⟩ 72 18 595).trans
      ((congrArg₂ (fun x y : ℤ => x+y) endpointPair14At72 totalAt90).trans (by decide))
  have totalAt54 : pairEndpointPart 0 ⟨7, by decide⟩ 54 631 = 266547402726 :=
    (pairEndpoint_split 0 ⟨7, by decide⟩ 54 18 613).trans
      ((congrArg₂ (fun x y : ℤ => x+y) endpointPair14At54 totalAt72).trans (by decide))
  have totalAt36 : pairEndpointPart 0 ⟨7, by decide⟩ 36 649 = 269282129931 :=
    (pairEndpoint_split 0 ⟨7, by decide⟩ 36 18 631).trans
      ((congrArg₂ (fun x y : ℤ => x+y) endpointPair14At36 totalAt54).trans (by decide))
  have totalAt18 : pairEndpointPart 0 ⟨7, by decide⟩ 18 667 = 275165089524 :=
    (pairEndpoint_split 0 ⟨7, by decide⟩ 18 18 649).trans
      ((congrArg₂ (fun x y : ℤ => x+y) endpointPair14At18 totalAt36).trans (by decide))
  have totalAt0 : pairEndpointPart 0 ⟨7, by decide⟩ 0 685 = 285111771828 :=
    (pairEndpoint_split 0 ⟨7, by decide⟩ 0 18 667).trans
      ((congrArg₂ (fun x y : ℤ => x+y) endpointPair14At0 totalAt18).trans (by decide))
  exact (pairEndpoint_whole 0 ⟨7, by decide⟩).symm.trans totalAt0

private theorem checkedCost14 : signedEndpointCost 0 ⟨7, by decide⟩=8643889832270720 := by
  change (1060:ℤ)*((analyticMarkedFor packedPower 14:ℤ)-analyticPairWord 0 ⟨7, by decide⟩)=8643889832270720
  exact (congrArg₂ (fun mark : ℕ => fun refund : ℤ => (1060:ℤ)*((mark:ℤ)-refund))
    endpointMarkTotal14 endpointPairTotal14).trans (by decide)

private theorem endpointMarkTotal1 : analyticMarkedFor packedPower 1=8416640810287 := by
  have totalAt240 : markedEndpointPart 1 240 1 = 16472278401 :=
    endpointMark1At240
  have totalAt236 : markedEndpointPart 1 236 5 = 82235879487 :=
    certifiedMarkedConcat 1 236 4 1
      65763601086 16472278401 82235879487
      endpointMark1At236 totalAt240 (by decide)
  have totalAt232 : markedEndpointPart 1 232 9 = 147754065844 :=
    certifiedMarkedConcat 1 232 4 5
      65518186357 82235879487 147754065844
      endpointMark1At232 totalAt236 (by decide)
  have totalAt228 : markedEndpointPart 1 228 13 = 213297156941 :=
    certifiedMarkedConcat 1 228 4 9
      65543091097 147754065844 213297156941
      endpointMark1At228 totalAt232 (by decide)
  have totalAt224 : markedEndpointPart 1 224 17 = 278979240205 :=
    certifiedMarkedConcat 1 224 4 13
      65682083264 213297156941 278979240205
      endpointMark1At224 totalAt228 (by decide)
  have totalAt222 : markedEndpointPart 1 222 19 = 311944835080 :=
    certifiedMarkedConcat 1 222 2 17
      32965594875 278979240205 311944835080
      endpointMark1At222 totalAt224 (by decide)
  have totalAt220 : markedEndpointPart 1 220 21 = 345044928157 :=
    certifiedMarkedConcat 1 220 2 19
      33100093077 311944835080 345044928157
      endpointMark1At220 totalAt222 (by decide)
  have totalAt218 : markedEndpointPart 1 218 23 = 378257330986 :=
    certifiedMarkedConcat 1 218 2 21
      33212402829 345044928157 378257330986
      endpointMark1At218 totalAt220 (by decide)
  have totalAt216 : markedEndpointPart 1 216 25 = 411610793595 :=
    certifiedMarkedConcat 1 216 2 23
      33353462609 378257330986 411610793595
      endpointMark1At216 totalAt218 (by decide)
  have totalAt214 : markedEndpointPart 1 214 27 = 445197980846 :=
    certifiedMarkedConcat 1 214 2 25
      33587187251 411610793595 445197980846
      endpointMark1At214 totalAt216 (by decide)
  have totalAt212 : markedEndpointPart 1 212 29 = 479231310124 :=
    certifiedMarkedConcat 1 212 2 27
      34033329278 445197980846 479231310124
      endpointMark1At212 totalAt214 (by decide)
  have totalAt210 : markedEndpointPart 1 210 31 = 514073153189 :=
    certifiedMarkedConcat 1 210 2 29
      34841843065 479231310124 514073153189
      endpointMark1At210 totalAt212 (by decide)
  have totalAt208 : markedEndpointPart 1 208 33 = 549980180953 :=
    certifiedMarkedConcat 1 208 2 31
      35907027764 514073153189 549980180953
      endpointMark1At208 totalAt210 (by decide)
  have totalAt206 : markedEndpointPart 1 206 35 = 587078635377 :=
    certifiedMarkedConcat 1 206 2 33
      37098454424 549980180953 587078635377
      endpointMark1At206 totalAt208 (by decide)
  have totalAt204 : markedEndpointPart 1 204 37 = 625384585073 :=
    certifiedMarkedConcat 1 204 2 35
      38305949696 587078635377 625384585073
      endpointMark1At204 totalAt206 (by decide)
  have totalAt202 : markedEndpointPart 1 202 39 = 664861623282 :=
    certifiedMarkedConcat 1 202 2 37
      39477038209 625384585073 664861623282
      endpointMark1At202 totalAt204 (by decide)
  have totalAt200 : markedEndpointPart 1 200 41 = 705456753717 :=
    certifiedMarkedConcat 1 200 2 39
      40595130435 664861623282 705456753717
      endpointMark1At200 totalAt202 (by decide)
  have totalAt198 : markedEndpointPart 1 198 43 = 747167266812 :=
    certifiedMarkedConcat 1 198 2 41
      41710513095 705456753717 747167266812
      endpointMark1At198 totalAt200 (by decide)
  have totalAt196 : markedEndpointPart 1 196 45 = 789956181887 :=
    certifiedMarkedConcat 1 196 2 43
      42788915075 747167266812 789956181887
      endpointMark1At196 totalAt198 (by decide)
  have totalAt194 : markedEndpointPart 1 194 47 = 833800428795 :=
    certifiedMarkedConcat 1 194 2 45
      43844246908 789956181887 833800428795
      endpointMark1At194 totalAt196 (by decide)
  have totalAt192 : markedEndpointPart 1 192 49 = 878705875243 :=
    certifiedMarkedConcat 1 192 2 47
      44905446448 833800428795 878705875243
      endpointMark1At192 totalAt194 (by decide)
  have totalAt190 : markedEndpointPart 1 190 51 = 924716168590 :=
    certifiedMarkedConcat 1 190 2 49
      46010293347 878705875243 924716168590
      endpointMark1At190 totalAt192 (by decide)
  have totalAt188 : markedEndpointPart 1 188 53 = 971855606612 :=
    certifiedMarkedConcat 1 188 2 51
      47139438022 924716168590 971855606612
      endpointMark1At188 totalAt190 (by decide)
  have totalAt186 : markedEndpointPart 1 186 55 = 1019903053011 :=
    certifiedMarkedConcat 1 186 2 53
      48047446399 971855606612 1019903053011
      endpointMark1At186 totalAt188 (by decide)
  have totalAt184 : markedEndpointPart 1 184 57 = 1069029360092 :=
    certifiedMarkedConcat 1 184 2 55
      49126307081 1019903053011 1069029360092
      endpointMark1At184 totalAt186 (by decide)
  have totalAt182 : markedEndpointPart 1 182 59 = 1119212135426 :=
    certifiedMarkedConcat 1 182 2 57
      50182775334 1069029360092 1119212135426
      endpointMark1At182 totalAt184 (by decide)
  have totalAt180 : markedEndpointPart 1 180 61 = 1170477880090 :=
    certifiedMarkedConcat 1 180 2 59
      51265744664 1119212135426 1170477880090
      endpointMark1At180 totalAt182 (by decide)
  have totalAt178 : markedEndpointPart 1 178 63 = 1222835288629 :=
    certifiedMarkedConcat 1 178 2 61
      52357408539 1170477880090 1222835288629
      endpointMark1At178 totalAt180 (by decide)
  have totalAt176 : markedEndpointPart 1 176 65 = 1276276129893 :=
    certifiedMarkedConcat 1 176 2 63
      53440841264 1222835288629 1276276129893
      endpointMark1At176 totalAt178 (by decide)
  have totalAt174 : markedEndpointPart 1 174 67 = 1330842517242 :=
    certifiedMarkedConcat 1 174 2 65
      54566387349 1276276129893 1330842517242
      endpointMark1At174 totalAt176 (by decide)
  have totalAt172 : markedEndpointPart 1 172 69 = 1386510302147 :=
    certifiedMarkedConcat 1 172 2 67
      55667784905 1330842517242 1386510302147
      endpointMark1At172 totalAt174 (by decide)
  have totalAt170 : markedEndpointPart 1 170 71 = 1443321896734 :=
    certifiedMarkedConcat 1 170 2 69
      56811594587 1386510302147 1443321896734
      endpointMark1At170 totalAt172 (by decide)
  have totalAt168 : markedEndpointPart 1 168 73 = 1501275645481 :=
    certifiedMarkedConcat 1 168 2 71
      57953748747 1443321896734 1501275645481
      endpointMark1At168 totalAt170 (by decide)
  have totalAt164 : markedEndpointPart 1 164 77 = 1620687183976 :=
    certifiedMarkedConcat 1 164 4 73
      119411538495 1501275645481 1620687183976
      endpointMark1At164 totalAt168 (by decide)
  have totalAt160 : markedEndpointPart 1 160 81 = 1744869288297 :=
    certifiedMarkedConcat 1 160 4 77
      124182104321 1620687183976 1744869288297
      endpointMark1At160 totalAt164 (by decide)
  have totalAt156 : markedEndpointPart 1 156 85 = 1873963314871 :=
    certifiedMarkedConcat 1 156 4 81
      129094026574 1744869288297 1873963314871
      endpointMark1At156 totalAt160 (by decide)
  have totalAt152 : markedEndpointPart 1 152 89 = 2008154160851 :=
    certifiedMarkedConcat 1 152 4 85
      134190845980 1873963314871 2008154160851
      endpointMark1At152 totalAt156 (by decide)
  have totalAt148 : markedEndpointPart 1 148 93 = 2147623550775 :=
    certifiedMarkedConcat 1 148 4 89
      139469389924 2008154160851 2147623550775
      endpointMark1At148 totalAt152 (by decide)
  have totalAt144 : markedEndpointPart 1 144 97 = 2292578454482 :=
    certifiedMarkedConcat 1 144 4 93
      144954903707 2147623550775 2292578454482
      endpointMark1At144 totalAt148 (by decide)
  have totalAt140 : markedEndpointPart 1 140 101 = 2442866217680 :=
    certifiedMarkedConcat 1 140 4 97
      150287763198 2292578454482 2442866217680
      endpointMark1At140 totalAt144 (by decide)
  have totalAt136 : markedEndpointPart 1 136 105 = 2597552895907 :=
    certifiedMarkedConcat 1 136 4 101
      154686678227 2442866217680 2597552895907
      endpointMark1At136 totalAt140 (by decide)
  have totalAt132 : markedEndpointPart 1 132 109 = 2756580684911 :=
    certifiedMarkedConcat 1 132 4 105
      159027789004 2597552895907 2756580684911
      endpointMark1At132 totalAt136 (by decide)
  have totalAt128 : markedEndpointPart 1 128 113 = 2920212506407 :=
    certifiedMarkedConcat 1 128 4 109
      163631821496 2756580684911 2920212506407
      endpointMark1At128 totalAt132 (by decide)
  have totalAt124 : markedEndpointPart 1 124 117 = 3089133632864 :=
    certifiedMarkedConcat 1 124 4 113
      168921126457 2920212506407 3089133632864
      endpointMark1At124 totalAt128 (by decide)
  have totalAt120 : markedEndpointPart 1 120 121 = 3264332944796 :=
    certifiedMarkedConcat 1 120 4 117
      175199311932 3089133632864 3264332944796
      endpointMark1At120 totalAt124 (by decide)
  have totalAt118 : markedEndpointPart 1 118 123 = 3354599989138 :=
    certifiedMarkedConcat 1 118 2 121
      90267044342 3264332944796 3354599989138
      endpointMark1At118 totalAt120 (by decide)
  have totalAt116 : markedEndpointPart 1 116 125 = 3446788409250 :=
    certifiedMarkedConcat 1 116 2 123
      92188420112 3354599989138 3446788409250
      endpointMark1At116 totalAt118 (by decide)
  have totalAt114 : markedEndpointPart 1 114 127 = 3541043883955 :=
    certifiedMarkedConcat 1 114 2 125
      94255474705 3446788409250 3541043883955
      endpointMark1At114 totalAt116 (by decide)
  have totalAt112 : markedEndpointPart 1 112 129 = 3637486803877 :=
    certifiedMarkedConcat 1 112 2 127
      96442919922 3541043883955 3637486803877
      endpointMark1At112 totalAt114 (by decide)
  have totalAt110 : markedEndpointPart 1 110 131 = 3736244696727 :=
    certifiedMarkedConcat 1 110 2 129
      98757892850 3637486803877 3736244696727
      endpointMark1At110 totalAt112 (by decide)
  have totalAt108 : markedEndpointPart 1 108 133 = 3837461497251 :=
    certifiedMarkedConcat 1 108 2 131
      101216800524 3736244696727 3837461497251
      endpointMark1At108 totalAt110 (by decide)
  have totalAt106 : markedEndpointPart 1 106 135 = 3941258026041 :=
    certifiedMarkedConcat 1 106 2 133
      103796528790 3837461497251 3941258026041
      endpointMark1At106 totalAt108 (by decide)
  have totalAt104 : markedEndpointPart 1 104 137 = 4047793101741 :=
    certifiedMarkedConcat 1 104 2 135
      106535075700 3941258026041 4047793101741
      endpointMark1At104 totalAt106 (by decide)
  have totalAt102 : markedEndpointPart 1 102 139 = 4157196364249 :=
    certifiedMarkedConcat 1 102 2 137
      109403262508 4047793101741 4157196364249
      endpointMark1At102 totalAt104 (by decide)
  have totalAt100 : markedEndpointPart 1 100 141 = 4269629560090 :=
    certifiedMarkedConcat 1 100 2 139
      112433195841 4157196364249 4269629560090
      endpointMark1At100 totalAt102 (by decide)
  have totalAt98 : markedEndpointPart 1 98 143 = 4385249855501 :=
    certifiedMarkedConcat 1 98 2 141
      115620295411 4269629560090 4385249855501
      endpointMark1At98 totalAt100 (by decide)
  have totalAt96 : markedEndpointPart 1 96 145 = 4504218054023 :=
    certifiedMarkedConcat 1 96 2 143
      118968198522 4385249855501 4504218054023
      endpointMark1At96 totalAt98 (by decide)
  have totalAt94 : markedEndpointPart 1 94 147 = 4626716232336 :=
    certifiedMarkedConcat 1 94 2 145
      122498178313 4504218054023 4626716232336
      endpointMark1At94 totalAt96 (by decide)
  have totalAt92 : markedEndpointPart 1 92 149 = 4752916100722 :=
    certifiedMarkedConcat 1 92 2 147
      126199868386 4626716232336 4752916100722
      endpointMark1At92 totalAt94 (by decide)
  have totalAt90 : markedEndpointPart 1 90 151 = 4883019852176 :=
    certifiedMarkedConcat 1 90 2 149
      130103751454 4752916100722 4883019852176
      endpointMark1At90 totalAt92 (by decide)
  have totalAt88 : markedEndpointPart 1 88 153 = 5017222252710 :=
    certifiedMarkedConcat 1 88 2 151
      134202400534 4883019852176 5017222252710
      endpointMark1At88 totalAt90 (by decide)
  have totalAt86 : markedEndpointPart 1 86 155 = 5155741686890 :=
    certifiedMarkedConcat 1 86 2 153
      138519434180 5017222252710 5155741686890
      endpointMark1At86 totalAt88 (by decide)
  have totalAt84 : markedEndpointPart 1 84 157 = 5298809859773 :=
    certifiedMarkedConcat 1 84 2 155
      143068172883 5155741686890 5298809859773
      endpointMark1At84 totalAt86 (by decide)
  have totalAt82 : markedEndpointPart 1 82 159 = 5446666701307 :=
    certifiedMarkedConcat 1 82 2 157
      147856841534 5298809859773 5446666701307
      endpointMark1At82 totalAt84 (by decide)
  have totalAt80 : markedEndpointPart 1 80 161 = 5599591884986 :=
    certifiedMarkedConcat 1 80 2 159
      152925183679 5446666701307 5599591884986
      endpointMark1At80 totalAt82 (by decide)
  have totalAt78 : markedEndpointPart 1 78 163 = 5757886094531 :=
    certifiedMarkedConcat 1 78 2 161
      158294209545 5599591884986 5757886094531
      endpointMark1At78 totalAt80 (by decide)
  have totalAt76 : markedEndpointPart 1 76 165 = 5921887982653 :=
    certifiedMarkedConcat 1 76 2 163
      164001888122 5757886094531 5921887982653
      endpointMark1At76 totalAt78 (by decide)
  have totalAt74 : markedEndpointPart 1 74 167 = 6091939706965 :=
    certifiedMarkedConcat 1 74 2 165
      170051724312 5921887982653 6091939706965
      endpointMark1At74 totalAt76 (by decide)
  have totalAt72 : markedEndpointPart 1 72 169 = 6268390878741 :=
    certifiedMarkedConcat 1 72 2 167
      176451171776 6091939706965 6268390878741
      endpointMark1At72 totalAt74 (by decide)
  have totalAt70 : markedEndpointPart 1 70 171 = 6451611914693 :=
    certifiedMarkedConcat 1 70 2 169
      183221035952 6268390878741 6451611914693
      endpointMark1At70 totalAt72 (by decide)
  have totalAt68 : markedEndpointPart 1 68 173 = 6642000511728 :=
    certifiedMarkedConcat 1 68 2 171
      190388597035 6451611914693 6642000511728
      endpointMark1At68 totalAt70 (by decide)
  have totalAt66 : markedEndpointPart 1 66 175 = 6839987969216 :=
    certifiedMarkedConcat 1 66 2 173
      197987457488 6642000511728 6839987969216
      endpointMark1At66 totalAt68 (by decide)
  have totalAt64 : markedEndpointPart 1 64 177 = 7046044623088 :=
    certifiedMarkedConcat 1 64 2 175
      206056653872 6839987969216 7046044623088
      endpointMark1At64 totalAt66 (by decide)
  have totalAt62 : markedEndpointPart 1 62 179 = 7260685312959 :=
    certifiedMarkedConcat 1 62 2 177
      214640689871 7046044623088 7260685312959
      endpointMark1At62 totalAt64 (by decide)
  have totalAt60 : markedEndpointPart 1 60 181 = 7484475413382 :=
    certifiedMarkedConcat 1 60 2 179
      223790100423 7260685312959 7484475413382
      endpointMark1At60 totalAt62 (by decide)
  have totalAt56 : markedEndpointPart 1 56 185 = 7962060801281 :=
    certifiedMarkedConcat 1 56 4 181
      477585387899 7484475413382 7962060801281
      endpointMark1At56 totalAt60 (by decide)
  have totalAt52 : markedEndpointPart 1 52 189 = 8416640810287 :=
    certifiedMarkedConcat 1 52 4 185
      454580009006 7962060801281 8416640810287
      endpointMark1At52 totalAt56 (by decide)
  exact (markedEndpoint_whole 1).symm.trans totalAt52

private theorem endpointPairTotal1 : analyticPairWord 1 ⟨0, by decide⟩=277875421680 := by
  have totalAt684 : pairEndpointPart 1 ⟨0, by decide⟩ 684 1 = 7149938 :=
    endpointPair1At684
  have totalAt666 : pairEndpointPart 1 ⟨0, by decide⟩ 666 19 = 2658021539 :=
    (pairEndpoint_split 1 ⟨0, by decide⟩ 666 18 1).trans
      ((congrArg₂ (fun x y : ℤ => x+y) endpointPair1At666 totalAt684).trans (by decide))
  have totalAt648 : pairEndpointPart 1 ⟨0, by decide⟩ 648 37 = 5486263221 :=
    (pairEndpoint_split 1 ⟨0, by decide⟩ 648 18 19).trans
      ((congrArg₂ (fun x y : ℤ => x+y) endpointPair1At648 totalAt666).trans (by decide))
  have totalAt630 : pairEndpointPart 1 ⟨0, by decide⟩ 630 55 = 9604811210 :=
    (pairEndpoint_split 1 ⟨0, by decide⟩ 630 18 37).trans
      ((congrArg₂ (fun x y : ℤ => x+y) endpointPair1At630 totalAt648).trans (by decide))
  have totalAt612 : pairEndpointPart 1 ⟨0, by decide⟩ 612 73 = 13708670449 :=
    (pairEndpoint_split 1 ⟨0, by decide⟩ 612 18 55).trans
      ((congrArg₂ (fun x y : ℤ => x+y) endpointPair1At612 totalAt630).trans (by decide))
  have totalAt594 : pairEndpointPart 1 ⟨0, by decide⟩ 594 91 = 17335559160 :=
    (pairEndpoint_split 1 ⟨0, by decide⟩ 594 18 73).trans
      ((congrArg₂ (fun x y : ℤ => x+y) endpointPair1At594 totalAt612).trans (by decide))
  have totalAt576 : pairEndpointPart 1 ⟨0, by decide⟩ 576 109 = 23150257307 :=
    (pairEndpoint_split 1 ⟨0, by decide⟩ 576 18 91).trans
      ((congrArg₂ (fun x y : ℤ => x+y) endpointPair1At576 totalAt594).trans (by decide))
  have totalAt558 : pairEndpointPart 1 ⟨0, by decide⟩ 558 127 = 26745579988 :=
    (pairEndpoint_split 1 ⟨0, by decide⟩ 558 18 109).trans
      ((congrArg₂ (fun x y : ℤ => x+y) endpointPair1At558 totalAt576).trans (by decide))
  have totalAt540 : pairEndpointPart 1 ⟨0, by decide⟩ 540 145 = 33401943456 :=
    (pairEndpoint_split 1 ⟨0, by decide⟩ 540 18 127).trans
      ((congrArg₂ (fun x y : ℤ => x+y) endpointPair1At540 totalAt558).trans (by decide))
  have totalAt522 : pairEndpointPart 1 ⟨0, by decide⟩ 522 163 = 37553794930 :=
    (pairEndpoint_split 1 ⟨0, by decide⟩ 522 18 145).trans
      ((congrArg₂ (fun x y : ℤ => x+y) endpointPair1At522 totalAt540).trans (by decide))
  have totalAt504 : pairEndpointPart 1 ⟨0, by decide⟩ 504 181 = 43699135587 :=
    (pairEndpoint_split 1 ⟨0, by decide⟩ 504 18 163).trans
      ((congrArg₂ (fun x y : ℤ => x+y) endpointPair1At504 totalAt522).trans (by decide))
  have totalAt486 : pairEndpointPart 1 ⟨0, by decide⟩ 486 199 = 50400107412 :=
    (pairEndpoint_split 1 ⟨0, by decide⟩ 486 18 181).trans
      ((congrArg₂ (fun x y : ℤ => x+y) endpointPair1At486 totalAt504).trans (by decide))
  have totalAt468 : pairEndpointPart 1 ⟨0, by decide⟩ 468 217 = 55156920243 :=
    (pairEndpoint_split 1 ⟨0, by decide⟩ 468 18 199).trans
      ((congrArg₂ (fun x y : ℤ => x+y) endpointPair1At468 totalAt486).trans (by decide))
  have totalAt450 : pairEndpointPart 1 ⟨0, by decide⟩ 450 235 = 66181679165 :=
    (pairEndpoint_split 1 ⟨0, by decide⟩ 450 18 217).trans
      ((congrArg₂ (fun x y : ℤ => x+y) endpointPair1At450 totalAt468).trans (by decide))
  have totalAt432 : pairEndpointPart 1 ⟨0, by decide⟩ 432 253 = 68497858578 :=
    (pairEndpoint_split 1 ⟨0, by decide⟩ 432 18 235).trans
      ((congrArg₂ (fun x y : ℤ => x+y) endpointPair1At432 totalAt450).trans (by decide))
  have totalAt414 : pairEndpointPart 1 ⟨0, by decide⟩ 414 271 = 76367925851 :=
    (pairEndpoint_split 1 ⟨0, by decide⟩ 414 18 253).trans
      ((congrArg₂ (fun x y : ℤ => x+y) endpointPair1At414 totalAt432).trans (by decide))
  have totalAt396 : pairEndpointPart 1 ⟨0, by decide⟩ 396 289 = 85729177459 :=
    (pairEndpoint_split 1 ⟨0, by decide⟩ 396 18 271).trans
      ((congrArg₂ (fun x y : ℤ => x+y) endpointPair1At396 totalAt414).trans (by decide))
  have totalAt378 : pairEndpointPart 1 ⟨0, by decide⟩ 378 307 = 89948295775 :=
    (pairEndpoint_split 1 ⟨0, by decide⟩ 378 18 289).trans
      ((congrArg₂ (fun x y : ℤ => x+y) endpointPair1At378 totalAt396).trans (by decide))
  have totalAt360 : pairEndpointPart 1 ⟨0, by decide⟩ 360 325 = 100253388101 :=
    (pairEndpoint_split 1 ⟨0, by decide⟩ 360 18 307).trans
      ((congrArg₂ (fun x y : ℤ => x+y) endpointPair1At360 totalAt378).trans (by decide))
  have totalAt342 : pairEndpointPart 1 ⟨0, by decide⟩ 342 343 = 108671457608 :=
    (pairEndpoint_split 1 ⟨0, by decide⟩ 342 18 325).trans
      ((congrArg₂ (fun x y : ℤ => x+y) endpointPair1At342 totalAt360).trans (by decide))
  have totalAt324 : pairEndpointPart 1 ⟨0, by decide⟩ 324 361 = 113669891904 :=
    (pairEndpoint_split 1 ⟨0, by decide⟩ 324 18 343).trans
      ((congrArg₂ (fun x y : ℤ => x+y) endpointPair1At324 totalAt342).trans (by decide))
  have totalAt306 : pairEndpointPart 1 ⟨0, by decide⟩ 306 379 = 124978491901 :=
    (pairEndpoint_split 1 ⟨0, by decide⟩ 306 18 361).trans
      ((congrArg₂ (fun x y : ℤ => x+y) endpointPair1At306 totalAt324).trans (by decide))
  have totalAt288 : pairEndpointPart 1 ⟨0, by decide⟩ 288 397 = 134989026964 :=
    (pairEndpoint_split 1 ⟨0, by decide⟩ 288 18 379).trans
      ((congrArg₂ (fun x y : ℤ => x+y) endpointPair1At288 totalAt306).trans (by decide))
  have totalAt270 : pairEndpointPart 1 ⟨0, by decide⟩ 270 415 = 139898739142 :=
    (pairEndpoint_split 1 ⟨0, by decide⟩ 270 18 397).trans
      ((congrArg₂ (fun x y : ℤ => x+y) endpointPair1At270 totalAt288).trans (by decide))
  have totalAt252 : pairEndpointPart 1 ⟨0, by decide⟩ 252 433 = 151027362212 :=
    (pairEndpoint_split 1 ⟨0, by decide⟩ 252 18 415).trans
      ((congrArg₂ (fun x y : ℤ => x+y) endpointPair1At252 totalAt270).trans (by decide))
  have totalAt234 : pairEndpointPart 1 ⟨0, by decide⟩ 234 451 = 162957214240 :=
    (pairEndpoint_split 1 ⟨0, by decide⟩ 234 18 433).trans
      ((congrArg₂ (fun x y : ℤ => x+y) endpointPair1At234 totalAt252).trans (by decide))
  have totalAt216 : pairEndpointPart 1 ⟨0, by decide⟩ 216 469 = 167152813755 :=
    (pairEndpoint_split 1 ⟨0, by decide⟩ 216 18 451).trans
      ((congrArg₂ (fun x y : ℤ => x+y) endpointPair1At216 totalAt234).trans (by decide))
  have totalAt198 : pairEndpointPart 1 ⟨0, by decide⟩ 198 487 = 177348901530 :=
    (pairEndpoint_split 1 ⟨0, by decide⟩ 198 18 469).trans
      ((congrArg₂ (fun x y : ℤ => x+y) endpointPair1At198 totalAt216).trans (by decide))
  have totalAt180 : pairEndpointPart 1 ⟨0, by decide⟩ 180 505 = 192883266275 :=
    (pairEndpoint_split 1 ⟨0, by decide⟩ 180 18 487).trans
      ((congrArg₂ (fun x y : ℤ => x+y) endpointPair1At180 totalAt198).trans (by decide))
  have totalAt162 : pairEndpointPart 1 ⟨0, by decide⟩ 162 523 = 196108793900 :=
    (pairEndpoint_split 1 ⟨0, by decide⟩ 162 18 505).trans
      ((congrArg₂ (fun x y : ℤ => x+y) endpointPair1At162 totalAt180).trans (by decide))
  have totalAt144 : pairEndpointPart 1 ⟨0, by decide⟩ 144 541 = 205094576279 :=
    (pairEndpoint_split 1 ⟨0, by decide⟩ 144 18 523).trans
      ((congrArg₂ (fun x y : ℤ => x+y) endpointPair1At144 totalAt162).trans (by decide))
  have totalAt126 : pairEndpointPart 1 ⟨0, by decide⟩ 126 559 = 221490573694 :=
    (pairEndpoint_split 1 ⟨0, by decide⟩ 126 18 541).trans
      ((congrArg₂ (fun x y : ℤ => x+y) endpointPair1At126 totalAt144).trans (by decide))
  have totalAt108 : pairEndpointPart 1 ⟨0, by decide⟩ 108 577 = 226778357627 :=
    (pairEndpoint_split 1 ⟨0, by decide⟩ 108 18 559).trans
      ((congrArg₂ (fun x y : ℤ => x+y) endpointPair1At108 totalAt126).trans (by decide))
  have totalAt90 : pairEndpointPart 1 ⟨0, by decide⟩ 90 595 = 233946672047 :=
    (pairEndpoint_split 1 ⟨0, by decide⟩ 90 18 577).trans
      ((congrArg₂ (fun x y : ℤ => x+y) endpointPair1At90 totalAt108).trans (by decide))
  have totalAt72 : pairEndpointPart 1 ⟨0, by decide⟩ 72 613 = 247920818544 :=
    (pairEndpoint_split 1 ⟨0, by decide⟩ 72 18 595).trans
      ((congrArg₂ (fun x y : ℤ => x+y) endpointPair1At72 totalAt90).trans (by decide))
  have totalAt54 : pairEndpointPart 1 ⟨0, by decide⟩ 54 631 = 259625449745 :=
    (pairEndpoint_split 1 ⟨0, by decide⟩ 54 18 613).trans
      ((congrArg₂ (fun x y : ℤ => x+y) endpointPair1At54 totalAt72).trans (by decide))
  have totalAt36 : pairEndpointPart 1 ⟨0, by decide⟩ 36 649 = 262243706272 :=
    (pairEndpoint_split 1 ⟨0, by decide⟩ 36 18 631).trans
      ((congrArg₂ (fun x y : ℤ => x+y) endpointPair1At36 totalAt54).trans (by decide))
  have totalAt18 : pairEndpointPart 1 ⟨0, by decide⟩ 18 667 = 268007218102 :=
    (pairEndpoint_split 1 ⟨0, by decide⟩ 18 18 649).trans
      ((congrArg₂ (fun x y : ℤ => x+y) endpointPair1At18 totalAt36).trans (by decide))
  have totalAt0 : pairEndpointPart 1 ⟨0, by decide⟩ 0 685 = 277875421680 :=
    (pairEndpoint_split 1 ⟨0, by decide⟩ 0 18 667).trans
      ((congrArg₂ (fun x y : ℤ => x+y) endpointPair1At0 totalAt18).trans (by decide))
  exact (pairEndpoint_whole 1 ⟨0, by decide⟩).symm.trans totalAt0

private theorem checkedCost1 : signedEndpointCost 1 ⟨0, by decide⟩=8570119954203171 := by
  change (1053:ℤ)*((analyticMarkedFor packedPower 1:ℤ)-analyticPairWord 1 ⟨0, by decide⟩)=8570119954203171
  exact (congrArg₂ (fun mark : ℕ => fun refund : ℤ => (1053:ℤ)*((mark:ℤ)-refund))
    endpointMarkTotal1 endpointPairTotal1).trans (by decide)

private theorem endpointMarkTotal13 : analyticMarkedFor packedPower 13=8432292413252 := by
  have totalAt240 : markedEndpointPart 13 240 1 = 16605667855 :=
    endpointMark13At240
  have totalAt236 : markedEndpointPart 13 236 5 = 83395234629 :=
    certifiedMarkedConcat 13 236 4 1
      66789566774 16605667855 83395234629
      endpointMark13At236 totalAt240 (by decide)
  have totalAt232 : markedEndpointPart 13 232 9 = 149326769580 :=
    certifiedMarkedConcat 13 232 4 5
      65931534951 83395234629 149326769580
      endpointMark13At232 totalAt236 (by decide)
  have totalAt228 : markedEndpointPart 13 228 13 = 215586852876 :=
    certifiedMarkedConcat 13 228 4 9
      66260083296 149326769580 215586852876
      endpointMark13At228 totalAt232 (by decide)
  have totalAt224 : markedEndpointPart 13 224 17 = 281675405858 :=
    certifiedMarkedConcat 13 224 4 13
      66088552982 215586852876 281675405858
      endpointMark13At224 totalAt228 (by decide)
  have totalAt222 : markedEndpointPart 13 222 19 = 314740565883 :=
    certifiedMarkedConcat 13 222 2 17
      33065160025 281675405858 314740565883
      endpointMark13At222 totalAt224 (by decide)
  have totalAt220 : markedEndpointPart 13 220 21 = 348150707287 :=
    certifiedMarkedConcat 13 220 2 19
      33410141404 314740565883 348150707287
      endpointMark13At220 totalAt222 (by decide)
  have totalAt218 : markedEndpointPart 13 218 23 = 381619678645 :=
    certifiedMarkedConcat 13 218 2 21
      33468971358 348150707287 381619678645
      endpointMark13At218 totalAt220 (by decide)
  have totalAt216 : markedEndpointPart 13 216 25 = 415176431679 :=
    certifiedMarkedConcat 13 216 2 23
      33556753034 381619678645 415176431679
      endpointMark13At216 totalAt218 (by decide)
  have totalAt214 : markedEndpointPart 13 214 27 = 449000202508 :=
    certifiedMarkedConcat 13 214 2 25
      33823770829 415176431679 449000202508
      endpointMark13At214 totalAt216 (by decide)
  have totalAt212 : markedEndpointPart 13 212 29 = 483307834227 :=
    certifiedMarkedConcat 13 212 2 27
      34307631719 449000202508 483307834227
      endpointMark13At212 totalAt214 (by decide)
  have totalAt210 : markedEndpointPart 13 210 31 = 518479836468 :=
    certifiedMarkedConcat 13 210 2 29
      35172002241 483307834227 518479836468
      endpointMark13At210 totalAt212 (by decide)
  have totalAt208 : markedEndpointPart 13 208 33 = 554830514465 :=
    certifiedMarkedConcat 13 208 2 31
      36350677997 518479836468 554830514465
      endpointMark13At208 totalAt210 (by decide)
  have totalAt206 : markedEndpointPart 13 206 35 = 592406961390 :=
    certifiedMarkedConcat 13 206 2 33
      37576446925 554830514465 592406961390
      endpointMark13At206 totalAt208 (by decide)
  have totalAt204 : markedEndpointPart 13 204 37 = 631105122400 :=
    certifiedMarkedConcat 13 204 2 35
      38698161010 592406961390 631105122400
      endpointMark13At204 totalAt206 (by decide)
  have totalAt202 : markedEndpointPart 13 202 39 = 670894620454 :=
    certifiedMarkedConcat 13 202 2 37
      39789498054 631105122400 670894620454
      endpointMark13At202 totalAt204 (by decide)
  have totalAt200 : markedEndpointPart 13 200 41 = 711874608095 :=
    certifiedMarkedConcat 13 200 2 39
      40979987641 670894620454 711874608095
      endpointMark13At200 totalAt202 (by decide)
  have totalAt198 : markedEndpointPart 13 198 43 = 753807328567 :=
    certifiedMarkedConcat 13 198 2 41
      41932720472 711874608095 753807328567
      endpointMark13At198 totalAt200 (by decide)
  have totalAt196 : markedEndpointPart 13 196 45 = 796923039584 :=
    certifiedMarkedConcat 13 196 2 43
      43115711017 753807328567 796923039584
      endpointMark13At196 totalAt198 (by decide)
  have totalAt194 : markedEndpointPart 13 194 47 = 840964555375 :=
    certifiedMarkedConcat 13 194 2 45
      44041515791 796923039584 840964555375
      endpointMark13At194 totalAt196 (by decide)
  have totalAt192 : markedEndpointPart 13 192 49 = 886187852445 :=
    certifiedMarkedConcat 13 192 2 47
      45223297070 840964555375 886187852445
      endpointMark13At192 totalAt194 (by decide)
  have totalAt190 : markedEndpointPart 13 190 51 = 932366433270 :=
    certifiedMarkedConcat 13 190 2 49
      46178580825 886187852445 932366433270
      endpointMark13At190 totalAt192 (by decide)
  have totalAt188 : markedEndpointPart 13 188 53 = 979641594678 :=
    certifiedMarkedConcat 13 188 2 51
      47275161408 932366433270 979641594678
      endpointMark13At188 totalAt190 (by decide)
  have totalAt186 : markedEndpointPart 13 186 55 = 1027907283047 :=
    certifiedMarkedConcat 13 186 2 53
      48265688369 979641594678 1027907283047
      endpointMark13At186 totalAt188 (by decide)
  have totalAt184 : markedEndpointPart 13 184 57 = 1077253661432 :=
    certifiedMarkedConcat 13 184 2 55
      49346378385 1027907283047 1077253661432
      endpointMark13At184 totalAt186 (by decide)
  have totalAt182 : markedEndpointPart 13 182 59 = 1127670802890 :=
    certifiedMarkedConcat 13 182 2 57
      50417141458 1077253661432 1127670802890
      endpointMark13At182 totalAt184 (by decide)
  have totalAt180 : markedEndpointPart 13 180 61 = 1179049423360 :=
    certifiedMarkedConcat 13 180 2 59
      51378620470 1127670802890 1179049423360
      endpointMark13At180 totalAt182 (by decide)
  have totalAt178 : markedEndpointPart 13 178 63 = 1231656572451 :=
    certifiedMarkedConcat 13 178 2 61
      52607149091 1179049423360 1231656572451
      endpointMark13At178 totalAt180 (by decide)
  have totalAt176 : markedEndpointPart 13 176 65 = 1285234912450 :=
    certifiedMarkedConcat 13 176 2 63
      53578339999 1231656572451 1285234912450
      endpointMark13At176 totalAt178 (by decide)
  have totalAt174 : markedEndpointPart 13 174 67 = 1339939975838 :=
    certifiedMarkedConcat 13 174 2 65
      54705063388 1285234912450 1339939975838
      endpointMark13At174 totalAt176 (by decide)
  have totalAt172 : markedEndpointPart 13 172 69 = 1395767848129 :=
    certifiedMarkedConcat 13 172 2 67
      55827872291 1339939975838 1395767848129
      endpointMark13At172 totalAt174 (by decide)
  have totalAt170 : markedEndpointPart 13 170 71 = 1452611893451 :=
    certifiedMarkedConcat 13 170 2 69
      56844045322 1395767848129 1452611893451
      endpointMark13At170 totalAt172 (by decide)
  have totalAt168 : markedEndpointPart 13 168 73 = 1510746834452 :=
    certifiedMarkedConcat 13 168 2 71
      58134941001 1452611893451 1510746834452
      endpointMark13At168 totalAt170 (by decide)
  have totalAt164 : markedEndpointPart 13 164 77 = 1630285090761 :=
    certifiedMarkedConcat 13 164 4 73
      119538256309 1510746834452 1630285090761
      endpointMark13At164 totalAt168 (by decide)
  have totalAt160 : markedEndpointPart 13 160 81 = 1754511992498 :=
    certifiedMarkedConcat 13 160 4 77
      124226901737 1630285090761 1754511992498
      endpointMark13At160 totalAt164 (by decide)
  have totalAt156 : markedEndpointPart 13 156 85 = 1883714088424 :=
    certifiedMarkedConcat 13 156 4 81
      129202095926 1754511992498 1883714088424
      endpointMark13At156 totalAt160 (by decide)
  have totalAt152 : markedEndpointPart 13 152 89 = 2018070080961 :=
    certifiedMarkedConcat 13 152 4 85
      134355992537 1883714088424 2018070080961
      endpointMark13At152 totalAt156 (by decide)
  have totalAt148 : markedEndpointPart 13 148 93 = 2157626040534 :=
    certifiedMarkedConcat 13 148 4 89
      139555959573 2018070080961 2157626040534
      endpointMark13At148 totalAt152 (by decide)
  have totalAt144 : markedEndpointPart 13 144 97 = 2302586985129 :=
    certifiedMarkedConcat 13 144 4 93
      144960944595 2157626040534 2302586985129
      endpointMark13At144 totalAt148 (by decide)
  have totalAt140 : markedEndpointPart 13 140 101 = 2452867481190 :=
    certifiedMarkedConcat 13 140 4 97
      150280496061 2302586985129 2452867481190
      endpointMark13At140 totalAt144 (by decide)
  have totalAt136 : markedEndpointPart 13 136 105 = 2607316138993 :=
    certifiedMarkedConcat 13 136 4 101
      154448657803 2452867481190 2607316138993
      endpointMark13At136 totalAt140 (by decide)
  have totalAt132 : markedEndpointPart 13 132 109 = 2766061438915 :=
    certifiedMarkedConcat 13 132 4 105
      158745299922 2607316138993 2766061438915
      endpointMark13At132 totalAt136 (by decide)
  have totalAt128 : markedEndpointPart 13 128 113 = 2929399628403 :=
    certifiedMarkedConcat 13 128 4 109
      163338189488 2766061438915 2929399628403
      endpointMark13At128 totalAt132 (by decide)
  have totalAt124 : markedEndpointPart 13 124 117 = 3098073324491 :=
    certifiedMarkedConcat 13 124 4 113
      168673696088 2929399628403 3098073324491
      endpointMark13At124 totalAt128 (by decide)
  have totalAt120 : markedEndpointPart 13 120 121 = 3273184553840 :=
    certifiedMarkedConcat 13 120 4 117
      175111229349 3098073324491 3273184553840
      endpointMark13At120 totalAt124 (by decide)
  have totalAt118 : markedEndpointPart 13 118 123 = 3363513062189 :=
    certifiedMarkedConcat 13 118 2 121
      90328508349 3273184553840 3363513062189
      endpointMark13At118 totalAt120 (by decide)
  have totalAt116 : markedEndpointPart 13 116 125 = 3455683495633 :=
    certifiedMarkedConcat 13 116 2 123
      92170433444 3363513062189 3455683495633
      endpointMark13At116 totalAt118 (by decide)
  have totalAt114 : markedEndpointPart 13 114 127 = 3550013818537 :=
    certifiedMarkedConcat 13 114 2 125
      94330322904 3455683495633 3550013818537
      endpointMark13At114 totalAt116 (by decide)
  have totalAt112 : markedEndpointPart 13 112 129 = 3646456963719 :=
    certifiedMarkedConcat 13 112 2 127
      96443145182 3550013818537 3646456963719
      endpointMark13At112 totalAt114 (by decide)
  have totalAt110 : markedEndpointPart 13 110 131 = 3745302818439 :=
    certifiedMarkedConcat 13 110 2 129
      98845854720 3646456963719 3745302818439
      endpointMark13At110 totalAt112 (by decide)
  have totalAt108 : markedEndpointPart 13 108 133 = 3846610675831 :=
    certifiedMarkedConcat 13 108 2 131
      101307857392 3745302818439 3846610675831
      endpointMark13At108 totalAt110 (by decide)
  have totalAt106 : markedEndpointPart 13 106 135 = 3950507917911 :=
    certifiedMarkedConcat 13 106 2 133
      103897242080 3846610675831 3950507917911
      endpointMark13At106 totalAt108 (by decide)
  have totalAt104 : markedEndpointPart 13 104 137 = 4057208007159 :=
    certifiedMarkedConcat 13 104 2 135
      106700089248 3950507917911 4057208007159
      endpointMark13At104 totalAt106 (by decide)
  have totalAt102 : markedEndpointPart 13 102 139 = 4166724345501 :=
    certifiedMarkedConcat 13 102 2 137
      109516338342 4057208007159 4166724345501
      endpointMark13At102 totalAt104 (by decide)
  have totalAt100 : markedEndpointPart 13 100 141 = 4279331529173 :=
    certifiedMarkedConcat 13 100 2 139
      112607183672 4166724345501 4279331529173
      endpointMark13At100 totalAt102 (by decide)
  have totalAt98 : markedEndpointPart 13 98 143 = 4395076864334 :=
    certifiedMarkedConcat 13 98 2 141
      115745335161 4279331529173 4395076864334
      endpointMark13At98 totalAt100 (by decide)
  have totalAt96 : markedEndpointPart 13 96 145 = 4514227834797 :=
    certifiedMarkedConcat 13 96 2 143
      119150970463 4395076864334 4514227834797
      endpointMark13At96 totalAt98 (by decide)
  have totalAt94 : markedEndpointPart 13 94 147 = 4636910879547 :=
    certifiedMarkedConcat 13 94 2 145
      122683044750 4514227834797 4636910879547
      endpointMark13At94 totalAt96 (by decide)
  have totalAt92 : markedEndpointPart 13 92 149 = 4763302083024 :=
    certifiedMarkedConcat 13 92 2 147
      126391203477 4636910879547 4763302083024
      endpointMark13At92 totalAt94 (by decide)
  have totalAt90 : markedEndpointPart 13 90 151 = 4893639870080 :=
    certifiedMarkedConcat 13 90 2 149
      130337787056 4763302083024 4893639870080
      endpointMark13At90 totalAt92 (by decide)
  have totalAt88 : markedEndpointPart 13 88 153 = 5028042517410 :=
    certifiedMarkedConcat 13 88 2 151
      134402647330 4893639870080 5028042517410
      endpointMark13At88 totalAt90 (by decide)
  have totalAt86 : markedEndpointPart 13 86 155 = 5166802380108 :=
    certifiedMarkedConcat 13 86 2 153
      138759862698 5028042517410 5166802380108
      endpointMark13At86 totalAt88 (by decide)
  have totalAt84 : markedEndpointPart 13 84 157 = 5310111542646 :=
    certifiedMarkedConcat 13 84 2 155
      143309162538 5166802380108 5310111542646
      endpointMark13At84 totalAt86 (by decide)
  have totalAt82 : markedEndpointPart 13 82 159 = 5458210477422 :=
    certifiedMarkedConcat 13 82 2 157
      148098934776 5310111542646 5458210477422
      endpointMark13At82 totalAt84 (by decide)
  have totalAt80 : markedEndpointPart 13 80 161 = 5611397446241 :=
    certifiedMarkedConcat 13 80 2 159
      153186968819 5458210477422 5611397446241
      endpointMark13At80 totalAt82 (by decide)
  have totalAt78 : markedEndpointPart 13 78 163 = 5769952773168 :=
    certifiedMarkedConcat 13 78 2 161
      158555326927 5611397446241 5769952773168
      endpointMark13At78 totalAt80 (by decide)
  have totalAt76 : markedEndpointPart 13 76 165 = 5934247489579 :=
    certifiedMarkedConcat 13 76 2 163
      164294716411 5769952773168 5934247489579
      endpointMark13At76 totalAt78 (by decide)
  have totalAt74 : markedEndpointPart 13 74 167 = 6104574399304 :=
    certifiedMarkedConcat 13 74 2 165
      170326909725 5934247489579 6104574399304
      endpointMark13At74 totalAt76 (by decide)
  have totalAt72 : markedEndpointPart 13 72 169 = 6281306494070 :=
    certifiedMarkedConcat 13 72 2 167
      176732094766 6104574399304 6281306494070
      endpointMark13At72 totalAt74 (by decide)
  have totalAt70 : markedEndpointPart 13 70 171 = 6464810290016 :=
    certifiedMarkedConcat 13 70 2 169
      183503795946 6281306494070 6464810290016
      endpointMark13At70 totalAt72 (by decide)
  have totalAt68 : markedEndpointPart 13 68 173 = 6655481949963 :=
    certifiedMarkedConcat 13 68 2 171
      190671659947 6464810290016 6655481949963
      endpointMark13At68 totalAt70 (by decide)
  have totalAt66 : markedEndpointPart 13 66 175 = 6853752188963 :=
    certifiedMarkedConcat 13 66 2 173
      198270239000 6655481949963 6853752188963
      endpointMark13At66 totalAt68 (by decide)
  have totalAt64 : markedEndpointPart 13 64 177 = 7060091116371 :=
    certifiedMarkedConcat 13 64 2 175
      206338927408 6853752188963 7060091116371
      endpointMark13At64 totalAt66 (by decide)
  have totalAt62 : markedEndpointPart 13 62 179 = 7275013472568 :=
    certifiedMarkedConcat 13 62 2 177
      214922356197 7060091116371 7275013472568
      endpointMark13At62 totalAt64 (by decide)
  have totalAt60 : markedEndpointPart 13 60 181 = 7499084576841 :=
    certifiedMarkedConcat 13 60 2 179
      224071104273 7275013472568 7499084576841
      endpointMark13At60 totalAt62 (by decide)
  have totalAt56 : markedEndpointPart 13 56 185 = 7977229822505 :=
    certifiedMarkedConcat 13 56 4 181
      478145245664 7499084576841 7977229822505
      endpointMark13At56 totalAt60 (by decide)
  have totalAt52 : markedEndpointPart 13 52 189 = 8432292413252 :=
    certifiedMarkedConcat 13 52 4 185
      455062590747 7977229822505 8432292413252
      endpointMark13At52 totalAt56 (by decide)
  exact (markedEndpoint_whole 13).symm.trans totalAt52

private theorem endpointPairTotal13 : analyticPairWord 1 ⟨6, by decide⟩=285115668635 := by
  have totalAt684 : pairEndpointPart 1 ⟨6, by decide⟩ 684 1 = 19412250 :=
    endpointPair13At684
  have totalAt666 : pairEndpointPart 1 ⟨6, by decide⟩ 666 19 = 2889783888 :=
    (pairEndpoint_split 1 ⟨6, by decide⟩ 666 18 1).trans
      ((congrArg₂ (fun x y : ℤ => x+y) endpointPair13At666 totalAt684).trans (by decide))
  have totalAt648 : pairEndpointPart 1 ⟨6, by decide⟩ 648 37 = 5920849236 :=
    (pairEndpoint_split 1 ⟨6, by decide⟩ 648 18 19).trans
      ((congrArg₂ (fun x y : ℤ => x+y) endpointPair13At648 totalAt666).trans (by decide))
  have totalAt630 : pairEndpointPart 1 ⟨6, by decide⟩ 630 55 = 10224920854 :=
    (pairEndpoint_split 1 ⟨6, by decide⟩ 630 18 37).trans
      ((congrArg₂ (fun x y : ℤ => x+y) endpointPair13At630 totalAt648).trans (by decide))
  have totalAt612 : pairEndpointPart 1 ⟨6, by decide⟩ 612 73 = 14553090385 :=
    (pairEndpoint_split 1 ⟨6, by decide⟩ 612 18 55).trans
      ((congrArg₂ (fun x y : ℤ => x+y) endpointPair13At612 totalAt630).trans (by decide))
  have totalAt594 : pairEndpointPart 1 ⟨6, by decide⟩ 594 91 = 18409724733 :=
    (pairEndpoint_split 1 ⟨6, by decide⟩ 594 18 73).trans
      ((congrArg₂ (fun x y : ℤ => x+y) endpointPair13At594 totalAt612).trans (by decide))
  have totalAt576 : pairEndpointPart 1 ⟨6, by decide⟩ 576 109 = 24397511001 :=
    (pairEndpoint_split 1 ⟨6, by decide⟩ 576 18 91).trans
      ((congrArg₂ (fun x y : ℤ => x+y) endpointPair13At576 totalAt594).trans (by decide))
  have totalAt558 : pairEndpointPart 1 ⟨6, by decide⟩ 558 127 = 28194619613 :=
    (pairEndpoint_split 1 ⟨6, by decide⟩ 558 18 109).trans
      ((congrArg₂ (fun x y : ℤ => x+y) endpointPair13At558 totalAt576).trans (by decide))
  have totalAt540 : pairEndpointPart 1 ⟨6, by decide⟩ 540 145 = 35083957159 :=
    (pairEndpoint_split 1 ⟨6, by decide⟩ 540 18 127).trans
      ((congrArg₂ (fun x y : ℤ => x+y) endpointPair13At540 totalAt558).trans (by decide))
  have totalAt522 : pairEndpointPart 1 ⟨6, by decide⟩ 522 163 = 39447119226 :=
    (pairEndpoint_split 1 ⟨6, by decide⟩ 522 18 145).trans
      ((congrArg₂ (fun x y : ℤ => x+y) endpointPair13At522 totalAt540).trans (by decide))
  have totalAt504 : pairEndpointPart 1 ⟨6, by decide⟩ 504 181 = 45766015194 :=
    (pairEndpoint_split 1 ⟨6, by decide⟩ 504 18 163).trans
      ((congrArg₂ (fun x y : ℤ => x+y) endpointPair13At504 totalAt522).trans (by decide))
  have totalAt486 : pairEndpointPart 1 ⟨6, by decide⟩ 486 199 = 52640697572 :=
    (pairEndpoint_split 1 ⟨6, by decide⟩ 486 18 181).trans
      ((congrArg₂ (fun x y : ℤ => x+y) endpointPair13At486 totalAt504).trans (by decide))
  have totalAt468 : pairEndpointPart 1 ⟨6, by decide⟩ 468 217 = 57621825895 :=
    (pairEndpoint_split 1 ⟨6, by decide⟩ 468 18 199).trans
      ((congrArg₂ (fun x y : ℤ => x+y) endpointPair13At468 totalAt486).trans (by decide))
  have totalAt450 : pairEndpointPart 1 ⟨6, by decide⟩ 450 235 = 68836892115 :=
    (pairEndpoint_split 1 ⟨6, by decide⟩ 450 18 217).trans
      ((congrArg₂ (fun x y : ℤ => x+y) endpointPair13At450 totalAt468).trans (by decide))
  have totalAt432 : pairEndpointPart 1 ⟨6, by decide⟩ 432 253 = 71372016280 :=
    (pairEndpoint_split 1 ⟨6, by decide⟩ 432 18 235).trans
      ((congrArg₂ (fun x y : ℤ => x+y) endpointPair13At432 totalAt450).trans (by decide))
  have totalAt414 : pairEndpointPart 1 ⟨6, by decide⟩ 414 271 = 79421485239 :=
    (pairEndpoint_split 1 ⟨6, by decide⟩ 414 18 253).trans
      ((congrArg₂ (fun x y : ℤ => x+y) endpointPair13At414 totalAt432).trans (by decide))
  have totalAt396 : pairEndpointPart 1 ⟨6, by decide⟩ 396 289 = 88934850941 :=
    (pairEndpoint_split 1 ⟨6, by decide⟩ 396 18 271).trans
      ((congrArg₂ (fun x y : ℤ => x+y) endpointPair13At396 totalAt414).trans (by decide))
  have totalAt378 : pairEndpointPart 1 ⟨6, by decide⟩ 378 307 = 93375715703 :=
    (pairEndpoint_split 1 ⟨6, by decide⟩ 378 18 289).trans
      ((congrArg₂ (fun x y : ℤ => x+y) endpointPair13At378 totalAt396).trans (by decide))
  have totalAt360 : pairEndpointPart 1 ⟨6, by decide⟩ 360 325 = 103922631560 :=
    (pairEndpoint_split 1 ⟨6, by decide⟩ 360 18 307).trans
      ((congrArg₂ (fun x y : ℤ => x+y) endpointPair13At360 totalAt378).trans (by decide))
  have totalAt342 : pairEndpointPart 1 ⟨6, by decide⟩ 342 343 = 112515968206 :=
    (pairEndpoint_split 1 ⟨6, by decide⟩ 342 18 325).trans
      ((congrArg₂ (fun x y : ℤ => x+y) endpointPair13At342 totalAt360).trans (by decide))
  have totalAt324 : pairEndpointPart 1 ⟨6, by decide⟩ 324 361 = 117702105011 :=
    (pairEndpoint_split 1 ⟨6, by decide⟩ 324 18 343).trans
      ((congrArg₂ (fun x y : ℤ => x+y) endpointPair13At324 totalAt342).trans (by decide))
  have totalAt306 : pairEndpointPart 1 ⟨6, by decide⟩ 306 379 = 129200220052 :=
    (pairEndpoint_split 1 ⟨6, by decide⟩ 306 18 361).trans
      ((congrArg₂ (fun x y : ℤ => x+y) endpointPair13At306 totalAt324).trans (by decide))
  have totalAt288 : pairEndpointPart 1 ⟨6, by decide⟩ 288 397 = 139347816731 :=
    (pairEndpoint_split 1 ⟨6, by decide⟩ 288 18 379).trans
      ((congrArg₂ (fun x y : ℤ => x+y) endpointPair13At288 totalAt306).trans (by decide))
  have totalAt270 : pairEndpointPart 1 ⟨6, by decide⟩ 270 415 = 144482085749 :=
    (pairEndpoint_split 1 ⟨6, by decide⟩ 270 18 397).trans
      ((congrArg₂ (fun x y : ℤ => x+y) endpointPair13At270 totalAt288).trans (by decide))
  have totalAt252 : pairEndpointPart 1 ⟨6, by decide⟩ 252 433 = 155849918358 :=
    (pairEndpoint_split 1 ⟨6, by decide⟩ 252 18 415).trans
      ((congrArg₂ (fun x y : ℤ => x+y) endpointPair13At252 totalAt270).trans (by decide))
  have totalAt234 : pairEndpointPart 1 ⟨6, by decide⟩ 234 451 = 167948698955 :=
    (pairEndpoint_split 1 ⟨6, by decide⟩ 234 18 433).trans
      ((congrArg₂ (fun x y : ℤ => x+y) endpointPair13At234 totalAt252).trans (by decide))
  have totalAt216 : pairEndpointPart 1 ⟨6, by decide⟩ 216 469 = 172357227194 :=
    (pairEndpoint_split 1 ⟨6, by decide⟩ 216 18 451).trans
      ((congrArg₂ (fun x y : ℤ => x+y) endpointPair13At216 totalAt234).trans (by decide))
  have totalAt198 : pairEndpointPart 1 ⟨6, by decide⟩ 198 487 = 182740244739 :=
    (pairEndpoint_split 1 ⟨6, by decide⟩ 198 18 469).trans
      ((congrArg₂ (fun x y : ℤ => x+y) endpointPair13At198 totalAt216).trans (by decide))
  have totalAt180 : pairEndpointPart 1 ⟨6, by decide⟩ 180 505 = 198418308300 :=
    (pairEndpoint_split 1 ⟨6, by decide⟩ 180 18 487).trans
      ((congrArg₂ (fun x y : ℤ => x+y) endpointPair13At180 totalAt198).trans (by decide))
  have totalAt162 : pairEndpointPart 1 ⟨6, by decide⟩ 162 523 = 201862508730 :=
    (pairEndpoint_split 1 ⟨6, by decide⟩ 162 18 505).trans
      ((congrArg₂ (fun x y : ℤ => x+y) endpointPair13At162 totalAt180).trans (by decide))
  have totalAt144 : pairEndpointPart 1 ⟨6, by decide⟩ 144 541 = 211085854128 :=
    (pairEndpoint_split 1 ⟨6, by decide⟩ 144 18 523).trans
      ((congrArg₂ (fun x y : ℤ => x+y) endpointPair13At144 totalAt162).trans (by decide))
  have totalAt126 : pairEndpointPart 1 ⟨6, by decide⟩ 126 559 = 227669343717 :=
    (pairEndpoint_split 1 ⟨6, by decide⟩ 126 18 541).trans
      ((congrArg₂ (fun x y : ℤ => x+y) endpointPair13At126 totalAt144).trans (by decide))
  have totalAt108 : pairEndpointPart 1 ⟨6, by decide⟩ 108 577 = 233199155210 :=
    (pairEndpoint_split 1 ⟨6, by decide⟩ 108 18 559).trans
      ((congrArg₂ (fun x y : ℤ => x+y) endpointPair13At108 totalAt126).trans (by decide))
  have totalAt90 : pairEndpointPart 1 ⟨6, by decide⟩ 90 595 = 240555745571 :=
    (pairEndpoint_split 1 ⟨6, by decide⟩ 90 18 577).trans
      ((congrArg₂ (fun x y : ℤ => x+y) endpointPair13At90 totalAt108).trans (by decide))
  have totalAt72 : pairEndpointPart 1 ⟨6, by decide⟩ 72 613 = 254726540877 :=
    (pairEndpoint_split 1 ⟨6, by decide⟩ 72 18 595).trans
      ((congrArg₂ (fun x y : ℤ => x+y) endpointPair13At72 totalAt90).trans (by decide))
  have totalAt54 : pairEndpointPart 1 ⟨6, by decide⟩ 54 631 = 266544246536 :=
    (pairEndpoint_split 1 ⟨6, by decide⟩ 54 18 613).trans
      ((congrArg₂ (fun x y : ℤ => x+y) endpointPair13At54 totalAt72).trans (by decide))
  have totalAt36 : pairEndpointPart 1 ⟨6, by decide⟩ 36 649 = 269277192347 :=
    (pairEndpoint_split 1 ⟨6, by decide⟩ 36 18 631).trans
      ((congrArg₂ (fun x y : ℤ => x+y) endpointPair13At36 totalAt54).trans (by decide))
  have totalAt18 : pairEndpointPart 1 ⟨6, by decide⟩ 18 667 = 275161637863 :=
    (pairEndpoint_split 1 ⟨6, by decide⟩ 18 18 649).trans
      ((congrArg₂ (fun x y : ℤ => x+y) endpointPair13At18 totalAt36).trans (by decide))
  have totalAt0 : pairEndpointPart 1 ⟨6, by decide⟩ 0 685 = 285115668635 :=
    (pairEndpoint_split 1 ⟨6, by decide⟩ 0 18 667).trans
      ((congrArg₂ (fun x y : ℤ => x+y) endpointPair13At0 totalAt18).trans (by decide))
  exact (pairEndpoint_whole 1 ⟨6, by decide⟩).symm.trans totalAt0

private theorem checkedCost13 : signedEndpointCost 1 ⟨6, by decide⟩=8627860172549403 := by
  change (1059:ℤ)*((analyticMarkedFor packedPower 13:ℤ)-analyticPairWord 1 ⟨6, by decide⟩)=8627860172549403
  exact (congrArg₂ (fun mark : ℕ => fun refund : ℤ => (1059:ℤ)*((mark:ℤ)-refund))
    endpointMarkTotal13 endpointPairTotal13).trans (by decide)

theorem verified {n : ℕ} (lo : 2^2153 ≤ (n^2+2*n)^4) (hi : (n^2+2*n)^4 < 2^2168) : HoldsAt n :=
  of_four_signed_costs checkedCost0.le checkedCost14.le checkedCost1.le checkedCost13.le lo hi

def intervalStop : ℕ := 3794275180128377091639574036764685364535950857523710002444946112771297432041422848

set_option exponentiation.threshold 10000000 in
theorem holdsAt_interval {n : ℕ} (lo : 1034421605947464648941022725226666719968470392715309972967887355356312583805922620 ≤ n) (hi : n < intervalStop) : HoldsAt n := by
  have monotone {x y : ℕ} (h : x ≤ y) : (x^2+2*x)^4 ≤ (y^2+2*y)^4 :=
    Nat.pow_le_pow_left (Nat.add_le_add (Nat.pow_le_pow_left h 2) (Nat.mul_le_mul_left 2 h)) 4
  have first : 2^2153 ≤ ((1034421605947464648941022725226666719968470392715309972967887355356312583805922620:ℕ)^2+2*(1034421605947464648941022725226666719968470392715309972967887355356312583805922620:ℕ))^4 := by decide +kernel
  have last : ((3794275180128377091639574036764685364535950857523710002444946112771297432041422847:ℕ)^2+2*3794275180128377091639574036764685364535950857523710002444946112771297432041422847)^4 < 2^2168 := by decide +kernel
  have inside : n ≤ 3794275180128377091639574036764685364535950857523710002444946112771297432041422847 := Nat.le_of_lt_succ hi
  exact verified (first.trans (monotone lo)) ((monotone inside).trans_lt last)

#print axioms verified
#print axioms holdsAt_interval

end OppermannP2.AdaptiveD9CompactBand2153Through2168
