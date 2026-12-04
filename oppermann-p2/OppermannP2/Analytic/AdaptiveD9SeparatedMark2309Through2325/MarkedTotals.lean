import OppermannP2.Analytic.AdaptiveD9SeparatedMark2309Through2325.MarkedEndpoint0
import OppermannP2.Analytic.AdaptiveD9SeparatedMark2309Through2325.MarkedEndpoint7
import OppermannP2.Analytic.AdaptiveD9SeparatedMark2309Through2325.MarkedEndpoint14
import OppermannP2.Analytic.AdaptiveD9SeparatedMark2309Through2325.MarkedEndpoint20
import OppermannP2.Analytic.AdaptiveD9SeparatedMark2309Through2325.MarkedEndpoint26
import OppermannP2.Analytic.AdaptiveD9SeparatedMark2309Through2325.MarkedEndpoint32
import OppermannP2.Analytic.AdaptiveD9SeparatedMark2309Through2325.MarkedEndpoint38
import OppermannP2.Analytic.AdaptiveD9SeparatedMark2309Through2325.MarkedEndpoint44
import OppermannP2.Analytic.AdaptiveD9SeparatedMark2309Through2325.MarkedEndpoint50
import OppermannP2.Analytic.AdaptiveD9SeparatedMark2309Through2325.MarkedEndpoint56
import OppermannP2.Analytic.AdaptiveD9SeparatedMark2309Through2325.MarkedEndpoint62
import OppermannP2.Analytic.AdaptiveD9SeparatedMark2309Through2325.MarkedEndpoint69
import OppermannP2.Analytic.AdaptiveD9SeparatedMark2309Through2325.MarkedEndpoint76
import OppermannP2.Analytic.AdaptiveD9SeparatedMark2309Through2325.MarkedEndpoint83
import OppermannP2.Analytic.AdaptiveD9SeparatedMark2309Through2325.MarkedEndpoint90
import OppermannP2.Analytic.AdaptiveD9SeparatedMark2309Through2325.MarkedEndpoint97
import OppermannP2.Analytic.AdaptiveD9SeparatedMark2309Through2325.MarkedEndpoint104
import OppermannP2.Analytic.AdaptiveD9SeparatedMark2309Through2325.MarkedEndpoint111
import OppermannP2.Analytic.AdaptiveD9SeparatedMark2309Through2325.MarkedEndpoint118
import OppermannP2.Analytic.AdaptiveD9SeparatedMark2309Through2325.MarkedEndpoint125
import OppermannP2.Analytic.AdaptiveD9SeparatedMark2309Through2325.MarkedEndpoint132
import OppermannP2.Analytic.AdaptiveD9SeparatedMark2309Through2325.MarkedEndpoint138
import OppermannP2.Analytic.AdaptiveD9SeparatedMark2309Through2325.MarkedEndpoint144
import OppermannP2.Analytic.AdaptiveD9SeparatedMark2309Through2325.MarkedEndpoint150
import OppermannP2.Analytic.AdaptiveD9SeparatedMark2309Through2325.MarkedEndpoint156
import OppermannP2.Analytic.AdaptiveD9SeparatedMark2309Through2325.MarkedEndpoint162
import OppermannP2.Analytic.AdaptiveD9SeparatedMark2309Through2325.MarkedEndpoint168
import OppermannP2.Analytic.AdaptiveD9SeparatedMark2309Through2325.MarkedEndpoint174
import OppermannP2.Analytic.AdaptiveD9SeparatedMark2309Through2325.MarkedEndpoint181
import OppermannP2.Analytic.AdaptiveD9SeparatedMark2309Through2325.MarkedEndpoint190

namespace OppermannP2.AdaptiveD9SeparatedMark2309Through2325

set_option Elab.async false
set_option maxRecDepth 60000
set_option maxHeartbeats 0

noncomputable section

private theorem certifiedMarkedConcat (k : Fin 16)
    (start count tail firstAmount nextAmount total : ℕ)
    (first : markedEndpointPart k start count=firstAmount)
    (next : markedEndpointPart k (start+count) tail=nextAmount)
    (sum : firstAmount+nextAmount=total) : markedEndpointPart k start (count+tail)=total := by
  calc
    _ = markedEndpointPart k start count+markedEndpointPart k (start+count) tail :=
      markedEndpoint_split k start count tail
    _ = firstAmount+nextAmount := congrArg₂ (fun x y : ℕ => x+y) first next
    _ = total := sum

theorem endpoint0 : analyticMarkedFor packedPower ⟨0,by decide⟩=8287294205378 := by
  have totalAt190 : markedEndpointPart ⟨0,by decide⟩ 249 14=219117382987 :=
    mark0_190
  have totalAt181 : markedEndpointPart ⟨0,by decide⟩ 240 23=361043397183 :=
    certifiedMarkedConcat ⟨0,by decide⟩ 240 9 14 141926014196 219117382987 361043397183 mark0_181 totalAt190 (by decide)
  have totalAt174 : markedEndpointPart ⟨0,by decide⟩ 233 30=473150351420 :=
    certifiedMarkedConcat ⟨0,by decide⟩ 233 7 23 112106954237 361043397183 473150351420 mark0_174 totalAt181 (by decide)
  have totalAt168 : markedEndpointPart ⟨0,by decide⟩ 227 36=571207390339 :=
    certifiedMarkedConcat ⟨0,by decide⟩ 227 6 30 98057038919 473150351420 571207390339 mark0_168 totalAt174 (by decide)
  have totalAt162 : markedEndpointPart ⟨0,by decide⟩ 221 42=676564395786 :=
    certifiedMarkedConcat ⟨0,by decide⟩ 221 6 36 105357005447 571207390339 676564395786 mark0_162 totalAt168 (by decide)
  have totalAt156 : markedEndpointPart ⟨0,by decide⟩ 215 48=791542808411 :=
    certifiedMarkedConcat ⟨0,by decide⟩ 215 6 42 114978412625 676564395786 791542808411 mark0_156 totalAt162 (by decide)
  have totalAt150 : markedEndpointPart ⟨0,by decide⟩ 209 54=915613509892 :=
    certifiedMarkedConcat ⟨0,by decide⟩ 209 6 48 124070701481 791542808411 915613509892 mark0_150 totalAt156 (by decide)
  have totalAt144 : markedEndpointPart ⟨0,by decide⟩ 203 60=1048397397692 :=
    certifiedMarkedConcat ⟨0,by decide⟩ 203 6 54 132783887800 915613509892 1048397397692 mark0_144 totalAt150 (by decide)
  have totalAt138 : markedEndpointPart ⟨0,by decide⟩ 197 66=1189893519194 :=
    certifiedMarkedConcat ⟨0,by decide⟩ 197 6 60 141496121502 1048397397692 1189893519194 mark0_138 totalAt144 (by decide)
  have totalAt132 : markedEndpointPart ⟨0,by decide⟩ 191 72=1340339987030 :=
    certifiedMarkedConcat ⟨0,by decide⟩ 191 6 66 150446467836 1189893519194 1340339987030 mark0_132 totalAt138 (by decide)
  have totalAt125 : markedEndpointPart ⟨0,by decide⟩ 184 79=1527497310027 :=
    certifiedMarkedConcat ⟨0,by decide⟩ 184 7 72 187157322997 1340339987030 1527497310027 mark0_125 totalAt132 (by decide)
  have totalAt118 : markedEndpointPart ⟨0,by decide⟩ 177 86=1727291096489 :=
    certifiedMarkedConcat ⟨0,by decide⟩ 177 7 79 199793786462 1527497310027 1727291096489 mark0_118 totalAt125 (by decide)
  have totalAt111 : markedEndpointPart ⟨0,by decide⟩ 170 93=1940596473409 :=
    certifiedMarkedConcat ⟨0,by decide⟩ 170 7 86 213305376920 1727291096489 1940596473409 mark0_111 totalAt118 (by decide)
  have totalAt104 : markedEndpointPart ⟨0,by decide⟩ 163 100=2168026633949 :=
    certifiedMarkedConcat ⟨0,by decide⟩ 163 7 93 227430160540 1940596473409 2168026633949 mark0_104 totalAt111 (by decide)
  have totalAt97 : markedEndpointPart ⟨0,by decide⟩ 156 107=2410347163551 :=
    certifiedMarkedConcat ⟨0,by decide⟩ 156 7 100 242320529602 2168026633949 2410347163551 mark0_97 totalAt104 (by decide)
  have totalAt90 : markedEndpointPart ⟨0,by decide⟩ 149 114=2668037250544 :=
    certifiedMarkedConcat ⟨0,by decide⟩ 149 7 107 257690086993 2410347163551 2668037250544 mark0_90 totalAt97 (by decide)
  have totalAt83 : markedEndpointPart ⟨0,by decide⟩ 142 121=2938059117937 :=
    certifiedMarkedConcat ⟨0,by decide⟩ 142 7 114 270021867393 2668037250544 2938059117937 mark0_83 totalAt90 (by decide)
  have totalAt76 : markedEndpointPart ⟨0,by decide⟩ 135 128=3221029830114 :=
    certifiedMarkedConcat ⟨0,by decide⟩ 135 7 121 282970712177 2938059117937 3221029830114 mark0_76 totalAt83 (by decide)
  have totalAt69 : markedEndpointPart ⟨0,by decide⟩ 128 135=3518487612141 :=
    certifiedMarkedConcat ⟨0,by decide⟩ 128 7 128 297457782027 3221029830114 3518487612141 mark0_69 totalAt76 (by decide)
  have totalAt62 : markedEndpointPart ⟨0,by decide⟩ 121 142=3833713226007 :=
    certifiedMarkedConcat ⟨0,by decide⟩ 121 7 135 315225613866 3518487612141 3833713226007 mark0_62 totalAt69 (by decide)
  have totalAt56 : markedEndpointPart ⟨0,by decide⟩ 115 148=4121602350467 :=
    certifiedMarkedConcat ⟨0,by decide⟩ 115 6 142 287889124460 3833713226007 4121602350467 mark0_56 totalAt62 (by decide)
  have totalAt50 : markedEndpointPart ⟨0,by decide⟩ 109 154=4429121156348 :=
    certifiedMarkedConcat ⟨0,by decide⟩ 109 6 148 307518805881 4121602350467 4429121156348 mark0_50 totalAt56 (by decide)
  have totalAt44 : markedEndpointPart ⟨0,by decide⟩ 103 160=4759641161892 :=
    certifiedMarkedConcat ⟨0,by decide⟩ 103 6 154 330520005544 4429121156348 4759641161892 mark0_44 totalAt50 (by decide)
  have totalAt38 : markedEndpointPart ⟨0,by decide⟩ 97 166=5116887369277 :=
    certifiedMarkedConcat ⟨0,by decide⟩ 97 6 160 357246207385 4759641161892 5116887369277 mark0_38 totalAt44 (by decide)
  have totalAt32 : markedEndpointPart ⟨0,by decide⟩ 91 172=5505263425579 :=
    certifiedMarkedConcat ⟨0,by decide⟩ 91 6 166 388376056302 5116887369277 5505263425579 mark0_32 totalAt38 (by decide)
  have totalAt26 : markedEndpointPart ⟨0,by decide⟩ 85 178=5929862796909 :=
    certifiedMarkedConcat ⟨0,by decide⟩ 85 6 172 424599371330 5505263425579 5929862796909 mark0_26 totalAt32 (by decide)
  have totalAt20 : markedEndpointPart ⟨0,by decide⟩ 79 184=6397368144729 :=
    certifiedMarkedConcat ⟨0,by decide⟩ 79 6 178 467505347820 5929862796909 6397368144729 mark0_20 totalAt26 (by decide)
  have totalAt14 : markedEndpointPart ⟨0,by decide⟩ 73 190=6915555895544 :=
    certifiedMarkedConcat ⟨0,by decide⟩ 73 6 184 518187750815 6397368144729 6915555895544 mark0_14 totalAt20 (by decide)
  have totalAt7 : markedEndpointPart ⟨0,by decide⟩ 66 197=7596148741001 :=
    certifiedMarkedConcat ⟨0,by decide⟩ 66 7 190 680592845457 6915555895544 7596148741001 mark0_7 totalAt14 (by decide)
  have totalAt0 : markedEndpointPart ⟨0,by decide⟩ 59 204=8287294205378 :=
    certifiedMarkedConcat ⟨0,by decide⟩ 59 7 197 691145464377 7596148741001 8287294205378 mark0_0 totalAt7 (by decide)
  exact (markedEndpoint_whole ⟨0,by decide⟩).symm.trans totalAt0

theorem endpoint1 : analyticMarkedFor packedPower ⟨1,by decide⟩=8277970568112 := by
  have totalAt190 : markedEndpointPart ⟨1,by decide⟩ 249 14=217271427252 :=
    mark1_190
  have totalAt181 : markedEndpointPart ⟨1,by decide⟩ 240 23=358380941928 :=
    certifiedMarkedConcat ⟨1,by decide⟩ 240 9 14 141109514676 217271427252 358380941928 mark1_181 totalAt190 (by decide)
  have totalAt174 : markedEndpointPart ⟨1,by decide⟩ 233 30=469939125558 :=
    certifiedMarkedConcat ⟨1,by decide⟩ 233 7 23 111558183630 358380941928 469939125558 mark1_174 totalAt181 (by decide)
  have totalAt168 : markedEndpointPart ⟨1,by decide⟩ 227 36=567703883229 :=
    certifiedMarkedConcat ⟨1,by decide⟩ 227 6 30 97764757671 469939125558 567703883229 mark1_168 totalAt174 (by decide)
  have totalAt162 : markedEndpointPart ⟨1,by decide⟩ 221 42=672889565687 :=
    certifiedMarkedConcat ⟨1,by decide⟩ 221 6 36 105185682458 567703883229 672889565687 mark1_162 totalAt168 (by decide)
  have totalAt156 : markedEndpointPart ⟨1,by decide⟩ 215 48=787677084780 :=
    certifiedMarkedConcat ⟨1,by decide⟩ 215 6 42 114787519093 672889565687 787677084780 mark1_156 totalAt162 (by decide)
  have totalAt150 : markedEndpointPart ⟨1,by decide⟩ 209 54=911522072842 :=
    certifiedMarkedConcat ⟨1,by decide⟩ 209 6 48 123844988062 787677084780 911522072842 mark1_150 totalAt156 (by decide)
  have totalAt144 : markedEndpointPart ⟨1,by decide⟩ 203 60=1044077811368 :=
    certifiedMarkedConcat ⟨1,by decide⟩ 203 6 54 132555738526 911522072842 1044077811368 mark1_144 totalAt150 (by decide)
  have totalAt138 : markedEndpointPart ⟨1,by decide⟩ 197 66=1185351306248 :=
    certifiedMarkedConcat ⟨1,by decide⟩ 197 6 60 141273494880 1044077811368 1185351306248 mark1_138 totalAt144 (by decide)
  have totalAt132 : markedEndpointPart ⟨1,by decide⟩ 191 72=1335561390348 :=
    certifiedMarkedConcat ⟨1,by decide⟩ 191 6 66 150210084100 1185351306248 1335561390348 mark1_132 totalAt138 (by decide)
  have totalAt125 : markedEndpointPart ⟨1,by decide⟩ 184 79=1522419833617 :=
    certifiedMarkedConcat ⟨1,by decide⟩ 184 7 72 186858443269 1335561390348 1522419833617 mark1_125 totalAt132 (by decide)
  have totalAt118 : markedEndpointPart ⟨1,by decide⟩ 177 86=1721950018224 :=
    certifiedMarkedConcat ⟨1,by decide⟩ 177 7 79 199530184607 1522419833617 1721950018224 mark1_118 totalAt125 (by decide)
  have totalAt111 : markedEndpointPart ⟨1,by decide⟩ 170 93=1934961862800 :=
    certifiedMarkedConcat ⟨1,by decide⟩ 170 7 86 213011844576 1721950018224 1934961862800 mark1_111 totalAt118 (by decide)
  have totalAt104 : markedEndpointPart ⟨1,by decide⟩ 163 100=2162088134055 :=
    certifiedMarkedConcat ⟨1,by decide⟩ 163 7 93 227126271255 1934961862800 2162088134055 mark1_104 totalAt111 (by decide)
  have totalAt97 : markedEndpointPart ⟨1,by decide⟩ 156 107=2404098369043 :=
    certifiedMarkedConcat ⟨1,by decide⟩ 156 7 100 242010234988 2162088134055 2404098369043 mark1_97 totalAt104 (by decide)
  have totalAt90 : markedEndpointPart ⟨1,by decide⟩ 149 114=2661394598352 :=
    certifiedMarkedConcat ⟨1,by decide⟩ 149 7 107 257296229309 2404098369043 2661394598352 mark1_90 totalAt97 (by decide)
  have totalAt83 : markedEndpointPart ⟨1,by decide⟩ 142 121=2931031730927 :=
    certifiedMarkedConcat ⟨1,by decide⟩ 142 7 114 269637132575 2661394598352 2931031730927 mark1_83 totalAt90 (by decide)
  have totalAt76 : markedEndpointPart ⟨1,by decide⟩ 135 128=3213623734735 :=
    certifiedMarkedConcat ⟨1,by decide⟩ 135 7 121 282592003808 2931031730927 3213623734735 mark1_76 totalAt83 (by decide)
  have totalAt69 : markedEndpointPart ⟨1,by decide⟩ 128 135=3510717705297 :=
    certifiedMarkedConcat ⟨1,by decide⟩ 128 7 128 297093970562 3213623734735 3510717705297 mark1_69 totalAt76 (by decide)
  have totalAt62 : markedEndpointPart ⟨1,by decide⟩ 121 142=3825636306577 :=
    certifiedMarkedConcat ⟨1,by decide⟩ 121 7 135 314918601280 3510717705297 3825636306577 mark1_62 totalAt69 (by decide)
  have totalAt56 : markedEndpointPart ⟨1,by decide⟩ 115 148=4113304511289 :=
    certifiedMarkedConcat ⟨1,by decide⟩ 115 6 142 287668204712 3825636306577 4113304511289 mark1_56 totalAt62 (by decide)
  have totalAt50 : markedEndpointPart ⟨1,by decide⟩ 109 154=4420633579737 :=
    certifiedMarkedConcat ⟨1,by decide⟩ 109 6 148 307329068448 4113304511289 4420633579737 mark1_50 totalAt56 (by decide)
  have totalAt44 : markedEndpointPart ⟨1,by decide⟩ 103 160=4750991667211 :=
    certifiedMarkedConcat ⟨1,by decide⟩ 103 6 154 330358087474 4420633579737 4750991667211 mark1_44 totalAt50 (by decide)
  have totalAt38 : markedEndpointPart ⟨1,by decide⟩ 97 166=5108108241487 :=
    certifiedMarkedConcat ⟨1,by decide⟩ 97 6 160 357116574276 4750991667211 5108108241487 mark1_38 totalAt44 (by decide)
  have totalAt32 : markedEndpointPart ⟨1,by decide⟩ 91 172=5496362599544 :=
    certifiedMarkedConcat ⟨1,by decide⟩ 91 6 166 388254358057 5108108241487 5496362599544 mark1_32 totalAt38 (by decide)
  have totalAt26 : markedEndpointPart ⟨1,by decide⟩ 85 178=5920854321657 :=
    certifiedMarkedConcat ⟨1,by decide⟩ 85 6 172 424491722113 5496362599544 5920854321657 mark1_26 totalAt32 (by decide)
  have totalAt20 : markedEndpointPart ⟨1,by decide⟩ 79 184=6388280295475 :=
    certifiedMarkedConcat ⟨1,by decide⟩ 79 6 178 467425973818 5920854321657 6388280295475 mark1_20 totalAt26 (by decide)
  have totalAt14 : markedEndpointPart ⟨1,by decide⟩ 73 190=6906395312305 :=
    certifiedMarkedConcat ⟨1,by decide⟩ 73 6 184 518115016830 6388280295475 6906395312305 mark1_14 totalAt20 (by decide)
  have totalAt7 : markedEndpointPart ⟨1,by decide⟩ 66 197=7586904233105 :=
    certifiedMarkedConcat ⟨1,by decide⟩ 66 7 190 680508920800 6906395312305 7586904233105 mark1_7 totalAt14 (by decide)
  have totalAt0 : markedEndpointPart ⟨1,by decide⟩ 59 204=8277970568112 :=
    certifiedMarkedConcat ⟨1,by decide⟩ 59 7 197 691066335007 7586904233105 8277970568112 mark1_0 totalAt7 (by decide)
  exact (markedEndpoint_whole ⟨1,by decide⟩).symm.trans totalAt0

theorem endpoint14 : analyticMarkedFor packedPower ⟨14,by decide⟩=8274491596834 := by
  have totalAt190 : markedEndpointPart ⟨14,by decide⟩ 249 14=216538371077 :=
    mark14_190
  have totalAt181 : markedEndpointPart ⟨14,by decide⟩ 240 23=357089930869 :=
    certifiedMarkedConcat ⟨14,by decide⟩ 240 9 14 140551559792 216538371077 357089930869 mark14_181 totalAt190 (by decide)
  have totalAt174 : markedEndpointPart ⟨14,by decide⟩ 233 30=468044918650 :=
    certifiedMarkedConcat ⟨14,by decide⟩ 233 7 23 110954987781 357089930869 468044918650 mark14_174 totalAt181 (by decide)
  have totalAt168 : markedEndpointPart ⟨14,by decide⟩ 227 36=566218685037 :=
    certifiedMarkedConcat ⟨14,by decide⟩ 227 6 30 98173766387 468044918650 566218685037 mark14_168 totalAt174 (by decide)
  have totalAt162 : markedEndpointPart ⟨14,by decide⟩ 221 42=672487807233 :=
    certifiedMarkedConcat ⟨14,by decide⟩ 221 6 36 106269122196 566218685037 672487807233 mark14_162 totalAt168 (by decide)
  have totalAt156 : markedEndpointPart ⟨14,by decide⟩ 215 48=788116208120 :=
    certifiedMarkedConcat ⟨14,by decide⟩ 215 6 42 115628400887 672487807233 788116208120 mark14_156 totalAt162 (by decide)
  have totalAt150 : markedEndpointPart ⟨14,by decide⟩ 209 54=912438107775 :=
    certifiedMarkedConcat ⟨14,by decide⟩ 209 6 48 124321899655 788116208120 912438107775 mark14_150 totalAt156 (by decide)
  have totalAt144 : markedEndpointPart ⟨14,by decide⟩ 203 60=1045359275669 :=
    certifiedMarkedConcat ⟨14,by decide⟩ 203 6 54 132921167894 912438107775 1045359275669 mark14_144 totalAt150 (by decide)
  have totalAt138 : markedEndpointPart ⟨14,by decide⟩ 197 66=1186953712109 :=
    certifiedMarkedConcat ⟨14,by decide⟩ 197 6 60 141594436440 1045359275669 1186953712109 mark14_138 totalAt144 (by decide)
  have totalAt132 : markedEndpointPart ⟨14,by decide⟩ 191 72=1337290716173 :=
    certifiedMarkedConcat ⟨14,by decide⟩ 191 6 66 150337004064 1186953712109 1337290716173 mark14_132 totalAt138 (by decide)
  have totalAt125 : markedEndpointPart ⟨14,by decide⟩ 184 79=1524014220636 :=
    certifiedMarkedConcat ⟨14,by decide⟩ 184 7 72 186723504463 1337290716173 1524014220636 mark14_125 totalAt132 (by decide)
  have totalAt118 : markedEndpointPart ⟨14,by decide⟩ 177 86=1723600330722 :=
    certifiedMarkedConcat ⟨14,by decide⟩ 177 7 79 199586110086 1524014220636 1723600330722 mark14_118 totalAt125 (by decide)
  have totalAt111 : markedEndpointPart ⟨14,by decide⟩ 170 93=1936338185747 :=
    certifiedMarkedConcat ⟨14,by decide⟩ 170 7 86 212737855025 1723600330722 1936338185747 mark14_111 totalAt118 (by decide)
  have totalAt104 : markedEndpointPart ⟨14,by decide⟩ 163 100=2163025771892 :=
    certifiedMarkedConcat ⟨14,by decide⟩ 163 7 93 226687586145 1936338185747 2163025771892 mark14_104 totalAt111 (by decide)
  have totalAt97 : markedEndpointPart ⟨14,by decide⟩ 156 107=2404470386268 :=
    certifiedMarkedConcat ⟨14,by decide⟩ 156 7 100 241444614376 2163025771892 2404470386268 mark14_97 totalAt104 (by decide)
  have totalAt90 : markedEndpointPart ⟨14,by decide⟩ 149 114=2660447768199 :=
    certifiedMarkedConcat ⟨14,by decide⟩ 149 7 107 255977381931 2404470386268 2660447768199 mark14_90 totalAt97 (by decide)
  have totalAt83 : markedEndpointPart ⟨14,by decide⟩ 142 121=2928748139584 :=
    certifiedMarkedConcat ⟨14,by decide⟩ 142 7 114 268300371385 2660447768199 2928748139584 mark14_83 totalAt90 (by decide)
  have totalAt76 : markedEndpointPart ⟨14,by decide⟩ 135 128=3209956485171 :=
    certifiedMarkedConcat ⟨14,by decide⟩ 135 7 121 281208345587 2928748139584 3209956485171 mark14_76 totalAt83 (by decide)
  have totalAt69 : markedEndpointPart ⟨14,by decide⟩ 128 135=3505709663761 :=
    certifiedMarkedConcat ⟨14,by decide⟩ 128 7 128 295753178590 3209956485171 3505709663761 mark14_69 totalAt76 (by decide)
  have totalAt62 : markedEndpointPart ⟨14,by decide⟩ 121 142=3819686148657 :=
    certifiedMarkedConcat ⟨14,by decide⟩ 121 7 135 313976484896 3505709663761 3819686148657 mark14_62 totalAt69 (by decide)
  have totalAt56 : markedEndpointPart ⟨14,by decide⟩ 115 148=4106852558595 :=
    certifiedMarkedConcat ⟨14,by decide⟩ 115 6 142 287166409938 3819686148657 4106852558595 mark14_56 totalAt62 (by decide)
  have totalAt50 : markedEndpointPart ⟨14,by decide⟩ 109 154=4413903356246 :=
    certifiedMarkedConcat ⟨14,by decide⟩ 109 6 148 307050797651 4106852558595 4413903356246 mark14_50 totalAt56 (by decide)
  have totalAt44 : markedEndpointPart ⟨14,by decide⟩ 103 160=4744184641461 :=
    certifiedMarkedConcat ⟨14,by decide⟩ 103 6 154 330281285215 4413903356246 4744184641461 mark14_44 totalAt50 (by decide)
  have totalAt38 : markedEndpointPart ⟨14,by decide⟩ 97 166=5101466621902 :=
    certifiedMarkedConcat ⟨14,by decide⟩ 97 6 160 357281980441 4744184641461 5101466621902 mark14_38 totalAt44 (by decide)
  have totalAt32 : markedEndpointPart ⟨14,by decide⟩ 91 172=5489938077865 :=
    certifiedMarkedConcat ⟨14,by decide⟩ 91 6 166 388471455963 5101466621902 5489938077865 mark14_32 totalAt38 (by decide)
  have totalAt26 : markedEndpointPart ⟨14,by decide⟩ 85 178=5914768853844 :=
    certifiedMarkedConcat ⟨14,by decide⟩ 85 6 172 424830775979 5489938077865 5914768853844 mark14_26 totalAt32 (by decide)
  have totalAt20 : markedEndpointPart ⟨14,by decide⟩ 79 184=6382779451904 :=
    certifiedMarkedConcat ⟨14,by decide⟩ 79 6 178 468010598060 5914768853844 6382779451904 mark14_20 totalAt26 (by decide)
  have totalAt14 : markedEndpointPart ⟨14,by decide⟩ 73 190=6901532724519 :=
    certifiedMarkedConcat ⟨14,by decide⟩ 73 6 184 518753272615 6382779451904 6901532724519 mark14_14 totalAt20 (by decide)
  have totalAt7 : markedEndpointPart ⟨14,by decide⟩ 66 197=7582790524686 :=
    certifiedMarkedConcat ⟨14,by decide⟩ 66 7 190 681257800167 6901532724519 7582790524686 mark14_7 totalAt14 (by decide)
  have totalAt0 : markedEndpointPart ⟨14,by decide⟩ 59 204=8274491596834 :=
    certifiedMarkedConcat ⟨14,by decide⟩ 59 7 197 691701072148 7582790524686 8274491596834 mark14_0 totalAt7 (by decide)
  exact (markedEndpoint_whole ⟨14,by decide⟩).symm.trans totalAt0

theorem endpoint15 : analyticMarkedFor packedPower ⟨15,by decide⟩=8271303985220 := by
  have totalAt190 : markedEndpointPart ⟨15,by decide⟩ 249 14=215962366349 :=
    mark15_190
  have totalAt181 : markedEndpointPart ⟨15,by decide⟩ 240 23=356261338661 :=
    certifiedMarkedConcat ⟨15,by decide⟩ 240 9 14 140298972312 215962366349 356261338661 mark15_181 totalAt190 (by decide)
  have totalAt174 : markedEndpointPart ⟨15,by decide⟩ 233 30=467047809494 :=
    certifiedMarkedConcat ⟨15,by decide⟩ 233 7 23 110786470833 356261338661 467047809494 mark15_174 totalAt181 (by decide)
  have totalAt168 : markedEndpointPart ⟨15,by decide⟩ 227 36=565127445882 :=
    certifiedMarkedConcat ⟨15,by decide⟩ 227 6 30 98079636388 467047809494 565127445882 mark15_168 totalAt174 (by decide)
  have totalAt162 : markedEndpointPart ⟨15,by decide⟩ 221 42=671330206591 :=
    certifiedMarkedConcat ⟨15,by decide⟩ 221 6 36 106202760709 565127445882 671330206591 mark15_162 totalAt168 (by decide)
  have totalAt156 : markedEndpointPart ⟨15,by decide⟩ 215 48=786886266321 :=
    certifiedMarkedConcat ⟨15,by decide⟩ 215 6 42 115556059730 671330206591 786886266321 mark15_156 totalAt162 (by decide)
  have totalAt150 : markedEndpointPart ⟨15,by decide⟩ 209 54=911125106025 :=
    certifiedMarkedConcat ⟨15,by decide⟩ 209 6 48 124238839704 786886266321 911125106025 mark15_150 totalAt156 (by decide)
  have totalAt144 : markedEndpointPart ⟨15,by decide⟩ 203 60=1043962909544 :=
    certifiedMarkedConcat ⟨15,by decide⟩ 203 6 54 132837803519 911125106025 1043962909544 mark15_144 totalAt150 (by decide)
  have totalAt138 : markedEndpointPart ⟨15,by decide⟩ 197 66=1185476122681 :=
    certifiedMarkedConcat ⟨15,by decide⟩ 197 6 60 141513213137 1043962909544 1185476122681 mark15_138 totalAt144 (by decide)
  have totalAt132 : markedEndpointPart ⟨15,by decide⟩ 191 72=1335727015198 :=
    certifiedMarkedConcat ⟨15,by decide⟩ 191 6 66 150250892517 1185476122681 1335727015198 mark15_132 totalAt138 (by decide)
  have totalAt125 : markedEndpointPart ⟨15,by decide⟩ 184 79=1522341795318 :=
    certifiedMarkedConcat ⟨15,by decide⟩ 184 7 72 186614780120 1335727015198 1522341795318 mark15_125 totalAt132 (by decide)
  have totalAt118 : markedEndpointPart ⟨15,by decide⟩ 177 86=1721832149070 :=
    certifiedMarkedConcat ⟨15,by decide⟩ 177 7 79 199490353752 1522341795318 1721832149070 mark15_118 totalAt125 (by decide)
  have totalAt111 : markedEndpointPart ⟨15,by decide⟩ 170 93=1934463510381 :=
    certifiedMarkedConcat ⟨15,by decide⟩ 170 7 86 212631361311 1721832149070 1934463510381 mark15_111 totalAt118 (by decide)
  have totalAt104 : markedEndpointPart ⟨15,by decide⟩ 163 100=2161040926013 :=
    certifiedMarkedConcat ⟨15,by decide⟩ 163 7 93 226577415632 1934463510381 2161040926013 mark15_104 totalAt111 (by decide)
  have totalAt97 : markedEndpointPart ⟨15,by decide⟩ 156 107=2402373130145 :=
    certifiedMarkedConcat ⟨15,by decide⟩ 156 7 100 241332204132 2161040926013 2402373130145 mark15_97 totalAt104 (by decide)
  have totalAt90 : markedEndpointPart ⟨15,by decide⟩ 149 114=2658207784211 :=
    certifiedMarkedConcat ⟨15,by decide⟩ 149 7 107 255834654066 2402373130145 2658207784211 mark15_90 totalAt97 (by decide)
  have totalAt83 : markedEndpointPart ⟨15,by decide⟩ 142 121=2926369110603 :=
    certifiedMarkedConcat ⟨15,by decide⟩ 142 7 114 268161326392 2658207784211 2926369110603 mark15_83 totalAt90 (by decide)
  have totalAt76 : markedEndpointPart ⟨15,by decide⟩ 135 128=3207440031876 :=
    certifiedMarkedConcat ⟨15,by decide⟩ 135 7 121 281070921273 2926369110603 3207440031876 mark15_76 totalAt83 (by decide)
  have totalAt69 : markedEndpointPart ⟨15,by decide⟩ 128 135=3503061486647 :=
    certifiedMarkedConcat ⟨15,by decide⟩ 128 7 128 295621454771 3207440031876 3503061486647 mark15_69 totalAt76 (by decide)
  have totalAt62 : markedEndpointPart ⟨15,by decide⟩ 121 142=3816927202050 :=
    certifiedMarkedConcat ⟨15,by decide⟩ 121 7 135 313865715403 3503061486647 3816927202050 mark15_62 totalAt69 (by decide)
  have totalAt56 : markedEndpointPart ⟨15,by decide⟩ 115 148=4104014235627 :=
    certifiedMarkedConcat ⟨15,by decide⟩ 115 6 142 287087033577 3816927202050 4104014235627 mark15_56 totalAt62 (by decide)
  have totalAt50 : markedEndpointPart ⟨15,by decide⟩ 109 154=4410996810175 :=
    certifiedMarkedConcat ⟨15,by decide⟩ 109 6 148 306982574548 4104014235627 4410996810175 mark15_50 totalAt56 (by decide)
  have totalAt44 : markedEndpointPart ⟨15,by decide⟩ 103 160=4741219718217 :=
    certifiedMarkedConcat ⟨15,by decide⟩ 103 6 154 330222908042 4410996810175 4741219718217 mark15_44 totalAt50 (by decide)
  have totalAt38 : markedEndpointPart ⟨15,by decide⟩ 97 166=5098454776271 :=
    certifiedMarkedConcat ⟨15,by decide⟩ 97 6 160 357235058054 4741219718217 5098454776271 mark15_38 totalAt44 (by decide)
  have totalAt32 : markedEndpointPart ⟨15,by decide⟩ 91 172=5486882221968 :=
    certifiedMarkedConcat ⟨15,by decide⟩ 91 6 166 388427445697 5098454776271 5486882221968 mark15_32 totalAt38 (by decide)
  have totalAt26 : markedEndpointPart ⟨15,by decide⟩ 85 178=5911675961985 :=
    certifiedMarkedConcat ⟨15,by decide⟩ 85 6 172 424793740017 5486882221968 5911675961985 mark15_26 totalAt32 (by decide)
  have totalAt20 : markedEndpointPart ⟨15,by decide⟩ 79 184=6379662128023 :=
    certifiedMarkedConcat ⟨15,by decide⟩ 79 6 178 467986166038 5911675961985 6379662128023 mark15_20 totalAt26 (by decide)
  have totalAt14 : markedEndpointPart ⟨15,by decide⟩ 73 190=6898393682376 :=
    certifiedMarkedConcat ⟨15,by decide⟩ 73 6 184 518731554353 6379662128023 6898393682376 mark15_14 totalAt20 (by decide)
  have totalAt7 : markedEndpointPart ⟨15,by decide⟩ 66 197=7579626480546 :=
    certifiedMarkedConcat ⟨15,by decide⟩ 66 7 190 681232798170 6898393682376 7579626480546 mark15_7 totalAt14 (by decide)
  have totalAt0 : markedEndpointPart ⟨15,by decide⟩ 59 204=8271303985220 :=
    certifiedMarkedConcat ⟨15,by decide⟩ 59 7 197 691677504674 7579626480546 8271303985220 mark15_0 totalAt7 (by decide)
  exact (markedEndpoint_whole ⟨15,by decide⟩).symm.trans totalAt0

end
end OppermannP2.AdaptiveD9SeparatedMark2309Through2325
