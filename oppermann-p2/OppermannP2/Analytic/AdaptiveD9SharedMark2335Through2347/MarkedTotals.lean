import OppermannP2.Analytic.AdaptiveD9SharedMark2335Through2347.MarkedEndpoint0
import OppermannP2.Analytic.AdaptiveD9SharedMark2335Through2347.MarkedEndpoint7
import OppermannP2.Analytic.AdaptiveD9SharedMark2335Through2347.MarkedEndpoint13
import OppermannP2.Analytic.AdaptiveD9SharedMark2335Through2347.MarkedEndpoint19
import OppermannP2.Analytic.AdaptiveD9SharedMark2335Through2347.MarkedEndpoint25
import OppermannP2.Analytic.AdaptiveD9SharedMark2335Through2347.MarkedEndpoint31
import OppermannP2.Analytic.AdaptiveD9SharedMark2335Through2347.MarkedEndpoint37
import OppermannP2.Analytic.AdaptiveD9SharedMark2335Through2347.MarkedEndpoint43
import OppermannP2.Analytic.AdaptiveD9SharedMark2335Through2347.MarkedEndpoint49
import OppermannP2.Analytic.AdaptiveD9SharedMark2335Through2347.MarkedEndpoint55
import OppermannP2.Analytic.AdaptiveD9SharedMark2335Through2347.MarkedEndpoint61
import OppermannP2.Analytic.AdaptiveD9SharedMark2335Through2347.MarkedEndpoint67
import OppermannP2.Analytic.AdaptiveD9SharedMark2335Through2347.MarkedEndpoint73
import OppermannP2.Analytic.AdaptiveD9SharedMark2335Through2347.MarkedEndpoint79
import OppermannP2.Analytic.AdaptiveD9SharedMark2335Through2347.MarkedEndpoint86
import OppermannP2.Analytic.AdaptiveD9SharedMark2335Through2347.MarkedEndpoint93
import OppermannP2.Analytic.AdaptiveD9SharedMark2335Through2347.MarkedEndpoint100
import OppermannP2.Analytic.AdaptiveD9SharedMark2335Through2347.MarkedEndpoint107
import OppermannP2.Analytic.AdaptiveD9SharedMark2335Through2347.MarkedEndpoint114
import OppermannP2.Analytic.AdaptiveD9SharedMark2335Through2347.MarkedEndpoint120
import OppermannP2.Analytic.AdaptiveD9SharedMark2335Through2347.MarkedEndpoint126
import OppermannP2.Analytic.AdaptiveD9SharedMark2335Through2347.MarkedEndpoint132
import OppermannP2.Analytic.AdaptiveD9SharedMark2335Through2347.MarkedEndpoint138
import OppermannP2.Analytic.AdaptiveD9SharedMark2335Through2347.MarkedEndpoint144
import OppermannP2.Analytic.AdaptiveD9SharedMark2335Through2347.MarkedEndpoint150
import OppermannP2.Analytic.AdaptiveD9SharedMark2335Through2347.MarkedEndpoint156
import OppermannP2.Analytic.AdaptiveD9SharedMark2335Through2347.MarkedEndpoint162
import OppermannP2.Analytic.AdaptiveD9SharedMark2335Through2347.MarkedEndpoint168
import OppermannP2.Analytic.AdaptiveD9SharedMark2335Through2347.MarkedEndpoint174
import OppermannP2.Analytic.AdaptiveD9SharedMark2335Through2347.MarkedEndpoint181
import OppermannP2.Analytic.AdaptiveD9SharedMark2335Through2347.MarkedEndpoint189
import OppermannP2.Analytic.AdaptiveD9SharedMark2335Through2347.MarkedEndpoint200

namespace OppermannP2.AdaptiveD9SharedMark2335Through2347

set_option Elab.async false
set_option maxRecDepth 60000
set_option maxHeartbeats 0

noncomputable section

private theorem certifiedMarkedConcat (k : Fin 12)
    (start count tail firstAmount nextAmount total : ℕ)
    (first : markedEndpointPart k start count=firstAmount)
    (next : markedEndpointPart k (start+count) tail=nextAmount)
    (sum : firstAmount+nextAmount=total) : markedEndpointPart k start (count+tail)=total := by
  calc
    _ = markedEndpointPart k start count+markedEndpointPart k (start+count) tail :=
      markedEndpoint_split k start count tail
    _ = firstAmount+nextAmount := congrArg₂ (fun x y : ℕ => x+y) first next
    _ = total := sum

theorem endpoint0 : analyticMarkedFor packedPower ⟨0,by decide⟩=8268965559912 := by
  have totalAt200 : markedEndpointPart ⟨0,by decide⟩ 259 4=61062583068 :=
    mark0_200
  have totalAt189 : markedEndpointPart ⟨0,by decide⟩ 248 15=229494874688 :=
    certifiedMarkedConcat ⟨0,by decide⟩ 248 11 4 168432291620 61062583068 229494874688 mark0_189 totalAt200 (by decide)
  have totalAt181 : markedEndpointPart ⟨0,by decide⟩ 240 23=353309024450 :=
    certifiedMarkedConcat ⟨0,by decide⟩ 240 8 15 123814149762 229494874688 353309024450 mark0_181 totalAt189 (by decide)
  have totalAt174 : markedEndpointPart ⟨0,by decide⟩ 233 30=463479490153 :=
    certifiedMarkedConcat ⟨0,by decide⟩ 233 7 23 110170465703 353309024450 463479490153 mark0_174 totalAt181 (by decide)
  have totalAt168 : markedEndpointPart ⟨0,by decide⟩ 227 36=561665186341 :=
    certifiedMarkedConcat ⟨0,by decide⟩ 227 6 30 98185696188 463479490153 561665186341 mark0_168 totalAt174 (by decide)
  have totalAt162 : markedEndpointPart ⟨0,by decide⟩ 221 42=668787060971 :=
    certifiedMarkedConcat ⟨0,by decide⟩ 221 6 36 107121874630 561665186341 668787060971 mark0_162 totalAt168 (by decide)
  have totalAt156 : markedEndpointPart ⟨0,by decide⟩ 215 48=785040875114 :=
    certifiedMarkedConcat ⟨0,by decide⟩ 215 6 42 116253814143 668787060971 785040875114 mark0_156 totalAt162 (by decide)
  have totalAt150 : markedEndpointPart ⟨0,by decide⟩ 209 54=910058701774 :=
    certifiedMarkedConcat ⟨0,by decide⟩ 209 6 48 125017826660 785040875114 910058701774 mark0_150 totalAt156 (by decide)
  have totalAt144 : markedEndpointPart ⟨0,by decide⟩ 203 60=1043491818178 :=
    certifiedMarkedConcat ⟨0,by decide⟩ 203 6 54 133433116404 910058701774 1043491818178 mark0_144 totalAt150 (by decide)
  have totalAt138 : markedEndpointPart ⟨0,by decide⟩ 197 66=1185370499639 :=
    certifiedMarkedConcat ⟨0,by decide⟩ 197 6 60 141878681461 1043491818178 1185370499639 mark0_138 totalAt144 (by decide)
  have totalAt132 : markedEndpointPart ⟨0,by decide⟩ 191 72=1335978131137 :=
    certifiedMarkedConcat ⟨0,by decide⟩ 191 6 66 150607631498 1185370499639 1335978131137 mark0_132 totalAt138 (by decide)
  have totalAt126 : markedEndpointPart ⟨0,by decide⟩ 185 78=1495548856903 :=
    certifiedMarkedConcat ⟨0,by decide⟩ 185 6 72 159570725766 1335978131137 1495548856903 mark0_126 totalAt132 (by decide)
  have totalAt120 : markedEndpointPart ⟨0,by decide⟩ 179 84=1664248109823 :=
    certifiedMarkedConcat ⟨0,by decide⟩ 179 6 78 168699252920 1495548856903 1664248109823 mark0_120 totalAt126 (by decide)
  have totalAt114 : markedEndpointPart ⟨0,by decide⟩ 173 90=1842391943613 :=
    certifiedMarkedConcat ⟨0,by decide⟩ 173 6 84 178143833790 1664248109823 1842391943613 mark0_114 totalAt120 (by decide)
  have totalAt107 : markedEndpointPart ⟨0,by decide⟩ 166 97=2062865575794 :=
    certifiedMarkedConcat ⟨0,by decide⟩ 166 7 90 220473632181 1842391943613 2062865575794 mark0_107 totalAt114 (by decide)
  have totalAt100 : markedEndpointPart ⟨0,by decide⟩ 159 104=2297653309793 :=
    certifiedMarkedConcat ⟨0,by decide⟩ 159 7 97 234787733999 2062865575794 2297653309793 mark0_100 totalAt107 (by decide)
  have totalAt93 : markedEndpointPart ⟨0,by decide⟩ 152 111=2547138258527 :=
    certifiedMarkedConcat ⟨0,by decide⟩ 152 7 104 249484948734 2297653309793 2547138258527 mark0_93 totalAt100 (by decide)
  have totalAt86 : markedEndpointPart ⟨0,by decide⟩ 145 118=2808948102289 :=
    certifiedMarkedConcat ⟨0,by decide⟩ 145 7 111 261809843762 2547138258527 2808948102289 mark0_86 totalAt93 (by decide)
  have totalAt79 : markedEndpointPart ⟨0,by decide⟩ 138 125=3083177431006 :=
    certifiedMarkedConcat ⟨0,by decide⟩ 138 7 118 274229328717 2808948102289 3083177431006 mark0_79 totalAt86 (by decide)
  have totalAt73 : markedEndpointPart ⟨0,by decide⟩ 132 131=3328900903694 :=
    certifiedMarkedConcat ⟨0,by decide⟩ 132 6 125 245723472688 3083177431006 3328900903694 mark0_73 totalAt79 (by decide)
  have totalAt67 : markedEndpointPart ⟨0,by decide⟩ 126 137=3586543107416 :=
    certifiedMarkedConcat ⟨0,by decide⟩ 126 6 131 257642203722 3328900903694 3586543107416 mark0_67 totalAt73 (by decide)
  have totalAt61 : markedEndpointPart ⟨0,by decide⟩ 120 143=3858864089024 :=
    certifiedMarkedConcat ⟨0,by decide⟩ 120 6 137 272320981608 3586543107416 3858864089024 mark0_61 totalAt67 (by decide)
  have totalAt55 : markedEndpointPart ⟨0,by decide⟩ 114 149=4148692197767 :=
    certifiedMarkedConcat ⟨0,by decide⟩ 114 6 143 289828108743 3858864089024 4148692197767 mark0_55 totalAt61 (by decide)
  have totalAt49 : markedEndpointPart ⟨0,by decide⟩ 108 155=4459237618963 :=
    certifiedMarkedConcat ⟨0,by decide⟩ 108 6 149 310545421196 4148692197767 4459237618963 mark0_49 totalAt55 (by decide)
  have totalAt43 : markedEndpointPart ⟨0,by decide⟩ 102 161=4793722004143 :=
    certifiedMarkedConcat ⟨0,by decide⟩ 102 6 155 334484385180 4459237618963 4793722004143 mark0_43 totalAt49 (by decide)
  have totalAt37 : markedEndpointPart ⟨0,by decide⟩ 96 167=5155995681897 :=
    certifiedMarkedConcat ⟨0,by decide⟩ 96 6 161 362273677754 4793722004143 5155995681897 mark0_37 totalAt43 (by decide)
  have totalAt31 : markedEndpointPart ⟨0,by decide⟩ 90 173=5550383840878 :=
    certifiedMarkedConcat ⟨0,by decide⟩ 90 6 167 394388158981 5155995681897 5550383840878 mark0_31 totalAt37 (by decide)
  have totalAt25 : markedEndpointPart ⟨0,by decide⟩ 84 179=5982234593383 :=
    certifiedMarkedConcat ⟨0,by decide⟩ 84 6 173 431850752505 5550383840878 5982234593383 mark0_25 totalAt31 (by decide)
  have totalAt19 : markedEndpointPart ⟨0,by decide⟩ 78 185=6458618919536 :=
    certifiedMarkedConcat ⟨0,by decide⟩ 78 6 179 476384326153 5982234593383 6458618919536 mark0_19 totalAt25 (by decide)
  have totalAt13 : markedEndpointPart ⟨0,by decide⟩ 72 191=6987078814907 :=
    certifiedMarkedConcat ⟨0,by decide⟩ 72 6 185 528459895371 6458618919536 6987078814907 mark0_13 totalAt19 (by decide)
  have totalAt7 : markedEndpointPart ⟨0,by decide⟩ 66 197=7576795860577 :=
    certifiedMarkedConcat ⟨0,by decide⟩ 66 6 191 589717045670 6987078814907 7576795860577 mark0_7 totalAt13 (by decide)
  have totalAt0 : markedEndpointPart ⟨0,by decide⟩ 59 204=8268965559912 :=
    certifiedMarkedConcat ⟨0,by decide⟩ 59 7 197 692169699335 7576795860577 8268965559912 mark0_0 totalAt7 (by decide)
  exact (markedEndpoint_whole ⟨0,by decide⟩).symm.trans totalAt0

theorem endpoint1 : analyticMarkedFor packedPower ⟨1,by decide⟩=8260467660046 := by
  have totalAt200 : markedEndpointPart ⟨1,by decide⟩ 259 4=60536881062 :=
    mark1_200
  have totalAt189 : markedEndpointPart ⟨1,by decide⟩ 248 15=227810477639 :=
    certifiedMarkedConcat ⟨1,by decide⟩ 248 11 4 167273596577 60536881062 227810477639 mark1_189 totalAt200 (by decide)
  have totalAt181 : markedEndpointPart ⟨1,by decide⟩ 240 23=350980856679 :=
    certifiedMarkedConcat ⟨1,by decide⟩ 240 8 15 123170379040 227810477639 350980856679 mark1_181 totalAt189 (by decide)
  have totalAt174 : markedEndpointPart ⟨1,by decide⟩ 233 30=460661885416 :=
    certifiedMarkedConcat ⟨1,by decide⟩ 233 7 23 109681028737 350980856679 460661885416 mark1_174 totalAt181 (by decide)
  have totalAt168 : markedEndpointPart ⟨1,by decide⟩ 227 36=558641186624 :=
    certifiedMarkedConcat ⟨1,by decide⟩ 227 6 30 97979301208 460661885416 558641186624 mark1_168 totalAt174 (by decide)
  have totalAt162 : markedEndpointPart ⟨1,by decide⟩ 221 42=665595398614 :=
    certifiedMarkedConcat ⟨1,by decide⟩ 221 6 36 106954211990 558641186624 665595398614 mark1_162 totalAt168 (by decide)
  have totalAt156 : markedEndpointPart ⟨1,by decide⟩ 215 48=781668801963 :=
    certifiedMarkedConcat ⟨1,by decide⟩ 215 6 42 116073403349 665595398614 781668801963 mark1_156 totalAt162 (by decide)
  have totalAt150 : markedEndpointPart ⟨1,by decide⟩ 209 54=906464886357 :=
    certifiedMarkedConcat ⟨1,by decide⟩ 209 6 48 124796084394 781668801963 906464886357 mark1_150 totalAt156 (by decide)
  have totalAt144 : markedEndpointPart ⟨1,by decide⟩ 203 60=1039676879768 :=
    certifiedMarkedConcat ⟨1,by decide⟩ 203 6 54 133211993411 906464886357 1039676879768 mark1_144 totalAt150 (by decide)
  have totalAt138 : markedEndpointPart ⟨1,by decide⟩ 197 66=1181342066964 :=
    certifiedMarkedConcat ⟨1,by decide⟩ 197 6 60 141665187196 1039676879768 1181342066964 mark1_138 totalAt144 (by decide)
  have totalAt132 : markedEndpointPart ⟨1,by decide⟩ 191 72=1331722449111 :=
    certifiedMarkedConcat ⟨1,by decide⟩ 191 6 66 150380382147 1181342066964 1331722449111 mark1_132 totalAt138 (by decide)
  have totalAt126 : markedEndpointPart ⟨1,by decide⟩ 185 78=1491051017148 :=
    certifiedMarkedConcat ⟨1,by decide⟩ 185 6 72 159328568037 1331722449111 1491051017148 mark1_126 totalAt132 (by decide)
  have totalAt120 : markedEndpointPart ⟨1,by decide⟩ 179 84=1659515659217 :=
    certifiedMarkedConcat ⟨1,by decide⟩ 179 6 78 168464642069 1491051017148 1659515659217 mark1_120 totalAt126 (by decide)
  have totalAt114 : markedEndpointPart ⟨1,by decide⟩ 173 90=1837434105365 :=
    certifiedMarkedConcat ⟨1,by decide⟩ 173 6 84 177918446148 1659515659217 1837434105365 mark1_114 totalAt120 (by decide)
  have totalAt107 : markedEndpointPart ⟨1,by decide⟩ 166 97=2057624744715 :=
    certifiedMarkedConcat ⟨1,by decide⟩ 166 7 90 220190639350 1837434105365 2057624744715 mark1_107 totalAt114 (by decide)
  have totalAt100 : markedEndpointPart ⟨1,by decide⟩ 159 104=2292119957081 :=
    certifiedMarkedConcat ⟨1,by decide⟩ 159 7 97 234495212366 2057624744715 2292119957081 mark1_100 totalAt107 (by decide)
  have totalAt93 : markedEndpointPart ⟨1,by decide⟩ 152 111=2541278649188 :=
    certifiedMarkedConcat ⟨1,by decide⟩ 152 7 104 249158692107 2292119957081 2541278649188 mark1_93 totalAt100 (by decide)
  have totalAt86 : markedEndpointPart ⟨1,by decide⟩ 145 118=2802715544462 :=
    certifiedMarkedConcat ⟨1,by decide⟩ 145 7 111 261436895274 2541278649188 2802715544462 mark1_86 totalAt93 (by decide)
  have totalAt79 : markedEndpointPart ⟨1,by decide⟩ 138 125=3076548975954 :=
    certifiedMarkedConcat ⟨1,by decide⟩ 138 7 118 273833431492 2802715544462 3076548975954 mark1_79 totalAt86 (by decide)
  have totalAt73 : markedEndpointPart ⟨1,by decide⟩ 132 131=3321968944637 :=
    certifiedMarkedConcat ⟨1,by decide⟩ 132 6 125 245419968683 3076548975954 3321968944637 mark1_73 totalAt79 (by decide)
  have totalAt67 : markedEndpointPart ⟨1,by decide⟩ 126 137=3579349914712 :=
    certifiedMarkedConcat ⟨1,by decide⟩ 126 6 131 257380970075 3321968944637 3579349914712 mark1_67 totalAt73 (by decide)
  have totalAt61 : markedEndpointPart ⟨1,by decide⟩ 120 143=3851449838904 :=
    certifiedMarkedConcat ⟨1,by decide⟩ 120 6 137 272099924192 3579349914712 3851449838904 mark1_61 totalAt67 (by decide)
  have totalAt55 : markedEndpointPart ⟨1,by decide⟩ 114 149=4141101547896 :=
    certifiedMarkedConcat ⟨1,by decide⟩ 114 6 143 289651708992 3851449838904 4141101547896 mark1_55 totalAt61 (by decide)
  have totalAt49 : markedEndpointPart ⟨1,by decide⟩ 108 155=4451482222938 :=
    certifiedMarkedConcat ⟨1,by decide⟩ 108 6 149 310380675042 4141101547896 4451482222938 mark1_49 totalAt55 (by decide)
  have totalAt43 : markedEndpointPart ⟨1,by decide⟩ 102 161=4785834910322 :=
    certifiedMarkedConcat ⟨1,by decide⟩ 102 6 155 334352687384 4451482222938 4785834910322 mark1_43 totalAt49 (by decide)
  have totalAt37 : markedEndpointPart ⟨1,by decide⟩ 96 167=5147994267257 :=
    certifiedMarkedConcat ⟨1,by decide⟩ 96 6 161 362159356935 4785834910322 5147994267257 mark1_37 totalAt43 (by decide)
  have totalAt31 : markedEndpointPart ⟨1,by decide⟩ 90 173=5542288724082 :=
    certifiedMarkedConcat ⟨1,by decide⟩ 90 6 167 394294456825 5147994267257 5542288724082 mark1_31 totalAt37 (by decide)
  have totalAt25 : markedEndpointPart ⟨1,by decide⟩ 84 179=5974069663884 :=
    certifiedMarkedConcat ⟨1,by decide⟩ 84 6 173 431780939802 5542288724082 5974069663884 mark1_25 totalAt31 (by decide)
  have totalAt19 : markedEndpointPart ⟨1,by decide⟩ 78 185=6450370602878 :=
    certifiedMarkedConcat ⟨1,by decide⟩ 78 6 179 476300938994 5974069663884 6450370602878 mark1_19 totalAt25 (by decide)
  have totalAt13 : markedEndpointPart ⟨1,by decide⟩ 72 191=6978748936567 :=
    certifiedMarkedConcat ⟨1,by decide⟩ 72 6 185 528378333689 6450370602878 6978748936567 mark1_13 totalAt19 (by decide)
  have totalAt7 : markedEndpointPart ⟨1,by decide⟩ 66 197=7568383180860 :=
    certifiedMarkedConcat ⟨1,by decide⟩ 66 6 191 589634244293 6978748936567 7568383180860 mark1_7 totalAt13 (by decide)
  have totalAt0 : markedEndpointPart ⟨1,by decide⟩ 59 204=8260467660046 :=
    certifiedMarkedConcat ⟨1,by decide⟩ 59 7 197 692084479186 7568383180860 8260467660046 mark1_0 totalAt7 (by decide)
  exact (markedEndpoint_whole ⟨1,by decide⟩).symm.trans totalAt0

theorem endpoint10 : analyticMarkedFor packedPower ⟨10,by decide⟩=8254330729261 := by
  have totalAt200 : markedEndpointPart ⟨10,by decide⟩ 259 4=60162253772 :=
    mark10_200
  have totalAt189 : markedEndpointPart ⟨10,by decide⟩ 248 15=226249226066 :=
    certifiedMarkedConcat ⟨10,by decide⟩ 248 11 4 166086972294 60162253772 226249226066 mark10_189 totalAt200 (by decide)
  have totalAt181 : markedEndpointPart ⟨10,by decide⟩ 240 23=348699567733 :=
    certifiedMarkedConcat ⟨10,by decide⟩ 240 8 15 122450341667 226249226066 348699567733 mark10_181 totalAt189 (by decide)
  have totalAt174 : markedEndpointPart ⟨10,by decide⟩ 233 30=457736345058 :=
    certifiedMarkedConcat ⟨10,by decide⟩ 233 7 23 109036777325 348699567733 457736345058 mark10_174 totalAt181 (by decide)
  have totalAt168 : markedEndpointPart ⟨10,by decide⟩ 227 36=556198160274 :=
    certifiedMarkedConcat ⟨10,by decide⟩ 227 6 30 98461815216 457736345058 556198160274 mark10_168 totalAt174 (by decide)
  have totalAt162 : markedEndpointPart ⟨10,by decide⟩ 221 42=663771406971 :=
    certifiedMarkedConcat ⟨10,by decide⟩ 221 6 36 107573246697 556198160274 663771406971 mark10_162 totalAt168 (by decide)
  have totalAt156 : markedEndpointPart ⟨10,by decide⟩ 215 48=780339024863 :=
    certifiedMarkedConcat ⟨10,by decide⟩ 215 6 42 116567617892 663771406971 780339024863 mark10_156 totalAt162 (by decide)
  have totalAt150 : markedEndpointPart ⟨10,by decide⟩ 209 54=905304651928 :=
    certifiedMarkedConcat ⟨10,by decide⟩ 209 6 48 124965627065 780339024863 905304651928 mark10_150 totalAt156 (by decide)
  have totalAt144 : markedEndpointPart ⟨10,by decide⟩ 203 60=1038628404994 :=
    certifiedMarkedConcat ⟨10,by decide⟩ 203 6 54 133323753066 905304651928 1038628404994 mark10_144 totalAt150 (by decide)
  have totalAt138 : markedEndpointPart ⟨10,by decide⟩ 197 66=1180393883547 :=
    certifiedMarkedConcat ⟨10,by decide⟩ 197 6 60 141765478553 1038628404994 1180393883547 mark10_138 totalAt144 (by decide)
  have totalAt132 : markedEndpointPart ⟨10,by decide⟩ 191 72=1330731947623 :=
    certifiedMarkedConcat ⟨10,by decide⟩ 191 6 66 150338064076 1180393883547 1330731947623 mark10_132 totalAt138 (by decide)
  have totalAt126 : markedEndpointPart ⟨10,by decide⟩ 185 78=1489872699725 :=
    certifiedMarkedConcat ⟨10,by decide⟩ 185 6 72 159140752102 1330731947623 1489872699725 mark10_126 totalAt132 (by decide)
  have totalAt120 : markedEndpointPart ⟨10,by decide⟩ 179 84=1658149654133 :=
    certifiedMarkedConcat ⟨10,by decide⟩ 179 6 78 168276954408 1489872699725 1658149654133 mark10_120 totalAt126 (by decide)
  have totalAt114 : markedEndpointPart ⟨10,by decide⟩ 173 90=1835894136017 :=
    certifiedMarkedConcat ⟨10,by decide⟩ 173 6 84 177744481884 1658149654133 1835894136017 mark10_114 totalAt120 (by decide)
  have totalAt107 : markedEndpointPart ⟨10,by decide⟩ 166 97=2055702772463 :=
    certifiedMarkedConcat ⟨10,by decide⟩ 166 7 90 219808636446 1835894136017 2055702772463 mark10_107 totalAt114 (by decide)
  have totalAt100 : markedEndpointPart ⟨10,by decide⟩ 159 104=2289703434820 :=
    certifiedMarkedConcat ⟨10,by decide⟩ 159 7 97 234000662357 2055702772463 2289703434820 mark10_100 totalAt107 (by decide)
  have totalAt93 : markedEndpointPart ⟨10,by decide⟩ 152 111=2538098321224 :=
    certifiedMarkedConcat ⟨10,by decide⟩ 152 7 104 248394886404 2289703434820 2538098321224 mark10_93 totalAt100 (by decide)
  have totalAt86 : markedEndpointPart ⟨10,by decide⟩ 145 118=2798407100740 :=
    certifiedMarkedConcat ⟨10,by decide⟩ 145 7 111 260308779516 2538098321224 2798407100740 mark10_86 totalAt93 (by decide)
  have totalAt79 : markedEndpointPart ⟨10,by decide⟩ 138 125=3070907717253 :=
    certifiedMarkedConcat ⟨10,by decide⟩ 138 7 118 272500616513 2798407100740 3070907717253 mark10_79 totalAt86 (by decide)
  have totalAt73 : markedEndpointPart ⟨10,by decide⟩ 132 131=3315369567221 :=
    certifiedMarkedConcat ⟨10,by decide⟩ 132 6 125 244461849968 3070907717253 3315369567221 mark10_73 totalAt79 (by decide)
  have totalAt67 : markedEndpointPart ⟨10,by decide⟩ 126 137=3572026822021 :=
    certifiedMarkedConcat ⟨10,by decide⟩ 126 6 131 256657254800 3315369567221 3572026822021 mark10_67 totalAt73 (by decide)
  have totalAt61 : markedEndpointPart ⟨10,by decide⟩ 120 143=3843626385637 :=
    certifiedMarkedConcat ⟨10,by decide⟩ 120 6 137 271599563616 3572026822021 3843626385637 mark10_61 totalAt67 (by decide)
  have totalAt55 : markedEndpointPart ⟨10,by decide⟩ 114 149=4133038653744 :=
    certifiedMarkedConcat ⟨10,by decide⟩ 114 6 143 289412268107 3843626385637 4133038653744 mark10_55 totalAt61 (by decide)
  have totalAt49 : markedEndpointPart ⟨10,by decide⟩ 108 155=4443238081388 :=
    certifiedMarkedConcat ⟨10,by decide⟩ 108 6 149 310199427644 4133038653744 4443238081388 mark10_49 totalAt55 (by decide)
  have totalAt43 : markedEndpointPart ⟨10,by decide⟩ 102 161=4777607151960 :=
    certifiedMarkedConcat ⟨10,by decide⟩ 102 6 155 334369070572 4443238081388 4777607151960 mark10_43 totalAt49 (by decide)
  have totalAt37 : markedEndpointPart ⟨10,by decide⟩ 96 167=5139883999846 :=
    certifiedMarkedConcat ⟨10,by decide⟩ 96 6 161 362276847886 4777607151960 5139883999846 mark10_37 totalAt43 (by decide)
  have totalAt31 : markedEndpointPart ⟨10,by decide⟩ 90 173=5534419847417 :=
    certifiedMarkedConcat ⟨10,by decide⟩ 90 6 167 394535847571 5139883999846 5534419847417 mark10_31 totalAt37 (by decide)
  have totalAt25 : markedEndpointPart ⟨10,by decide⟩ 84 179=5966597708457 :=
    certifiedMarkedConcat ⟨10,by decide⟩ 84 6 173 432177861040 5534419847417 5966597708457 mark10_25 totalAt31 (by decide)
  have totalAt19 : markedEndpointPart ⟨10,by decide⟩ 78 185=6443224131902 :=
    certifiedMarkedConcat ⟨10,by decide⟩ 78 6 179 476626423445 5966597708457 6443224131902 mark10_19 totalAt25 (by decide)
  have totalAt13 : markedEndpointPart ⟨10,by decide⟩ 72 191=6971938797187 :=
    certifiedMarkedConcat ⟨10,by decide⟩ 72 6 185 528714665285 6443224131902 6971938797187 mark10_13 totalAt19 (by decide)
  have totalAt7 : markedEndpointPart ⟨10,by decide⟩ 66 197=7561900462631 :=
    certifiedMarkedConcat ⟨10,by decide⟩ 66 6 191 589961665444 6971938797187 7561900462631 mark10_7 totalAt13 (by decide)
  have totalAt0 : markedEndpointPart ⟨10,by decide⟩ 59 204=8254330729261 :=
    certifiedMarkedConcat ⟨10,by decide⟩ 59 7 197 692430266630 7561900462631 8254330729261 mark10_0 totalAt7 (by decide)
  exact (markedEndpoint_whole ⟨10,by decide⟩).symm.trans totalAt0

theorem endpoint11 : analyticMarkedFor packedPower ⟨11,by decide⟩=8250393520762 := by
  have totalAt200 : markedEndpointPart ⟨11,by decide⟩ 259 4=59932236837 :=
    mark11_200
  have totalAt189 : markedEndpointPart ⟨11,by decide⟩ 248 15=225515051629 :=
    certifiedMarkedConcat ⟨11,by decide⟩ 248 11 4 165582814792 59932236837 225515051629 mark11_189 totalAt200 (by decide)
  have totalAt181 : markedEndpointPart ⟨11,by decide⟩ 240 23=347687661897 :=
    certifiedMarkedConcat ⟨11,by decide⟩ 240 8 15 122172610268 225515051629 347687661897 mark11_181 totalAt189 (by decide)
  have totalAt174 : markedEndpointPart ⟨11,by decide⟩ 233 30=456513260666 :=
    certifiedMarkedConcat ⟨11,by decide⟩ 233 7 23 108825598769 347687661897 456513260666 mark11_174 totalAt181 (by decide)
  have totalAt168 : markedEndpointPart ⟨11,by decide⟩ 227 36=554876887283 :=
    certifiedMarkedConcat ⟨11,by decide⟩ 227 6 30 98363626617 456513260666 554876887283 mark11_168 totalAt174 (by decide)
  have totalAt162 : markedEndpointPart ⟨11,by decide⟩ 221 42=662364300260 :=
    certifiedMarkedConcat ⟨11,by decide⟩ 221 6 36 107487412977 554876887283 662364300260 mark11_162 totalAt168 (by decide)
  have totalAt156 : markedEndpointPart ⟨11,by decide⟩ 215 48=778843547254 :=
    certifiedMarkedConcat ⟨11,by decide⟩ 215 6 42 116479246994 662364300260 778843547254 mark11_156 totalAt162 (by decide)
  have totalAt150 : markedEndpointPart ⟨11,by decide⟩ 209 54=903701840059 :=
    certifiedMarkedConcat ⟨11,by decide⟩ 209 6 48 124858292805 778843547254 903701840059 mark11_150 totalAt156 (by decide)
  have totalAt144 : markedEndpointPart ⟨11,by decide⟩ 203 60=1036919161757 :=
    certifiedMarkedConcat ⟨11,by decide⟩ 203 6 54 133217321698 903701840059 1036919161757 mark11_144 totalAt150 (by decide)
  have totalAt138 : markedEndpointPart ⟨11,by decide⟩ 197 66=1178582029399 :=
    certifiedMarkedConcat ⟨11,by decide⟩ 197 6 60 141662867642 1036919161757 1178582029399 mark11_138 totalAt144 (by decide)
  have totalAt132 : markedEndpointPart ⟨11,by decide⟩ 191 72=1328810943968 :=
    certifiedMarkedConcat ⟨11,by decide⟩ 191 6 66 150228914569 1178582029399 1328810943968 mark11_132 totalAt138 (by decide)
  have totalAt126 : markedEndpointPart ⟨11,by decide⟩ 185 78=1487835495074 :=
    certifiedMarkedConcat ⟨11,by decide⟩ 185 6 72 159024551106 1328810943968 1487835495074 mark11_126 totalAt132 (by decide)
  have totalAt120 : markedEndpointPart ⟨11,by decide⟩ 179 84=1655999944565 :=
    certifiedMarkedConcat ⟨11,by decide⟩ 179 6 78 168164449491 1487835495074 1655999944565 mark11_120 totalAt126 (by decide)
  have totalAt114 : markedEndpointPart ⟨11,by decide⟩ 173 90=1833636391618 :=
    certifiedMarkedConcat ⟨11,by decide⟩ 173 6 84 177636447053 1655999944565 1833636391618 mark11_114 totalAt120 (by decide)
  have totalAt107 : markedEndpointPart ⟨11,by decide⟩ 166 97=2053309474106 :=
    certifiedMarkedConcat ⟨11,by decide⟩ 166 7 90 219673082488 1833636391618 2053309474106 mark11_107 totalAt114 (by decide)
  have totalAt100 : markedEndpointPart ⟨11,by decide⟩ 159 104=2287170086958 :=
    certifiedMarkedConcat ⟨11,by decide⟩ 159 7 97 233860612852 2053309474106 2287170086958 mark11_100 totalAt107 (by decide)
  have totalAt93 : markedEndpointPart ⟨11,by decide⟩ 152 111=2535408177774 :=
    certifiedMarkedConcat ⟨11,by decide⟩ 152 7 104 248238090816 2287170086958 2535408177774 mark11_93 totalAt100 (by decide)
  have totalAt86 : markedEndpointPart ⟨11,by decide⟩ 145 118=2795537153008 :=
    certifiedMarkedConcat ⟨11,by decide⟩ 145 7 111 260128975234 2535408177774 2795537153008 mark11_86 totalAt93 (by decide)
  have totalAt79 : markedEndpointPart ⟨11,by decide⟩ 138 125=3067847552070 :=
    certifiedMarkedConcat ⟨11,by decide⟩ 138 7 118 272310399062 2795537153008 3067847552070 mark11_79 totalAt86 (by decide)
  have totalAt73 : markedEndpointPart ⟨11,by decide⟩ 132 131=3312164006447 :=
    certifiedMarkedConcat ⟨11,by decide⟩ 132 6 125 244316454377 3067847552070 3312164006447 mark11_73 totalAt79 (by decide)
  have totalAt67 : markedEndpointPart ⟨11,by decide⟩ 126 137=3568696337645 :=
    certifiedMarkedConcat ⟨11,by decide⟩ 126 6 131 256532331198 3312164006447 3568696337645 mark11_67 totalAt73 (by decide)
  have totalAt61 : markedEndpointPart ⟨11,by decide⟩ 120 143=3840189526885 :=
    certifiedMarkedConcat ⟨11,by decide⟩ 120 6 137 271493189240 3568696337645 3840189526885 mark11_61 totalAt67 (by decide)
  have totalAt55 : markedEndpointPart ⟨11,by decide⟩ 114 149=4129516653356 :=
    certifiedMarkedConcat ⟨11,by decide⟩ 114 6 143 289327126471 3840189526885 4129516653356 mark11_55 totalAt61 (by decide)
  have totalAt49 : markedEndpointPart ⟨11,by decide⟩ 108 155=4439636609193 :=
    certifiedMarkedConcat ⟨11,by decide⟩ 108 6 149 310119955837 4129516653356 4439636609193 mark11_49 totalAt55 (by decide)
  have totalAt43 : markedEndpointPart ⟨11,by decide⟩ 102 161=4773942216488 :=
    certifiedMarkedConcat ⟨11,by decide⟩ 102 6 155 334305607295 4439636609193 4773942216488 mark11_43 totalAt49 (by decide)
  have totalAt37 : markedEndpointPart ⟨11,by decide⟩ 96 167=5136164079897 :=
    certifiedMarkedConcat ⟨11,by decide⟩ 96 6 161 362221863409 4773942216488 5136164079897 mark11_37 totalAt43 (by decide)
  have totalAt31 : markedEndpointPart ⟨11,by decide⟩ 90 173=5530654989565 :=
    certifiedMarkedConcat ⟨11,by decide⟩ 90 6 167 394490909668 5136164079897 5530654989565 mark11_31 totalAt37 (by decide)
  have totalAt25 : markedEndpointPart ⟨11,by decide⟩ 84 179=5962801022266 :=
    certifiedMarkedConcat ⟨11,by decide⟩ 84 6 173 432146032701 5530654989565 5962801022266 mark11_25 totalAt31 (by decide)
  have totalAt19 : markedEndpointPart ⟨11,by decide⟩ 78 185=6439392023608 :=
    certifiedMarkedConcat ⟨11,by decide⟩ 78 6 179 476591001342 5962801022266 6439392023608 mark11_19 totalAt25 (by decide)
  have totalAt13 : markedEndpointPart ⟨11,by decide⟩ 72 191=6968072327179 :=
    certifiedMarkedConcat ⟨11,by decide⟩ 72 6 185 528680303571 6439392023608 6968072327179 mark11_13 totalAt19 (by decide)
  have totalAt7 : markedEndpointPart ⟨11,by decide⟩ 66 197=7557999128551 :=
    certifiedMarkedConcat ⟨11,by decide⟩ 66 6 191 589926801372 6968072327179 7557999128551 mark11_7 totalAt13 (by decide)
  have totalAt0 : markedEndpointPart ⟨11,by decide⟩ 59 204=8250393520762 :=
    certifiedMarkedConcat ⟨11,by decide⟩ 59 7 197 692394392211 7557999128551 8250393520762 mark11_0 totalAt7 (by decide)
  exact (markedEndpoint_whole ⟨11,by decide⟩).symm.trans totalAt0

end
end OppermannP2.AdaptiveD9SharedMark2335Through2347
