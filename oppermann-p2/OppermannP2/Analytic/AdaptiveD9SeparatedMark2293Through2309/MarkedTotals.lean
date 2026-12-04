import OppermannP2.Analytic.AdaptiveD9SeparatedMark2293Through2309.MarkedEndpoint0
import OppermannP2.Analytic.AdaptiveD9SeparatedMark2293Through2309.MarkedEndpoint7
import OppermannP2.Analytic.AdaptiveD9SeparatedMark2293Through2309.MarkedEndpoint14
import OppermannP2.Analytic.AdaptiveD9SeparatedMark2293Through2309.MarkedEndpoint20
import OppermannP2.Analytic.AdaptiveD9SeparatedMark2293Through2309.MarkedEndpoint26
import OppermannP2.Analytic.AdaptiveD9SeparatedMark2293Through2309.MarkedEndpoint32
import OppermannP2.Analytic.AdaptiveD9SeparatedMark2293Through2309.MarkedEndpoint38
import OppermannP2.Analytic.AdaptiveD9SeparatedMark2293Through2309.MarkedEndpoint44
import OppermannP2.Analytic.AdaptiveD9SeparatedMark2293Through2309.MarkedEndpoint50
import OppermannP2.Analytic.AdaptiveD9SeparatedMark2293Through2309.MarkedEndpoint57
import OppermannP2.Analytic.AdaptiveD9SeparatedMark2293Through2309.MarkedEndpoint64
import OppermannP2.Analytic.AdaptiveD9SeparatedMark2293Through2309.MarkedEndpoint71
import OppermannP2.Analytic.AdaptiveD9SeparatedMark2293Through2309.MarkedEndpoint78
import OppermannP2.Analytic.AdaptiveD9SeparatedMark2293Through2309.MarkedEndpoint85
import OppermannP2.Analytic.AdaptiveD9SeparatedMark2293Through2309.MarkedEndpoint92
import OppermannP2.Analytic.AdaptiveD9SeparatedMark2293Through2309.MarkedEndpoint99
import OppermannP2.Analytic.AdaptiveD9SeparatedMark2293Through2309.MarkedEndpoint106
import OppermannP2.Analytic.AdaptiveD9SeparatedMark2293Through2309.MarkedEndpoint113
import OppermannP2.Analytic.AdaptiveD9SeparatedMark2293Through2309.MarkedEndpoint120
import OppermannP2.Analytic.AdaptiveD9SeparatedMark2293Through2309.MarkedEndpoint127
import OppermannP2.Analytic.AdaptiveD9SeparatedMark2293Through2309.MarkedEndpoint134
import OppermannP2.Analytic.AdaptiveD9SeparatedMark2293Through2309.MarkedEndpoint141
import OppermannP2.Analytic.AdaptiveD9SeparatedMark2293Through2309.MarkedEndpoint147
import OppermannP2.Analytic.AdaptiveD9SeparatedMark2293Through2309.MarkedEndpoint153
import OppermannP2.Analytic.AdaptiveD9SeparatedMark2293Through2309.MarkedEndpoint159
import OppermannP2.Analytic.AdaptiveD9SeparatedMark2293Through2309.MarkedEndpoint165
import OppermannP2.Analytic.AdaptiveD9SeparatedMark2293Through2309.MarkedEndpoint171
import OppermannP2.Analytic.AdaptiveD9SeparatedMark2293Through2309.MarkedEndpoint178
import OppermannP2.Analytic.AdaptiveD9SeparatedMark2293Through2309.MarkedEndpoint187
import OppermannP2.Analytic.AdaptiveD9SeparatedMark2293Through2309.MarkedEndpoint200

namespace OppermannP2.AdaptiveD9SeparatedMark2293Through2309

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

theorem endpoint0 : analyticMarkedFor packedPower ⟨0,by decide⟩=8303614340644 := by
  have totalAt200 : markedEndpointPart ⟨0,by decide⟩ 259 4=62663927438 :=
    mark0_200
  have totalAt187 : markedEndpointPart ⟨0,by decide⟩ 246 17=269548635902 :=
    certifiedMarkedConcat ⟨0,by decide⟩ 246 13 4 206884708464 62663927438 269548635902 mark0_187 totalAt200 (by decide)
  have totalAt178 : markedEndpointPart ⟨0,by decide⟩ 237 26=413781595477 :=
    certifiedMarkedConcat ⟨0,by decide⟩ 237 9 17 144232959575 269548635902 413781595477 mark0_178 totalAt187 (by decide)
  have totalAt171 : markedEndpointPart ⟨0,by decide⟩ 230 33=527844485545 :=
    certifiedMarkedConcat ⟨0,by decide⟩ 230 7 26 114062890068 413781595477 527844485545 mark0_171 totalAt178 (by decide)
  have totalAt165 : markedEndpointPart ⟨0,by decide⟩ 224 39=628569660415 :=
    certifiedMarkedConcat ⟨0,by decide⟩ 224 6 33 100725174870 527844485545 628569660415 mark0_165 totalAt171 (by decide)
  have totalAt159 : markedEndpointPart ⟨0,by decide⟩ 218 45=737762166601 :=
    certifiedMarkedConcat ⟨0,by decide⟩ 218 6 39 109192506186 628569660415 737762166601 mark0_159 totalAt165 (by decide)
  have totalAt153 : markedEndpointPart ⟨0,by decide⟩ 212 51=856794545276 :=
    certifiedMarkedConcat ⟨0,by decide⟩ 212 6 45 119032378675 737762166601 856794545276 mark0_153 totalAt159 (by decide)
  have totalAt147 : markedEndpointPart ⟨0,by decide⟩ 206 57=984768897058 :=
    certifiedMarkedConcat ⟨0,by decide⟩ 206 6 51 127974351782 856794545276 984768897058 mark0_147 totalAt153 (by decide)
  have totalAt141 : markedEndpointPart ⟨0,by decide⟩ 200 63=1121709286232 :=
    certifiedMarkedConcat ⟨0,by decide⟩ 200 6 57 136940389174 984768897058 1121709286232 mark0_141 totalAt147 (by decide)
  have totalAt134 : markedEndpointPart ⟨0,by decide⟩ 193 70=1292974391332 :=
    certifiedMarkedConcat ⟨0,by decide⟩ 193 7 63 171265105100 1121709286232 1292974391332 mark0_134 totalAt141 (by decide)
  have totalAt127 : markedEndpointPart ⟨0,by decide⟩ 186 77=1476647745599 :=
    certifiedMarkedConcat ⟨0,by decide⟩ 186 7 70 183673354267 1292974391332 1476647745599 mark0_127 totalAt134 (by decide)
  have totalAt120 : markedEndpointPart ⟨0,by decide⟩ 179 84=1673360657408 :=
    certifiedMarkedConcat ⟨0,by decide⟩ 179 7 77 196712911809 1476647745599 1673360657408 mark0_120 totalAt127 (by decide)
  have totalAt113 : markedEndpointPart ⟨0,by decide⟩ 172 91=1883257565137 :=
    certifiedMarkedConcat ⟨0,by decide⟩ 172 7 84 209896907729 1673360657408 1883257565137 mark0_113 totalAt120 (by decide)
  have totalAt106 : markedEndpointPart ⟨0,by decide⟩ 165 98=2107324693833 :=
    certifiedMarkedConcat ⟨0,by decide⟩ 165 7 91 224067128696 1883257565137 2107324693833 mark0_106 totalAt113 (by decide)
  have totalAt99 : markedEndpointPart ⟨0,by decide⟩ 158 105=2346258344253 :=
    certifiedMarkedConcat ⟨0,by decide⟩ 158 7 98 238933650420 2107324693833 2346258344253 mark0_99 totalAt106 (by decide)
  have totalAt92 : markedEndpointPart ⟨0,by decide⟩ 151 112=2600926668851 :=
    certifiedMarkedConcat ⟨0,by decide⟩ 151 7 105 254668324598 2346258344253 2600926668851 mark0_92 totalAt99 (by decide)
  have totalAt85 : markedEndpointPart ⟨0,by decide⟩ 144 119=2869600063490 :=
    certifiedMarkedConcat ⟨0,by decide⟩ 144 7 112 268673394639 2600926668851 2869600063490 mark0_85 totalAt92 (by decide)
  have totalAt78 : markedEndpointPart ⟨0,by decide⟩ 137 126=3151014063537 :=
    certifiedMarkedConcat ⟨0,by decide⟩ 137 7 119 281414000047 2869600063490 3151014063537 mark0_78 totalAt85 (by decide)
  have totalAt71 : markedEndpointPart ⟨0,by decide⟩ 130 133=3446471329069 :=
    certifiedMarkedConcat ⟨0,by decide⟩ 130 7 126 295457265532 3151014063537 3446471329069 mark0_71 totalAt78 (by decide)
  have totalAt64 : markedEndpointPart ⟨0,by decide⟩ 123 140=3758000419895 :=
    certifiedMarkedConcat ⟨0,by decide⟩ 123 7 133 311529090826 3446471329069 3758000419895 mark0_64 totalAt71 (by decide)
  have totalAt57 : markedEndpointPart ⟨0,by decide⟩ 116 147=4090069407655 :=
    certifiedMarkedConcat ⟨0,by decide⟩ 116 7 140 332068987760 3758000419895 4090069407655 mark0_57 totalAt64 (by decide)
  have totalAt50 : markedEndpointPart ⟨0,by decide⟩ 109 154=4447576137346 :=
    certifiedMarkedConcat ⟨0,by decide⟩ 109 7 147 357506729691 4090069407655 4447576137346 mark0_50 totalAt57 (by decide)
  have totalAt44 : markedEndpointPart ⟨0,by decide⟩ 103 160=4778432043367 :=
    certifiedMarkedConcat ⟨0,by decide⟩ 103 6 154 330855906021 4447576137346 4778432043367 mark0_44 totalAt50 (by decide)
  have totalAt38 : markedEndpointPart ⟨0,by decide⟩ 97 166=5135819875317 :=
    certifiedMarkedConcat ⟨0,by decide⟩ 97 6 160 357387831950 4778432043367 5135819875317 mark0_38 totalAt44 (by decide)
  have totalAt32 : markedEndpointPart ⟨0,by decide⟩ 91 172=5524075632240 :=
    certifiedMarkedConcat ⟨0,by decide⟩ 91 6 166 388255756923 5135819875317 5524075632240 mark0_32 totalAt38 (by decide)
  have totalAt26 : markedEndpointPart ⟨0,by decide⟩ 85 178=5948374382203 :=
    certifiedMarkedConcat ⟨0,by decide⟩ 85 6 172 424298749963 5524075632240 5948374382203 mark0_26 totalAt32 (by decide)
  have totalAt20 : markedEndpointPart ⟨0,by decide⟩ 79 184=6415385891875 :=
    certifiedMarkedConcat ⟨0,by decide⟩ 79 6 178 467011509672 5948374382203 6415385891875 mark0_20 totalAt26 (by decide)
  have totalAt14 : markedEndpointPart ⟨0,by decide⟩ 73 190=6933034996355 :=
    certifiedMarkedConcat ⟨0,by decide⟩ 73 6 184 517649104480 6415385891875 6933034996355 mark0_14 totalAt20 (by decide)
  have totalAt7 : markedEndpointPart ⟨0,by decide⟩ 66 197=7613006696411 :=
    certifiedMarkedConcat ⟨0,by decide⟩ 66 7 190 679971700056 6933034996355 7613006696411 mark0_7 totalAt14 (by decide)
  have totalAt0 : markedEndpointPart ⟨0,by decide⟩ 59 204=8303614340644 :=
    certifiedMarkedConcat ⟨0,by decide⟩ 59 7 197 690607644233 7613006696411 8303614340644 mark0_0 totalAt7 (by decide)
  exact (markedEndpoint_whole ⟨0,by decide⟩).symm.trans totalAt0

theorem endpoint1 : analyticMarkedFor packedPower ⟨1,by decide⟩=8293797284286 := by
  have totalAt200 : markedEndpointPart ⟨1,by decide⟩ 259 4=62058496589 :=
    mark1_200
  have totalAt187 : markedEndpointPart ⟨1,by decide⟩ 246 17=267247032850 :=
    certifiedMarkedConcat ⟨1,by decide⟩ 246 13 4 205188536261 62058496589 267247032850 mark1_187 totalAt200 (by decide)
  have totalAt178 : markedEndpointPart ⟨1,by decide⟩ 237 26=410685433451 :=
    certifiedMarkedConcat ⟨1,by decide⟩ 237 9 17 143438400601 267247032850 410685433451 mark1_178 totalAt187 (by decide)
  have totalAt171 : markedEndpointPart ⟨1,by decide⟩ 230 33=524216031638 :=
    certifiedMarkedConcat ⟨1,by decide⟩ 230 7 26 113530598187 410685433451 524216031638 mark1_171 totalAt178 (by decide)
  have totalAt165 : markedEndpointPart ⟨1,by decide⟩ 224 39=624668941729 :=
    certifiedMarkedConcat ⟨1,by decide⟩ 224 6 33 100452910091 524216031638 624668941729 mark1_165 totalAt171 (by decide)
  have totalAt159 : markedEndpointPart ⟨1,by decide⟩ 218 45=733688838128 :=
    certifiedMarkedConcat ⟨1,by decide⟩ 218 6 39 109019896399 624668941729 733688838128 mark1_159 totalAt165 (by decide)
  have totalAt153 : markedEndpointPart ⟨1,by decide⟩ 212 51=852498920599 :=
    certifiedMarkedConcat ⟨1,by decide⟩ 212 6 45 118810082471 733688838128 852498920599 mark1_153 totalAt159 (by decide)
  have totalAt147 : markedEndpointPart ⟨1,by decide⟩ 206 57=980267722316 :=
    certifiedMarkedConcat ⟨1,by decide⟩ 206 6 51 127768801717 852498920599 980267722316 mark1_147 totalAt153 (by decide)
  have totalAt141 : markedEndpointPart ⟨1,by decide⟩ 200 63=1116983987618 :=
    certifiedMarkedConcat ⟨1,by decide⟩ 200 6 57 136716265302 980267722316 1116983987618 mark1_141 totalAt147 (by decide)
  have totalAt134 : markedEndpointPart ⟨1,by decide⟩ 193 70=1287958999037 :=
    certifiedMarkedConcat ⟨1,by decide⟩ 193 7 63 170975011419 1116983987618 1287958999037 mark1_134 totalAt141 (by decide)
  have totalAt127 : markedEndpointPart ⟨1,by decide⟩ 186 77=1471354580462 :=
    certifiedMarkedConcat ⟨1,by decide⟩ 186 7 70 183395581425 1287958999037 1471354580462 mark1_127 totalAt134 (by decide)
  have totalAt120 : markedEndpointPart ⟨1,by decide⟩ 179 84=1667757168750 :=
    certifiedMarkedConcat ⟨1,by decide⟩ 179 7 77 196402588288 1471354580462 1667757168750 mark1_120 totalAt127 (by decide)
  have totalAt113 : markedEndpointPart ⟨1,by decide⟩ 172 91=1877381218782 :=
    certifiedMarkedConcat ⟨1,by decide⟩ 172 7 84 209624050032 1667757168750 1877381218782 mark1_113 totalAt120 (by decide)
  have totalAt106 : markedEndpointPart ⟨1,by decide⟩ 165 98=2101144176115 :=
    certifiedMarkedConcat ⟨1,by decide⟩ 165 7 91 223762957333 1877381218782 2101144176115 mark1_106 totalAt113 (by decide)
  have totalAt99 : markedEndpointPart ⟨1,by decide⟩ 158 105=2339763489752 :=
    certifiedMarkedConcat ⟨1,by decide⟩ 158 7 98 238619313637 2101144176115 2339763489752 mark1_99 totalAt106 (by decide)
  have totalAt92 : markedEndpointPart ⟨1,by decide⟩ 151 112=2594095980324 :=
    certifiedMarkedConcat ⟨1,by decide⟩ 151 7 105 254332490572 2339763489752 2594095980324 mark1_92 totalAt99 (by decide)
  have totalAt85 : markedEndpointPart ⟨1,by decide⟩ 144 119=2862359596516 :=
    certifiedMarkedConcat ⟨1,by decide⟩ 144 7 112 268263616192 2594095980324 2862359596516 mark1_85 totalAt92 (by decide)
  have totalAt78 : markedEndpointPart ⟨1,by decide⟩ 137 126=3143364395700 :=
    certifiedMarkedConcat ⟨1,by decide⟩ 137 7 119 281004799184 2862359596516 3143364395700 mark1_78 totalAt85 (by decide)
  have totalAt71 : markedEndpointPart ⟨1,by decide⟩ 130 133=3438417275170 :=
    certifiedMarkedConcat ⟨1,by decide⟩ 130 7 126 295052879470 3143364395700 3438417275170 mark1_71 totalAt78 (by decide)
  have totalAt64 : markedEndpointPart ⟨1,by decide⟩ 123 140=3749596419732 :=
    certifiedMarkedConcat ⟨1,by decide⟩ 123 7 133 311179144562 3438417275170 3749596419732 mark1_64 totalAt71 (by decide)
  have totalAt57 : markedEndpointPart ⟨1,by decide⟩ 116 147=4081370012698 :=
    certifiedMarkedConcat ⟨1,by decide⟩ 116 7 140 331773592966 3749596419732 4081370012698 mark1_57 totalAt64 (by decide)
  have totalAt50 : markedEndpointPart ⟨1,by decide⟩ 109 154=4438642529154 :=
    certifiedMarkedConcat ⟨1,by decide⟩ 109 7 147 357272516456 4081370012698 4438642529154 mark1_50 totalAt57 (by decide)
  have totalAt44 : markedEndpointPart ⟨1,by decide⟩ 103 160=4769328816737 :=
    certifiedMarkedConcat ⟨1,by decide⟩ 103 6 154 330686287583 4438642529154 4769328816737 mark1_44 totalAt50 (by decide)
  have totalAt38 : markedEndpointPart ⟨1,by decide⟩ 97 166=5126571119679 :=
    certifiedMarkedConcat ⟨1,by decide⟩ 97 6 160 357242302942 4769328816737 5126571119679 mark1_38 totalAt44 (by decide)
  have totalAt32 : markedEndpointPart ⟨1,by decide⟩ 91 172=5514701043864 :=
    certifiedMarkedConcat ⟨1,by decide⟩ 91 6 166 388129924185 5126571119679 5514701043864 mark1_32 totalAt38 (by decide)
  have totalAt26 : markedEndpointPart ⟨1,by decide⟩ 85 178=5938886262812 :=
    certifiedMarkedConcat ⟨1,by decide⟩ 85 6 172 424185218948 5514701043864 5938886262812 mark1_26 totalAt32 (by decide)
  have totalAt20 : markedEndpointPart ⟨1,by decide⟩ 79 184=6405812692979 :=
    certifiedMarkedConcat ⟨1,by decide⟩ 79 6 178 466926430167 5938886262812 6405812692979 mark1_20 totalAt26 (by decide)
  have totalAt14 : markedEndpointPart ⟨1,by decide⟩ 73 190=6923386499314 :=
    certifiedMarkedConcat ⟨1,by decide⟩ 73 6 184 517573806335 6405812692979 6923386499314 mark1_14 totalAt20 (by decide)
  have totalAt7 : markedEndpointPart ⟨1,by decide⟩ 66 197=7603271462467 :=
    certifiedMarkedConcat ⟨1,by decide⟩ 66 7 190 679884963153 6923386499314 7603271462467 mark1_7 totalAt14 (by decide)
  have totalAt0 : markedEndpointPart ⟨1,by decide⟩ 59 204=8293797284286 :=
    certifiedMarkedConcat ⟨1,by decide⟩ 59 7 197 690525821819 7603271462467 8293797284286 mark1_0 totalAt7 (by decide)
  exact (markedEndpoint_whole ⟨1,by decide⟩).symm.trans totalAt0

theorem endpoint14 : analyticMarkedFor packedPower ⟨14,by decide⟩=8290060413867 := by
  have totalAt200 : markedEndpointPart ⟨14,by decide⟩ 259 4=62843766532 :=
    mark14_200
  have totalAt187 : markedEndpointPart ⟨14,by decide⟩ 246 17=266829199407 :=
    certifiedMarkedConcat ⟨14,by decide⟩ 246 13 4 203985432875 62843766532 266829199407 mark14_187 totalAt200 (by decide)
  have totalAt178 : markedEndpointPart ⟨14,by decide⟩ 237 26=409797607023 :=
    certifiedMarkedConcat ⟨14,by decide⟩ 237 9 17 142968407616 266829199407 409797607023 mark14_178 totalAt187 (by decide)
  have totalAt171 : markedEndpointPart ⟨14,by decide⟩ 230 33=522816242016 :=
    certifiedMarkedConcat ⟨14,by decide⟩ 230 7 26 113018634993 409797607023 522816242016 mark14_171 totalAt178 (by decide)
  have totalAt165 : markedEndpointPart ⟨14,by decide⟩ 224 39=623802801551 :=
    certifiedMarkedConcat ⟨14,by decide⟩ 224 6 33 100986559535 522816242016 623802801551 mark14_165 totalAt171 (by decide)
  have totalAt159 : markedEndpointPart ⟨14,by decide⟩ 218 45=733921100298 :=
    certifiedMarkedConcat ⟨14,by decide⟩ 218 6 39 110118298747 623802801551 733921100298 mark14_159 totalAt165 (by decide)
  have totalAt153 : markedEndpointPart ⟨14,by decide⟩ 212 51=853351626291 :=
    certifiedMarkedConcat ⟨14,by decide⟩ 212 6 45 119430525993 733921100298 853351626291 mark14_153 totalAt159 (by decide)
  have totalAt147 : markedEndpointPart ⟨14,by decide⟩ 206 57=981786958957 :=
    certifiedMarkedConcat ⟨14,by decide⟩ 206 6 51 128435332666 853351626291 981786958957 mark14_147 totalAt153 (by decide)
  have totalAt141 : markedEndpointPart ⟨14,by decide⟩ 200 63=1118925213539 :=
    certifiedMarkedConcat ⟨14,by decide⟩ 200 6 57 137138254582 981786958957 1118925213539 mark14_141 totalAt147 (by decide)
  have totalAt134 : markedEndpointPart ⟨14,by decide⟩ 193 70=1290047068134 :=
    certifiedMarkedConcat ⟨14,by decide⟩ 193 7 63 171121854595 1118925213539 1290047068134 mark14_134 totalAt141 (by decide)
  have totalAt127 : markedEndpointPart ⟨14,by decide⟩ 186 77=1473577927210 :=
    certifiedMarkedConcat ⟨14,by decide⟩ 186 7 70 183530859076 1290047068134 1473577927210 mark14_127 totalAt134 (by decide)
  have totalAt120 : markedEndpointPart ⟨14,by decide⟩ 179 84=1669750189604 :=
    certifiedMarkedConcat ⟨14,by decide⟩ 179 7 77 196172262394 1473577927210 1669750189604 mark14_120 totalAt127 (by decide)
  have totalAt113 : markedEndpointPart ⟨14,by decide⟩ 172 91=1879353905526 :=
    certifiedMarkedConcat ⟨14,by decide⟩ 172 7 84 209603715922 1669750189604 1879353905526 mark14_113 totalAt120 (by decide)
  have totalAt106 : markedEndpointPart ⟨14,by decide⟩ 165 98=2102756796150 :=
    certifiedMarkedConcat ⟨14,by decide⟩ 165 7 91 223402890624 1879353905526 2102756796150 mark14_106 totalAt113 (by decide)
  have totalAt99 : markedEndpointPart ⟨14,by decide⟩ 158 105=2340853980958 :=
    certifiedMarkedConcat ⟨14,by decide⟩ 158 7 98 238097184808 2102756796150 2340853980958 mark14_99 totalAt106 (by decide)
  have totalAt92 : markedEndpointPart ⟨14,by decide⟩ 151 112=2594412942253 :=
    certifiedMarkedConcat ⟨14,by decide⟩ 151 7 105 253558961295 2340853980958 2594412942253 mark14_92 totalAt99 (by decide)
  have totalAt85 : markedEndpointPart ⟨14,by decide⟩ 144 119=2861218223141 :=
    certifiedMarkedConcat ⟨14,by decide⟩ 144 7 112 266805280888 2594412942253 2861218223141 mark14_85 totalAt92 (by decide)
  have totalAt78 : markedEndpointPart ⟨14,by decide⟩ 137 126=3140668187444 :=
    certifiedMarkedConcat ⟨14,by decide⟩ 137 7 119 279449964303 2861218223141 3140668187444 mark14_78 totalAt85 (by decide)
  have totalAt71 : markedEndpointPart ⟨14,by decide⟩ 130 133=3434118912559 :=
    certifiedMarkedConcat ⟨14,by decide⟩ 130 7 126 293450725115 3140668187444 3434118912559 mark14_71 totalAt78 (by decide)
  have totalAt64 : markedEndpointPart ⟨14,by decide⟩ 123 140=3744063320315 :=
    certifiedMarkedConcat ⟨14,by decide⟩ 123 7 133 309944407756 3434118912559 3744063320315 mark14_64 totalAt71 (by decide)
  have totalAt57 : markedEndpointPart ⟨14,by decide⟩ 116 147=4074990158928 :=
    certifiedMarkedConcat ⟨14,by decide⟩ 116 7 140 330926838613 3744063320315 4074990158928 mark14_57 totalAt64 (by decide)
  have totalAt50 : markedEndpointPart ⟨14,by decide⟩ 109 154=4431868375277 :=
    certifiedMarkedConcat ⟨14,by decide⟩ 109 7 147 356878216349 4074990158928 4431868375277 mark14_50 totalAt57 (by decide)
  have totalAt44 : markedEndpointPart ⟨14,by decide⟩ 103 160=4762440915272 :=
    certifiedMarkedConcat ⟨14,by decide⟩ 103 6 154 330572539995 4431868375277 4762440915272 mark14_44 totalAt50 (by decide)
  have totalAt38 : markedEndpointPart ⟨14,by decide⟩ 97 166=5119743069307 :=
    certifiedMarkedConcat ⟨14,by decide⟩ 97 6 160 357302154035 4762440915272 5119743069307 mark14_38 totalAt44 (by decide)
  have totalAt32 : markedEndpointPart ⟨14,by decide⟩ 91 172=5508077080476 :=
    certifiedMarkedConcat ⟨14,by decide⟩ 91 6 166 388334011169 5119743069307 5508077080476 mark14_32 totalAt38 (by decide)
  have totalAt26 : markedEndpointPart ⟨14,by decide⟩ 85 178=5932570144975 :=
    certifiedMarkedConcat ⟨14,by decide⟩ 85 6 172 424493064499 5508077080476 5932570144975 mark14_26 totalAt32 (by decide)
  have totalAt20 : markedEndpointPart ⟨14,by decide⟩ 79 184=6400054836496 :=
    certifiedMarkedConcat ⟨14,by decide⟩ 79 6 178 467484691521 5932570144975 6400054836496 mark14_20 totalAt26 (by decide)
  have totalAt14 : markedEndpointPart ⟨14,by decide⟩ 73 190=6918266375293 :=
    certifiedMarkedConcat ⟨14,by decide⟩ 73 6 184 518211538797 6400054836496 6918266375293 mark14_14 totalAt20 (by decide)
  have totalAt7 : markedEndpointPart ⟨14,by decide⟩ 66 197=7598900863127 :=
    certifiedMarkedConcat ⟨14,by decide⟩ 66 7 190 680634487834 6918266375293 7598900863127 mark14_7 totalAt14 (by decide)
  have totalAt0 : markedEndpointPart ⟨14,by decide⟩ 59 204=8290060413867 :=
    certifiedMarkedConcat ⟨14,by decide⟩ 59 7 197 691159550740 7598900863127 8290060413867 mark14_0 totalAt7 (by decide)
  exact (markedEndpoint_whole ⟨14,by decide⟩).symm.trans totalAt0

theorem endpoint15 : analyticMarkedFor packedPower ⟨15,by decide⟩=8286720556856 := by
  have totalAt200 : markedEndpointPart ⟨15,by decide⟩ 259 4=62666825325 :=
    mark15_200
  have totalAt187 : markedEndpointPart ⟨15,by decide⟩ 246 17=266120998045 :=
    certifiedMarkedConcat ⟨15,by decide⟩ 246 13 4 203454172720 62666825325 266120998045 mark15_187 totalAt200 (by decide)
  have totalAt178 : markedEndpointPart ⟨15,by decide⟩ 237 26=408843953327 :=
    certifiedMarkedConcat ⟨15,by decide⟩ 237 9 17 142722955282 266120998045 408843953327 mark15_178 totalAt187 (by decide)
  have totalAt171 : markedEndpointPart ⟨15,by decide⟩ 230 33=521699015290 :=
    certifiedMarkedConcat ⟨15,by decide⟩ 230 7 26 112855061963 408843953327 521699015290 mark15_171 totalAt178 (by decide)
  have totalAt165 : markedEndpointPart ⟨15,by decide⟩ 224 39=622594053765 :=
    certifiedMarkedConcat ⟨15,by decide⟩ 224 6 33 100895038475 521699015290 622594053765 mark15_165 totalAt171 (by decide)
  have totalAt159 : markedEndpointPart ⟨15,by decide⟩ 218 45=732644891036 :=
    certifiedMarkedConcat ⟨15,by decide⟩ 218 6 39 110050837271 622594053765 732644891036 mark15_159 totalAt165 (by decide)
  have totalAt153 : markedEndpointPart ⟨15,by decide⟩ 212 51=851992340433 :=
    certifiedMarkedConcat ⟨15,by decide⟩ 212 6 45 119347449397 732644891036 851992340433 mark15_153 totalAt159 (by decide)
  have totalAt147 : markedEndpointPart ⟨15,by decide⟩ 206 57=980352080383 :=
    certifiedMarkedConcat ⟨15,by decide⟩ 206 6 51 128359739950 851992340433 980352080383 mark15_147 totalAt153 (by decide)
  have totalAt141 : markedEndpointPart ⟨15,by decide⟩ 200 63=1117408483579 :=
    certifiedMarkedConcat ⟨15,by decide⟩ 200 6 57 137056403196 980352080383 1117408483579 mark15_141 totalAt147 (by decide)
  have totalAt134 : markedEndpointPart ⟨15,by decide⟩ 193 70=1288424543596 :=
    certifiedMarkedConcat ⟨15,by decide⟩ 193 7 63 171016060017 1117408483579 1288424543596 mark15_134 totalAt141 (by decide)
  have totalAt127 : markedEndpointPart ⟨15,by decide⟩ 186 77=1471854264183 :=
    certifiedMarkedConcat ⟨15,by decide⟩ 186 7 70 183429720587 1288424543596 1471854264183 mark15_127 totalAt134 (by decide)
  have totalAt120 : markedEndpointPart ⟨15,by decide⟩ 179 84=1667913707096 :=
    certifiedMarkedConcat ⟨15,by decide⟩ 179 7 77 196059442913 1471854264183 1667913707096 mark15_120 totalAt127 (by decide)
  have totalAt113 : markedEndpointPart ⟨15,by decide⟩ 172 91=1877418357987 :=
    certifiedMarkedConcat ⟨15,by decide⟩ 172 7 84 209504650891 1667913707096 1877418357987 mark15_113 totalAt120 (by decide)
  have totalAt106 : markedEndpointPart ⟨15,by decide⟩ 165 98=2100710947027 :=
    certifiedMarkedConcat ⟨15,by decide⟩ 165 7 91 223292589040 1877418357987 2100710947027 mark15_106 totalAt113 (by decide)
  have totalAt99 : markedEndpointPart ⟨15,by decide⟩ 158 105=2338694221694 :=
    certifiedMarkedConcat ⟨15,by decide⟩ 158 7 98 237983274667 2100710947027 2338694221694 mark15_99 totalAt106 (by decide)
  have totalAt92 : markedEndpointPart ⟨15,by decide⟩ 151 112=2592131293842 :=
    certifiedMarkedConcat ⟨15,by decide⟩ 151 7 105 253437072148 2338694221694 2592131293842 mark15_92 totalAt99 (by decide)
  have totalAt85 : markedEndpointPart ⟨15,by decide⟩ 144 119=2858788391012 :=
    certifiedMarkedConcat ⟨15,by decide⟩ 144 7 112 266657097170 2592131293842 2858788391012 mark15_85 totalAt92 (by decide)
  have totalAt78 : markedEndpointPart ⟨15,by decide⟩ 137 126=3138089924500 :=
    certifiedMarkedConcat ⟨15,by decide⟩ 137 7 119 279301533488 2858788391012 3138089924500 mark15_78 totalAt85 (by decide)
  have totalAt71 : markedEndpointPart ⟨15,by decide⟩ 130 133=3431394086425 :=
    certifiedMarkedConcat ⟨15,by decide⟩ 130 7 126 293304161925 3138089924500 3431394086425 mark15_71 totalAt78 (by decide)
  have totalAt64 : markedEndpointPart ⟨15,by decide⟩ 123 140=3741211948677 :=
    certifiedMarkedConcat ⟨15,by decide⟩ 123 7 133 309817862252 3431394086425 3741211948677 mark15_64 totalAt71 (by decide)
  have totalAt57 : markedEndpointPart ⟨15,by decide⟩ 116 147=4072032424301 :=
    certifiedMarkedConcat ⟨15,by decide⟩ 116 7 140 330820475624 3741211948677 4072032424301 mark15_57 totalAt64 (by decide)
  have totalAt50 : markedEndpointPart ⟨15,by decide⟩ 109 154=4428826484843 :=
    certifiedMarkedConcat ⟨15,by decide⟩ 109 7 147 356794060542 4072032424301 4428826484843 mark15_50 totalAt57 (by decide)
  have totalAt44 : markedEndpointPart ⟨15,by decide⟩ 103 160=4759337976105 :=
    certifiedMarkedConcat ⟨15,by decide⟩ 103 6 154 330511491262 4428826484843 4759337976105 mark15_44 totalAt50 (by decide)
  have totalAt38 : markedEndpointPart ⟨15,by decide⟩ 97 166=5116587505952 :=
    certifiedMarkedConcat ⟨15,by decide⟩ 97 6 160 357249529847 4759337976105 5116587505952 mark15_38 totalAt44 (by decide)
  have totalAt32 : markedEndpointPart ⟨15,by decide⟩ 91 172=5504875937252 :=
    certifiedMarkedConcat ⟨15,by decide⟩ 91 6 166 388288431300 5116587505952 5504875937252 mark15_32 totalAt38 (by decide)
  have totalAt26 : markedEndpointPart ⟨15,by decide⟩ 85 178=5929329433978 :=
    certifiedMarkedConcat ⟨15,by decide⟩ 85 6 172 424453496726 5504875937252 5929329433978 mark15_26 totalAt32 (by decide)
  have totalAt20 : markedEndpointPart ⟨15,by decide⟩ 79 184=6396787694081 :=
    certifiedMarkedConcat ⟨15,by decide⟩ 79 6 178 467458260103 5929329433978 6396787694081 mark15_20 totalAt26 (by decide)
  have totalAt14 : markedEndpointPart ⟨15,by decide⟩ 73 190=6914976730725 :=
    certifiedMarkedConcat ⟨15,by decide⟩ 73 6 184 518189036644 6396787694081 6914976730725 mark15_14 totalAt20 (by decide)
  have totalAt7 : markedEndpointPart ⟨15,by decide⟩ 66 197=7595585375364 :=
    certifiedMarkedConcat ⟨15,by decide⟩ 66 7 190 680608644639 6914976730725 7595585375364 mark15_7 totalAt14 (by decide)
  have totalAt0 : markedEndpointPart ⟨15,by decide⟩ 59 204=8286720556856 :=
    certifiedMarkedConcat ⟨15,by decide⟩ 59 7 197 691135181492 7595585375364 8286720556856 mark15_0 totalAt7 (by decide)
  exact (markedEndpoint_whole ⟨15,by decide⟩).symm.trans totalAt0

end
end OppermannP2.AdaptiveD9SeparatedMark2293Through2309
