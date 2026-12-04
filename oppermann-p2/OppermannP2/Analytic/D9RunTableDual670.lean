import OppermannP2.Analytic.D9RunDualReceipts
import OppermannP2.Analytic.D9RunTableFast670

namespace OppermannP2.D9Terminal.H670

open Finset BrunBudget D9CoarseProfile

set_option maxRecDepth 50000
set_option maxHeartbeats 0
set_option Elab.async false

def runFastSpatial (i : ℕ) : ℕ :=
  RunReceipt.fastSpatialWord Registry670.packedPrice anchor i (runReceipts i)

private def fastSpatialGroup (start count : ℕ) : ℕ :=
  ((List.range' start count).map runFastSpatial).sum

private theorem append_fast_cost {start mid count x y : ℕ} (left : start ≤ mid)
    (lower : x ≤ ∑ i∈Ico start mid,runFastSpatial i) (added : y ≤ fastSpatialGroup mid count) :
    x+y ≤ ∑ i∈Ico start (mid+count),runFastSpatial i := by
  rw [←sum_Ico_consecutive runFastSpatial left (Nat.le_add_right _ _)]
  apply Nat.add_le_add lower
  rw [←List.toFinset_range'_1,List.sum_toFinset _ List.nodup_range',←fastSpatialGroup]
  exact added


private theorem fast70 : 248956049 ≤ fastSpatialGroup 70 4 := by decide +kernel

private theorem prefix74 : 248956049 ≤ ∑ i∈Ico 70 74,runFastSpatial i :=
  @append_fast_cost 70 70 4 0 248956049 (by decide) (by simp only [Ico_self,sum_empty,le_refl]) fast70

private theorem fast74 : 287260165 ≤ fastSpatialGroup 74 4 := by decide +kernel

private theorem prefix78 : 536216214 ≤ ∑ i∈Ico 70 78,runFastSpatial i :=
  @append_fast_cost 70 74 4 248956049 287260165 (by decide) prefix74 fast74

private theorem fast78 : 283732824 ≤ fastSpatialGroup 78 4 := by decide +kernel

private theorem prefix82 : 819949038 ≤ ∑ i∈Ico 70 82,runFastSpatial i :=
  @append_fast_cost 70 78 4 536216214 283732824 (by decide) prefix78 fast78

private theorem fast82 : 280501506 ≤ fastSpatialGroup 82 4 := by decide +kernel

private theorem prefix86 : 1100450544 ≤ ∑ i∈Ico 70 86,runFastSpatial i :=
  @append_fast_cost 70 82 4 819949038 280501506 (by decide) prefix82 fast82

private theorem fast86 : 277524081 ≤ fastSpatialGroup 86 4 := by decide +kernel

private theorem prefix90 : 1377974625 ≤ ∑ i∈Ico 70 90,runFastSpatial i :=
  @append_fast_cost 70 86 4 1100450544 277524081 (by decide) prefix86 fast86

private theorem fast90 : 274797044 ≤ fastSpatialGroup 90 4 := by decide +kernel

private theorem prefix94 : 1652771669 ≤ ∑ i∈Ico 70 94,runFastSpatial i :=
  @append_fast_cost 70 90 4 1377974625 274797044 (by decide) prefix90 fast90

private theorem fast94 : 273555152 ≤ fastSpatialGroup 94 4 := by decide +kernel

private theorem prefix98 : 1926326821 ≤ ∑ i∈Ico 70 98,runFastSpatial i :=
  @append_fast_cost 70 94 4 1652771669 273555152 (by decide) prefix94 fast94

private theorem fast98 : 176665765 ≤ fastSpatialGroup 98 4 := by decide +kernel

private theorem prefix102 : 2102992586 ≤ ∑ i∈Ico 70 102,runFastSpatial i :=
  @append_fast_cost 70 98 4 1926326821 176665765 (by decide) prefix98 fast98

private theorem fast102 : 150669293 ≤ fastSpatialGroup 102 4 := by decide +kernel

private theorem prefix106 : 2253661879 ≤ ∑ i∈Ico 70 106,runFastSpatial i :=
  @append_fast_cost 70 102 4 2102992586 150669293 (by decide) prefix102 fast102

private theorem fast106 : 134345260 ≤ fastSpatialGroup 106 4 := by decide +kernel

private theorem prefix110 : 2388007139 ≤ ∑ i∈Ico 70 110,runFastSpatial i :=
  @append_fast_cost 70 106 4 2253661879 134345260 (by decide) prefix106 fast106

private theorem fast110 : 146777678 ≤ fastSpatialGroup 110 4 := by decide +kernel

private theorem prefix114 : 2534784817 ≤ ∑ i∈Ico 70 114,runFastSpatial i :=
  @append_fast_cost 70 110 4 2388007139 146777678 (by decide) prefix110 fast110

private theorem fast114 : 161432928 ≤ fastSpatialGroup 114 4 := by decide +kernel

private theorem prefix118 : 2696217745 ≤ ∑ i∈Ico 70 118,runFastSpatial i :=
  @append_fast_cost 70 114 4 2534784817 161432928 (by decide) prefix114 fast114

private theorem fast118 : 194083520 ≤ fastSpatialGroup 118 4 := by decide +kernel

private theorem prefix122 : 2890301265 ≤ ∑ i∈Ico 70 122,runFastSpatial i :=
  @append_fast_cost 70 118 4 2696217745 194083520 (by decide) prefix118 fast118

private theorem fast122 : 207787856 ≤ fastSpatialGroup 122 4 := by decide +kernel

private theorem prefix126 : 3098089121 ≤ ∑ i∈Ico 70 126,runFastSpatial i :=
  @append_fast_cost 70 122 4 2890301265 207787856 (by decide) prefix122 fast122

private theorem fast126 : 240560648 ≤ fastSpatialGroup 126 4 := by decide +kernel

private theorem prefix130 : 3338649769 ≤ ∑ i∈Ico 70 130,runFastSpatial i :=
  @append_fast_cost 70 126 4 3098089121 240560648 (by decide) prefix126 fast126

private theorem fast130 : 249531767 ≤ fastSpatialGroup 130 4 := by decide +kernel

private theorem prefix134 : 3588181536 ≤ ∑ i∈Ico 70 134,runFastSpatial i :=
  @append_fast_cost 70 130 4 3338649769 249531767 (by decide) prefix130 fast130

private theorem fast134 : 277396524 ≤ fastSpatialGroup 134 4 := by decide +kernel

private theorem prefix138 : 3865578060 ≤ ∑ i∈Ico 70 138,runFastSpatial i :=
  @append_fast_cost 70 134 4 3588181536 277396524 (by decide) prefix134 fast134

private theorem fast138 : 327864511 ≤ fastSpatialGroup 138 4 := by decide +kernel

private theorem prefix142 : 4193442571 ≤ ∑ i∈Ico 70 142,runFastSpatial i :=
  @append_fast_cost 70 138 4 3865578060 327864511 (by decide) prefix138 fast138

private theorem fast142 : 338318932 ≤ fastSpatialGroup 142 4 := by decide +kernel

private theorem prefix146 : 4531761503 ≤ ∑ i∈Ico 70 146,runFastSpatial i :=
  @append_fast_cost 70 142 4 4193442571 338318932 (by decide) prefix142 fast142

private theorem fast146 : 336769832 ≤ fastSpatialGroup 146 4 := by decide +kernel

private theorem prefix150 : 4868531335 ≤ ∑ i∈Ico 70 150,runFastSpatial i :=
  @append_fast_cost 70 146 4 4531761503 336769832 (by decide) prefix146 fast146

private theorem fast150 : 388991963 ≤ fastSpatialGroup 150 4 := by decide +kernel

private theorem prefix154 : 5257523298 ≤ ∑ i∈Ico 70 154,runFastSpatial i :=
  @append_fast_cost 70 150 4 4868531335 388991963 (by decide) prefix150 fast150

private theorem fast154 : 390721885 ≤ fastSpatialGroup 154 4 := by decide +kernel

private theorem prefix158 : 5648245183 ≤ ∑ i∈Ico 70 158,runFastSpatial i :=
  @append_fast_cost 70 154 4 5257523298 390721885 (by decide) prefix154 fast154

private theorem fast158 : 374943718 ≤ fastSpatialGroup 158 4 := by decide +kernel

private theorem prefix162 : 6023188901 ≤ ∑ i∈Ico 70 162,runFastSpatial i :=
  @append_fast_cost 70 158 4 5648245183 374943718 (by decide) prefix158 fast158

private theorem fast162 : 368401227 ≤ fastSpatialGroup 162 4 := by decide +kernel

private theorem prefix166 : 6391590128 ≤ ∑ i∈Ico 70 166,runFastSpatial i :=
  @append_fast_cost 70 162 4 6023188901 368401227 (by decide) prefix162 fast162

private theorem fast166 : 371593687 ≤ fastSpatialGroup 166 4 := by decide +kernel

private theorem prefix170 : 6763183815 ≤ ∑ i∈Ico 70 170,runFastSpatial i :=
  @append_fast_cost 70 166 4 6391590128 371593687 (by decide) prefix166 fast166

private theorem fast170 : 362648741 ≤ fastSpatialGroup 170 4 := by decide +kernel

private theorem prefix174 : 7125832556 ≤ ∑ i∈Ico 70 174,runFastSpatial i :=
  @append_fast_cost 70 170 4 6763183815 362648741 (by decide) prefix170 fast170

private theorem fast174 : 354096740 ≤ fastSpatialGroup 174 4 := by decide +kernel

private theorem prefix178 : 7479929296 ≤ ∑ i∈Ico 70 178,runFastSpatial i :=
  @append_fast_cost 70 174 4 7125832556 354096740 (by decide) prefix174 fast174

private theorem fast178 : 424684481 ≤ fastSpatialGroup 178 4 := by decide +kernel

private theorem prefix182 : 7904613777 ≤ ∑ i∈Ico 70 182,runFastSpatial i :=
  @append_fast_cost 70 178 4 7479929296 424684481 (by decide) prefix178 fast178

private theorem fast182 : 341727996 ≤ fastSpatialGroup 182 4 := by decide +kernel

private theorem prefix186 : 8246341773 ≤ ∑ i∈Ico 70 186,runFastSpatial i :=
  @append_fast_cost 70 182 4 7904613777 341727996 (by decide) prefix182 fast182

private theorem fast186 : 394343905 ≤ fastSpatialGroup 186 4 := by decide +kernel

private theorem prefix190 : 8640685678 ≤ ∑ i∈Ico 70 190,runFastSpatial i :=
  @append_fast_cost 70 186 4 8246341773 394343905 (by decide) prefix186 fast186

private theorem fast190 : 338983072 ≤ fastSpatialGroup 190 4 := by decide +kernel

private theorem prefix194 : 8979668750 ≤ ∑ i∈Ico 70 194,runFastSpatial i :=
  @append_fast_cost 70 190 4 8640685678 338983072 (by decide) prefix190 fast190

private theorem fast194 : 403994537 ≤ fastSpatialGroup 194 4 := by decide +kernel

private theorem prefix198 : 9383663287 ≤ ∑ i∈Ico 70 198,runFastSpatial i :=
  @append_fast_cost 70 194 4 8979668750 403994537 (by decide) prefix194 fast194

private theorem fast198 : 324918274 ≤ fastSpatialGroup 198 4 := by decide +kernel

private theorem prefix202 : 9708581561 ≤ ∑ i∈Ico 70 202,runFastSpatial i :=
  @append_fast_cost 70 198 4 9383663287 324918274 (by decide) prefix198 fast198

private theorem fast202 : 362394259 ≤ fastSpatialGroup 202 4 := by decide +kernel

private theorem prefix206 : 10070975820 ≤ ∑ i∈Ico 70 206,runFastSpatial i :=
  @append_fast_cost 70 202 4 9708581561 362394259 (by decide) prefix202 fast202

private theorem fast206 : 282229567 ≤ fastSpatialGroup 206 4 := by decide +kernel

private theorem prefix210 : 10353205387 ≤ ∑ i∈Ico 70 210,runFastSpatial i :=
  @append_fast_cost 70 206 4 10070975820 282229567 (by decide) prefix206 fast206

private theorem fast210 : 370580359 ≤ fastSpatialGroup 210 4 := by decide +kernel

private theorem prefix214 : 10723785746 ≤ ∑ i∈Ico 70 214,runFastSpatial i :=
  @append_fast_cost 70 210 4 10353205387 370580359 (by decide) prefix210 fast210

private theorem fast214 : 325698698 ≤ fastSpatialGroup 214 4 := by decide +kernel

private theorem prefix218 : 11049484444 ≤ ∑ i∈Ico 70 218,runFastSpatial i :=
  @append_fast_cost 70 214 4 10723785746 325698698 (by decide) prefix214 fast214

private theorem fast218 : 313113104 ≤ fastSpatialGroup 218 4 := by decide +kernel

private theorem prefix222 : 11362597548 ≤ ∑ i∈Ico 70 222,runFastSpatial i :=
  @append_fast_cost 70 218 4 11049484444 313113104 (by decide) prefix218 fast218

private theorem fast222 : 362196048 ≤ fastSpatialGroup 222 4 := by decide +kernel

private theorem prefix226 : 11724793596 ≤ ∑ i∈Ico 70 226,runFastSpatial i :=
  @append_fast_cost 70 222 4 11362597548 362196048 (by decide) prefix222 fast222

private theorem fast226 : 313023208 ≤ fastSpatialGroup 226 4 := by decide +kernel

private theorem prefix230 : 12037816804 ≤ ∑ i∈Ico 70 230,runFastSpatial i :=
  @append_fast_cost 70 226 4 11724793596 313023208 (by decide) prefix226 fast226

private theorem fast230 : 323241442 ≤ fastSpatialGroup 230 4 := by decide +kernel

private theorem prefix234 : 12361058246 ≤ ∑ i∈Ico 70 234,runFastSpatial i :=
  @append_fast_cost 70 230 4 12037816804 323241442 (by decide) prefix230 fast230

private theorem fast234 : 303782303 ≤ fastSpatialGroup 234 4 := by decide +kernel

private theorem prefix238 : 12664840549 ≤ ∑ i∈Ico 70 238,runFastSpatial i :=
  @append_fast_cost 70 234 4 12361058246 303782303 (by decide) prefix234 fast234

private theorem fast238 : 353754852 ≤ fastSpatialGroup 238 4 := by decide +kernel

private theorem prefix242 : 13018595401 ≤ ∑ i∈Ico 70 242,runFastSpatial i :=
  @append_fast_cost 70 238 4 12664840549 353754852 (by decide) prefix238 fast238

private theorem fast242 : 261362010 ≤ fastSpatialGroup 242 4 := by decide +kernel

private theorem prefix246 : 13279957411 ≤ ∑ i∈Ico 70 246,runFastSpatial i :=
  @append_fast_cost 70 242 4 13018595401 261362010 (by decide) prefix242 fast242

private theorem fast246 : 270963315 ≤ fastSpatialGroup 246 4 := by decide +kernel

private theorem prefix250 : 13550920726 ≤ ∑ i∈Ico 70 250,runFastSpatial i :=
  @append_fast_cost 70 246 4 13279957411 270963315 (by decide) prefix246 fast246

private theorem fast250 : 216797090 ≤ fastSpatialGroup 250 4 := by decide +kernel

private theorem prefix254 : 13767717816 ≤ ∑ i∈Ico 70 254,runFastSpatial i :=
  @append_fast_cost 70 250 4 13550920726 216797090 (by decide) prefix250 fast250

private theorem fast254 : 122226726 ≤ fastSpatialGroup 254 4 := by decide +kernel

private theorem prefix258 : 13889944542 ≤ ∑ i∈Ico 70 258,runFastSpatial i :=
  @append_fast_cost 70 254 4 13767717816 122226726 (by decide) prefix254 fast254

private theorem fast258 : 40085692 ≤ fastSpatialGroup 258 4 := by decide +kernel

private theorem prefix262 : 13930030234 ≤ ∑ i∈Ico 70 262,runFastSpatial i :=
  @append_fast_cost 70 258 4 13889944542 40085692 (by decide) prefix258 fast258

private theorem fast262 : 179773366 ≤ fastSpatialGroup 262 4 := by decide +kernel

private theorem prefix266 : 14109803600 ≤ ∑ i∈Ico 70 266,runFastSpatial i :=
  @append_fast_cost 70 262 4 13930030234 179773366 (by decide) prefix262 fast262

private theorem fast266 : 756373014 ≤ fastSpatialGroup 266 4 := by decide +kernel

private theorem prefix270 : 14866176614 ≤ ∑ i∈Ico 70 270,runFastSpatial i :=
  @append_fast_cost 70 266 4 14109803600 756373014 (by decide) prefix266 fast266

private theorem fast270 : 1028199685 ≤ fastSpatialGroup 270 4 := by decide +kernel

private theorem prefix274 : 15894376299 ≤ ∑ i∈Ico 70 274,runFastSpatial i :=
  @append_fast_cost 70 270 4 14866176614 1028199685 (by decide) prefix270 fast270

private theorem fast274 : 1235395259 ≤ fastSpatialGroup 274 4 := by decide +kernel

private theorem prefix278 : 17129771558 ≤ ∑ i∈Ico 70 278,runFastSpatial i :=
  @append_fast_cost 70 274 4 15894376299 1235395259 (by decide) prefix274 fast274

private theorem fast278 : 1431075508 ≤ fastSpatialGroup 278 4 := by decide +kernel

private theorem prefix282 : 18560847066 ≤ ∑ i∈Ico 70 282,runFastSpatial i :=
  @append_fast_cost 70 278 4 17129771558 1431075508 (by decide) prefix278 fast278

private theorem fast282 : 1431269669 ≤ fastSpatialGroup 282 4 := by decide +kernel

private theorem prefix286 : 19992116735 ≤ ∑ i∈Ico 70 286,runFastSpatial i :=
  @append_fast_cost 70 282 4 18560847066 1431269669 (by decide) prefix282 fast282

private theorem fast286 : 1428057518 ≤ fastSpatialGroup 286 4 := by decide +kernel

private theorem prefix290 : 21420174253 ≤ ∑ i∈Ico 70 290,runFastSpatial i :=
  @append_fast_cost 70 286 4 19992116735 1428057518 (by decide) prefix286 fast286

private theorem fast290 : 2004300524 ≤ fastSpatialGroup 290 4 := by decide +kernel

private theorem prefix294 : 23424474777 ≤ ∑ i∈Ico 70 294,runFastSpatial i :=
  @append_fast_cost 70 290 4 21420174253 2004300524 (by decide) prefix290 fast290

private theorem fast294 : 2019748478 ≤ fastSpatialGroup 294 4 := by decide +kernel

private theorem prefix298 : 25444223255 ≤ ∑ i∈Ico 70 298,runFastSpatial i :=
  @append_fast_cost 70 294 4 23424474777 2019748478 (by decide) prefix294 fast294

private theorem fast298 : 2258979428 ≤ fastSpatialGroup 298 4 := by decide +kernel

private theorem prefix302 : 27703202683 ≤ ∑ i∈Ico 70 302,runFastSpatial i :=
  @append_fast_cost 70 298 4 25444223255 2258979428 (by decide) prefix298 fast298

private theorem fast302 : 2846547521 ≤ fastSpatialGroup 302 4 := by decide +kernel

private theorem prefix306 : 30549750204 ≤ ∑ i∈Ico 70 306,runFastSpatial i :=
  @append_fast_cost 70 302 4 27703202683 2846547521 (by decide) prefix302 fast302

private theorem fast306 : 1295302470 ≤ fastSpatialGroup 306 2 := by decide +kernel

private theorem prefix308 : 31845052674 ≤ ∑ i∈Ico 70 308,runFastSpatial i :=
  @append_fast_cost 70 306 2 30549750204 1295302470 (by decide) prefix306 fast306

theorem runFastSpatial_total : 31840000000 ≤ ∑ i∈Ico 70 308,runFastSpatial i :=
  (by decide : 31840000000 ≤ 31845052674).trans prefix308

#print axioms runFastSpatial_total

end OppermannP2.D9Terminal.H670
