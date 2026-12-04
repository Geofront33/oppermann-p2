import OppermannP2.Analytic.D9RunDualReceipts
import OppermannP2.Analytic.D9RunTableFast680

namespace OppermannP2.D9Terminal.H680

open Finset BrunBudget D9CoarseProfile

set_option maxRecDepth 50000
set_option maxHeartbeats 0
set_option Elab.async false

def runFastSpatial (i : ℕ) : ℕ :=
  RunReceipt.fastSpatialWord Registry680.packedPrice anchor i (runReceipts i)

private def fastSpatialGroup (start count : ℕ) : ℕ :=
  ((List.range' start count).map runFastSpatial).sum

private theorem append_fast_cost {start mid count x y : ℕ} (left : start ≤ mid)
    (lower : x ≤ ∑ i∈Ico start mid,runFastSpatial i) (added : y ≤ fastSpatialGroup mid count) :
    x+y ≤ ∑ i∈Ico start (mid+count),runFastSpatial i := by
  rw [←sum_Ico_consecutive runFastSpatial left (Nat.le_add_right _ _)]
  apply Nat.add_le_add lower
  rw [←List.toFinset_range'_1,List.sum_toFinset _ List.nodup_range',←fastSpatialGroup]
  exact added


private theorem fast70 : 231879612 ≤ fastSpatialGroup 70 4 := by decide +kernel

private theorem prefix74 : 231879612 ≤ ∑ i∈Ico 70 74,runFastSpatial i :=
  @append_fast_cost 70 70 4 0 231879612 (by decide) (by simp only [Ico_self,sum_empty,le_refl]) fast70

private theorem fast74 : 267690982 ≤ fastSpatialGroup 74 4 := by decide +kernel

private theorem prefix78 : 499570594 ≤ ∑ i∈Ico 70 78,runFastSpatial i :=
  @append_fast_cost 70 74 4 231879612 267690982 (by decide) prefix74 fast74

private theorem fast78 : 264552300 ≤ fastSpatialGroup 78 4 := by decide +kernel

private theorem prefix82 : 764122894 ≤ ∑ i∈Ico 70 82,runFastSpatial i :=
  @append_fast_cost 70 78 4 499570594 264552300 (by decide) prefix78 fast78

private theorem fast82 : 261683962 ≤ fastSpatialGroup 82 4 := by decide +kernel

private theorem prefix86 : 1025806856 ≤ ∑ i∈Ico 70 86,runFastSpatial i :=
  @append_fast_cost 70 82 4 764122894 261683962 (by decide) prefix82 fast82

private theorem fast86 : 259045994 ≤ fastSpatialGroup 86 4 := by decide +kernel

private theorem prefix90 : 1284852850 ≤ ∑ i∈Ico 70 90,runFastSpatial i :=
  @append_fast_cost 70 86 4 1025806856 259045994 (by decide) prefix86 fast86

private theorem fast90 : 256609547 ≤ fastSpatialGroup 90 4 := by decide +kernel

private theorem prefix94 : 1541462397 ≤ ∑ i∈Ico 70 94,runFastSpatial i :=
  @append_fast_cost 70 90 4 1284852850 256609547 (by decide) prefix90 fast90

private theorem fast94 : 254666705 ≤ fastSpatialGroup 94 4 := by decide +kernel

private theorem prefix98 : 1796129102 ≤ ∑ i∈Ico 70 98,runFastSpatial i :=
  @append_fast_cost 70 94 4 1541462397 254666705 (by decide) prefix94 fast94

private theorem fast98 : 257140499 ≤ fastSpatialGroup 98 4 := by decide +kernel

private theorem prefix102 : 2053269601 ≤ ∑ i∈Ico 70 102,runFastSpatial i :=
  @append_fast_cost 70 98 4 1796129102 257140499 (by decide) prefix98 fast98

private theorem fast102 : 190945932 ≤ fastSpatialGroup 102 4 := by decide +kernel

private theorem prefix106 : 2244215533 ≤ ∑ i∈Ico 70 106,runFastSpatial i :=
  @append_fast_cost 70 102 4 2053269601 190945932 (by decide) prefix102 fast102

private theorem fast106 : 129207067 ≤ fastSpatialGroup 106 4 := by decide +kernel

private theorem prefix110 : 2373422600 ≤ ∑ i∈Ico 70 110,runFastSpatial i :=
  @append_fast_cost 70 106 4 2244215533 129207067 (by decide) prefix106 fast106

private theorem fast110 : 138815394 ≤ fastSpatialGroup 110 4 := by decide +kernel

private theorem prefix114 : 2512237994 ≤ ∑ i∈Ico 70 114,runFastSpatial i :=
  @append_fast_cost 70 110 4 2373422600 138815394 (by decide) prefix110 fast110

private theorem fast114 : 161363048 ≤ fastSpatialGroup 114 4 := by decide +kernel

private theorem prefix118 : 2673601042 ≤ ∑ i∈Ico 70 118,runFastSpatial i :=
  @append_fast_cost 70 114 4 2512237994 161363048 (by decide) prefix114 fast114

private theorem fast118 : 166687397 ≤ fastSpatialGroup 118 4 := by decide +kernel

private theorem prefix122 : 2840288439 ≤ ∑ i∈Ico 70 122,runFastSpatial i :=
  @append_fast_cost 70 118 4 2673601042 166687397 (by decide) prefix118 fast118

private theorem fast122 : 200672463 ≤ fastSpatialGroup 122 4 := by decide +kernel

private theorem prefix126 : 3040960902 ≤ ∑ i∈Ico 70 126,runFastSpatial i :=
  @append_fast_cost 70 122 4 2840288439 200672463 (by decide) prefix122 fast122

private theorem fast126 : 250669707 ≤ fastSpatialGroup 126 4 := by decide +kernel

private theorem prefix130 : 3291630609 ≤ ∑ i∈Ico 70 130,runFastSpatial i :=
  @append_fast_cost 70 126 4 3040960902 250669707 (by decide) prefix126 fast126

private theorem fast130 : 266198264 ≤ fastSpatialGroup 130 4 := by decide +kernel

private theorem prefix134 : 3557828873 ≤ ∑ i∈Ico 70 134,runFastSpatial i :=
  @append_fast_cost 70 130 4 3291630609 266198264 (by decide) prefix130 fast130

private theorem fast134 : 262542240 ≤ fastSpatialGroup 134 4 := by decide +kernel

private theorem prefix138 : 3820371113 ≤ ∑ i∈Ico 70 138,runFastSpatial i :=
  @append_fast_cost 70 134 4 3557828873 262542240 (by decide) prefix134 fast134

private theorem fast138 : 300448095 ≤ fastSpatialGroup 138 4 := by decide +kernel

private theorem prefix142 : 4120819208 ≤ ∑ i∈Ico 70 142,runFastSpatial i :=
  @append_fast_cost 70 138 4 3820371113 300448095 (by decide) prefix138 fast138

private theorem fast142 : 319773041 ≤ fastSpatialGroup 142 4 := by decide +kernel

private theorem prefix146 : 4440592249 ≤ ∑ i∈Ico 70 146,runFastSpatial i :=
  @append_fast_cost 70 142 4 4120819208 319773041 (by decide) prefix142 fast142

private theorem fast146 : 355173687 ≤ fastSpatialGroup 146 4 := by decide +kernel

private theorem prefix150 : 4795765936 ≤ ∑ i∈Ico 70 150,runFastSpatial i :=
  @append_fast_cost 70 146 4 4440592249 355173687 (by decide) prefix146 fast146

private theorem fast150 : 417090475 ≤ fastSpatialGroup 150 4 := by decide +kernel

private theorem prefix154 : 5212856411 ≤ ∑ i∈Ico 70 154,runFastSpatial i :=
  @append_fast_cost 70 150 4 4795765936 417090475 (by decide) prefix150 fast150

private theorem fast154 : 429741051 ≤ fastSpatialGroup 154 4 := by decide +kernel

private theorem prefix158 : 5642597462 ≤ ∑ i∈Ico 70 158,runFastSpatial i :=
  @append_fast_cost 70 154 4 5212856411 429741051 (by decide) prefix154 fast154

private theorem fast158 : 411073475 ≤ fastSpatialGroup 158 4 := by decide +kernel

private theorem prefix162 : 6053670937 ≤ ∑ i∈Ico 70 162,runFastSpatial i :=
  @append_fast_cost 70 158 4 5642597462 411073475 (by decide) prefix158 fast158

private theorem fast162 : 464150297 ≤ fastSpatialGroup 162 4 := by decide +kernel

private theorem prefix166 : 6517821234 ≤ ∑ i∈Ico 70 166,runFastSpatial i :=
  @append_fast_cost 70 162 4 6053670937 464150297 (by decide) prefix162 fast162

private theorem fast166 : 410897803 ≤ fastSpatialGroup 166 4 := by decide +kernel

private theorem prefix170 : 6928719037 ≤ ∑ i∈Ico 70 170,runFastSpatial i :=
  @append_fast_cost 70 166 4 6517821234 410897803 (by decide) prefix166 fast166

private theorem fast170 : 437818406 ≤ fastSpatialGroup 170 4 := by decide +kernel

private theorem prefix174 : 7366537443 ≤ ∑ i∈Ico 70 174,runFastSpatial i :=
  @append_fast_cost 70 170 4 6928719037 437818406 (by decide) prefix170 fast170

private theorem fast174 : 445279671 ≤ fastSpatialGroup 174 4 := by decide +kernel

private theorem prefix178 : 7811817114 ≤ ∑ i∈Ico 70 178,runFastSpatial i :=
  @append_fast_cost 70 174 4 7366537443 445279671 (by decide) prefix174 fast174

private theorem fast178 : 423812125 ≤ fastSpatialGroup 178 4 := by decide +kernel

private theorem prefix182 : 8235629239 ≤ ∑ i∈Ico 70 182,runFastSpatial i :=
  @append_fast_cost 70 178 4 7811817114 423812125 (by decide) prefix178 fast178

private theorem fast182 : 459739138 ≤ fastSpatialGroup 182 4 := by decide +kernel

private theorem prefix186 : 8695368377 ≤ ∑ i∈Ico 70 186,runFastSpatial i :=
  @append_fast_cost 70 182 4 8235629239 459739138 (by decide) prefix182 fast182

private theorem fast186 : 437516082 ≤ fastSpatialGroup 186 4 := by decide +kernel

private theorem prefix190 : 9132884459 ≤ ∑ i∈Ico 70 190,runFastSpatial i :=
  @append_fast_cost 70 186 4 8695368377 437516082 (by decide) prefix186 fast186

private theorem fast190 : 334402993 ≤ fastSpatialGroup 190 4 := by decide +kernel

private theorem prefix194 : 9467287452 ≤ ∑ i∈Ico 70 194,runFastSpatial i :=
  @append_fast_cost 70 190 4 9132884459 334402993 (by decide) prefix190 fast190

private theorem fast194 : 474310463 ≤ fastSpatialGroup 194 4 := by decide +kernel

private theorem prefix198 : 9941597915 ≤ ∑ i∈Ico 70 198,runFastSpatial i :=
  @append_fast_cost 70 194 4 9467287452 474310463 (by decide) prefix194 fast194

private theorem fast198 : 365534254 ≤ fastSpatialGroup 198 4 := by decide +kernel

private theorem prefix202 : 10307132169 ≤ ∑ i∈Ico 70 202,runFastSpatial i :=
  @append_fast_cost 70 198 4 9941597915 365534254 (by decide) prefix198 fast198

private theorem fast202 : 402755763 ≤ fastSpatialGroup 202 4 := by decide +kernel

private theorem prefix206 : 10709887932 ≤ ∑ i∈Ico 70 206,runFastSpatial i :=
  @append_fast_cost 70 202 4 10307132169 402755763 (by decide) prefix202 fast202

private theorem fast206 : 414017438 ≤ fastSpatialGroup 206 4 := by decide +kernel

private theorem prefix210 : 11123905370 ≤ ∑ i∈Ico 70 210,runFastSpatial i :=
  @append_fast_cost 70 206 4 10709887932 414017438 (by decide) prefix206 fast206

private theorem fast210 : 409215272 ≤ fastSpatialGroup 210 4 := by decide +kernel

private theorem prefix214 : 11533120642 ≤ ∑ i∈Ico 70 214,runFastSpatial i :=
  @append_fast_cost 70 210 4 11123905370 409215272 (by decide) prefix210 fast210

private theorem fast214 : 363363589 ≤ fastSpatialGroup 214 4 := by decide +kernel

private theorem prefix218 : 11896484231 ≤ ∑ i∈Ico 70 218,runFastSpatial i :=
  @append_fast_cost 70 214 4 11533120642 363363589 (by decide) prefix214 fast214

private theorem fast218 : 350830051 ≤ fastSpatialGroup 218 4 := by decide +kernel

private theorem prefix222 : 12247314282 ≤ ∑ i∈Ico 70 222,runFastSpatial i :=
  @append_fast_cost 70 218 4 11896484231 350830051 (by decide) prefix218 fast218

private theorem fast222 : 418671335 ≤ fastSpatialGroup 222 4 := by decide +kernel

private theorem prefix226 : 12665985617 ≤ ∑ i∈Ico 70 226,runFastSpatial i :=
  @append_fast_cost 70 222 4 12247314282 418671335 (by decide) prefix222 fast222

private theorem fast226 : 349132421 ≤ fastSpatialGroup 226 4 := by decide +kernel

private theorem prefix230 : 13015118038 ≤ ∑ i∈Ico 70 230,runFastSpatial i :=
  @append_fast_cost 70 226 4 12665985617 349132421 (by decide) prefix226 fast226

private theorem fast230 : 370157343 ≤ fastSpatialGroup 230 4 := by decide +kernel

private theorem prefix234 : 13385275381 ≤ ∑ i∈Ico 70 234,runFastSpatial i :=
  @append_fast_cost 70 230 4 13015118038 370157343 (by decide) prefix230 fast230

private theorem fast234 : 302108952 ≤ fastSpatialGroup 234 4 := by decide +kernel

private theorem prefix238 : 13687384333 ≤ ∑ i∈Ico 70 238,runFastSpatial i :=
  @append_fast_cost 70 234 4 13385275381 302108952 (by decide) prefix234 fast234

private theorem fast238 : 405886952 ≤ fastSpatialGroup 238 4 := by decide +kernel

private theorem prefix242 : 14093271285 ≤ ∑ i∈Ico 70 242,runFastSpatial i :=
  @append_fast_cost 70 238 4 13687384333 405886952 (by decide) prefix238 fast238

private theorem fast242 : 305387770 ≤ fastSpatialGroup 242 4 := by decide +kernel

private theorem prefix246 : 14398659055 ≤ ∑ i∈Ico 70 246,runFastSpatial i :=
  @append_fast_cost 70 242 4 14093271285 305387770 (by decide) prefix242 fast242

private theorem fast246 : 344693327 ≤ fastSpatialGroup 246 4 := by decide +kernel

private theorem prefix250 : 14743352382 ≤ ∑ i∈Ico 70 250,runFastSpatial i :=
  @append_fast_cost 70 246 4 14398659055 344693327 (by decide) prefix246 fast246

private theorem fast250 : 285491833 ≤ fastSpatialGroup 250 4 := by decide +kernel

private theorem prefix254 : 15028844215 ≤ ∑ i∈Ico 70 254,runFastSpatial i :=
  @append_fast_cost 70 250 4 14743352382 285491833 (by decide) prefix250 fast250

private theorem fast254 : 247583994 ≤ fastSpatialGroup 254 4 := by decide +kernel

private theorem prefix258 : 15276428209 ≤ ∑ i∈Ico 70 258,runFastSpatial i :=
  @append_fast_cost 70 254 4 15028844215 247583994 (by decide) prefix254 fast254

private theorem fast258 : 131697090 ≤ fastSpatialGroup 258 4 := by decide +kernel

private theorem prefix262 : 15408125299 ≤ ∑ i∈Ico 70 262,runFastSpatial i :=
  @append_fast_cost 70 258 4 15276428209 131697090 (by decide) prefix258 fast258

private theorem fast262 : 50563532 ≤ fastSpatialGroup 262 4 := by decide +kernel

private theorem prefix266 : 15458688831 ≤ ∑ i∈Ico 70 266,runFastSpatial i :=
  @append_fast_cost 70 262 4 15408125299 50563532 (by decide) prefix262 fast262

private theorem fast266 : 170577484 ≤ fastSpatialGroup 266 4 := by decide +kernel

private theorem prefix270 : 15629266315 ≤ ∑ i∈Ico 70 270,runFastSpatial i :=
  @append_fast_cost 70 266 4 15458688831 170577484 (by decide) prefix266 fast266

private theorem fast270 : 802708761 ≤ fastSpatialGroup 270 4 := by decide +kernel

private theorem prefix274 : 16431975076 ≤ ∑ i∈Ico 70 274,runFastSpatial i :=
  @append_fast_cost 70 270 4 15629266315 802708761 (by decide) prefix270 fast270

private theorem fast274 : 1289457796 ≤ fastSpatialGroup 274 4 := by decide +kernel

private theorem prefix278 : 17721432872 ≤ ∑ i∈Ico 70 278,runFastSpatial i :=
  @append_fast_cost 70 274 4 16431975076 1289457796 (by decide) prefix274 fast274

private theorem fast278 : 1384505274 ≤ fastSpatialGroup 278 4 := by decide +kernel

private theorem prefix282 : 19105938146 ≤ ∑ i∈Ico 70 282,runFastSpatial i :=
  @append_fast_cost 70 278 4 17721432872 1384505274 (by decide) prefix278 fast278

private theorem fast282 : 1376524246 ≤ fastSpatialGroup 282 4 := by decide +kernel

private theorem prefix286 : 20482462392 ≤ ∑ i∈Ico 70 286,runFastSpatial i :=
  @append_fast_cost 70 282 4 19105938146 1376524246 (by decide) prefix282 fast282

private theorem fast286 : 1509499084 ≤ fastSpatialGroup 286 4 := by decide +kernel

private theorem prefix290 : 21991961476 ≤ ∑ i∈Ico 70 290,runFastSpatial i :=
  @append_fast_cost 70 286 4 20482462392 1509499084 (by decide) prefix286 fast286

private theorem fast290 : 1905531540 ≤ fastSpatialGroup 290 4 := by decide +kernel

private theorem prefix294 : 23897493016 ≤ ∑ i∈Ico 70 294,runFastSpatial i :=
  @append_fast_cost 70 290 4 21991961476 1905531540 (by decide) prefix290 fast290

private theorem fast294 : 1900560699 ≤ fastSpatialGroup 294 4 := by decide +kernel

private theorem prefix298 : 25798053715 ≤ ∑ i∈Ico 70 298,runFastSpatial i :=
  @append_fast_cost 70 294 4 23897493016 1900560699 (by decide) prefix294 fast294

private theorem fast298 : 2299508516 ≤ fastSpatialGroup 298 4 := by decide +kernel

private theorem prefix302 : 28097562231 ≤ ∑ i∈Ico 70 302,runFastSpatial i :=
  @append_fast_cost 70 298 4 25798053715 2299508516 (by decide) prefix298 fast298

private theorem fast302 : 2675009755 ≤ fastSpatialGroup 302 4 := by decide +kernel

private theorem prefix306 : 30772571986 ≤ ∑ i∈Ico 70 306,runFastSpatial i :=
  @append_fast_cost 70 302 4 28097562231 2675009755 (by decide) prefix302 fast302

private theorem fast306 : 2716204550 ≤ fastSpatialGroup 306 4 := by decide +kernel

private theorem prefix310 : 33488776536 ≤ ∑ i∈Ico 70 310,runFastSpatial i :=
  @append_fast_cost 70 306 4 30772571986 2716204550 (by decide) prefix306 fast306

private theorem fast310 : 1809906670 ≤ fastSpatialGroup 310 2 := by decide +kernel

private theorem prefix312 : 35298683206 ≤ ∑ i∈Ico 70 312,runFastSpatial i :=
  @append_fast_cost 70 310 2 33488776536 1809906670 (by decide) prefix310 fast310

theorem runFastSpatial_total : 35290000000 ≤ ∑ i∈Ico 70 312,runFastSpatial i :=
  (by decide : 35290000000 ≤ 35298683206).trans prefix312

#print axioms runFastSpatial_total

end OppermannP2.D9Terminal.H680
