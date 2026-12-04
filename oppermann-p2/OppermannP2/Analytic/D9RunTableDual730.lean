import OppermannP2.Analytic.D9RunDualReceipts
import OppermannP2.Analytic.D9RunTableFast730

namespace OppermannP2.D9Terminal.H730

open Finset BrunBudget D9CoarseProfile

set_option maxRecDepth 50000
set_option maxHeartbeats 0
set_option Elab.async false

def runFastSpatial (i : ℕ) : ℕ :=
  RunReceipt.fastSpatialWord Registry730.packedPrice anchor i (runReceipts i)

private def fastSpatialGroup (start count : ℕ) : ℕ :=
  ((List.range' start count).map runFastSpatial).sum

private theorem append_fast_cost {start mid count x y : ℕ} (left : start ≤ mid)
    (lower : x ≤ ∑ i∈Ico start mid,runFastSpatial i) (added : y ≤ fastSpatialGroup mid count) :
    x+y ≤ ∑ i∈Ico start (mid+count),runFastSpatial i := by
  rw [←sum_Ico_consecutive runFastSpatial left (Nat.le_add_right _ _)]
  apply Nat.add_le_add lower
  rw [←List.toFinset_range'_1,List.sum_toFinset _ List.nodup_range',←fastSpatialGroup]
  exact added


private theorem fast70 : 119905076 ≤ fastSpatialGroup 70 4 := by decide +kernel

private theorem prefix74 : 119905076 ≤ ∑ i∈Ico 70 74,runFastSpatial i :=
  @append_fast_cost 70 70 4 0 119905076 (by decide) (by simp only [Ico_self,sum_empty,le_refl]) fast70

private theorem fast74 : 132474452 ≤ fastSpatialGroup 74 4 := by decide +kernel

private theorem prefix78 : 252379528 ≤ ∑ i∈Ico 70 78,runFastSpatial i :=
  @append_fast_cost 70 74 4 119905076 132474452 (by decide) prefix74 fast74

private theorem fast78 : 131413751 ≤ fastSpatialGroup 78 4 := by decide +kernel

private theorem prefix82 : 383793279 ≤ ∑ i∈Ico 70 82,runFastSpatial i :=
  @append_fast_cost 70 78 4 252379528 131413751 (by decide) prefix78 fast78

private theorem fast82 : 130472231 ≤ fastSpatialGroup 82 4 := by decide +kernel

private theorem prefix86 : 514265510 ≤ ∑ i∈Ico 70 86,runFastSpatial i :=
  @append_fast_cost 70 82 4 383793279 130472231 (by decide) prefix82 fast82

private theorem fast86 : 129630487 ≤ fastSpatialGroup 86 4 := by decide +kernel

private theorem prefix90 : 643895997 ≤ ∑ i∈Ico 70 90,runFastSpatial i :=
  @append_fast_cost 70 86 4 514265510 129630487 (by decide) prefix86 fast86

private theorem fast90 : 128874695 ≤ fastSpatialGroup 90 4 := by decide +kernel

private theorem prefix94 : 772770692 ≤ ∑ i∈Ico 70 94,runFastSpatial i :=
  @append_fast_cost 70 90 4 643895997 128874695 (by decide) prefix90 fast90

private theorem fast94 : 128191154 ≤ fastSpatialGroup 94 4 := by decide +kernel

private theorem prefix98 : 900961846 ≤ ∑ i∈Ico 70 98,runFastSpatial i :=
  @append_fast_cost 70 94 4 772770692 128191154 (by decide) prefix94 fast94

private theorem fast98 : 127571209 ≤ fastSpatialGroup 98 4 := by decide +kernel

private theorem prefix102 : 1028533055 ≤ ∑ i∈Ico 70 102,runFastSpatial i :=
  @append_fast_cost 70 98 4 900961846 127571209 (by decide) prefix98 fast98

private theorem fast102 : 127130615 ≤ fastSpatialGroup 102 4 := by decide +kernel

private theorem prefix106 : 1155663670 ≤ ∑ i∈Ico 70 106,runFastSpatial i :=
  @append_fast_cost 70 102 4 1028533055 127130615 (by decide) prefix102 fast102

private theorem fast106 : 129788548 ≤ fastSpatialGroup 106 4 := by decide +kernel

private theorem prefix110 : 1285452218 ≤ ∑ i∈Ico 70 110,runFastSpatial i :=
  @append_fast_cost 70 106 4 1155663670 129788548 (by decide) prefix106 fast106

private theorem fast110 : 87442685 ≤ fastSpatialGroup 110 4 := by decide +kernel

private theorem prefix114 : 1372894903 ≤ ∑ i∈Ico 70 114,runFastSpatial i :=
  @append_fast_cost 70 110 4 1285452218 87442685 (by decide) prefix110 fast110

private theorem fast114 : 84754237 ≤ fastSpatialGroup 114 4 := by decide +kernel

private theorem prefix118 : 1457649140 ≤ ∑ i∈Ico 70 118,runFastSpatial i :=
  @append_fast_cost 70 114 4 1372894903 84754237 (by decide) prefix114 fast114

private theorem fast118 : 84003911 ≤ fastSpatialGroup 118 4 := by decide +kernel

private theorem prefix122 : 1541653051 ≤ ∑ i∈Ico 70 122,runFastSpatial i :=
  @append_fast_cost 70 118 4 1457649140 84003911 (by decide) prefix118 fast118

private theorem fast122 : 81687321 ≤ fastSpatialGroup 122 4 := by decide +kernel

private theorem prefix126 : 1623340372 ≤ ∑ i∈Ico 70 126,runFastSpatial i :=
  @append_fast_cost 70 122 4 1541653051 81687321 (by decide) prefix122 fast122

private theorem fast126 : 94953790 ≤ fastSpatialGroup 126 4 := by decide +kernel

private theorem prefix130 : 1718294162 ≤ ∑ i∈Ico 70 130,runFastSpatial i :=
  @append_fast_cost 70 126 4 1623340372 94953790 (by decide) prefix126 fast126

private theorem fast130 : 111207346 ≤ fastSpatialGroup 130 4 := by decide +kernel

private theorem prefix134 : 1829501508 ≤ ∑ i∈Ico 70 134,runFastSpatial i :=
  @append_fast_cost 70 130 4 1718294162 111207346 (by decide) prefix130 fast130

private theorem fast134 : 114070353 ≤ fastSpatialGroup 134 4 := by decide +kernel

private theorem prefix138 : 1943571861 ≤ ∑ i∈Ico 70 138,runFastSpatial i :=
  @append_fast_cost 70 134 4 1829501508 114070353 (by decide) prefix134 fast134

private theorem fast138 : 135846584 ≤ fastSpatialGroup 138 4 := by decide +kernel

private theorem prefix142 : 2079418445 ≤ ∑ i∈Ico 70 142,runFastSpatial i :=
  @append_fast_cost 70 138 4 1943571861 135846584 (by decide) prefix138 fast138

private theorem fast142 : 142353694 ≤ fastSpatialGroup 142 4 := by decide +kernel

private theorem prefix146 : 2221772139 ≤ ∑ i∈Ico 70 146,runFastSpatial i :=
  @append_fast_cost 70 142 4 2079418445 142353694 (by decide) prefix142 fast142

private theorem fast146 : 165910462 ≤ fastSpatialGroup 146 4 := by decide +kernel

private theorem prefix150 : 2387682601 ≤ ∑ i∈Ico 70 150,runFastSpatial i :=
  @append_fast_cost 70 146 4 2221772139 165910462 (by decide) prefix146 fast146

private theorem fast150 : 189471581 ≤ fastSpatialGroup 150 4 := by decide +kernel

private theorem prefix154 : 2577154182 ≤ ∑ i∈Ico 70 154,runFastSpatial i :=
  @append_fast_cost 70 150 4 2387682601 189471581 (by decide) prefix150 fast150

private theorem fast154 : 218718991 ≤ fastSpatialGroup 154 4 := by decide +kernel

private theorem prefix158 : 2795873173 ≤ ∑ i∈Ico 70 158,runFastSpatial i :=
  @append_fast_cost 70 154 4 2577154182 218718991 (by decide) prefix154 fast154

private theorem fast158 : 252981666 ≤ fastSpatialGroup 158 4 := by decide +kernel

private theorem prefix162 : 3048854839 ≤ ∑ i∈Ico 70 162,runFastSpatial i :=
  @append_fast_cost 70 158 4 2795873173 252981666 (by decide) prefix158 fast158

private theorem fast162 : 261348130 ≤ fastSpatialGroup 162 4 := by decide +kernel

private theorem prefix166 : 3310202969 ≤ ∑ i∈Ico 70 166,runFastSpatial i :=
  @append_fast_cost 70 162 4 3048854839 261348130 (by decide) prefix162 fast162

private theorem fast166 : 294539259 ≤ fastSpatialGroup 166 4 := by decide +kernel

private theorem prefix170 : 3604742228 ≤ ∑ i∈Ico 70 170,runFastSpatial i :=
  @append_fast_cost 70 166 4 3310202969 294539259 (by decide) prefix166 fast166

private theorem fast170 : 307764713 ≤ fastSpatialGroup 170 4 := by decide +kernel

private theorem prefix174 : 3912506941 ≤ ∑ i∈Ico 70 174,runFastSpatial i :=
  @append_fast_cost 70 170 4 3604742228 307764713 (by decide) prefix170 fast170

private theorem fast174 : 364713770 ≤ fastSpatialGroup 174 4 := by decide +kernel

private theorem prefix178 : 4277220711 ≤ ∑ i∈Ico 70 178,runFastSpatial i :=
  @append_fast_cost 70 174 4 3912506941 364713770 (by decide) prefix174 fast174

private theorem fast178 : 362877331 ≤ fastSpatialGroup 178 4 := by decide +kernel

private theorem prefix182 : 4640098042 ≤ ∑ i∈Ico 70 182,runFastSpatial i :=
  @append_fast_cost 70 178 4 4277220711 362877331 (by decide) prefix178 fast178

private theorem fast182 : 406488288 ≤ fastSpatialGroup 182 4 := by decide +kernel

private theorem prefix186 : 5046586330 ≤ ∑ i∈Ico 70 186,runFastSpatial i :=
  @append_fast_cost 70 182 4 4640098042 406488288 (by decide) prefix182 fast182

private theorem fast186 : 414530981 ≤ fastSpatialGroup 186 4 := by decide +kernel

private theorem prefix190 : 5461117311 ≤ ∑ i∈Ico 70 190,runFastSpatial i :=
  @append_fast_cost 70 186 4 5046586330 414530981 (by decide) prefix186 fast186

private theorem fast190 : 389387254 ≤ fastSpatialGroup 190 4 := by decide +kernel

private theorem prefix194 : 5850504565 ≤ ∑ i∈Ico 70 194,runFastSpatial i :=
  @append_fast_cost 70 190 4 5461117311 389387254 (by decide) prefix190 fast190

private theorem fast194 : 404242850 ≤ fastSpatialGroup 194 4 := by decide +kernel

private theorem prefix198 : 6254747415 ≤ ∑ i∈Ico 70 198,runFastSpatial i :=
  @append_fast_cost 70 194 4 5850504565 404242850 (by decide) prefix194 fast194

private theorem fast198 : 354705777 ≤ fastSpatialGroup 198 4 := by decide +kernel

private theorem prefix202 : 6609453192 ≤ ∑ i∈Ico 70 202,runFastSpatial i :=
  @append_fast_cost 70 198 4 6254747415 354705777 (by decide) prefix198 fast198

private theorem fast202 : 391824453 ≤ fastSpatialGroup 202 4 := by decide +kernel

private theorem prefix206 : 7001277645 ≤ ∑ i∈Ico 70 206,runFastSpatial i :=
  @append_fast_cost 70 202 4 6609453192 391824453 (by decide) prefix202 fast202

private theorem fast206 : 340819074 ≤ fastSpatialGroup 206 4 := by decide +kernel

private theorem prefix210 : 7342096719 ≤ ∑ i∈Ico 70 210,runFastSpatial i :=
  @append_fast_cost 70 206 4 7001277645 340819074 (by decide) prefix206 fast206

private theorem fast210 : 359464200 ≤ fastSpatialGroup 210 4 := by decide +kernel

private theorem prefix214 : 7701560919 ≤ ∑ i∈Ico 70 214,runFastSpatial i :=
  @append_fast_cost 70 210 4 7342096719 359464200 (by decide) prefix210 fast210

private theorem fast214 : 356711764 ≤ fastSpatialGroup 214 4 := by decide +kernel

private theorem prefix218 : 8058272683 ≤ ∑ i∈Ico 70 218,runFastSpatial i :=
  @append_fast_cost 70 214 4 7701560919 356711764 (by decide) prefix214 fast214

private theorem fast218 : 346013581 ≤ fastSpatialGroup 218 4 := by decide +kernel

private theorem prefix222 : 8404286264 ≤ ∑ i∈Ico 70 222,runFastSpatial i :=
  @append_fast_cost 70 218 4 8058272683 346013581 (by decide) prefix218 fast218

private theorem fast222 : 355548458 ≤ fastSpatialGroup 222 4 := by decide +kernel

private theorem prefix226 : 8759834722 ≤ ∑ i∈Ico 70 226,runFastSpatial i :=
  @append_fast_cost 70 222 4 8404286264 355548458 (by decide) prefix222 fast222

private theorem fast226 : 348045395 ≤ fastSpatialGroup 226 4 := by decide +kernel

private theorem prefix230 : 9107880117 ≤ ∑ i∈Ico 70 230,runFastSpatial i :=
  @append_fast_cost 70 226 4 8759834722 348045395 (by decide) prefix226 fast226

private theorem fast230 : 320282474 ≤ fastSpatialGroup 230 4 := by decide +kernel

private theorem prefix234 : 9428162591 ≤ ∑ i∈Ico 70 234,runFastSpatial i :=
  @append_fast_cost 70 230 4 9107880117 320282474 (by decide) prefix230 fast230

private theorem fast234 : 303335804 ≤ fastSpatialGroup 234 4 := by decide +kernel

private theorem prefix238 : 9731498395 ≤ ∑ i∈Ico 70 238,runFastSpatial i :=
  @append_fast_cost 70 234 4 9428162591 303335804 (by decide) prefix234 fast234

private theorem fast238 : 409302534 ≤ fastSpatialGroup 238 4 := by decide +kernel

private theorem prefix242 : 10140800929 ≤ ∑ i∈Ico 70 242,runFastSpatial i :=
  @append_fast_cost 70 238 4 9731498395 409302534 (by decide) prefix238 fast238

private theorem fast242 : 310980739 ≤ fastSpatialGroup 242 4 := by decide +kernel

private theorem prefix246 : 10451781668 ≤ ∑ i∈Ico 70 246,runFastSpatial i :=
  @append_fast_cost 70 242 4 10140800929 310980739 (by decide) prefix242 fast242

private theorem fast246 : 356627931 ≤ fastSpatialGroup 246 4 := by decide +kernel

private theorem prefix250 : 10808409599 ≤ ∑ i∈Ico 70 250,runFastSpatial i :=
  @append_fast_cost 70 246 4 10451781668 356627931 (by decide) prefix246 fast246

private theorem fast250 : 287775453 ≤ fastSpatialGroup 250 4 := by decide +kernel

private theorem prefix254 : 11096185052 ≤ ∑ i∈Ico 70 254,runFastSpatial i :=
  @append_fast_cost 70 250 4 10808409599 287775453 (by decide) prefix250 fast250

private theorem fast254 : 336388353 ≤ fastSpatialGroup 254 4 := by decide +kernel

private theorem prefix258 : 11432573405 ≤ ∑ i∈Ico 70 258,runFastSpatial i :=
  @append_fast_cost 70 254 4 11096185052 336388353 (by decide) prefix254 fast254

private theorem fast258 : 290301541 ≤ fastSpatialGroup 258 4 := by decide +kernel

private theorem prefix262 : 11722874946 ≤ ∑ i∈Ico 70 262,runFastSpatial i :=
  @append_fast_cost 70 258 4 11432573405 290301541 (by decide) prefix258 fast258

private theorem fast262 : 323165709 ≤ fastSpatialGroup 262 4 := by decide +kernel

private theorem prefix266 : 12046040655 ≤ ∑ i∈Ico 70 266,runFastSpatial i :=
  @append_fast_cost 70 262 4 11722874946 323165709 (by decide) prefix262 fast262

private theorem fast266 : 316636756 ≤ fastSpatialGroup 266 4 := by decide +kernel

private theorem prefix270 : 12362677411 ≤ ∑ i∈Ico 70 270,runFastSpatial i :=
  @append_fast_cost 70 266 4 12046040655 316636756 (by decide) prefix266 fast266

private theorem fast270 : 298667690 ≤ fastSpatialGroup 270 4 := by decide +kernel

private theorem prefix274 : 12661345101 ≤ ∑ i∈Ico 70 274,runFastSpatial i :=
  @append_fast_cost 70 270 4 12362677411 298667690 (by decide) prefix270 fast270

private theorem fast274 : 223977409 ≤ fastSpatialGroup 274 4 := by decide +kernel

private theorem prefix278 : 12885322510 ≤ ∑ i∈Ico 70 278,runFastSpatial i :=
  @append_fast_cost 70 274 4 12661345101 223977409 (by decide) prefix274 fast274

private theorem fast278 : 186365397 ≤ fastSpatialGroup 278 4 := by decide +kernel

private theorem prefix282 : 13071687907 ≤ ∑ i∈Ico 70 282,runFastSpatial i :=
  @append_fast_cost 70 278 4 12885322510 186365397 (by decide) prefix278 fast278

private theorem fast282 : 37626165 ≤ fastSpatialGroup 282 4 := by decide +kernel

private theorem prefix286 : 13109314072 ≤ ∑ i∈Ico 70 286,runFastSpatial i :=
  @append_fast_cost 70 282 4 13071687907 37626165 (by decide) prefix282 fast282

private theorem fast286 : 119526501 ≤ fastSpatialGroup 286 4 := by decide +kernel

private theorem prefix290 : 13228840573 ≤ ∑ i∈Ico 70 290,runFastSpatial i :=
  @append_fast_cost 70 286 4 13109314072 119526501 (by decide) prefix286 fast286

private theorem fast290 : 594118189 ≤ fastSpatialGroup 290 4 := by decide +kernel

private theorem prefix294 : 13822958762 ≤ ∑ i∈Ico 70 294,runFastSpatial i :=
  @append_fast_cost 70 290 4 13228840573 594118189 (by decide) prefix290 fast290

private theorem fast294 : 1094156571 ≤ fastSpatialGroup 294 4 := by decide +kernel

private theorem prefix298 : 14917115333 ≤ ∑ i∈Ico 70 298,runFastSpatial i :=
  @append_fast_cost 70 294 4 13822958762 1094156571 (by decide) prefix294 fast294

private theorem fast298 : 1274217673 ≤ fastSpatialGroup 298 4 := by decide +kernel

private theorem prefix302 : 16191333006 ≤ ∑ i∈Ico 70 302,runFastSpatial i :=
  @append_fast_cost 70 298 4 14917115333 1274217673 (by decide) prefix298 fast298

private theorem fast302 : 1270087725 ≤ fastSpatialGroup 302 4 := by decide +kernel

private theorem prefix306 : 17461420731 ≤ ∑ i∈Ico 70 306,runFastSpatial i :=
  @append_fast_cost 70 302 4 16191333006 1270087725 (by decide) prefix302 fast302

private theorem fast306 : 1272330824 ≤ fastSpatialGroup 306 4 := by decide +kernel

private theorem prefix310 : 18733751555 ≤ ∑ i∈Ico 70 310,runFastSpatial i :=
  @append_fast_cost 70 306 4 17461420731 1272330824 (by decide) prefix306 fast306

private theorem fast310 : 1648950287 ≤ fastSpatialGroup 310 4 := by decide +kernel

private theorem prefix314 : 20382701842 ≤ ∑ i∈Ico 70 314,runFastSpatial i :=
  @append_fast_cost 70 310 4 18733751555 1648950287 (by decide) prefix310 fast310

private theorem fast314 : 1776630748 ≤ fastSpatialGroup 314 4 := by decide +kernel

private theorem prefix318 : 22159332590 ≤ ∑ i∈Ico 70 318,runFastSpatial i :=
  @append_fast_cost 70 314 4 20382701842 1776630748 (by decide) prefix314 fast314

private theorem fast318 : 1779846140 ≤ fastSpatialGroup 318 4 := by decide +kernel

private theorem prefix322 : 23939178730 ≤ ∑ i∈Ico 70 322,runFastSpatial i :=
  @append_fast_cost 70 318 4 22159332590 1779846140 (by decide) prefix318 fast318

private theorem fast322 : 2150849336 ≤ fastSpatialGroup 322 4 := by decide +kernel

private theorem prefix326 : 26090028066 ≤ ∑ i∈Ico 70 326,runFastSpatial i :=
  @append_fast_cost 70 322 4 23939178730 2150849336 (by decide) prefix322 fast322

private theorem fast326 : 2538470818 ≤ fastSpatialGroup 326 4 := by decide +kernel

private theorem prefix330 : 28628498884 ≤ ∑ i∈Ico 70 330,runFastSpatial i :=
  @append_fast_cost 70 326 4 26090028066 2538470818 (by decide) prefix326 fast326

private theorem fast330 : 2850892397 ≤ fastSpatialGroup 330 4 := by decide +kernel

private theorem prefix334 : 31479391281 ≤ ∑ i∈Ico 70 334,runFastSpatial i :=
  @append_fast_cost 70 330 4 28628498884 2850892397 (by decide) prefix330 fast330

private theorem fast334 : 3502599219 ≤ fastSpatialGroup 334 4 := by decide +kernel

private theorem prefix338 : 34981990500 ≤ ∑ i∈Ico 70 338,runFastSpatial i :=
  @append_fast_cost 70 334 4 31479391281 3502599219 (by decide) prefix334 fast334

private theorem fast338 : 728437270 ≤ fastSpatialGroup 338 1 := by decide +kernel

private theorem prefix339 : 35710427770 ≤ ∑ i∈Ico 70 339,runFastSpatial i :=
  @append_fast_cost 70 338 1 34981990500 728437270 (by decide) prefix338 fast338

theorem runFastSpatial_total : 35710000000 ≤ ∑ i∈Ico 70 339,runFastSpatial i :=
  (by decide : 35710000000 ≤ 35710427770).trans prefix339

#print axioms runFastSpatial_total

end OppermannP2.D9Terminal.H730
