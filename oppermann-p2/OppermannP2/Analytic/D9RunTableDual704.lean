import OppermannP2.Analytic.D9RunDualReceipts
import OppermannP2.Analytic.D9RunTableFast704

namespace OppermannP2.D9Terminal.H704

open Finset BrunBudget D9CoarseProfile

set_option maxRecDepth 50000
set_option maxHeartbeats 0
set_option Elab.async false

def runFastSpatial (i : ℕ) : ℕ :=
  RunReceipt.fastSpatialWord Registry704.packedPrice anchor i (runReceipts i)

private def fastSpatialGroup (start count : ℕ) : ℕ :=
  ((List.range' start count).map runFastSpatial).sum

private theorem append_fast_cost {start mid count x y : ℕ} (left : start ≤ mid)
    (lower : x ≤ ∑ i∈Ico start mid,runFastSpatial i) (added : y ≤ fastSpatialGroup mid count) :
    x+y ≤ ∑ i∈Ico start (mid+count),runFastSpatial i := by
  rw [←sum_Ico_consecutive runFastSpatial left (Nat.le_add_right _ _)]
  apply Nat.add_le_add lower
  rw [←List.toFinset_range'_1,List.sum_toFinset _ List.nodup_range',←fastSpatialGroup]
  exact added


private theorem fast70 : 195337075 ≤ fastSpatialGroup 70 4 := by decide +kernel

private theorem prefix74 : 195337075 ≤ ∑ i∈Ico 70 74,runFastSpatial i :=
  @append_fast_cost 70 70 4 0 195337075 (by decide) (by simp only [Ico_self,sum_empty,le_refl]) fast70

private theorem fast74 : 225858525 ≤ fastSpatialGroup 74 4 := by decide +kernel

private theorem prefix78 : 421195600 ≤ ∑ i∈Ico 70 78,runFastSpatial i :=
  @append_fast_cost 70 74 4 195337075 225858525 (by decide) prefix74 fast74

private theorem fast78 : 223605571 ≤ fastSpatialGroup 78 4 := by decide +kernel

private theorem prefix82 : 644801171 ≤ ∑ i∈Ico 70 82,runFastSpatial i :=
  @append_fast_cost 70 78 4 421195600 223605571 (by decide) prefix78 fast78

private theorem fast82 : 221567961 ≤ fastSpatialGroup 82 4 := by decide +kernel

private theorem prefix86 : 866369132 ≤ ∑ i∈Ico 70 86,runFastSpatial i :=
  @append_fast_cost 70 82 4 644801171 221567961 (by decide) prefix82 fast82

private theorem fast86 : 219713080 ≤ fastSpatialGroup 86 4 := by decide +kernel

private theorem prefix90 : 1086082212 ≤ ∑ i∈Ico 70 90,runFastSpatial i :=
  @append_fast_cost 70 86 4 866369132 219713080 (by decide) prefix86 fast86

private theorem fast90 : 218015167 ≤ fastSpatialGroup 90 4 := by decide +kernel

private theorem prefix94 : 1304097379 ≤ ∑ i∈Ico 70 94,runFastSpatial i :=
  @append_fast_cost 70 90 4 1086082212 218015167 (by decide) prefix90 fast90

private theorem fast94 : 216455993 ≤ fastSpatialGroup 94 4 := by decide +kernel

private theorem prefix98 : 1520553372 ≤ ∑ i∈Ico 70 98,runFastSpatial i :=
  @append_fast_cost 70 94 4 1304097379 216455993 (by decide) prefix94 fast94

private theorem fast98 : 215197708 ≤ fastSpatialGroup 98 4 := by decide +kernel

private theorem prefix102 : 1735751080 ≤ ∑ i∈Ico 70 102,runFastSpatial i :=
  @append_fast_cost 70 98 4 1520553372 215197708 (by decide) prefix98 fast98

private theorem fast102 : 220170521 ≤ fastSpatialGroup 102 4 := by decide +kernel

private theorem prefix106 : 1955921601 ≤ ∑ i∈Ico 70 106,runFastSpatial i :=
  @append_fast_cost 70 102 4 1735751080 220170521 (by decide) prefix102 fast102

private theorem fast106 : 128596079 ≤ fastSpatialGroup 106 4 := by decide +kernel

private theorem prefix110 : 2084517680 ≤ ∑ i∈Ico 70 110,runFastSpatial i :=
  @append_fast_cost 70 106 4 1955921601 128596079 (by decide) prefix106 fast106

private theorem fast110 : 109731222 ≤ fastSpatialGroup 110 4 := by decide +kernel

private theorem prefix114 : 2194248902 ≤ ∑ i∈Ico 70 114,runFastSpatial i :=
  @append_fast_cost 70 110 4 2084517680 109731222 (by decide) prefix110 fast110

private theorem fast114 : 116354663 ≤ fastSpatialGroup 114 4 := by decide +kernel

private theorem prefix118 : 2310603565 ≤ ∑ i∈Ico 70 118,runFastSpatial i :=
  @append_fast_cost 70 114 4 2194248902 116354663 (by decide) prefix114 fast114

private theorem fast118 : 135793074 ≤ fastSpatialGroup 118 4 := by decide +kernel

private theorem prefix122 : 2446396639 ≤ ∑ i∈Ico 70 122,runFastSpatial i :=
  @append_fast_cost 70 118 4 2310603565 135793074 (by decide) prefix118 fast118

private theorem fast122 : 140664416 ≤ fastSpatialGroup 122 4 := by decide +kernel

private theorem prefix126 : 2587061055 ≤ ∑ i∈Ico 70 126,runFastSpatial i :=
  @append_fast_cost 70 122 4 2446396639 140664416 (by decide) prefix122 fast122

private theorem fast126 : 165664341 ≤ fastSpatialGroup 126 4 := by decide +kernel

private theorem prefix130 : 2752725396 ≤ ∑ i∈Ico 70 130,runFastSpatial i :=
  @append_fast_cost 70 126 4 2587061055 165664341 (by decide) prefix126 fast126

private theorem fast130 : 171181051 ≤ fastSpatialGroup 130 4 := by decide +kernel

private theorem prefix134 : 2923906447 ≤ ∑ i∈Ico 70 134,runFastSpatial i :=
  @append_fast_cost 70 130 4 2752725396 171181051 (by decide) prefix130 fast130

private theorem fast134 : 203591760 ≤ fastSpatialGroup 134 4 := by decide +kernel

private theorem prefix138 : 3127498207 ≤ ∑ i∈Ico 70 138,runFastSpatial i :=
  @append_fast_cost 70 134 4 2923906447 203591760 (by decide) prefix134 fast134

private theorem fast138 : 232208441 ≤ fastSpatialGroup 138 4 := by decide +kernel

private theorem prefix142 : 3359706648 ≤ ∑ i∈Ico 70 142,runFastSpatial i :=
  @append_fast_cost 70 138 4 3127498207 232208441 (by decide) prefix138 fast138

private theorem fast142 : 275335216 ≤ fastSpatialGroup 142 4 := by decide +kernel

private theorem prefix146 : 3635041864 ≤ ∑ i∈Ico 70 146,runFastSpatial i :=
  @append_fast_cost 70 142 4 3359706648 275335216 (by decide) prefix142 fast142

private theorem fast146 : 272282705 ≤ fastSpatialGroup 146 4 := by decide +kernel

private theorem prefix150 : 3907324569 ≤ ∑ i∈Ico 70 150,runFastSpatial i :=
  @append_fast_cost 70 146 4 3635041864 272282705 (by decide) prefix146 fast146

private theorem fast150 : 315964498 ≤ fastSpatialGroup 150 4 := by decide +kernel

private theorem prefix154 : 4223289067 ≤ ∑ i∈Ico 70 154,runFastSpatial i :=
  @append_fast_cost 70 150 4 3907324569 315964498 (by decide) prefix150 fast150

private theorem fast154 : 328816825 ≤ fastSpatialGroup 154 4 := by decide +kernel

private theorem prefix158 : 4552105892 ≤ ∑ i∈Ico 70 158,runFastSpatial i :=
  @append_fast_cost 70 154 4 4223289067 328816825 (by decide) prefix154 fast154

private theorem fast158 : 366333357 ≤ fastSpatialGroup 158 4 := by decide +kernel

private theorem prefix162 : 4918439249 ≤ ∑ i∈Ico 70 162,runFastSpatial i :=
  @append_fast_cost 70 158 4 4552105892 366333357 (by decide) prefix158 fast158

private theorem fast162 : 433815144 ≤ fastSpatialGroup 162 4 := by decide +kernel

private theorem prefix166 : 5352254393 ≤ ∑ i∈Ico 70 166,runFastSpatial i :=
  @append_fast_cost 70 162 4 4918439249 433815144 (by decide) prefix162 fast162

private theorem fast166 : 449918039 ≤ fastSpatialGroup 166 4 := by decide +kernel

private theorem prefix170 : 5802172432 ≤ ∑ i∈Ico 70 170,runFastSpatial i :=
  @append_fast_cost 70 166 4 5352254393 449918039 (by decide) prefix166 fast166

private theorem fast170 : 432332278 ≤ fastSpatialGroup 170 4 := by decide +kernel

private theorem prefix174 : 6234504710 ≤ ∑ i∈Ico 70 174,runFastSpatial i :=
  @append_fast_cost 70 170 4 5802172432 432332278 (by decide) prefix170 fast170

private theorem fast174 : 434994631 ≤ fastSpatialGroup 174 4 := by decide +kernel

private theorem prefix178 : 6669499341 ≤ ∑ i∈Ico 70 178,runFastSpatial i :=
  @append_fast_cost 70 174 4 6234504710 434994631 (by decide) prefix174 fast174

private theorem fast178 : 483071726 ≤ fastSpatialGroup 178 4 := by decide +kernel

private theorem prefix182 : 7152571067 ≤ ∑ i∈Ico 70 182,runFastSpatial i :=
  @append_fast_cost 70 178 4 6669499341 483071726 (by decide) prefix178 fast178

private theorem fast182 : 464898583 ≤ fastSpatialGroup 182 4 := by decide +kernel

private theorem prefix186 : 7617469650 ≤ ∑ i∈Ico 70 186,runFastSpatial i :=
  @append_fast_cost 70 182 4 7152571067 464898583 (by decide) prefix182 fast182

private theorem fast186 : 433575855 ≤ fastSpatialGroup 186 4 := by decide +kernel

private theorem prefix190 : 8051045505 ≤ ∑ i∈Ico 70 190,runFastSpatial i :=
  @append_fast_cost 70 186 4 7617469650 433575855 (by decide) prefix186 fast186

private theorem fast190 : 402134519 ≤ fastSpatialGroup 190 4 := by decide +kernel

private theorem prefix194 : 8453180024 ≤ ∑ i∈Ico 70 194,runFastSpatial i :=
  @append_fast_cost 70 190 4 8051045505 402134519 (by decide) prefix190 fast190

private theorem fast194 : 469328034 ≤ fastSpatialGroup 194 4 := by decide +kernel

private theorem prefix198 : 8922508058 ≤ ∑ i∈Ico 70 198,runFastSpatial i :=
  @append_fast_cost 70 194 4 8453180024 469328034 (by decide) prefix194 fast194

private theorem fast198 : 407487637 ≤ fastSpatialGroup 198 4 := by decide +kernel

private theorem prefix202 : 9329995695 ≤ ∑ i∈Ico 70 202,runFastSpatial i :=
  @append_fast_cost 70 198 4 8922508058 407487637 (by decide) prefix198 fast198

private theorem fast202 : 458303017 ≤ fastSpatialGroup 202 4 := by decide +kernel

private theorem prefix206 : 9788298712 ≤ ∑ i∈Ico 70 206,runFastSpatial i :=
  @append_fast_cost 70 202 4 9329995695 458303017 (by decide) prefix202 fast202

private theorem fast206 : 411787863 ≤ fastSpatialGroup 206 4 := by decide +kernel

private theorem prefix210 : 10200086575 ≤ ∑ i∈Ico 70 210,runFastSpatial i :=
  @append_fast_cost 70 206 4 9788298712 411787863 (by decide) prefix206 fast206

private theorem fast210 : 407871946 ≤ fastSpatialGroup 210 4 := by decide +kernel

private theorem prefix214 : 10607958521 ≤ ∑ i∈Ico 70 214,runFastSpatial i :=
  @append_fast_cost 70 210 4 10200086575 407871946 (by decide) prefix210 fast210

private theorem fast214 : 362758973 ≤ fastSpatialGroup 214 4 := by decide +kernel

private theorem prefix218 : 10970717494 ≤ ∑ i∈Ico 70 218,runFastSpatial i :=
  @append_fast_cost 70 214 4 10607958521 362758973 (by decide) prefix214 fast214

private theorem fast218 : 405191060 ≤ fastSpatialGroup 218 4 := by decide +kernel

private theorem prefix222 : 11375908554 ≤ ∑ i∈Ico 70 222,runFastSpatial i :=
  @append_fast_cost 70 218 4 10970717494 405191060 (by decide) prefix218 fast218

private theorem fast222 : 419956536 ≤ fastSpatialGroup 222 4 := by decide +kernel

private theorem prefix226 : 11795865090 ≤ ∑ i∈Ico 70 226,runFastSpatial i :=
  @append_fast_cost 70 222 4 11375908554 419956536 (by decide) prefix222 fast222

private theorem fast226 : 396078885 ≤ fastSpatialGroup 226 4 := by decide +kernel

private theorem prefix230 : 12191943975 ≤ ∑ i∈Ico 70 230,runFastSpatial i :=
  @append_fast_cost 70 226 4 11795865090 396078885 (by decide) prefix226 fast226

private theorem fast230 : 373277981 ≤ fastSpatialGroup 230 4 := by decide +kernel

private theorem prefix234 : 12565221956 ≤ ∑ i∈Ico 70 234,runFastSpatial i :=
  @append_fast_cost 70 230 4 12191943975 373277981 (by decide) prefix230 fast230

private theorem fast234 : 357573338 ≤ fastSpatialGroup 234 4 := by decide +kernel

private theorem prefix238 : 12922795294 ≤ ∑ i∈Ico 70 238,runFastSpatial i :=
  @append_fast_cost 70 234 4 12565221956 357573338 (by decide) prefix234 fast234

private theorem fast238 : 411787659 ≤ fastSpatialGroup 238 4 := by decide +kernel

private theorem prefix242 : 13334582953 ≤ ∑ i∈Ico 70 242,runFastSpatial i :=
  @append_fast_cost 70 238 4 12922795294 411787659 (by decide) prefix238 fast238

private theorem fast242 : 352180295 ≤ fastSpatialGroup 242 4 := by decide +kernel

private theorem prefix246 : 13686763248 ≤ ∑ i∈Ico 70 246,runFastSpatial i :=
  @append_fast_cost 70 242 4 13334582953 352180295 (by decide) prefix242 fast242

private theorem fast246 : 418023072 ≤ fastSpatialGroup 246 4 := by decide +kernel

private theorem prefix250 : 14104786320 ≤ ∑ i∈Ico 70 250,runFastSpatial i :=
  @append_fast_cost 70 246 4 13686763248 418023072 (by decide) prefix246 fast246

private theorem fast250 : 334425695 ≤ fastSpatialGroup 250 4 := by decide +kernel

private theorem prefix254 : 14439212015 ≤ ∑ i∈Ico 70 254,runFastSpatial i :=
  @append_fast_cost 70 250 4 14104786320 334425695 (by decide) prefix250 fast250

private theorem fast254 : 371118583 ≤ fastSpatialGroup 254 4 := by decide +kernel

private theorem prefix258 : 14810330598 ≤ ∑ i∈Ico 70 258,runFastSpatial i :=
  @append_fast_cost 70 254 4 14439212015 371118583 (by decide) prefix254 fast254

private theorem fast258 : 318459932 ≤ fastSpatialGroup 258 4 := by decide +kernel

private theorem prefix262 : 15128790530 ≤ ∑ i∈Ico 70 262,runFastSpatial i :=
  @append_fast_cost 70 258 4 14810330598 318459932 (by decide) prefix258 fast258

private theorem fast262 : 373241890 ≤ fastSpatialGroup 262 4 := by decide +kernel

private theorem prefix266 : 15502032420 ≤ ∑ i∈Ico 70 266,runFastSpatial i :=
  @append_fast_cost 70 262 4 15128790530 373241890 (by decide) prefix262 fast262

private theorem fast266 : 198738208 ≤ fastSpatialGroup 266 4 := by decide +kernel

private theorem prefix270 : 15700770628 ≤ ∑ i∈Ico 70 270,runFastSpatial i :=
  @append_fast_cost 70 266 4 15502032420 198738208 (by decide) prefix266 fast266

private theorem fast270 : 92832758 ≤ fastSpatialGroup 270 4 := by decide +kernel

private theorem prefix274 : 15793603386 ≤ ∑ i∈Ico 70 274,runFastSpatial i :=
  @append_fast_cost 70 270 4 15700770628 92832758 (by decide) prefix270 fast270

private theorem fast274 : 76333819 ≤ fastSpatialGroup 274 4 := by decide +kernel

private theorem prefix278 : 15869937205 ≤ ∑ i∈Ico 70 278,runFastSpatial i :=
  @append_fast_cost 70 274 4 15793603386 76333819 (by decide) prefix274 fast274

private theorem fast278 : 435918269 ≤ fastSpatialGroup 278 4 := by decide +kernel

private theorem prefix282 : 16305855474 ≤ ∑ i∈Ico 70 282,runFastSpatial i :=
  @append_fast_cost 70 278 4 15869937205 435918269 (by decide) prefix278 fast278

private theorem fast282 : 1162783663 ≤ fastSpatialGroup 282 4 := by decide +kernel

private theorem prefix286 : 17468639137 ≤ ∑ i∈Ico 70 286,runFastSpatial i :=
  @append_fast_cost 70 282 4 16305855474 1162783663 (by decide) prefix282 fast282

private theorem fast286 : 1349092223 ≤ fastSpatialGroup 286 4 := by decide +kernel

private theorem prefix290 : 18817731360 ≤ ∑ i∈Ico 70 290,runFastSpatial i :=
  @append_fast_cost 70 286 4 17468639137 1349092223 (by decide) prefix286 fast286

private theorem fast290 : 1350040978 ≤ fastSpatialGroup 290 4 := by decide +kernel

private theorem prefix294 : 20167772338 ≤ ∑ i∈Ico 70 294,runFastSpatial i :=
  @append_fast_cost 70 290 4 18817731360 1350040978 (by decide) prefix290 fast290

private theorem fast294 : 1749712399 ≤ fastSpatialGroup 294 4 := by decide +kernel

private theorem prefix298 : 21917484737 ≤ ∑ i∈Ico 70 298,runFastSpatial i :=
  @append_fast_cost 70 294 4 20167772338 1749712399 (by decide) prefix294 fast294

private theorem fast298 : 1884420442 ≤ fastSpatialGroup 298 4 := by decide +kernel

private theorem prefix302 : 23801905179 ≤ ∑ i∈Ico 70 302,runFastSpatial i :=
  @append_fast_cost 70 298 4 21917484737 1884420442 (by decide) prefix298 fast298

private theorem fast302 : 1879508158 ≤ fastSpatialGroup 302 4 := by decide +kernel

private theorem prefix306 : 25681413337 ≤ ∑ i∈Ico 70 306,runFastSpatial i :=
  @append_fast_cost 70 302 4 23801905179 1879508158 (by decide) prefix302 fast302

private theorem fast306 : 2080576755 ≤ fastSpatialGroup 306 4 := by decide +kernel

private theorem prefix310 : 27761990092 ≤ ∑ i∈Ico 70 310,runFastSpatial i :=
  @append_fast_cost 70 306 4 25681413337 2080576755 (by decide) prefix306 fast306

private theorem fast310 : 2657684255 ≤ fastSpatialGroup 310 4 := by decide +kernel

private theorem prefix314 : 30419674347 ≤ ∑ i∈Ico 70 314,runFastSpatial i :=
  @append_fast_cost 70 310 4 27761990092 2657684255 (by decide) prefix310 fast310

private theorem fast314 : 2691532907 ≤ fastSpatialGroup 314 4 := by decide +kernel

private theorem prefix318 : 33111207254 ≤ ∑ i∈Ico 70 318,runFastSpatial i :=
  @append_fast_cost 70 314 4 30419674347 2691532907 (by decide) prefix314 fast314

private theorem fast318 : 3555719954 ≤ fastSpatialGroup 318 4 := by decide +kernel

private theorem prefix322 : 36666927208 ≤ ∑ i∈Ico 70 322,runFastSpatial i :=
  @append_fast_cost 70 318 4 33111207254 3555719954 (by decide) prefix318 fast318

private theorem fast322 : 3936971466 ≤ fastSpatialGroup 322 4 := by decide +kernel

private theorem prefix326 : 40603898674 ≤ ∑ i∈Ico 70 326,runFastSpatial i :=
  @append_fast_cost 70 322 4 36666927208 3936971466 (by decide) prefix322 fast322

theorem runFastSpatial_total : 40600000000 ≤ ∑ i∈Ico 70 326,runFastSpatial i :=
  (by decide : 40600000000 ≤ 40603898674).trans prefix326

#print axioms runFastSpatial_total

end OppermannP2.D9Terminal.H704
