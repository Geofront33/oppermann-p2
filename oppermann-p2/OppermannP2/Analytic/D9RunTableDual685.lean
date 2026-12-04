import OppermannP2.Analytic.D9RunDualReceipts
import OppermannP2.Analytic.D9RunTableFast685

namespace OppermannP2.D9Terminal.H685

open Finset BrunBudget D9CoarseProfile

set_option maxRecDepth 50000
set_option maxHeartbeats 0
set_option Elab.async false

def runFastSpatial (i : ℕ) : ℕ :=
  RunReceipt.fastSpatialWord Registry685.packedPrice anchor i (runReceipts i)

private def fastSpatialGroup (start count : ℕ) : ℕ :=
  ((List.range' start count).map runFastSpatial).sum

private theorem append_fast_cost {start mid count x y : ℕ} (left : start ≤ mid)
    (lower : x ≤ ∑ i∈Ico start mid,runFastSpatial i) (added : y ≤ fastSpatialGroup mid count) :
    x+y ≤ ∑ i∈Ico start (mid+count),runFastSpatial i := by
  rw [←sum_Ico_consecutive runFastSpatial left (Nat.le_add_right _ _)]
  apply Nat.add_le_add lower
  rw [←List.toFinset_range'_1,List.sum_toFinset _ List.nodup_range',←fastSpatialGroup]
  exact added


private theorem fast70 : 234736578 ≤ fastSpatialGroup 70 4 := by decide +kernel

private theorem prefix74 : 234736578 ≤ ∑ i∈Ico 70 74,runFastSpatial i :=
  @append_fast_cost 70 70 4 0 234736578 (by decide) (by simp only [Ico_self,sum_empty,le_refl]) fast70

private theorem fast74 : 258528116 ≤ fastSpatialGroup 74 4 := by decide +kernel

private theorem prefix78 : 493264694 ≤ ∑ i∈Ico 70 78,runFastSpatial i :=
  @append_fast_cost 70 74 4 234736578 258528116 (by decide) prefix74 fast74

private theorem fast78 : 255606327 ≤ fastSpatialGroup 78 4 := by decide +kernel

private theorem prefix82 : 748871021 ≤ ∑ i∈Ico 70 82,runFastSpatial i :=
  @append_fast_cost 70 78 4 493264694 255606327 (by decide) prefix78 fast78

private theorem fast82 : 252940868 ≤ fastSpatialGroup 82 4 := by decide +kernel

private theorem prefix86 : 1001811889 ≤ ∑ i∈Ico 70 86,runFastSpatial i :=
  @append_fast_cost 70 82 4 748871021 252940868 (by decide) prefix82 fast82

private theorem fast86 : 250493687 ≤ fastSpatialGroup 86 4 := by decide +kernel

private theorem prefix90 : 1252305576 ≤ ∑ i∈Ico 70 90,runFastSpatial i :=
  @append_fast_cost 70 86 4 1001811889 250493687 (by decide) prefix86 fast86

private theorem fast90 : 248236182 ≤ fastSpatialGroup 90 4 := by decide +kernel

private theorem prefix94 : 1500541758 ≤ ∑ i∈Ico 70 94,runFastSpatial i :=
  @append_fast_cost 70 90 4 1252305576 248236182 (by decide) prefix90 fast90

private theorem fast94 : 246260140 ≤ fastSpatialGroup 94 4 := by decide +kernel

private theorem prefix98 : 1746801898 ≤ ∑ i∈Ico 70 98,runFastSpatial i :=
  @append_fast_cost 70 94 4 1500541758 246260140 (by decide) prefix94 fast94

private theorem fast98 : 247677640 ≤ fastSpatialGroup 98 4 := by decide +kernel

private theorem prefix102 : 1994479538 ≤ ∑ i∈Ico 70 102,runFastSpatial i :=
  @append_fast_cost 70 98 4 1746801898 247677640 (by decide) prefix98 fast98

private theorem fast102 : 199376362 ≤ fastSpatialGroup 102 4 := by decide +kernel

private theorem prefix106 : 2193855900 ≤ ∑ i∈Ico 70 106,runFastSpatial i :=
  @append_fast_cost 70 102 4 1994479538 199376362 (by decide) prefix102 fast102

private theorem fast106 : 140716329 ≤ fastSpatialGroup 106 4 := by decide +kernel

private theorem prefix110 : 2334572229 ≤ ∑ i∈Ico 70 110,runFastSpatial i :=
  @append_fast_cost 70 106 4 2193855900 140716329 (by decide) prefix106 fast106

private theorem fast110 : 154078233 ≤ fastSpatialGroup 110 4 := by decide +kernel

private theorem prefix114 : 2488650462 ≤ ∑ i∈Ico 70 114,runFastSpatial i :=
  @append_fast_cost 70 110 4 2334572229 154078233 (by decide) prefix110 fast110

private theorem fast114 : 174111239 ≤ fastSpatialGroup 114 4 := by decide +kernel

private theorem prefix118 : 2662761701 ≤ ∑ i∈Ico 70 118,runFastSpatial i :=
  @append_fast_cost 70 114 4 2488650462 174111239 (by decide) prefix114 fast114

private theorem fast118 : 196547939 ≤ fastSpatialGroup 118 4 := by decide +kernel

private theorem prefix122 : 2859309640 ≤ ∑ i∈Ico 70 122,runFastSpatial i :=
  @append_fast_cost 70 118 4 2662761701 196547939 (by decide) prefix118 fast118

private theorem fast122 : 206027433 ≤ fastSpatialGroup 122 4 := by decide +kernel

private theorem prefix126 : 3065337073 ≤ ∑ i∈Ico 70 126,runFastSpatial i :=
  @append_fast_cost 70 122 4 2859309640 206027433 (by decide) prefix122 fast122

private theorem fast126 : 210138775 ≤ fastSpatialGroup 126 4 := by decide +kernel

private theorem prefix130 : 3275475848 ≤ ∑ i∈Ico 70 130,runFastSpatial i :=
  @append_fast_cost 70 126 4 3065337073 210138775 (by decide) prefix126 fast126

private theorem fast130 : 240033859 ≤ fastSpatialGroup 130 4 := by decide +kernel

private theorem prefix134 : 3515509707 ≤ ∑ i∈Ico 70 134,runFastSpatial i :=
  @append_fast_cost 70 130 4 3275475848 240033859 (by decide) prefix130 fast130

private theorem fast134 : 247036346 ≤ fastSpatialGroup 134 4 := by decide +kernel

private theorem prefix138 : 3762546053 ≤ ∑ i∈Ico 70 138,runFastSpatial i :=
  @append_fast_cost 70 134 4 3515509707 247036346 (by decide) prefix134 fast134

private theorem fast138 : 279356794 ≤ fastSpatialGroup 138 4 := by decide +kernel

private theorem prefix142 : 4041902847 ≤ ∑ i∈Ico 70 142,runFastSpatial i :=
  @append_fast_cost 70 138 4 3762546053 279356794 (by decide) prefix138 fast138

private theorem fast142 : 323220556 ≤ fastSpatialGroup 142 4 := by decide +kernel

private theorem prefix146 : 4365123403 ≤ ∑ i∈Ico 70 146,runFastSpatial i :=
  @append_fast_cost 70 142 4 4041902847 323220556 (by decide) prefix142 fast142

private theorem fast146 : 337550123 ≤ fastSpatialGroup 146 4 := by decide +kernel

private theorem prefix150 : 4702673526 ≤ ∑ i∈Ico 70 150,runFastSpatial i :=
  @append_fast_cost 70 146 4 4365123403 337550123 (by decide) prefix146 fast146

private theorem fast150 : 384711595 ≤ fastSpatialGroup 150 4 := by decide +kernel

private theorem prefix154 : 5087385121 ≤ ∑ i∈Ico 70 154,runFastSpatial i :=
  @append_fast_cost 70 150 4 4702673526 384711595 (by decide) prefix150 fast150

private theorem fast154 : 395603634 ≤ fastSpatialGroup 154 4 := by decide +kernel

private theorem prefix158 : 5482988755 ≤ ∑ i∈Ico 70 158,runFastSpatial i :=
  @append_fast_cost 70 154 4 5087385121 395603634 (by decide) prefix154 fast154

private theorem fast158 : 439443643 ≤ fastSpatialGroup 158 4 := by decide +kernel

private theorem prefix162 : 5922432398 ≤ ∑ i∈Ico 70 162,runFastSpatial i :=
  @append_fast_cost 70 158 4 5482988755 439443643 (by decide) prefix158 fast158

private theorem fast162 : 492806136 ≤ fastSpatialGroup 162 4 := by decide +kernel

private theorem prefix166 : 6415238534 ≤ ∑ i∈Ico 70 166,runFastSpatial i :=
  @append_fast_cost 70 162 4 5922432398 492806136 (by decide) prefix162 fast162

private theorem fast166 : 514010390 ≤ fastSpatialGroup 166 4 := by decide +kernel

private theorem prefix170 : 6929248924 ≤ ∑ i∈Ico 70 170,runFastSpatial i :=
  @append_fast_cost 70 166 4 6415238534 514010390 (by decide) prefix166 fast166

private theorem fast170 : 519486624 ≤ fastSpatialGroup 170 4 := by decide +kernel

private theorem prefix174 : 7448735548 ≤ ∑ i∈Ico 70 174,runFastSpatial i :=
  @append_fast_cost 70 170 4 6929248924 519486624 (by decide) prefix170 fast170

private theorem fast174 : 519380705 ≤ fastSpatialGroup 174 4 := by decide +kernel

private theorem prefix178 : 7968116253 ≤ ∑ i∈Ico 70 178,runFastSpatial i :=
  @append_fast_cost 70 174 4 7448735548 519380705 (by decide) prefix174 fast174

private theorem fast178 : 490079434 ≤ fastSpatialGroup 178 4 := by decide +kernel

private theorem prefix182 : 8458195687 ≤ ∑ i∈Ico 70 182,runFastSpatial i :=
  @append_fast_cost 70 178 4 7968116253 490079434 (by decide) prefix178 fast178

private theorem fast182 : 514958687 ≤ fastSpatialGroup 182 4 := by decide +kernel

private theorem prefix186 : 8973154374 ≤ ∑ i∈Ico 70 186,runFastSpatial i :=
  @append_fast_cost 70 182 4 8458195687 514958687 (by decide) prefix182 fast182

private theorem fast186 : 472554002 ≤ fastSpatialGroup 186 4 := by decide +kernel

private theorem prefix190 : 9445708376 ≤ ∑ i∈Ico 70 190,runFastSpatial i :=
  @append_fast_cost 70 186 4 8973154374 472554002 (by decide) prefix186 fast186

private theorem fast190 : 361979631 ≤ fastSpatialGroup 190 4 := by decide +kernel

private theorem prefix194 : 9807688007 ≤ ∑ i∈Ico 70 194,runFastSpatial i :=
  @append_fast_cost 70 190 4 9445708376 361979631 (by decide) prefix190 fast190

private theorem fast194 : 401650630 ≤ fastSpatialGroup 194 4 := by decide +kernel

private theorem prefix198 : 10209338637 ≤ ∑ i∈Ico 70 198,runFastSpatial i :=
  @append_fast_cost 70 194 4 9807688007 401650630 (by decide) prefix194 fast194

private theorem fast198 : 411789816 ≤ fastSpatialGroup 198 4 := by decide +kernel

private theorem prefix202 : 10621128453 ≤ ∑ i∈Ico 70 202,runFastSpatial i :=
  @append_fast_cost 70 198 4 10209338637 411789816 (by decide) prefix198 fast198

private theorem fast202 : 409015083 ≤ fastSpatialGroup 202 4 := by decide +kernel

private theorem prefix206 : 11030143536 ≤ ∑ i∈Ico 70 206,runFastSpatial i :=
  @append_fast_cost 70 202 4 10621128453 409015083 (by decide) prefix202 fast202

private theorem fast206 : 361948772 ≤ fastSpatialGroup 206 4 := by decide +kernel

private theorem prefix210 : 11392092308 ≤ ∑ i∈Ico 70 210,runFastSpatial i :=
  @append_fast_cost 70 206 4 11030143536 361948772 (by decide) prefix206 fast206

private theorem fast210 : 351415381 ≤ fastSpatialGroup 210 4 := by decide +kernel

private theorem prefix214 : 11743507689 ≤ ∑ i∈Ico 70 214,runFastSpatial i :=
  @append_fast_cost 70 210 4 11392092308 351415381 (by decide) prefix210 fast210

private theorem fast214 : 419781904 ≤ fastSpatialGroup 214 4 := by decide +kernel

private theorem prefix218 : 12163289593 ≤ ∑ i∈Ico 70 218,runFastSpatial i :=
  @append_fast_cost 70 214 4 11743507689 419781904 (by decide) prefix214 fast214

private theorem fast218 : 350428442 ≤ fastSpatialGroup 218 4 := by decide +kernel

private theorem prefix222 : 12513718035 ≤ ∑ i∈Ico 70 222,runFastSpatial i :=
  @append_fast_cost 70 218 4 12163289593 350428442 (by decide) prefix218 fast218

private theorem fast222 : 372645609 ≤ fastSpatialGroup 222 4 := by decide +kernel

private theorem prefix226 : 12886363644 ≤ ∑ i∈Ico 70 226,runFastSpatial i :=
  @append_fast_cost 70 222 4 12513718035 372645609 (by decide) prefix222 fast222

private theorem fast226 : 304457294 ≤ fastSpatialGroup 226 4 := by decide +kernel

private theorem prefix230 : 13190820938 ≤ ∑ i∈Ico 70 230,runFastSpatial i :=
  @append_fast_cost 70 226 4 12886363644 304457294 (by decide) prefix226 fast226

private theorem fast230 : 411278882 ≤ fastSpatialGroup 230 4 := by decide +kernel

private theorem prefix234 : 13602099820 ≤ ∑ i∈Ico 70 234,runFastSpatial i :=
  @append_fast_cost 70 230 4 13190820938 411278882 (by decide) prefix230 fast230

private theorem fast234 : 308895339 ≤ fastSpatialGroup 234 4 := by decide +kernel

private theorem prefix238 : 13910995159 ≤ ∑ i∈Ico 70 238,runFastSpatial i :=
  @append_fast_cost 70 234 4 13602099820 308895339 (by decide) prefix234 fast234

private theorem fast238 : 356263888 ≤ fastSpatialGroup 238 4 := by decide +kernel

private theorem prefix242 : 14267259047 ≤ ∑ i∈Ico 70 242,runFastSpatial i :=
  @append_fast_cost 70 238 4 13910995159 356263888 (by decide) prefix238 fast238

private theorem fast242 : 331493354 ≤ fastSpatialGroup 242 4 := by decide +kernel

private theorem prefix246 : 14598752401 ≤ ∑ i∈Ico 70 246,runFastSpatial i :=
  @append_fast_cost 70 242 4 14267259047 331493354 (by decide) prefix242 fast242

private theorem fast246 : 369665370 ≤ fastSpatialGroup 246 4 := by decide +kernel

private theorem prefix250 : 14968417771 ≤ ∑ i∈Ico 70 250,runFastSpatial i :=
  @append_fast_cost 70 246 4 14598752401 369665370 (by decide) prefix246 fast246

private theorem fast250 : 255193878 ≤ fastSpatialGroup 250 4 := by decide +kernel

private theorem prefix254 : 15223611649 ≤ ∑ i∈Ico 70 254,runFastSpatial i :=
  @append_fast_cost 70 250 4 14968417771 255193878 (by decide) prefix250 fast250

private theorem fast254 : 346376031 ≤ fastSpatialGroup 254 4 := by decide +kernel

private theorem prefix258 : 15569987680 ≤ ∑ i∈Ico 70 258,runFastSpatial i :=
  @append_fast_cost 70 254 4 15223611649 346376031 (by decide) prefix254 fast254

private theorem fast258 : 207333776 ≤ fastSpatialGroup 258 4 := by decide +kernel

private theorem prefix262 : 15777321456 ≤ ∑ i∈Ico 70 262,runFastSpatial i :=
  @append_fast_cost 70 258 4 15569987680 207333776 (by decide) prefix258 fast258

private theorem fast262 : 94990234 ≤ fastSpatialGroup 262 4 := by decide +kernel

private theorem prefix266 : 15872311690 ≤ ∑ i∈Ico 70 266,runFastSpatial i :=
  @append_fast_cost 70 262 4 15777321456 94990234 (by decide) prefix262 fast262

private theorem fast266 : 76898448 ≤ fastSpatialGroup 266 4 := by decide +kernel

private theorem prefix270 : 15949210138 ≤ ∑ i∈Ico 70 270,runFastSpatial i :=
  @append_fast_cost 70 266 4 15872311690 76898448 (by decide) prefix266 fast266

private theorem fast270 : 461059531 ≤ fastSpatialGroup 270 4 := by decide +kernel

private theorem prefix274 : 16410269669 ≤ ∑ i∈Ico 70 274,runFastSpatial i :=
  @append_fast_cost 70 270 4 15949210138 461059531 (by decide) prefix270 fast270

private theorem fast274 : 1198534832 ≤ fastSpatialGroup 274 4 := by decide +kernel

private theorem prefix278 : 17608804501 ≤ ∑ i∈Ico 70 278,runFastSpatial i :=
  @append_fast_cost 70 274 4 16410269669 1198534832 (by decide) prefix274 fast274

private theorem fast278 : 1388883150 ≤ fastSpatialGroup 278 4 := by decide +kernel

private theorem prefix282 : 18997687651 ≤ ∑ i∈Ico 70 282,runFastSpatial i :=
  @append_fast_cost 70 278 4 17608804501 1388883150 (by decide) prefix278 fast278

private theorem fast282 : 1388240734 ≤ fastSpatialGroup 282 4 := by decide +kernel

private theorem prefix286 : 20385928385 ≤ ∑ i∈Ico 70 286,runFastSpatial i :=
  @append_fast_cost 70 282 4 18997687651 1388240734 (by decide) prefix282 fast282

private theorem fast286 : 1795760422 ≤ fastSpatialGroup 286 4 := by decide +kernel

private theorem prefix290 : 22181688807 ≤ ∑ i∈Ico 70 290,runFastSpatial i :=
  @append_fast_cost 70 286 4 20385928385 1795760422 (by decide) prefix286 fast286

private theorem fast290 : 1929932940 ≤ fastSpatialGroup 290 4 := by decide +kernel

private theorem prefix294 : 24111621747 ≤ ∑ i∈Ico 70 294,runFastSpatial i :=
  @append_fast_cost 70 290 4 22181688807 1929932940 (by decide) prefix290 fast290

private theorem fast294 : 1923851779 ≤ fastSpatialGroup 294 4 := by decide +kernel

private theorem prefix298 : 26035473526 ≤ ∑ i∈Ico 70 298,runFastSpatial i :=
  @append_fast_cost 70 294 4 24111621747 1923851779 (by decide) prefix294 fast294

private theorem fast298 : 2128504150 ≤ fastSpatialGroup 298 4 := by decide +kernel

private theorem prefix302 : 28163977676 ≤ ∑ i∈Ico 70 302,runFastSpatial i :=
  @append_fast_cost 70 298 4 26035473526 2128504150 (by decide) prefix298 fast298

private theorem fast302 : 2713774449 ≤ fastSpatialGroup 302 4 := by decide +kernel

private theorem prefix306 : 30877752125 ≤ ∑ i∈Ico 70 306,runFastSpatial i :=
  @append_fast_cost 70 302 4 28163977676 2713774449 (by decide) prefix302 fast302

private theorem fast306 : 3029027293 ≤ fastSpatialGroup 306 4 := by decide +kernel

private theorem prefix310 : 33906779418 ≤ ∑ i∈Ico 70 310,runFastSpatial i :=
  @append_fast_cost 70 306 4 30877752125 3029027293 (by decide) prefix306 fast306

private theorem fast310 : 3576676173 ≤ fastSpatialGroup 310 4 := by decide +kernel

private theorem prefix314 : 37483455591 ≤ ∑ i∈Ico 70 314,runFastSpatial i :=
  @append_fast_cost 70 310 4 33906779418 3576676173 (by decide) prefix310 fast310

private theorem fast314 : 868125920 ≤ fastSpatialGroup 314 1 := by decide +kernel

private theorem prefix315 : 38351581511 ≤ ∑ i∈Ico 70 315,runFastSpatial i :=
  @append_fast_cost 70 314 1 37483455591 868125920 (by decide) prefix314 fast314

theorem runFastSpatial_total : 38350000000 ≤ ∑ i∈Ico 70 315,runFastSpatial i :=
  (by decide : 38350000000 ≤ 38351581511).trans prefix315

#print axioms runFastSpatial_total

end OppermannP2.D9Terminal.H685
