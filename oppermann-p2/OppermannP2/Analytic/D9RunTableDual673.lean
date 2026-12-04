import OppermannP2.Analytic.D9RunDualReceipts
import OppermannP2.Analytic.D9RunTableFast673

namespace OppermannP2.D9Terminal.H673

open Finset BrunBudget D9CoarseProfile

set_option maxRecDepth 50000
set_option maxHeartbeats 0
set_option Elab.async false

def runFastSpatial (i : ℕ) : ℕ :=
  RunReceipt.fastSpatialWord Registry673.packedPrice anchor i (runReceipts i)

private def fastSpatialGroup (start count : ℕ) : ℕ :=
  ((List.range' start count).map runFastSpatial).sum

private theorem append_fast_cost {start mid count x y : ℕ} (left : start ≤ mid)
    (lower : x ≤ ∑ i∈Ico start mid,runFastSpatial i) (added : y ≤ fastSpatialGroup mid count) :
    x+y ≤ ∑ i∈Ico start (mid+count),runFastSpatial i := by
  rw [←sum_Ico_consecutive runFastSpatial left (Nat.le_add_right _ _)]
  apply Nat.add_le_add lower
  rw [←List.toFinset_range'_1,List.sum_toFinset _ List.nodup_range',←fastSpatialGroup]
  exact added


private theorem fast70 : 255504395 ≤ fastSpatialGroup 70 4 := by decide +kernel

private theorem prefix74 : 255504395 ≤ ∑ i∈Ico 70 74,runFastSpatial i :=
  @append_fast_cost 70 70 4 0 255504395 (by decide) (by simp only [Ico_self,sum_empty,le_refl]) fast70

private theorem fast74 : 281197633 ≤ fastSpatialGroup 74 4 := by decide +kernel

private theorem prefix78 : 536702028 ≤ ∑ i∈Ico 70 78,runFastSpatial i :=
  @append_fast_cost 70 74 4 255504395 281197633 (by decide) prefix74 fast74

private theorem fast78 : 277806360 ≤ fastSpatialGroup 78 4 := by decide +kernel

private theorem prefix82 : 814508388 ≤ ∑ i∈Ico 70 82,runFastSpatial i :=
  @append_fast_cost 70 78 4 536702028 277806360 (by decide) prefix78 fast78

private theorem fast82 : 274702937 ≤ fastSpatialGroup 82 4 := by decide +kernel

private theorem prefix86 : 1089211325 ≤ ∑ i∈Ico 70 86,runFastSpatial i :=
  @append_fast_cost 70 82 4 814508388 274702937 (by decide) prefix82 fast82

private theorem fast86 : 271843346 ≤ fastSpatialGroup 86 4 := by decide +kernel

private theorem prefix90 : 1361054671 ≤ ∑ i∈Ico 70 90,runFastSpatial i :=
  @append_fast_cost 70 86 4 1089211325 271843346 (by decide) prefix86 fast86

private theorem fast90 : 269207138 ≤ fastSpatialGroup 90 4 := by decide +kernel

private theorem prefix94 : 1630261809 ≤ ∑ i∈Ico 70 94,runFastSpatial i :=
  @append_fast_cost 70 90 4 1361054671 269207138 (by decide) prefix90 fast90

private theorem fast94 : 267708609 ≤ fastSpatialGroup 94 4 := by decide +kernel

private theorem prefix98 : 1897970418 ≤ ∑ i∈Ico 70 98,runFastSpatial i :=
  @append_fast_cost 70 94 4 1630261809 267708609 (by decide) prefix94 fast94

private theorem fast98 : 195587748 ≤ fastSpatialGroup 98 4 := by decide +kernel

private theorem prefix102 : 2093558166 ≤ ∑ i∈Ico 70 102,runFastSpatial i :=
  @append_fast_cost 70 98 4 1897970418 195587748 (by decide) prefix98 fast98

private theorem fast102 : 122241439 ≤ fastSpatialGroup 102 4 := by decide +kernel

private theorem prefix106 : 2215799605 ≤ ∑ i∈Ico 70 106,runFastSpatial i :=
  @append_fast_cost 70 102 4 2093558166 122241439 (by decide) prefix102 fast102

private theorem fast106 : 128230863 ≤ fastSpatialGroup 106 4 := by decide +kernel

private theorem prefix110 : 2344030468 ≤ ∑ i∈Ico 70 110,runFastSpatial i :=
  @append_fast_cost 70 106 4 2215799605 128230863 (by decide) prefix106 fast106

private theorem fast110 : 148033114 ≤ fastSpatialGroup 110 4 := by decide +kernel

private theorem prefix114 : 2492063582 ≤ ∑ i∈Ico 70 114,runFastSpatial i :=
  @append_fast_cost 70 110 4 2344030468 148033114 (by decide) prefix110 fast110

private theorem fast114 : 173092377 ≤ fastSpatialGroup 114 4 := by decide +kernel

private theorem prefix118 : 2665155959 ≤ ∑ i∈Ico 70 118,runFastSpatial i :=
  @append_fast_cost 70 114 4 2492063582 173092377 (by decide) prefix114 fast114

private theorem fast118 : 169593149 ≤ fastSpatialGroup 118 4 := by decide +kernel

private theorem prefix122 : 2834749108 ≤ ∑ i∈Ico 70 122,runFastSpatial i :=
  @append_fast_cost 70 118 4 2665155959 169593149 (by decide) prefix118 fast118

private theorem fast122 : 174141741 ≤ fastSpatialGroup 122 4 := by decide +kernel

private theorem prefix126 : 3008890849 ≤ ∑ i∈Ico 70 126,runFastSpatial i :=
  @append_fast_cost 70 122 4 2834749108 174141741 (by decide) prefix122 fast122

private theorem fast126 : 206230662 ≤ fastSpatialGroup 126 4 := by decide +kernel

private theorem prefix130 : 3215121511 ≤ ∑ i∈Ico 70 130,runFastSpatial i :=
  @append_fast_cost 70 126 4 3008890849 206230662 (by decide) prefix126 fast126

private theorem fast130 : 228369009 ≤ fastSpatialGroup 130 4 := by decide +kernel

private theorem prefix134 : 3443490520 ≤ ∑ i∈Ico 70 134,runFastSpatial i :=
  @append_fast_cost 70 130 4 3215121511 228369009 (by decide) prefix130 fast130

private theorem fast134 : 235712164 ≤ fastSpatialGroup 134 4 := by decide +kernel

private theorem prefix138 : 3679202684 ≤ ∑ i∈Ico 70 138,runFastSpatial i :=
  @append_fast_cost 70 134 4 3443490520 235712164 (by decide) prefix134 fast134

private theorem fast138 : 275913762 ≤ fastSpatialGroup 138 4 := by decide +kernel

private theorem prefix142 : 3955116446 ≤ ∑ i∈Ico 70 142,runFastSpatial i :=
  @append_fast_cost 70 138 4 3679202684 275913762 (by decide) prefix138 fast138

private theorem fast142 : 275760747 ≤ fastSpatialGroup 142 4 := by decide +kernel

private theorem prefix146 : 4230877193 ≤ ∑ i∈Ico 70 146,runFastSpatial i :=
  @append_fast_cost 70 142 4 3955116446 275760747 (by decide) prefix142 fast142

private theorem fast146 : 329514969 ≤ fastSpatialGroup 146 4 := by decide +kernel

private theorem prefix150 : 4560392162 ≤ ∑ i∈Ico 70 150,runFastSpatial i :=
  @append_fast_cost 70 146 4 4230877193 329514969 (by decide) prefix146 fast146

private theorem fast150 : 351053797 ≤ fastSpatialGroup 150 4 := by decide +kernel

private theorem prefix154 : 4911445959 ≤ ∑ i∈Ico 70 154,runFastSpatial i :=
  @append_fast_cost 70 150 4 4560392162 351053797 (by decide) prefix150 fast150

private theorem fast154 : 356514765 ≤ fastSpatialGroup 154 4 := by decide +kernel

private theorem prefix158 : 5267960724 ≤ ∑ i∈Ico 70 158,runFastSpatial i :=
  @append_fast_cost 70 154 4 4911445959 356514765 (by decide) prefix154 fast154

private theorem fast158 : 388178708 ≤ fastSpatialGroup 158 4 := by decide +kernel

private theorem prefix162 : 5656139432 ≤ ∑ i∈Ico 70 162,runFastSpatial i :=
  @append_fast_cost 70 158 4 5267960724 388178708 (by decide) prefix158 fast158

private theorem fast162 : 432423389 ≤ fastSpatialGroup 162 4 := by decide +kernel

private theorem prefix166 : 6088562821 ≤ ∑ i∈Ico 70 166,runFastSpatial i :=
  @append_fast_cost 70 162 4 5656139432 432423389 (by decide) prefix162 fast162

private theorem fast166 : 427414226 ≤ fastSpatialGroup 166 4 := by decide +kernel

private theorem prefix170 : 6515977047 ≤ ∑ i∈Ico 70 170,runFastSpatial i :=
  @append_fast_cost 70 166 4 6088562821 427414226 (by decide) prefix166 fast166

private theorem fast170 : 420389156 ≤ fastSpatialGroup 170 4 := by decide +kernel

private theorem prefix174 : 6936366203 ≤ ∑ i∈Ico 70 174,runFastSpatial i :=
  @append_fast_cost 70 170 4 6515977047 420389156 (by decide) prefix170 fast170

private theorem fast174 : 401584589 ≤ fastSpatialGroup 174 4 := by decide +kernel

private theorem prefix178 : 7337950792 ≤ ∑ i∈Ico 70 178,runFastSpatial i :=
  @append_fast_cost 70 174 4 6936366203 401584589 (by decide) prefix174 fast174

private theorem fast178 : 346195337 ≤ fastSpatialGroup 178 4 := by decide +kernel

private theorem prefix182 : 7684146129 ≤ ∑ i∈Ico 70 182,runFastSpatial i :=
  @append_fast_cost 70 178 4 7337950792 346195337 (by decide) prefix178 fast178

private theorem fast182 : 296019164 ≤ fastSpatialGroup 182 4 := by decide +kernel

private theorem prefix186 : 7980165293 ≤ ∑ i∈Ico 70 186,runFastSpatial i :=
  @append_fast_cost 70 182 4 7684146129 296019164 (by decide) prefix182 fast182

private theorem fast186 : 343064039 ≤ fastSpatialGroup 186 4 := by decide +kernel

private theorem prefix190 : 8323229332 ≤ ∑ i∈Ico 70 190,runFastSpatial i :=
  @append_fast_cost 70 186 4 7980165293 343064039 (by decide) prefix186 fast186

private theorem fast190 : 275527551 ≤ fastSpatialGroup 190 4 := by decide +kernel

private theorem prefix194 : 8598756883 ≤ ∑ i∈Ico 70 194,runFastSpatial i :=
  @append_fast_cost 70 190 4 8323229332 275527551 (by decide) prefix190 fast190

private theorem fast194 : 325113228 ≤ fastSpatialGroup 194 4 := by decide +kernel

private theorem prefix198 : 8923870111 ≤ ∑ i∈Ico 70 198,runFastSpatial i :=
  @append_fast_cost 70 194 4 8598756883 325113228 (by decide) prefix194 fast194

private theorem fast198 : 279568902 ≤ fastSpatialGroup 198 4 := by decide +kernel

private theorem prefix202 : 9203439013 ≤ ∑ i∈Ico 70 202,runFastSpatial i :=
  @append_fast_cost 70 198 4 8923870111 279568902 (by decide) prefix198 fast198

private theorem fast202 : 315880451 ≤ fastSpatialGroup 202 4 := by decide +kernel

private theorem prefix206 : 9519319464 ≤ ∑ i∈Ico 70 206,runFastSpatial i :=
  @append_fast_cost 70 202 4 9203439013 315880451 (by decide) prefix202 fast202

private theorem fast206 : 323945505 ≤ fastSpatialGroup 206 4 := by decide +kernel

private theorem prefix210 : 9843264969 ≤ ∑ i∈Ico 70 210,runFastSpatial i :=
  @append_fast_cost 70 206 4 9519319464 323945505 (by decide) prefix206 fast206

private theorem fast210 : 279863516 ≤ fastSpatialGroup 210 4 := by decide +kernel

private theorem prefix214 : 10123128485 ≤ ∑ i∈Ico 70 214,runFastSpatial i :=
  @append_fast_cost 70 210 4 9843264969 279863516 (by decide) prefix210 fast210

private theorem fast214 : 297327393 ≤ fastSpatialGroup 214 4 := by decide +kernel

private theorem prefix218 : 10420455878 ≤ ∑ i∈Ico 70 218,runFastSpatial i :=
  @append_fast_cost 70 214 4 10123128485 297327393 (by decide) prefix214 fast214

private theorem fast218 : 276501310 ≤ fastSpatialGroup 218 4 := by decide +kernel

private theorem prefix222 : 10696957188 ≤ ∑ i∈Ico 70 222,runFastSpatial i :=
  @append_fast_cost 70 218 4 10420455878 276501310 (by decide) prefix218 fast218

private theorem fast222 : 324109516 ≤ fastSpatialGroup 222 4 := by decide +kernel

private theorem prefix226 : 11021066704 ≤ ∑ i∈Ico 70 226,runFastSpatial i :=
  @append_fast_cost 70 222 4 10696957188 324109516 (by decide) prefix222 fast222

private theorem fast226 : 267256727 ≤ fastSpatialGroup 226 4 := by decide +kernel

private theorem prefix230 : 11288323431 ≤ ∑ i∈Ico 70 230,runFastSpatial i :=
  @append_fast_cost 70 226 4 11021066704 267256727 (by decide) prefix226 fast226

private theorem fast230 : 298128796 ≤ fastSpatialGroup 230 4 := by decide +kernel

private theorem prefix234 : 11586452227 ≤ ∑ i∈Ico 70 234,runFastSpatial i :=
  @append_fast_cost 70 230 4 11288323431 298128796 (by decide) prefix230 fast230

private theorem fast234 : 240354379 ≤ fastSpatialGroup 234 4 := by decide +kernel

private theorem prefix238 : 11826806606 ≤ ∑ i∈Ico 70 238,runFastSpatial i :=
  @append_fast_cost 70 234 4 11586452227 240354379 (by decide) prefix234 fast234

private theorem fast238 : 276504602 ≤ fastSpatialGroup 238 4 := by decide +kernel

private theorem prefix242 : 12103311208 ≤ ∑ i∈Ico 70 242,runFastSpatial i :=
  @append_fast_cost 70 238 4 11826806606 276504602 (by decide) prefix238 fast238

private theorem fast242 : 233774549 ≤ fastSpatialGroup 242 4 := by decide +kernel

private theorem prefix246 : 12337085757 ≤ ∑ i∈Ico 70 246,runFastSpatial i :=
  @append_fast_cost 70 242 4 12103311208 233774549 (by decide) prefix242 fast242

private theorem fast246 : 307156447 ≤ fastSpatialGroup 246 4 := by decide +kernel

private theorem prefix250 : 12644242204 ≤ ∑ i∈Ico 70 250,runFastSpatial i :=
  @append_fast_cost 70 246 4 12337085757 307156447 (by decide) prefix246 fast246

private theorem fast250 : 178164303 ≤ fastSpatialGroup 250 4 := by decide +kernel

private theorem prefix254 : 12822406507 ≤ ∑ i∈Ico 70 254,runFastSpatial i :=
  @append_fast_cost 70 250 4 12644242204 178164303 (by decide) prefix250 fast250

private theorem fast254 : 164385337 ≤ fastSpatialGroup 254 4 := by decide +kernel

private theorem prefix258 : 12986791844 ≤ ∑ i∈Ico 70 258,runFastSpatial i :=
  @append_fast_cost 70 254 4 12822406507 164385337 (by decide) prefix254 fast254

private theorem fast258 : 70281396 ≤ fastSpatialGroup 258 4 := by decide +kernel

private theorem prefix262 : 13057073240 ≤ ∑ i∈Ico 70 262,runFastSpatial i :=
  @append_fast_cost 70 258 4 12986791844 70281396 (by decide) prefix258 fast258

private theorem fast262 : 109577288 ≤ fastSpatialGroup 262 4 := by decide +kernel

private theorem prefix266 : 13166650528 ≤ ∑ i∈Ico 70 266,runFastSpatial i :=
  @append_fast_cost 70 262 4 13057073240 109577288 (by decide) prefix262 fast262

private theorem fast266 : 477358158 ≤ fastSpatialGroup 266 4 := by decide +kernel

private theorem prefix270 : 13644008686 ≤ ∑ i∈Ico 70 270,runFastSpatial i :=
  @append_fast_cost 70 266 4 13166650528 477358158 (by decide) prefix266 fast266

private theorem fast270 : 1021980085 ≤ fastSpatialGroup 270 4 := by decide +kernel

private theorem prefix274 : 14665988771 ≤ ∑ i∈Ico 70 274,runFastSpatial i :=
  @append_fast_cost 70 270 4 13644008686 1021980085 (by decide) prefix270 fast270

private theorem fast274 : 1021649214 ≤ fastSpatialGroup 274 4 := by decide +kernel

private theorem prefix278 : 15687637985 ≤ ∑ i∈Ico 70 278,runFastSpatial i :=
  @append_fast_cost 70 274 4 14665988771 1021649214 (by decide) prefix274 fast274

private theorem fast278 : 1422382226 ≤ fastSpatialGroup 278 4 := by decide +kernel

private theorem prefix282 : 17110020211 ≤ ∑ i∈Ico 70 282,runFastSpatial i :=
  @append_fast_cost 70 278 4 15687637985 1422382226 (by decide) prefix278 fast278

private theorem fast282 : 1422719435 ≤ fastSpatialGroup 282 4 := by decide +kernel

private theorem prefix286 : 18532739646 ≤ ∑ i∈Ico 70 286,runFastSpatial i :=
  @append_fast_cost 70 282 4 17110020211 1422719435 (by decide) prefix282 fast282

private theorem fast286 : 1417059862 ≤ fastSpatialGroup 286 4 := by decide +kernel

private theorem prefix290 : 19949799508 ≤ ∑ i∈Ico 70 290,runFastSpatial i :=
  @append_fast_cost 70 286 4 18532739646 1417059862 (by decide) prefix286 fast286

private theorem fast290 : 1848698229 ≤ fastSpatialGroup 290 4 := by decide +kernel

private theorem prefix294 : 21798497737 ≤ ∑ i∈Ico 70 294,runFastSpatial i :=
  @append_fast_cost 70 290 4 19949799508 1848698229 (by decide) prefix290 fast290

private theorem fast294 : 1996944347 ≤ fastSpatialGroup 294 4 := by decide +kernel

private theorem prefix298 : 23795442084 ≤ ∑ i∈Ico 70 298,runFastSpatial i :=
  @append_fast_cost 70 294 4 21798497737 1996944347 (by decide) prefix294 fast294

private theorem fast298 : 2228909410 ≤ fastSpatialGroup 298 4 := by decide +kernel

private theorem prefix302 : 26024351494 ≤ ∑ i∈Ico 70 302,runFastSpatial i :=
  @append_fast_cost 70 298 4 23795442084 2228909410 (by decide) prefix298 fast298

private theorem fast302 : 2658173041 ≤ fastSpatialGroup 302 4 := by decide +kernel

private theorem prefix306 : 28682524535 ≤ ∑ i∈Ico 70 306,runFastSpatial i :=
  @append_fast_cost 70 302 4 26024351494 2658173041 (by decide) prefix302 fast302

private theorem fast306 : 2010460312 ≤ fastSpatialGroup 306 3 := by decide +kernel

private theorem prefix309 : 30692984847 ≤ ∑ i∈Ico 70 309,runFastSpatial i :=
  @append_fast_cost 70 306 3 28682524535 2010460312 (by decide) prefix306 fast306

theorem runFastSpatial_total : 30690000000 ≤ ∑ i∈Ico 70 309,runFastSpatial i :=
  (by decide : 30690000000 ≤ 30692984847).trans prefix309

#print axioms runFastSpatial_total

end OppermannP2.D9Terminal.H673
