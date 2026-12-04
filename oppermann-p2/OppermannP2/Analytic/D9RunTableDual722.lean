import OppermannP2.Analytic.D9RunDualReceipts
import OppermannP2.Analytic.D9RunTableFast722

namespace OppermannP2.D9Terminal.H722

open Finset BrunBudget D9CoarseProfile

set_option maxRecDepth 50000
set_option maxHeartbeats 0
set_option Elab.async false

def runFastSpatial (i : ℕ) : ℕ :=
  RunReceipt.fastSpatialWord Registry722.packedPrice anchor i (runReceipts i)

private def fastSpatialGroup (start count : ℕ) : ℕ :=
  ((List.range' start count).map runFastSpatial).sum

private theorem append_fast_cost {start mid count x y : ℕ} (left : start ≤ mid)
    (lower : x ≤ ∑ i∈Ico start mid,runFastSpatial i) (added : y ≤ fastSpatialGroup mid count) :
    x+y ≤ ∑ i∈Ico start (mid+count),runFastSpatial i := by
  rw [←sum_Ico_consecutive runFastSpatial left (Nat.le_add_right _ _)]
  apply Nat.add_le_add lower
  rw [←List.toFinset_range'_1,List.sum_toFinset _ List.nodup_range',←fastSpatialGroup]
  exact added


private theorem fast70 : 127487731 ≤ fastSpatialGroup 70 4 := by decide +kernel

private theorem prefix74 : 127487731 ≤ ∑ i∈Ico 70 74,runFastSpatial i :=
  @append_fast_cost 70 70 4 0 127487731 (by decide) (by simp only [Ico_self,sum_empty,le_refl]) fast70

private theorem fast74 : 140767953 ≤ fastSpatialGroup 74 4 := by decide +kernel

private theorem prefix78 : 268255684 ≤ ∑ i∈Ico 70 78,runFastSpatial i :=
  @append_fast_cost 70 74 4 127487731 140767953 (by decide) prefix74 fast74

private theorem fast78 : 139551851 ≤ fastSpatialGroup 78 4 := by decide +kernel

private theorem prefix82 : 407807535 ≤ ∑ i∈Ico 70 82,runFastSpatial i :=
  @append_fast_cost 70 78 4 268255684 139551851 (by decide) prefix78 fast78

private theorem fast82 : 138464840 ≤ fastSpatialGroup 82 4 := by decide +kernel

private theorem prefix86 : 546272375 ≤ ∑ i∈Ico 70 86,runFastSpatial i :=
  @append_fast_cost 70 82 4 407807535 138464840 (by decide) prefix82 fast82

private theorem fast86 : 137485313 ≤ fastSpatialGroup 86 4 := by decide +kernel

private theorem prefix90 : 683757688 ≤ ∑ i∈Ico 70 90,runFastSpatial i :=
  @append_fast_cost 70 86 4 546272375 137485313 (by decide) prefix86 fast86

private theorem fast90 : 136599818 ≤ fastSpatialGroup 90 4 := by decide +kernel

private theorem prefix94 : 820357506 ≤ ∑ i∈Ico 70 94,runFastSpatial i :=
  @append_fast_cost 70 90 4 683757688 136599818 (by decide) prefix90 fast90

private theorem fast94 : 135792291 ≤ fastSpatialGroup 94 4 := by decide +kernel

private theorem prefix98 : 956149797 ≤ ∑ i∈Ico 70 98,runFastSpatial i :=
  @append_fast_cost 70 94 4 820357506 135792291 (by decide) prefix94 fast94

private theorem fast98 : 189636102 ≤ fastSpatialGroup 98 4 := by decide +kernel

private theorem prefix102 : 1145785899 ≤ ∑ i∈Ico 70 102,runFastSpatial i :=
  @append_fast_cost 70 98 4 956149797 189636102 (by decide) prefix98 fast98

private theorem fast102 : 162069676 ≤ fastSpatialGroup 102 4 := by decide +kernel

private theorem prefix106 : 1307855575 ≤ ∑ i∈Ico 70 106,runFastSpatial i :=
  @append_fast_cost 70 102 4 1145785899 162069676 (by decide) prefix102 fast102

private theorem fast106 : 121773009 ≤ fastSpatialGroup 106 4 := by decide +kernel

private theorem prefix110 : 1429628584 ≤ ∑ i∈Ico 70 110,runFastSpatial i :=
  @append_fast_cost 70 106 4 1307855575 121773009 (by decide) prefix106 fast106

private theorem fast110 : 106074015 ≤ fastSpatialGroup 110 4 := by decide +kernel

private theorem prefix114 : 1535702599 ≤ ∑ i∈Ico 70 114,runFastSpatial i :=
  @append_fast_cost 70 110 4 1429628584 106074015 (by decide) prefix110 fast110

private theorem fast114 : 88734420 ≤ fastSpatialGroup 114 4 := by decide +kernel

private theorem prefix118 : 1624437019 ≤ ∑ i∈Ico 70 118,runFastSpatial i :=
  @append_fast_cost 70 114 4 1535702599 88734420 (by decide) prefix114 fast114

private theorem fast118 : 83982773 ≤ fastSpatialGroup 118 4 := by decide +kernel

private theorem prefix122 : 1708419792 ≤ ∑ i∈Ico 70 122,runFastSpatial i :=
  @append_fast_cost 70 118 4 1624437019 83982773 (by decide) prefix118 fast118

private theorem fast122 : 97567975 ≤ fastSpatialGroup 122 4 := by decide +kernel

private theorem prefix126 : 1805987767 ≤ ∑ i∈Ico 70 126,runFastSpatial i :=
  @append_fast_cost 70 122 4 1708419792 97567975 (by decide) prefix122 fast122

private theorem fast126 : 114212614 ≤ fastSpatialGroup 126 4 := by decide +kernel

private theorem prefix130 : 1920200381 ≤ ∑ i∈Ico 70 130,runFastSpatial i :=
  @append_fast_cost 70 126 4 1805987767 114212614 (by decide) prefix126 fast126

private theorem fast130 : 117098953 ≤ fastSpatialGroup 130 4 := by decide +kernel

private theorem prefix134 : 2037299334 ≤ ∑ i∈Ico 70 134,runFastSpatial i :=
  @append_fast_cost 70 130 4 1920200381 117098953 (by decide) prefix130 fast130

private theorem fast134 : 139391092 ≤ fastSpatialGroup 134 4 := by decide +kernel

private theorem prefix138 : 2176690426 ≤ ∑ i∈Ico 70 138,runFastSpatial i :=
  @append_fast_cost 70 134 4 2037299334 139391092 (by decide) prefix134 fast134

private theorem fast138 : 162305608 ≤ fastSpatialGroup 138 4 := by decide +kernel

private theorem prefix142 : 2338996034 ≤ ∑ i∈Ico 70 142,runFastSpatial i :=
  @append_fast_cost 70 138 4 2176690426 162305608 (by decide) prefix138 fast138

private theorem fast142 : 170101158 ≤ fastSpatialGroup 142 4 := by decide +kernel

private theorem prefix146 : 2509097192 ≤ ∑ i∈Ico 70 146,runFastSpatial i :=
  @append_fast_cost 70 142 4 2338996034 170101158 (by decide) prefix142 fast142

private theorem fast146 : 194184476 ≤ fastSpatialGroup 146 4 := by decide +kernel

private theorem prefix150 : 2703281668 ≤ ∑ i∈Ico 70 150,runFastSpatial i :=
  @append_fast_cost 70 146 4 2509097192 194184476 (by decide) prefix146 fast146

private theorem fast150 : 224083865 ≤ fastSpatialGroup 150 4 := by decide +kernel

private theorem prefix154 : 2927365533 ≤ ∑ i∈Ico 70 154,runFastSpatial i :=
  @append_fast_cost 70 150 4 2703281668 224083865 (by decide) prefix150 fast150

private theorem fast154 : 259102572 ≤ fastSpatialGroup 154 4 := by decide +kernel

private theorem prefix158 : 3186468105 ≤ ∑ i∈Ico 70 158,runFastSpatial i :=
  @append_fast_cost 70 154 4 2927365533 259102572 (by decide) prefix154 fast154

private theorem fast158 : 267585856 ≤ fastSpatialGroup 158 4 := by decide +kernel

private theorem prefix162 : 3454053961 ≤ ∑ i∈Ico 70 162,runFastSpatial i :=
  @append_fast_cost 70 158 4 3186468105 267585856 (by decide) prefix158 fast158

private theorem fast162 : 301476918 ≤ fastSpatialGroup 162 4 := by decide +kernel

private theorem prefix166 : 3755530879 ≤ ∑ i∈Ico 70 166,runFastSpatial i :=
  @append_fast_cost 70 162 4 3454053961 301476918 (by decide) prefix162 fast162

private theorem fast166 : 348168236 ≤ fastSpatialGroup 166 4 := by decide +kernel

private theorem prefix170 : 4103699115 ≤ ∑ i∈Ico 70 170,runFastSpatial i :=
  @append_fast_cost 70 166 4 3755530879 348168236 (by decide) prefix166 fast166

private theorem fast170 : 373092310 ≤ fastSpatialGroup 170 4 := by decide +kernel

private theorem prefix174 : 4476791425 ≤ ∑ i∈Ico 70 174,runFastSpatial i :=
  @append_fast_cost 70 170 4 4103699115 373092310 (by decide) prefix170 fast170

private theorem fast174 : 371117063 ≤ fastSpatialGroup 174 4 := by decide +kernel

private theorem prefix178 : 4847908488 ≤ ∑ i∈Ico 70 178,runFastSpatial i :=
  @append_fast_cost 70 174 4 4476791425 371117063 (by decide) prefix174 fast174

private theorem fast178 : 415621683 ≤ fastSpatialGroup 178 4 := by decide +kernel

private theorem prefix182 : 5263530171 ≤ ∑ i∈Ico 70 182,runFastSpatial i :=
  @append_fast_cost 70 178 4 4847908488 415621683 (by decide) prefix178 fast178

private theorem fast182 : 423653463 ≤ fastSpatialGroup 182 4 := by decide +kernel

private theorem prefix186 : 5687183634 ≤ ∑ i∈Ico 70 186,runFastSpatial i :=
  @append_fast_cost 70 182 4 5263530171 423653463 (by decide) prefix182 fast182

private theorem fast186 : 405174926 ≤ fastSpatialGroup 186 4 := by decide +kernel

private theorem prefix190 : 6092358560 ≤ ∑ i∈Ico 70 190,runFastSpatial i :=
  @append_fast_cost 70 186 4 5687183634 405174926 (by decide) prefix186 fast186

private theorem fast190 : 370665592 ≤ fastSpatialGroup 190 4 := by decide +kernel

private theorem prefix194 : 6463024152 ≤ ∑ i∈Ico 70 194,runFastSpatial i :=
  @append_fast_cost 70 190 4 6092358560 370665592 (by decide) prefix190 fast190

private theorem fast194 : 395547944 ≤ fastSpatialGroup 194 4 := by decide +kernel

private theorem prefix198 : 6858572096 ≤ ∑ i∈Ico 70 198,runFastSpatial i :=
  @append_fast_cost 70 194 4 6463024152 395547944 (by decide) prefix194 fast194

private theorem fast198 : 357202035 ≤ fastSpatialGroup 198 4 := by decide +kernel

private theorem prefix202 : 7215774131 ≤ ∑ i∈Ico 70 202,runFastSpatial i :=
  @append_fast_cost 70 198 4 6858572096 357202035 (by decide) prefix198 fast198

private theorem fast202 : 394571851 ≤ fastSpatialGroup 202 4 := by decide +kernel

private theorem prefix206 : 7610345982 ≤ ∑ i∈Ico 70 206,runFastSpatial i :=
  @append_fast_cost 70 202 4 7215774131 394571851 (by decide) prefix202 fast202

private theorem fast206 : 342058910 ≤ fastSpatialGroup 206 4 := by decide +kernel

private theorem prefix210 : 7952404892 ≤ ∑ i∈Ico 70 210,runFastSpatial i :=
  @append_fast_cost 70 206 4 7610345982 342058910 (by decide) prefix206 fast206

private theorem fast210 : 361799643 ≤ fastSpatialGroup 210 4 := by decide +kernel

private theorem prefix214 : 8314204535 ≤ ∑ i∈Ico 70 214,runFastSpatial i :=
  @append_fast_cost 70 210 4 7952404892 361799643 (by decide) prefix210 fast210

private theorem fast214 : 358844047 ≤ fastSpatialGroup 214 4 := by decide +kernel

private theorem prefix218 : 8673048582 ≤ ∑ i∈Ico 70 218,runFastSpatial i :=
  @append_fast_cost 70 214 4 8314204535 358844047 (by decide) prefix214 fast214

private theorem fast218 : 347879360 ≤ fastSpatialGroup 218 4 := by decide +kernel

private theorem prefix222 : 9020927942 ≤ ∑ i∈Ico 70 222,runFastSpatial i :=
  @append_fast_cost 70 218 4 8673048582 347879360 (by decide) prefix218 fast218

private theorem fast222 : 416365069 ≤ fastSpatialGroup 222 4 := by decide +kernel

private theorem prefix226 : 9437293011 ≤ ∑ i∈Ico 70 226,runFastSpatial i :=
  @append_fast_cost 70 222 4 9020927942 416365069 (by decide) prefix222 fast222

private theorem fast226 : 348778330 ≤ fastSpatialGroup 226 4 := by decide +kernel

private theorem prefix230 : 9786071341 ≤ ∑ i∈Ico 70 230,runFastSpatial i :=
  @append_fast_cost 70 226 4 9437293011 348778330 (by decide) prefix226 fast226

private theorem fast230 : 321613098 ≤ fastSpatialGroup 230 4 := by decide +kernel

private theorem prefix234 : 10107684439 ≤ ∑ i∈Ico 70 234,runFastSpatial i :=
  @append_fast_cost 70 230 4 9786071341 321613098 (by decide) prefix230 fast230

private theorem fast234 : 304333351 ≤ fastSpatialGroup 234 4 := by decide +kernel

private theorem prefix238 : 10412017790 ≤ ∑ i∈Ico 70 238,runFastSpatial i :=
  @append_fast_cost 70 234 4 10107684439 304333351 (by decide) prefix234 fast234

private theorem fast238 : 410411526 ≤ fastSpatialGroup 238 4 := by decide +kernel

private theorem prefix242 : 10822429316 ≤ ∑ i∈Ico 70 242,runFastSpatial i :=
  @append_fast_cost 70 238 4 10412017790 410411526 (by decide) prefix238 fast238

private theorem fast242 : 310825946 ≤ fastSpatialGroup 242 4 := by decide +kernel

private theorem prefix246 : 11133255262 ≤ ∑ i∈Ico 70 246,runFastSpatial i :=
  @append_fast_cost 70 242 4 10822429316 310825946 (by decide) prefix242 fast242

private theorem fast246 : 357353404 ≤ fastSpatialGroup 246 4 := by decide +kernel

private theorem prefix250 : 11490608666 ≤ ∑ i∈Ico 70 250,runFastSpatial i :=
  @append_fast_cost 70 246 4 11133255262 357353404 (by decide) prefix246 fast246

private theorem fast250 : 287995192 ≤ fastSpatialGroup 250 4 := by decide +kernel

private theorem prefix254 : 11778603858 ≤ ∑ i∈Ico 70 254,runFastSpatial i :=
  @append_fast_cost 70 250 4 11490608666 287995192 (by decide) prefix250 fast250

private theorem fast254 : 372774023 ≤ fastSpatialGroup 254 4 := by decide +kernel

private theorem prefix258 : 12151377881 ≤ ∑ i∈Ico 70 258,runFastSpatial i :=
  @append_fast_cost 70 254 4 11778603858 372774023 (by decide) prefix254 fast254

private theorem fast258 : 289149265 ≤ fastSpatialGroup 258 4 := by decide +kernel

private theorem prefix262 : 12440527146 ≤ ∑ i∈Ico 70 262,runFastSpatial i :=
  @append_fast_cost 70 258 4 12151377881 289149265 (by decide) prefix258 fast258

private theorem fast262 : 322712919 ≤ fastSpatialGroup 262 4 := by decide +kernel

private theorem prefix266 : 12763240065 ≤ ∑ i∈Ico 70 266,runFastSpatial i :=
  @append_fast_cost 70 262 4 12440527146 322712919 (by decide) prefix262 fast262

private theorem fast266 : 283320415 ≤ fastSpatialGroup 266 4 := by decide +kernel

private theorem prefix270 : 13046560480 ≤ ∑ i∈Ico 70 270,runFastSpatial i :=
  @append_fast_cost 70 266 4 12763240065 283320415 (by decide) prefix266 fast266

private theorem fast270 : 256771787 ≤ fastSpatialGroup 270 4 := by decide +kernel

private theorem prefix274 : 13303332267 ≤ ∑ i∈Ico 70 274,runFastSpatial i :=
  @append_fast_cost 70 270 4 13046560480 256771787 (by decide) prefix270 fast270

private theorem fast274 : 154760925 ≤ fastSpatialGroup 274 4 := by decide +kernel

private theorem prefix278 : 13458093192 ≤ ∑ i∈Ico 70 278,runFastSpatial i :=
  @append_fast_cost 70 274 4 13303332267 154760925 (by decide) prefix274 fast274

private theorem fast278 : 48728947 ≤ fastSpatialGroup 278 4 := by decide +kernel

private theorem prefix282 : 13506822139 ≤ ∑ i∈Ico 70 282,runFastSpatial i :=
  @append_fast_cost 70 278 4 13458093192 48728947 (by decide) prefix278 fast278

private theorem fast282 : 85214451 ≤ fastSpatialGroup 282 4 := by decide +kernel

private theorem prefix286 : 13592036590 ≤ ∑ i∈Ico 70 286,runFastSpatial i :=
  @append_fast_cost 70 282 4 13506822139 85214451 (by decide) prefix282 fast282

private theorem fast286 : 438372484 ≤ fastSpatialGroup 286 4 := by decide +kernel

private theorem prefix290 : 14030409074 ≤ ∑ i∈Ico 70 290,runFastSpatial i :=
  @append_fast_cost 70 286 4 13592036590 438372484 (by decide) prefix286 fast286

private theorem fast290 : 1114030949 ≤ fastSpatialGroup 290 4 := by decide +kernel

private theorem prefix294 : 15144440023 ≤ ∑ i∈Ico 70 294,runFastSpatial i :=
  @append_fast_cost 70 290 4 14030409074 1114030949 (by decide) prefix290 fast290

private theorem fast294 : 1297248672 ≤ fastSpatialGroup 294 4 := by decide +kernel

private theorem prefix298 : 16441688695 ≤ ∑ i∈Ico 70 298,runFastSpatial i :=
  @append_fast_cost 70 294 4 15144440023 1297248672 (by decide) prefix294 fast294

private theorem fast298 : 1292928553 ≤ fastSpatialGroup 298 4 := by decide +kernel

private theorem prefix302 : 17734617248 ≤ ∑ i∈Ico 70 302,runFastSpatial i :=
  @append_fast_cost 70 298 4 16441688695 1292928553 (by decide) prefix298 fast298

private theorem fast302 : 1295099635 ≤ fastSpatialGroup 302 4 := by decide +kernel

private theorem prefix306 : 19029716883 ≤ ∑ i∈Ico 70 306,runFastSpatial i :=
  @append_fast_cost 70 302 4 17734617248 1295099635 (by decide) prefix302 fast302

private theorem fast306 : 1678312401 ≤ fastSpatialGroup 306 4 := by decide +kernel

private theorem prefix310 : 20708029284 ≤ ∑ i∈Ico 70 310,runFastSpatial i :=
  @append_fast_cost 70 306 4 19029716883 1678312401 (by decide) prefix306 fast306

private theorem fast310 : 1808121449 ≤ fastSpatialGroup 310 4 := by decide +kernel

private theorem prefix314 : 22516150733 ≤ ∑ i∈Ico 70 314,runFastSpatial i :=
  @append_fast_cost 70 310 4 20708029284 1808121449 (by decide) prefix310 fast310

private theorem fast314 : 1811248006 ≤ fastSpatialGroup 314 4 := by decide +kernel

private theorem prefix318 : 24327398739 ≤ ∑ i∈Ico 70 318,runFastSpatial i :=
  @append_fast_cost 70 314 4 22516150733 1811248006 (by decide) prefix314 fast314

private theorem fast318 : 2376953970 ≤ fastSpatialGroup 318 4 := by decide +kernel

private theorem prefix322 : 26704352709 ≤ ∑ i∈Ico 70 322,runFastSpatial i :=
  @append_fast_cost 70 318 4 24327398739 2376953970 (by decide) prefix318 fast318

private theorem fast322 : 2582856162 ≤ fastSpatialGroup 322 4 := by decide +kernel

private theorem prefix326 : 29287208871 ≤ ∑ i∈Ico 70 326,runFastSpatial i :=
  @append_fast_cost 70 322 4 26704352709 2582856162 (by decide) prefix322 fast322

private theorem fast326 : 2900516584 ≤ fastSpatialGroup 326 4 := by decide +kernel

private theorem prefix330 : 32187725455 ≤ ∑ i∈Ico 70 330,runFastSpatial i :=
  @append_fast_cost 70 326 4 29287208871 2900516584 (by decide) prefix326 fast326

private theorem fast330 : 3563318867 ≤ fastSpatialGroup 330 4 := by decide +kernel

private theorem prefix334 : 35751044322 ≤ ∑ i∈Ico 70 334,runFastSpatial i :=
  @append_fast_cost 70 330 4 32187725455 3563318867 (by decide) prefix330 fast330

private theorem fast334 : 741033044 ≤ fastSpatialGroup 334 1 := by decide +kernel

private theorem prefix335 : 36492077366 ≤ ∑ i∈Ico 70 335,runFastSpatial i :=
  @append_fast_cost 70 334 1 35751044322 741033044 (by decide) prefix334 fast334

theorem runFastSpatial_total : 36490000000 ≤ ∑ i∈Ico 70 335,runFastSpatial i :=
  (by decide : 36490000000 ≤ 36492077366).trans prefix335

#print axioms runFastSpatial_total

end OppermannP2.D9Terminal.H722
