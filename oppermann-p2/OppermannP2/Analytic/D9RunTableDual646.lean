import OppermannP2.Analytic.D9RunDualReceipts
import OppermannP2.Analytic.D9RunTableFast646

namespace OppermannP2.D9Terminal.H646

open Finset BrunBudget D9CoarseProfile

set_option maxRecDepth 50000
set_option maxHeartbeats 0
set_option Elab.async false

def runFastSpatial (i : ℕ) : ℕ :=
  RunReceipt.fastSpatialWord Registry646.packedPrice anchor i (runReceipts i)

private def fastSpatialGroup (start count : ℕ) : ℕ :=
  ((List.range' start count).map runFastSpatial).sum

private theorem append_fast_cost {start mid count x y : ℕ} (left : start ≤ mid)
    (lower : x ≤ ∑ i∈Ico start mid,runFastSpatial i) (added : y ≤ fastSpatialGroup mid count) :
    x+y ≤ ∑ i∈Ico start (mid+count),runFastSpatial i := by
  rw [←sum_Ico_consecutive runFastSpatial left (Nat.le_add_right _ _)]
  apply Nat.add_le_add lower
  rw [←List.toFinset_range'_1,List.sum_toFinset _ List.nodup_range',←fastSpatialGroup]
  exact added


private theorem fast70 : 218833172 ≤ fastSpatialGroup 70 4 := by decide +kernel

private theorem prefix74 : 218833172 ≤ ∑ i∈Ico 70 74,runFastSpatial i :=
  @append_fast_cost 70 70 4 0 218833172 (by decide) (by simp only [Ico_self,sum_empty,le_refl]) fast70

private theorem fast74 : 240466910 ≤ fastSpatialGroup 74 4 := by decide +kernel

private theorem prefix78 : 459300082 ≤ ∑ i∈Ico 70 78,runFastSpatial i :=
  @append_fast_cost 70 74 4 218833172 240466910 (by decide) prefix74 fast74

private theorem fast78 : 237175998 ≤ fastSpatialGroup 78 4 := by decide +kernel

private theorem prefix82 : 696476080 ≤ ∑ i∈Ico 70 82,runFastSpatial i :=
  @append_fast_cost 70 78 4 459300082 237175998 (by decide) prefix78 fast78

private theorem fast82 : 234145243 ≤ fastSpatialGroup 82 4 := by decide +kernel

private theorem prefix86 : 930621323 ≤ ∑ i∈Ico 70 86,runFastSpatial i :=
  @append_fast_cost 70 82 4 696476080 234145243 (by decide) prefix82 fast82

private theorem fast86 : 231360311 ≤ fastSpatialGroup 86 4 := by decide +kernel

private theorem prefix90 : 1161981634 ≤ ∑ i∈Ico 70 90,runFastSpatial i :=
  @append_fast_cost 70 86 4 930621323 231360311 (by decide) prefix86 fast86

private theorem fast90 : 230131244 ≤ fastSpatialGroup 90 4 := by decide +kernel

private theorem prefix94 : 1392112878 ≤ ∑ i∈Ico 70 94,runFastSpatial i :=
  @append_fast_cost 70 90 4 1161981634 230131244 (by decide) prefix90 fast90

private theorem fast94 : 204101850 ≤ fastSpatialGroup 94 4 := by decide +kernel

private theorem prefix98 : 1596214728 ≤ ∑ i∈Ico 70 98,runFastSpatial i :=
  @append_fast_cost 70 94 4 1392112878 204101850 (by decide) prefix94 fast94

private theorem fast98 : 130583797 ≤ fastSpatialGroup 98 4 := by decide +kernel

private theorem prefix102 : 1726798525 ≤ ∑ i∈Ico 70 102,runFastSpatial i :=
  @append_fast_cost 70 98 4 1596214728 130583797 (by decide) prefix98 fast98

private theorem fast102 : 134361179 ≤ fastSpatialGroup 102 4 := by decide +kernel

private theorem prefix106 : 1861159704 ≤ ∑ i∈Ico 70 106,runFastSpatial i :=
  @append_fast_cost 70 102 4 1726798525 134361179 (by decide) prefix102 fast102

private theorem fast106 : 154127446 ≤ fastSpatialGroup 106 4 := by decide +kernel

private theorem prefix110 : 2015287150 ≤ ∑ i∈Ico 70 110,runFastSpatial i :=
  @append_fast_cost 70 106 4 1861159704 154127446 (by decide) prefix106 fast106

private theorem fast110 : 179915819 ≤ fastSpatialGroup 110 4 := by decide +kernel

private theorem prefix114 : 2195202969 ≤ ∑ i∈Ico 70 114,runFastSpatial i :=
  @append_fast_cost 70 110 4 2015287150 179915819 (by decide) prefix110 fast110

private theorem fast114 : 187438294 ≤ fastSpatialGroup 114 4 := by decide +kernel

private theorem prefix118 : 2382641263 ≤ ∑ i∈Ico 70 118,runFastSpatial i :=
  @append_fast_cost 70 114 4 2195202969 187438294 (by decide) prefix114 fast114

private theorem fast118 : 220107560 ≤ fastSpatialGroup 118 4 := by decide +kernel

private theorem prefix122 : 2602748823 ≤ ∑ i∈Ico 70 122,runFastSpatial i :=
  @append_fast_cost 70 118 4 2382641263 220107560 (by decide) prefix118 fast118

private theorem fast122 : 217078082 ≤ fastSpatialGroup 122 4 := by decide +kernel

private theorem prefix126 : 2819826905 ≤ ∑ i∈Ico 70 126,runFastSpatial i :=
  @append_fast_cost 70 122 4 2602748823 217078082 (by decide) prefix122 fast122

private theorem fast126 : 221521597 ≤ fastSpatialGroup 126 4 := by decide +kernel

private theorem prefix130 : 3041348502 ≤ ∑ i∈Ico 70 130,runFastSpatial i :=
  @append_fast_cost 70 126 4 2819826905 221521597 (by decide) prefix126 fast126

private theorem fast130 : 263651370 ≤ fastSpatialGroup 130 4 := by decide +kernel

private theorem prefix134 : 3304999872 ≤ ∑ i∈Ico 70 134,runFastSpatial i :=
  @append_fast_cost 70 130 4 3041348502 263651370 (by decide) prefix130 fast130

private theorem fast134 : 260850331 ≤ fastSpatialGroup 134 4 := by decide +kernel

private theorem prefix138 : 3565850203 ≤ ∑ i∈Ico 70 138,runFastSpatial i :=
  @append_fast_cost 70 134 4 3304999872 260850331 (by decide) prefix134 fast134

private theorem fast138 : 299019143 ≤ fastSpatialGroup 138 4 := by decide +kernel

private theorem prefix142 : 3864869346 ≤ ∑ i∈Ico 70 142,runFastSpatial i :=
  @append_fast_cost 70 138 4 3565850203 299019143 (by decide) prefix138 fast138

private theorem fast142 : 297253322 ≤ fastSpatialGroup 142 4 := by decide +kernel

private theorem prefix146 : 4162122668 ≤ ∑ i∈Ico 70 146,runFastSpatial i :=
  @append_fast_cost 70 142 4 3864869346 297253322 (by decide) prefix142 fast142

private theorem fast146 : 285270698 ≤ fastSpatialGroup 146 4 := by decide +kernel

private theorem prefix150 : 4447393366 ≤ ∑ i∈Ico 70 150,runFastSpatial i :=
  @append_fast_cost 70 146 4 4162122668 285270698 (by decide) prefix146 fast146

private theorem fast150 : 281360755 ≤ fastSpatialGroup 150 4 := by decide +kernel

private theorem prefix154 : 4728754121 ≤ ∑ i∈Ico 70 154,runFastSpatial i :=
  @append_fast_cost 70 150 4 4447393366 281360755 (by decide) prefix150 fast150

private theorem fast154 : 282508800 ≤ fastSpatialGroup 154 4 := by decide +kernel

private theorem prefix158 : 5011262921 ≤ ∑ i∈Ico 70 158,runFastSpatial i :=
  @append_fast_cost 70 154 4 4728754121 282508800 (by decide) prefix154 fast154

private theorem fast158 : 275243732 ≤ fastSpatialGroup 158 4 := by decide +kernel

private theorem prefix162 : 5286506653 ≤ ∑ i∈Ico 70 162,runFastSpatial i :=
  @append_fast_cost 70 158 4 5011262921 275243732 (by decide) prefix158 fast158

private theorem fast162 : 282114006 ≤ fastSpatialGroup 162 4 := by decide +kernel

private theorem prefix166 : 5568620659 ≤ ∑ i∈Ico 70 166,runFastSpatial i :=
  @append_fast_cost 70 162 4 5286506653 282114006 (by decide) prefix162 fast162

private theorem fast166 : 297003205 ≤ fastSpatialGroup 166 4 := by decide +kernel

private theorem prefix170 : 5865623864 ≤ ∑ i∈Ico 70 170,runFastSpatial i :=
  @append_fast_cost 70 166 4 5568620659 297003205 (by decide) prefix166 fast166

private theorem fast170 : 329618103 ≤ fastSpatialGroup 170 4 := by decide +kernel

private theorem prefix174 : 6195241967 ≤ ∑ i∈Ico 70 174,runFastSpatial i :=
  @append_fast_cost 70 170 4 5865623864 329618103 (by decide) prefix170 fast170

private theorem fast174 : 265987742 ≤ fastSpatialGroup 174 4 := by decide +kernel

private theorem prefix178 : 6461229709 ≤ ∑ i∈Ico 70 178,runFastSpatial i :=
  @append_fast_cost 70 174 4 6195241967 265987742 (by decide) prefix174 fast174

private theorem fast178 : 312825244 ≤ fastSpatialGroup 178 4 := by decide +kernel

private theorem prefix182 : 6774054953 ≤ ∑ i∈Ico 70 182,runFastSpatial i :=
  @append_fast_cost 70 178 4 6461229709 312825244 (by decide) prefix178 fast178

private theorem fast182 : 259429394 ≤ fastSpatialGroup 182 4 := by decide +kernel

private theorem prefix186 : 7033484347 ≤ ∑ i∈Ico 70 186,runFastSpatial i :=
  @append_fast_cost 70 182 4 6774054953 259429394 (by decide) prefix182 fast182

private theorem fast186 : 289352790 ≤ fastSpatialGroup 186 4 := by decide +kernel

private theorem prefix190 : 7322837137 ≤ ∑ i∈Ico 70 190,runFastSpatial i :=
  @append_fast_cost 70 186 4 7033484347 289352790 (by decide) prefix186 fast186

private theorem fast190 : 235143720 ≤ fastSpatialGroup 190 4 := by decide +kernel

private theorem prefix194 : 7557980857 ≤ ∑ i∈Ico 70 194,runFastSpatial i :=
  @append_fast_cost 70 190 4 7322837137 235143720 (by decide) prefix190 fast190

private theorem fast194 : 270433246 ≤ fastSpatialGroup 194 4 := by decide +kernel

private theorem prefix198 : 7828414103 ≤ ∑ i∈Ico 70 198,runFastSpatial i :=
  @append_fast_cost 70 194 4 7557980857 270433246 (by decide) prefix194 fast194

private theorem fast198 : 231559740 ≤ fastSpatialGroup 198 4 := by decide +kernel

private theorem prefix202 : 8059973843 ≤ ∑ i∈Ico 70 202,runFastSpatial i :=
  @append_fast_cost 70 198 4 7828414103 231559740 (by decide) prefix198 fast198

private theorem fast202 : 276248012 ≤ fastSpatialGroup 202 4 := by decide +kernel

private theorem prefix206 : 8336221855 ≤ ∑ i∈Ico 70 206,runFastSpatial i :=
  @append_fast_cost 70 202 4 8059973843 276248012 (by decide) prefix202 fast202

private theorem fast206 : 251662856 ≤ fastSpatialGroup 206 4 := by decide +kernel

private theorem prefix210 : 8587884711 ≤ ∑ i∈Ico 70 210,runFastSpatial i :=
  @append_fast_cost 70 206 4 8336221855 251662856 (by decide) prefix206 fast206

private theorem fast210 : 276317747 ≤ fastSpatialGroup 210 4 := by decide +kernel

private theorem prefix214 : 8864202458 ≤ ∑ i∈Ico 70 214,runFastSpatial i :=
  @append_fast_cost 70 210 4 8587884711 276317747 (by decide) prefix210 fast210

private theorem fast214 : 237939632 ≤ fastSpatialGroup 214 4 := by decide +kernel

private theorem prefix218 : 9102142090 ≤ ∑ i∈Ico 70 218,runFastSpatial i :=
  @append_fast_cost 70 214 4 8864202458 237939632 (by decide) prefix214 fast214

private theorem fast218 : 250059733 ≤ fastSpatialGroup 218 4 := by decide +kernel

private theorem prefix222 : 9352201823 ≤ ∑ i∈Ico 70 222,runFastSpatial i :=
  @append_fast_cost 70 218 4 9102142090 250059733 (by decide) prefix218 fast218

private theorem fast222 : 246255783 ≤ fastSpatialGroup 222 4 := by decide +kernel

private theorem prefix226 : 9598457606 ≤ ∑ i∈Ico 70 226,runFastSpatial i :=
  @append_fast_cost 70 222 4 9352201823 246255783 (by decide) prefix222 fast222

private theorem fast226 : 236286032 ≤ fastSpatialGroup 226 4 := by decide +kernel

private theorem prefix230 : 9834743638 ≤ ∑ i∈Ico 70 230,runFastSpatial i :=
  @append_fast_cost 70 226 4 9598457606 236286032 (by decide) prefix226 fast226

private theorem fast230 : 280522266 ≤ fastSpatialGroup 230 4 := by decide +kernel

private theorem prefix234 : 10115265904 ≤ ∑ i∈Ico 70 234,runFastSpatial i :=
  @append_fast_cost 70 230 4 9834743638 280522266 (by decide) prefix230 fast230

private theorem fast234 : 216327108 ≤ fastSpatialGroup 234 4 := by decide +kernel

private theorem prefix238 : 10331593012 ≤ ∑ i∈Ico 70 238,runFastSpatial i :=
  @append_fast_cost 70 234 4 10115265904 216327108 (by decide) prefix234 fast234

private theorem fast238 : 191203296 ≤ fastSpatialGroup 238 4 := by decide +kernel

private theorem prefix242 : 10522796308 ≤ ∑ i∈Ico 70 242,runFastSpatial i :=
  @append_fast_cost 70 238 4 10331593012 191203296 (by decide) prefix238 fast238

private theorem fast242 : 147307967 ≤ fastSpatialGroup 242 4 := by decide +kernel

private theorem prefix246 : 10670104275 ≤ ∑ i∈Ico 70 246,runFastSpatial i :=
  @append_fast_cost 70 242 4 10522796308 147307967 (by decide) prefix242 fast242

private theorem fast246 : 49286840 ≤ fastSpatialGroup 246 4 := by decide +kernel

private theorem prefix250 : 10719391115 ≤ ∑ i∈Ico 70 250,runFastSpatial i :=
  @append_fast_cost 70 246 4 10670104275 49286840 (by decide) prefix246 fast246

private theorem fast250 : 66459287 ≤ fastSpatialGroup 250 4 := by decide +kernel

private theorem prefix254 : 10785850402 ≤ ∑ i∈Ico 70 254,runFastSpatial i :=
  @append_fast_cost 70 250 4 10719391115 66459287 (by decide) prefix250 fast250

private theorem fast254 : 343672602 ≤ fastSpatialGroup 254 4 := by decide +kernel

private theorem prefix258 : 11129523004 ≤ ∑ i∈Ico 70 258,runFastSpatial i :=
  @append_fast_cost 70 254 4 10785850402 343672602 (by decide) prefix254 fast254

private theorem fast258 : 763218783 ≤ fastSpatialGroup 258 4 := by decide +kernel

private theorem prefix262 : 11892741787 ≤ ∑ i∈Ico 70 262,runFastSpatial i :=
  @append_fast_cost 70 258 4 11129523004 763218783 (by decide) prefix258 fast258

private theorem fast262 : 911665668 ≤ fastSpatialGroup 262 4 := by decide +kernel

private theorem prefix266 : 12804407455 ≤ ∑ i∈Ico 70 266,runFastSpatial i :=
  @append_fast_cost 70 262 4 11892741787 911665668 (by decide) prefix262 fast262

private theorem fast266 : 1058704885 ≤ fastSpatialGroup 266 4 := by decide +kernel

private theorem prefix270 : 13863112340 ≤ ∑ i∈Ico 70 270,runFastSpatial i :=
  @append_fast_cost 70 266 4 12804407455 1058704885 (by decide) prefix266 fast266

private theorem fast270 : 1051041823 ≤ fastSpatialGroup 270 4 := by decide +kernel

private theorem prefix274 : 14914154163 ≤ ∑ i∈Ico 70 274,runFastSpatial i :=
  @append_fast_cost 70 270 4 13863112340 1051041823 (by decide) prefix270 fast270

private theorem fast274 : 1052444938 ≤ fastSpatialGroup 274 4 := by decide +kernel

private theorem prefix278 : 15966599101 ≤ ∑ i∈Ico 70 278,runFastSpatial i :=
  @append_fast_cost 70 274 4 14914154163 1052444938 (by decide) prefix274 fast274

private theorem fast278 : 1464021239 ≤ fastSpatialGroup 278 4 := by decide +kernel

private theorem prefix282 : 17430620340 ≤ ∑ i∈Ico 70 282,runFastSpatial i :=
  @append_fast_cost 70 278 4 15966599101 1464021239 (by decide) prefix278 fast278

private theorem fast282 : 1481175288 ≤ fastSpatialGroup 282 4 := by decide +kernel

private theorem prefix286 : 18911795628 ≤ ∑ i∈Ico 70 286,runFastSpatial i :=
  @append_fast_cost 70 282 4 17430620340 1481175288 (by decide) prefix282 fast282

private theorem fast286 : 1786358256 ≤ fastSpatialGroup 286 4 := by decide +kernel

private theorem prefix290 : 20698153884 ≤ ∑ i∈Ico 70 290,runFastSpatial i :=
  @append_fast_cost 70 286 4 18911795628 1786358256 (by decide) prefix286 fast286

private theorem fast290 : 2033967676 ≤ fastSpatialGroup 290 4 := by decide +kernel

private theorem prefix294 : 22732121560 ≤ ∑ i∈Ico 70 294,runFastSpatial i :=
  @append_fast_cost 70 290 4 20698153884 2033967676 (by decide) prefix290 fast290

theorem runFastSpatial_total : 22730000000 ≤ ∑ i∈Ico 70 294,runFastSpatial i :=
  (by decide : 22730000000 ≤ 22732121560).trans prefix294

#print axioms runFastSpatial_total

end OppermannP2.D9Terminal.H646
