import OppermannP2.Analytic.D9RunDualReceipts
import OppermannP2.Analytic.D9RunTableFast676

namespace OppermannP2.D9Terminal.H676

open Finset BrunBudget D9CoarseProfile

set_option maxRecDepth 50000
set_option maxHeartbeats 0
set_option Elab.async false

def runFastSpatial (i : ℕ) : ℕ :=
  RunReceipt.fastSpatialWord Registry676.packedPrice anchor i (runReceipts i)

private def fastSpatialGroup (start count : ℕ) : ℕ :=
  ((List.range' start count).map runFastSpatial).sum

private theorem append_fast_cost {start mid count x y : ℕ} (left : start ≤ mid)
    (lower : x ≤ ∑ i∈Ico start mid,runFastSpatial i) (added : y ≤ fastSpatialGroup mid count) :
    x+y ≤ ∑ i∈Ico start (mid+count),runFastSpatial i := by
  rw [←sum_Ico_consecutive runFastSpatial left (Nat.le_add_right _ _)]
  apply Nat.add_le_add lower
  rw [←List.toFinset_range'_1,List.sum_toFinset _ List.nodup_range',←fastSpatialGroup]
  exact added


private theorem fast70 : 238712038 ≤ fastSpatialGroup 70 4 := by decide +kernel

private theorem prefix74 : 238712038 ≤ ∑ i∈Ico 70 74,runFastSpatial i :=
  @append_fast_cost 70 70 4 0 238712038 (by decide) (by simp only [Ico_self,sum_empty,le_refl]) fast70

private theorem fast74 : 275530856 ≤ fastSpatialGroup 74 4 := by decide +kernel

private theorem prefix78 : 514242894 ≤ ∑ i∈Ico 70 78,runFastSpatial i :=
  @append_fast_cost 70 74 4 238712038 275530856 (by decide) prefix74 fast74

private theorem fast78 : 272248332 ≤ fastSpatialGroup 78 4 := by decide +kernel

private theorem prefix82 : 786491226 ≤ ∑ i∈Ico 70 82,runFastSpatial i :=
  @append_fast_cost 70 78 4 514242894 272248332 (by decide) prefix78 fast78

private theorem fast82 : 269245308 ≤ fastSpatialGroup 82 4 := by decide +kernel

private theorem prefix86 : 1055736534 ≤ ∑ i∈Ico 70 86,runFastSpatial i :=
  @append_fast_cost 70 82 4 786491226 269245308 (by decide) prefix82 fast82

private theorem fast86 : 266483124 ≤ fastSpatialGroup 86 4 := by decide +kernel

private theorem prefix90 : 1322219658 ≤ ∑ i∈Ico 70 90,runFastSpatial i :=
  @append_fast_cost 70 86 4 1055736534 266483124 (by decide) prefix86 fast86

private theorem fast90 : 263935146 ≤ fastSpatialGroup 90 4 := by decide +kernel

private theorem prefix94 : 1586154804 ≤ ∑ i∈Ico 70 94,runFastSpatial i :=
  @append_fast_cost 70 90 4 1322219658 263935146 (by decide) prefix90 fast90

private theorem fast94 : 262208201 ≤ fastSpatialGroup 94 4 := by decide +kernel

private theorem prefix98 : 1848363005 ≤ ∑ i∈Ico 70 98,runFastSpatial i :=
  @append_fast_cost 70 94 4 1586154804 262208201 (by decide) prefix94 fast94

private theorem fast98 : 190766747 ≤ fastSpatialGroup 98 4 := by decide +kernel

private theorem prefix102 : 2039129752 ≤ ∑ i∈Ico 70 102,runFastSpatial i :=
  @append_fast_cost 70 98 4 1848363005 190766747 (by decide) prefix98 fast98

private theorem fast102 : 144738794 ≤ fastSpatialGroup 102 4 := by decide +kernel

private theorem prefix106 : 2183868546 ≤ ∑ i∈Ico 70 106,runFastSpatial i :=
  @append_fast_cost 70 102 4 2039129752 144738794 (by decide) prefix102 fast102

private theorem fast106 : 116248515 ≤ fastSpatialGroup 106 4 := by decide +kernel

private theorem prefix110 : 2300117061 ≤ ∑ i∈Ico 70 110,runFastSpatial i :=
  @append_fast_cost 70 106 4 2183868546 116248515 (by decide) prefix106 fast106

private theorem fast110 : 127575719 ≤ fastSpatialGroup 110 4 := by decide +kernel

private theorem prefix114 : 2427692780 ≤ ∑ i∈Ico 70 114,runFastSpatial i :=
  @append_fast_cost 70 110 4 2300117061 127575719 (by decide) prefix110 fast110

private theorem fast114 : 145345104 ≤ fastSpatialGroup 114 4 := by decide +kernel

private theorem prefix118 : 2573037884 ≤ ∑ i∈Ico 70 118,runFastSpatial i :=
  @append_fast_cost 70 114 4 2427692780 145345104 (by decide) prefix114 fast114

private theorem fast118 : 157493372 ≤ fastSpatialGroup 118 4 := by decide +kernel

private theorem prefix122 : 2730531256 ≤ ∑ i∈Ico 70 122,runFastSpatial i :=
  @append_fast_cost 70 118 4 2573037884 157493372 (by decide) prefix118 fast118

private theorem fast122 : 200613959 ≤ fastSpatialGroup 122 4 := by decide +kernel

private theorem prefix126 : 2931145215 ≤ ∑ i∈Ico 70 126,runFastSpatial i :=
  @append_fast_cost 70 122 4 2730531256 200613959 (by decide) prefix122 fast122

private theorem fast126 : 209348588 ≤ fastSpatialGroup 126 4 := by decide +kernel

private theorem prefix130 : 3140493803 ≤ ∑ i∈Ico 70 130,runFastSpatial i :=
  @append_fast_cost 70 126 4 2931145215 209348588 (by decide) prefix126 fast126

private theorem fast130 : 208570751 ≤ fastSpatialGroup 130 4 := by decide +kernel

private theorem prefix134 : 3349064554 ≤ ∑ i∈Ico 70 134,runFastSpatial i :=
  @append_fast_cost 70 130 4 3140493803 208570751 (by decide) prefix130 fast130

private theorem fast134 : 242530593 ≤ fastSpatialGroup 134 4 := by decide +kernel

private theorem prefix138 : 3591595147 ≤ ∑ i∈Ico 70 138,runFastSpatial i :=
  @append_fast_cost 70 134 4 3349064554 242530593 (by decide) prefix134 fast134

private theorem fast138 : 278720230 ≤ fastSpatialGroup 138 4 := by decide +kernel

private theorem prefix142 : 3870315377 ≤ ∑ i∈Ico 70 142,runFastSpatial i :=
  @append_fast_cost 70 138 4 3591595147 278720230 (by decide) prefix138 fast138

private theorem fast142 : 288890369 ≤ fastSpatialGroup 142 4 := by decide +kernel

private theorem prefix146 : 4159205746 ≤ ∑ i∈Ico 70 146,runFastSpatial i :=
  @append_fast_cost 70 142 4 3870315377 288890369 (by decide) prefix142 fast142

private theorem fast146 : 329196669 ≤ fastSpatialGroup 146 4 := by decide +kernel

private theorem prefix150 : 4488402415 ≤ ∑ i∈Ico 70 150,runFastSpatial i :=
  @append_fast_cost 70 146 4 4159205746 329196669 (by decide) prefix146 fast146

private theorem fast150 : 374890029 ≤ fastSpatialGroup 150 4 := by decide +kernel

private theorem prefix154 : 4863292444 ≤ ∑ i∈Ico 70 154,runFastSpatial i :=
  @append_fast_cost 70 150 4 4488402415 374890029 (by decide) prefix150 fast150

private theorem fast154 : 384899701 ≤ fastSpatialGroup 154 4 := by decide +kernel

private theorem prefix158 : 5248192145 ≤ ∑ i∈Ico 70 158,runFastSpatial i :=
  @append_fast_cost 70 154 4 4863292444 384899701 (by decide) prefix154 fast154

private theorem fast158 : 379680135 ≤ fastSpatialGroup 158 4 := by decide +kernel

private theorem prefix162 : 5627872280 ≤ ∑ i∈Ico 70 162,runFastSpatial i :=
  @append_fast_cost 70 158 4 5248192145 379680135 (by decide) prefix158 fast158

private theorem fast162 : 364674637 ≤ fastSpatialGroup 162 4 := by decide +kernel

private theorem prefix166 : 5992546917 ≤ ∑ i∈Ico 70 166,runFastSpatial i :=
  @append_fast_cost 70 162 4 5627872280 364674637 (by decide) prefix162 fast162

private theorem fast166 : 363446219 ≤ fastSpatialGroup 166 4 := by decide +kernel

private theorem prefix170 : 6355993136 ≤ ∑ i∈Ico 70 170,runFastSpatial i :=
  @append_fast_cost 70 166 4 5992546917 363446219 (by decide) prefix166 fast166

private theorem fast170 : 364074179 ≤ fastSpatialGroup 170 4 := by decide +kernel

private theorem prefix174 : 6720067315 ≤ ∑ i∈Ico 70 174,runFastSpatial i :=
  @append_fast_cost 70 170 4 6355993136 364074179 (by decide) prefix170 fast170

private theorem fast174 : 351746791 ≤ fastSpatialGroup 174 4 := by decide +kernel

private theorem prefix178 : 7071814106 ≤ ∑ i∈Ico 70 178,runFastSpatial i :=
  @append_fast_cost 70 174 4 6720067315 351746791 (by decide) prefix174 fast174

private theorem fast178 : 318628567 ≤ fastSpatialGroup 178 4 := by decide +kernel

private theorem prefix182 : 7390442673 ≤ ∑ i∈Ico 70 182,runFastSpatial i :=
  @append_fast_cost 70 178 4 7071814106 318628567 (by decide) prefix178 fast178

private theorem fast182 : 340642224 ≤ fastSpatialGroup 182 4 := by decide +kernel

private theorem prefix186 : 7731084897 ≤ ∑ i∈Ico 70 186,runFastSpatial i :=
  @append_fast_cost 70 182 4 7390442673 340642224 (by decide) prefix182 fast182

private theorem fast186 : 392353025 ≤ fastSpatialGroup 186 4 := by decide +kernel

private theorem prefix190 : 8123437922 ≤ ∑ i∈Ico 70 190,runFastSpatial i :=
  @append_fast_cost 70 186 4 7731084897 392353025 (by decide) prefix186 fast186

private theorem fast190 : 337413677 ≤ fastSpatialGroup 190 4 := by decide +kernel

private theorem prefix194 : 8460851599 ≤ ∑ i∈Ico 70 194,runFastSpatial i :=
  @append_fast_cost 70 190 4 8123437922 337413677 (by decide) prefix190 fast190

private theorem fast194 : 343601276 ≤ fastSpatialGroup 194 4 := by decide +kernel

private theorem prefix198 : 8804452875 ≤ ∑ i∈Ico 70 198,runFastSpatial i :=
  @append_fast_cost 70 194 4 8460851599 343601276 (by decide) prefix194 fast194

private theorem fast198 : 323617310 ≤ fastSpatialGroup 198 4 := by decide +kernel

private theorem prefix202 : 9128070185 ≤ ∑ i∈Ico 70 202,runFastSpatial i :=
  @append_fast_cost 70 198 4 8804452875 323617310 (by decide) prefix198 fast198

private theorem fast202 : 361060392 ≤ fastSpatialGroup 202 4 := by decide +kernel

private theorem prefix206 : 9489130577 ≤ ∑ i∈Ico 70 206,runFastSpatial i :=
  @append_fast_cost 70 202 4 9128070185 361060392 (by decide) prefix202 fast202

private theorem fast206 : 281298369 ≤ fastSpatialGroup 206 4 := by decide +kernel

private theorem prefix210 : 9770428946 ≤ ∑ i∈Ico 70 210,runFastSpatial i :=
  @append_fast_cost 70 206 4 9489130577 281298369 (by decide) prefix206 fast206

private theorem fast210 : 369528333 ≤ fastSpatialGroup 210 4 := by decide +kernel

private theorem prefix214 : 10139957279 ≤ ∑ i∈Ico 70 214,runFastSpatial i :=
  @append_fast_cost 70 210 4 9770428946 369528333 (by decide) prefix210 fast210

private theorem fast214 : 324894678 ≤ fastSpatialGroup 214 4 := by decide +kernel

private theorem prefix218 : 10464851957 ≤ ∑ i∈Ico 70 218,runFastSpatial i :=
  @append_fast_cost 70 214 4 10139957279 324894678 (by decide) prefix214 fast214

private theorem fast218 : 312509800 ≤ fastSpatialGroup 218 4 := by decide +kernel

private theorem prefix222 : 10777361757 ≤ ∑ i∈Ico 70 222,runFastSpatial i :=
  @append_fast_cost 70 218 4 10464851957 312509800 (by decide) prefix218 fast218

private theorem fast222 : 297166041 ≤ fastSpatialGroup 222 4 := by decide +kernel

private theorem prefix226 : 11074527798 ≤ ∑ i∈Ico 70 226,runFastSpatial i :=
  @append_fast_cost 70 222 4 10777361757 297166041 (by decide) prefix222 fast222

private theorem fast226 : 312779709 ≤ fastSpatialGroup 226 4 := by decide +kernel

private theorem prefix230 : 11387307507 ≤ ∑ i∈Ico 70 230,runFastSpatial i :=
  @append_fast_cost 70 226 4 11074527798 312779709 (by decide) prefix226 fast226

private theorem fast230 : 323133697 ≤ fastSpatialGroup 230 4 := by decide +kernel

private theorem prefix234 : 11710441204 ≤ ∑ i∈Ico 70 234,runFastSpatial i :=
  @append_fast_cost 70 230 4 11387307507 323133697 (by decide) prefix230 fast230

private theorem fast234 : 267204295 ≤ fastSpatialGroup 234 4 := by decide +kernel

private theorem prefix238 : 11977645499 ≤ ∑ i∈Ico 70 238,runFastSpatial i :=
  @append_fast_cost 70 234 4 11710441204 267204295 (by decide) prefix234 fast234

private theorem fast238 : 354185090 ≤ fastSpatialGroup 238 4 := by decide +kernel

private theorem prefix242 : 12331830589 ≤ ∑ i∈Ico 70 242,runFastSpatial i :=
  @append_fast_cost 70 238 4 11977645499 354185090 (by decide) prefix238 fast238

private theorem fast242 : 272461749 ≤ fastSpatialGroup 242 4 := by decide +kernel

private theorem prefix246 : 12604292338 ≤ ∑ i∈Ico 70 246,runFastSpatial i :=
  @append_fast_cost 70 242 4 12331830589 272461749 (by decide) prefix242 fast242

private theorem fast246 : 288766974 ≤ fastSpatialGroup 246 4 := by decide +kernel

private theorem prefix250 : 12893059312 ≤ ∑ i∈Ico 70 250,runFastSpatial i :=
  @append_fast_cost 70 246 4 12604292338 288766974 (by decide) prefix246 fast246

private theorem fast250 : 220709106 ≤ fastSpatialGroup 250 4 := by decide +kernel

private theorem prefix254 : 13113768418 ≤ ∑ i∈Ico 70 254,runFastSpatial i :=
  @append_fast_cost 70 250 4 12893059312 220709106 (by decide) prefix250 fast250

private theorem fast254 : 206202695 ≤ fastSpatialGroup 254 4 := by decide +kernel

private theorem prefix258 : 13319971113 ≤ ∑ i∈Ico 70 258,runFastSpatial i :=
  @append_fast_cost 70 254 4 13113768418 206202695 (by decide) prefix254 fast254

private theorem fast258 : 90325894 ≤ fastSpatialGroup 258 4 := by decide +kernel

private theorem prefix262 : 13410297007 ≤ ∑ i∈Ico 70 262,runFastSpatial i :=
  @append_fast_cost 70 258 4 13319971113 90325894 (by decide) prefix258 fast258

private theorem fast262 : 65204064 ≤ fastSpatialGroup 262 4 := by decide +kernel

private theorem prefix266 : 13475501071 ≤ ∑ i∈Ico 70 266,runFastSpatial i :=
  @append_fast_cost 70 262 4 13410297007 65204064 (by decide) prefix262 fast262

private theorem fast266 : 327319884 ≤ fastSpatialGroup 266 4 := by decide +kernel

private theorem prefix270 : 13802820955 ≤ ∑ i∈Ico 70 270,runFastSpatial i :=
  @append_fast_cost 70 266 4 13475501071 327319884 (by decide) prefix266 fast266

private theorem fast270 : 944097526 ≤ fastSpatialGroup 270 4 := by decide +kernel

private theorem prefix274 : 14746918481 ≤ ∑ i∈Ico 70 274,runFastSpatial i :=
  @append_fast_cost 70 270 4 13802820955 944097526 (by decide) prefix270 fast270

private theorem fast274 : 1015249510 ≤ fastSpatialGroup 274 4 := by decide +kernel

private theorem prefix278 : 15762167991 ≤ ∑ i∈Ico 70 278,runFastSpatial i :=
  @append_fast_cost 70 274 4 14746918481 1015249510 (by decide) prefix274 fast274

private theorem fast278 : 1314450123 ≤ fastSpatialGroup 278 4 := by decide +kernel

private theorem prefix282 : 17076618114 ≤ ∑ i∈Ico 70 282,runFastSpatial i :=
  @append_fast_cost 70 278 4 15762167991 1314450123 (by decide) prefix278 fast278

private theorem fast282 : 1414044504 ≤ fastSpatialGroup 282 4 := by decide +kernel

private theorem prefix286 : 18490662618 ≤ ∑ i∈Ico 70 286,runFastSpatial i :=
  @append_fast_cost 70 282 4 17076618114 1414044504 (by decide) prefix282 fast282

private theorem fast286 : 1407546817 ≤ fastSpatialGroup 286 4 := by decide +kernel

private theorem prefix290 : 19898209435 ≤ ∑ i∈Ico 70 290,runFastSpatial i :=
  @append_fast_cost 70 286 4 18490662618 1407546817 (by decide) prefix286 fast286

private theorem fast290 : 1552069384 ≤ fastSpatialGroup 290 4 := by decide +kernel

private theorem prefix294 : 21450278819 ≤ ∑ i∈Ico 70 294,runFastSpatial i :=
  @append_fast_cost 70 290 4 19898209435 1552069384 (by decide) prefix290 fast290

private theorem fast294 : 1975688198 ≤ fastSpatialGroup 294 4 := by decide +kernel

private theorem prefix298 : 23425967017 ≤ ∑ i∈Ico 70 298,runFastSpatial i :=
  @append_fast_cost 70 294 4 21450278819 1975688198 (by decide) prefix294 fast294

private theorem fast298 : 1992365871 ≤ fastSpatialGroup 298 4 := by decide +kernel

private theorem prefix302 : 25418332888 ≤ ∑ i∈Ico 70 302,runFastSpatial i :=
  @append_fast_cost 70 298 4 23425967017 1992365871 (by decide) prefix298 fast298

private theorem fast302 : 2438606160 ≤ fastSpatialGroup 302 4 := by decide +kernel

private theorem prefix306 : 27856939048 ≤ ∑ i∈Ico 70 306,runFastSpatial i :=
  @append_fast_cost 70 302 4 25418332888 2438606160 (by decide) prefix302 fast302

private theorem fast306 : 2740744361 ≤ fastSpatialGroup 306 4 := by decide +kernel

private theorem prefix310 : 30597683409 ≤ ∑ i∈Ico 70 310,runFastSpatial i :=
  @append_fast_cost 70 306 4 27856939048 2740744361 (by decide) prefix306 fast306

private theorem fast310 : 635809872 ≤ fastSpatialGroup 310 1 := by decide +kernel

private theorem prefix311 : 31233493281 ≤ ∑ i∈Ico 70 311,runFastSpatial i :=
  @append_fast_cost 70 310 1 30597683409 635809872 (by decide) prefix310 fast310

theorem runFastSpatial_total : 31230000000 ≤ ∑ i∈Ico 70 311,runFastSpatial i :=
  (by decide : 31230000000 ≤ 31233493281).trans prefix311

#print axioms runFastSpatial_total

end OppermannP2.D9Terminal.H676
