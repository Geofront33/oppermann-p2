import OppermannP2.Analytic.D9RunDualReceipts
import OppermannP2.Analytic.D9RunTableFast647

namespace OppermannP2.D9Terminal.H647

open Finset BrunBudget D9CoarseProfile

set_option maxRecDepth 50000
set_option maxHeartbeats 0
set_option Elab.async false

def runFastSpatial (i : ℕ) : ℕ :=
  RunReceipt.fastSpatialWord Registry647.packedPrice anchor i (runReceipts i)

private def fastSpatialGroup (start count : ℕ) : ℕ :=
  ((List.range' start count).map runFastSpatial).sum

private theorem append_fast_cost {start mid count x y : ℕ} (left : start ≤ mid)
    (lower : x ≤ ∑ i∈Ico start mid,runFastSpatial i) (added : y ≤ fastSpatialGroup mid count) :
    x+y ≤ ∑ i∈Ico start (mid+count),runFastSpatial i := by
  rw [←sum_Ico_consecutive runFastSpatial left (Nat.le_add_right _ _)]
  apply Nat.add_le_add lower
  rw [←List.toFinset_range'_1,List.sum_toFinset _ List.nodup_range',←fastSpatialGroup]
  exact added


private theorem fast70 : 207388958 ≤ fastSpatialGroup 70 4 := by decide +kernel

private theorem prefix74 : 207388958 ≤ ∑ i∈Ico 70 74,runFastSpatial i :=
  @append_fast_cost 70 70 4 0 207388958 (by decide) (by simp only [Ico_self,sum_empty,le_refl]) fast70

private theorem fast74 : 238996349 ≤ fastSpatialGroup 74 4 := by decide +kernel

private theorem prefix78 : 446385307 ≤ ∑ i∈Ico 70 78,runFastSpatial i :=
  @append_fast_cost 70 74 4 207388958 238996349 (by decide) prefix74 fast74

private theorem fast78 : 235727910 ≤ fastSpatialGroup 78 4 := by decide +kernel

private theorem prefix82 : 682113217 ≤ ∑ i∈Ico 70 82,runFastSpatial i :=
  @append_fast_cost 70 78 4 446385307 235727910 (by decide) prefix78 fast78

private theorem fast82 : 232719235 ≤ fastSpatialGroup 82 4 := by decide +kernel

private theorem prefix86 : 914832452 ≤ ∑ i∈Ico 70 86,runFastSpatial i :=
  @append_fast_cost 70 82 4 682113217 232719235 (by decide) prefix82 fast82

private theorem fast86 : 229951023 ≤ fastSpatialGroup 86 4 := by decide +kernel

private theorem prefix90 : 1144783475 ≤ ∑ i∈Ico 70 90,runFastSpatial i :=
  @append_fast_cost 70 86 4 914832452 229951023 (by decide) prefix86 fast86

private theorem fast90 : 228320755 ≤ fastSpatialGroup 90 4 := by decide +kernel

private theorem prefix94 : 1373104230 ≤ ∑ i∈Ico 70 94,runFastSpatial i :=
  @append_fast_cost 70 90 4 1144783475 228320755 (by decide) prefix90 fast90

private theorem fast94 : 203689657 ≤ fastSpatialGroup 94 4 := by decide +kernel

private theorem prefix98 : 1576793887 ≤ ∑ i∈Ico 70 98,runFastSpatial i :=
  @append_fast_cost 70 94 4 1373104230 203689657 (by decide) prefix94 fast94

private theorem fast98 : 141931200 ≤ fastSpatialGroup 98 4 := by decide +kernel

private theorem prefix102 : 1718725087 ≤ ∑ i∈Ico 70 102,runFastSpatial i :=
  @append_fast_cost 70 98 4 1576793887 141931200 (by decide) prefix98 fast98

private theorem fast102 : 132095636 ≤ fastSpatialGroup 102 4 := by decide +kernel

private theorem prefix106 : 1850820723 ≤ ∑ i∈Ico 70 106,runFastSpatial i :=
  @append_fast_cost 70 102 4 1718725087 132095636 (by decide) prefix102 fast102

private theorem fast106 : 139335597 ≤ fastSpatialGroup 106 4 := by decide +kernel

private theorem prefix110 : 1990156320 ≤ ∑ i∈Ico 70 110,runFastSpatial i :=
  @append_fast_cost 70 106 4 1850820723 139335597 (by decide) prefix106 fast106

private theorem fast110 : 152595657 ≤ fastSpatialGroup 110 4 := by decide +kernel

private theorem prefix114 : 2142751977 ≤ ∑ i∈Ico 70 114,runFastSpatial i :=
  @append_fast_cost 70 110 4 1990156320 152595657 (by decide) prefix110 fast110

private theorem fast114 : 156059864 ≤ fastSpatialGroup 114 4 := by decide +kernel

private theorem prefix118 : 2298811841 ≤ ∑ i∈Ico 70 118,runFastSpatial i :=
  @append_fast_cost 70 114 4 2142751977 156059864 (by decide) prefix114 fast114

private theorem fast118 : 182671428 ≤ fastSpatialGroup 118 4 := by decide +kernel

private theorem prefix122 : 2481483269 ≤ ∑ i∈Ico 70 122,runFastSpatial i :=
  @append_fast_cost 70 118 4 2298811841 182671428 (by decide) prefix118 fast118

private theorem fast122 : 183331190 ≤ fastSpatialGroup 122 4 := by decide +kernel

private theorem prefix126 : 2664814459 ≤ ∑ i∈Ico 70 126,runFastSpatial i :=
  @append_fast_cost 70 122 4 2481483269 183331190 (by decide) prefix122 fast122

private theorem fast126 : 215645490 ≤ fastSpatialGroup 126 4 := by decide +kernel

private theorem prefix130 : 2880459949 ≤ ∑ i∈Ico 70 130,runFastSpatial i :=
  @append_fast_cost 70 126 4 2664814459 215645490 (by decide) prefix126 fast126

private theorem fast130 : 224907967 ≤ fastSpatialGroup 130 4 := by decide +kernel

private theorem prefix134 : 3105367916 ≤ ∑ i∈Ico 70 134,runFastSpatial i :=
  @append_fast_cost 70 130 4 2880459949 224907967 (by decide) prefix130 fast130

private theorem fast134 : 251666721 ≤ fastSpatialGroup 134 4 := by decide +kernel

private theorem prefix138 : 3357034637 ≤ ∑ i∈Ico 70 138,runFastSpatial i :=
  @append_fast_cost 70 134 4 3105367916 251666721 (by decide) prefix134 fast134

private theorem fast138 : 272485194 ≤ fastSpatialGroup 138 4 := by decide +kernel

private theorem prefix142 : 3629519831 ≤ ∑ i∈Ico 70 142,runFastSpatial i :=
  @append_fast_cost 70 138 4 3357034637 272485194 (by decide) prefix138 fast138

private theorem fast142 : 322592585 ≤ fastSpatialGroup 142 4 := by decide +kernel

private theorem prefix146 : 3952112416 ≤ ∑ i∈Ico 70 146,runFastSpatial i :=
  @append_fast_cost 70 142 4 3629519831 322592585 (by decide) prefix142 fast142

private theorem fast146 : 297597895 ≤ fastSpatialGroup 146 4 := by decide +kernel

private theorem prefix150 : 4249710311 ≤ ∑ i∈Ico 70 150,runFastSpatial i :=
  @append_fast_cost 70 146 4 3952112416 297597895 (by decide) prefix146 fast146

private theorem fast150 : 333504763 ≤ fastSpatialGroup 150 4 := by decide +kernel

private theorem prefix154 : 4583215074 ≤ ∑ i∈Ico 70 154,runFastSpatial i :=
  @append_fast_cost 70 150 4 4249710311 333504763 (by decide) prefix150 fast150

private theorem fast154 : 322234483 ≤ fastSpatialGroup 154 4 := by decide +kernel

private theorem prefix158 : 4905449557 ≤ ∑ i∈Ico 70 158,runFastSpatial i :=
  @append_fast_cost 70 154 4 4583215074 322234483 (by decide) prefix154 fast154

private theorem fast158 : 317280078 ≤ fastSpatialGroup 158 4 := by decide +kernel

private theorem prefix162 : 5222729635 ≤ ∑ i∈Ico 70 162,runFastSpatial i :=
  @append_fast_cost 70 158 4 4905449557 317280078 (by decide) prefix158 fast158

private theorem fast162 : 312491750 ≤ fastSpatialGroup 162 4 := by decide +kernel

private theorem prefix166 : 5535221385 ≤ ∑ i∈Ico 70 166,runFastSpatial i :=
  @append_fast_cost 70 162 4 5222729635 312491750 (by decide) prefix162 fast162

private theorem fast166 : 298012626 ≤ fastSpatialGroup 166 4 := by decide +kernel

private theorem prefix170 : 5833234011 ≤ ∑ i∈Ico 70 170,runFastSpatial i :=
  @append_fast_cost 70 166 4 5535221385 298012626 (by decide) prefix166 fast166

private theorem fast170 : 256938876 ≤ fastSpatialGroup 170 4 := by decide +kernel

private theorem prefix174 : 6090172887 ≤ ∑ i∈Ico 70 174,runFastSpatial i :=
  @append_fast_cost 70 170 4 5833234011 256938876 (by decide) prefix170 fast170

private theorem fast174 : 229019998 ≤ fastSpatialGroup 174 4 := by decide +kernel

private theorem prefix178 : 6319192885 ≤ ∑ i∈Ico 70 178,runFastSpatial i :=
  @append_fast_cost 70 174 4 6090172887 229019998 (by decide) prefix174 fast174

private theorem fast178 : 243846312 ≤ fastSpatialGroup 178 4 := by decide +kernel

private theorem prefix182 : 6563039197 ≤ ∑ i∈Ico 70 182,runFastSpatial i :=
  @append_fast_cost 70 178 4 6319192885 243846312 (by decide) prefix178 fast178

private theorem fast182 : 233580060 ≤ fastSpatialGroup 182 4 := by decide +kernel

private theorem prefix186 : 6796619257 ≤ ∑ i∈Ico 70 186,runFastSpatial i :=
  @append_fast_cost 70 182 4 6563039197 233580060 (by decide) prefix182 fast182

private theorem fast186 : 270335225 ≤ fastSpatialGroup 186 4 := by decide +kernel

private theorem prefix190 : 7066954482 ≤ ∑ i∈Ico 70 190,runFastSpatial i :=
  @append_fast_cost 70 186 4 6796619257 270335225 (by decide) prefix186 fast186

private theorem fast190 : 230601896 ≤ fastSpatialGroup 190 4 := by decide +kernel

private theorem prefix194 : 7297556378 ≤ ∑ i∈Ico 70 194,runFastSpatial i :=
  @append_fast_cost 70 190 4 7066954482 230601896 (by decide) prefix190 fast190

private theorem fast194 : 235784858 ≤ fastSpatialGroup 194 4 := by decide +kernel

private theorem prefix198 : 7533341236 ≤ ∑ i∈Ico 70 198,runFastSpatial i :=
  @append_fast_cost 70 194 4 7297556378 235784858 (by decide) prefix194 fast194

private theorem fast198 : 220394434 ≤ fastSpatialGroup 198 4 := by decide +kernel

private theorem prefix202 : 7753735670 ≤ ∑ i∈Ico 70 202,runFastSpatial i :=
  @append_fast_cost 70 198 4 7533341236 220394434 (by decide) prefix198 fast198

private theorem fast202 : 246787154 ≤ fastSpatialGroup 202 4 := by decide +kernel

private theorem prefix206 : 8000522824 ≤ ∑ i∈Ico 70 206,runFastSpatial i :=
  @append_fast_cost 70 202 4 7753735670 246787154 (by decide) prefix202 fast202

private theorem fast206 : 190488153 ≤ fastSpatialGroup 206 4 := by decide +kernel

private theorem prefix210 : 8191010977 ≤ ∑ i∈Ico 70 210,runFastSpatial i :=
  @append_fast_cost 70 206 4 8000522824 190488153 (by decide) prefix206 fast206

private theorem fast210 : 251380962 ≤ fastSpatialGroup 210 4 := by decide +kernel

private theorem prefix214 : 8442391939 ≤ ∑ i∈Ico 70 214,runFastSpatial i :=
  @append_fast_cost 70 210 4 8191010977 251380962 (by decide) prefix210 fast210

private theorem fast214 : 219328067 ≤ fastSpatialGroup 214 4 := by decide +kernel

private theorem prefix218 : 8661720006 ≤ ∑ i∈Ico 70 218,runFastSpatial i :=
  @append_fast_cost 70 214 4 8442391939 219328067 (by decide) prefix214 fast214

private theorem fast218 : 210901261 ≤ fastSpatialGroup 218 4 := by decide +kernel

private theorem prefix222 : 8872621267 ≤ ∑ i∈Ico 70 222,runFastSpatial i :=
  @append_fast_cost 70 218 4 8661720006 210901261 (by decide) prefix218 fast218

private theorem fast222 : 243110754 ≤ fastSpatialGroup 222 4 := by decide +kernel

private theorem prefix226 : 9115732021 ≤ ∑ i∈Ico 70 226,runFastSpatial i :=
  @append_fast_cost 70 222 4 8872621267 243110754 (by decide) prefix222 fast222

private theorem fast226 : 209295153 ≤ fastSpatialGroup 226 4 := by decide +kernel

private theorem prefix230 : 9325027174 ≤ ∑ i∈Ico 70 230,runFastSpatial i :=
  @append_fast_cost 70 226 4 9115732021 209295153 (by decide) prefix226 fast226

private theorem fast230 : 215428938 ≤ fastSpatialGroup 230 4 := by decide +kernel

private theorem prefix234 : 9540456112 ≤ ∑ i∈Ico 70 234,runFastSpatial i :=
  @append_fast_cost 70 230 4 9325027174 215428938 (by decide) prefix230 fast230

private theorem fast234 : 188477127 ≤ fastSpatialGroup 234 4 := by decide +kernel

private theorem prefix238 : 9728933239 ≤ ∑ i∈Ico 70 238,runFastSpatial i :=
  @append_fast_cost 70 234 4 9540456112 188477127 (by decide) prefix234 fast234

private theorem fast238 : 194321892 ≤ fastSpatialGroup 238 4 := by decide +kernel

private theorem prefix242 : 9923255131 ≤ ∑ i∈Ico 70 242,runFastSpatial i :=
  @append_fast_cost 70 238 4 9728933239 194321892 (by decide) prefix238 fast238

private theorem fast242 : 125182614 ≤ fastSpatialGroup 242 4 := by decide +kernel

private theorem prefix246 : 10048437745 ≤ ∑ i∈Ico 70 246,runFastSpatial i :=
  @append_fast_cost 70 242 4 9923255131 125182614 (by decide) prefix242 fast242

private theorem fast246 : 45582100 ≤ fastSpatialGroup 246 4 := by decide +kernel

private theorem prefix250 : 10094019845 ≤ ∑ i∈Ico 70 250,runFastSpatial i :=
  @append_fast_cost 70 246 4 10048437745 45582100 (by decide) prefix246 fast246

private theorem fast250 : 58453857 ≤ fastSpatialGroup 250 4 := by decide +kernel

private theorem prefix254 : 10152473702 ≤ ∑ i∈Ico 70 254,runFastSpatial i :=
  @append_fast_cost 70 250 4 10094019845 58453857 (by decide) prefix250 fast250

private theorem fast254 : 296390753 ≤ fastSpatialGroup 254 4 := by decide +kernel

private theorem prefix258 : 10448864455 ≤ ∑ i∈Ico 70 258,runFastSpatial i :=
  @append_fast_cost 70 254 4 10152473702 296390753 (by decide) prefix254 fast254

private theorem fast258 : 707010505 ≤ fastSpatialGroup 258 4 := by decide +kernel

private theorem prefix262 : 11155874960 ≤ ∑ i∈Ico 70 262,runFastSpatial i :=
  @append_fast_cost 70 258 4 10448864455 707010505 (by decide) prefix258 fast258

private theorem fast262 : 912382785 ≤ fastSpatialGroup 262 4 := by decide +kernel

private theorem prefix266 : 12068257745 ≤ ∑ i∈Ico 70 266,runFastSpatial i :=
  @append_fast_cost 70 262 4 11155874960 912382785 (by decide) prefix262 fast262

private theorem fast266 : 1054976425 ≤ fastSpatialGroup 266 4 := by decide +kernel

private theorem prefix270 : 13123234170 ≤ ∑ i∈Ico 70 270,runFastSpatial i :=
  @append_fast_cost 70 266 4 12068257745 1054976425 (by decide) prefix266 fast266

private theorem fast270 : 1052828916 ≤ fastSpatialGroup 270 4 := by decide +kernel

private theorem prefix274 : 14176063086 ≤ ∑ i∈Ico 70 274,runFastSpatial i :=
  @append_fast_cost 70 270 4 13123234170 1052828916 (by decide) prefix270 fast270

private theorem fast274 : 1047806704 ≤ fastSpatialGroup 274 4 := by decide +kernel

private theorem prefix278 : 15223869790 ≤ ∑ i∈Ico 70 278,runFastSpatial i :=
  @append_fast_cost 70 274 4 14176063086 1047806704 (by decide) prefix274 fast274

private theorem fast278 : 1466201372 ≤ fastSpatialGroup 278 4 := by decide +kernel

private theorem prefix282 : 16690071162 ≤ ∑ i∈Ico 70 282,runFastSpatial i :=
  @append_fast_cost 70 278 4 15223869790 1466201372 (by decide) prefix278 fast278

private theorem fast282 : 1472076029 ≤ fastSpatialGroup 282 4 := by decide +kernel

private theorem prefix286 : 18162147191 ≤ ∑ i∈Ico 70 286,runFastSpatial i :=
  @append_fast_cost 70 282 4 16690071162 1472076029 (by decide) prefix282 fast282

private theorem fast286 : 1638545847 ≤ fastSpatialGroup 286 4 := by decide +kernel

private theorem prefix290 : 19800693038 ≤ ∑ i∈Ico 70 290,runFastSpatial i :=
  @append_fast_cost 70 286 4 18162147191 1638545847 (by decide) prefix286 fast286

private theorem fast290 : 2041802192 ≤ fastSpatialGroup 290 4 := by decide +kernel

private theorem prefix294 : 21842495230 ≤ ∑ i∈Ico 70 294,runFastSpatial i :=
  @append_fast_cost 70 290 4 19800693038 2041802192 (by decide) prefix290 fast290

private theorem fast294 : 466827664 ≤ fastSpatialGroup 294 1 := by decide +kernel

private theorem prefix295 : 22309322894 ≤ ∑ i∈Ico 70 295,runFastSpatial i :=
  @append_fast_cost 70 294 1 21842495230 466827664 (by decide) prefix294 fast294

theorem runFastSpatial_total : 22300000000 ≤ ∑ i∈Ico 70 295,runFastSpatial i :=
  (by decide : 22300000000 ≤ 22309322894).trans prefix295

#print axioms runFastSpatial_total

end OppermannP2.D9Terminal.H647
