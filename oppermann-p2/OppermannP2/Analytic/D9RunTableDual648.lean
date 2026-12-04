import OppermannP2.Analytic.D9RunDualReceipts
import OppermannP2.Analytic.D9RunTableFast648

namespace OppermannP2.D9Terminal.H648

open Finset BrunBudget D9CoarseProfile

set_option maxRecDepth 50000
set_option maxHeartbeats 0
set_option Elab.async false

def runFastSpatial (i : ℕ) : ℕ :=
  RunReceipt.fastSpatialWord Registry648.packedPrice anchor i (runReceipts i)

private def fastSpatialGroup (start count : ℕ) : ℕ :=
  ((List.range' start count).map runFastSpatial).sum

private theorem append_fast_cost {start mid count x y : ℕ} (left : start ≤ mid)
    (lower : x ≤ ∑ i∈Ico start mid,runFastSpatial i) (added : y ≤ fastSpatialGroup mid count) :
    x+y ≤ ∑ i∈Ico start (mid+count),runFastSpatial i := by
  rw [←sum_Ico_consecutive runFastSpatial left (Nat.le_add_right _ _)]
  apply Nat.add_le_add lower
  rw [←List.toFinset_range'_1,List.sum_toFinset _ List.nodup_range',←fastSpatialGroup]
  exact added


private theorem fast70 : 215935586 ≤ fastSpatialGroup 70 4 := by decide +kernel

private theorem prefix74 : 215935586 ≤ ∑ i∈Ico 70 74,runFastSpatial i :=
  @append_fast_cost 70 70 4 0 215935586 (by decide) (by simp only [Ico_self,sum_empty,le_refl]) fast70

private theorem fast74 : 237309051 ≤ fastSpatialGroup 74 4 := by decide +kernel

private theorem prefix78 : 453244637 ≤ ∑ i∈Ico 70 78,runFastSpatial i :=
  @append_fast_cost 70 74 4 215935586 237309051 (by decide) prefix74 fast74

private theorem fast78 : 234090257 ≤ fastSpatialGroup 78 4 := by decide +kernel

private theorem prefix82 : 687334894 ≤ ∑ i∈Ico 70 82,runFastSpatial i :=
  @append_fast_cost 70 78 4 453244637 234090257 (by decide) prefix78 fast78

private theorem fast82 : 231125772 ≤ fastSpatialGroup 82 4 := by decide +kernel

private theorem prefix86 : 918460666 ≤ ∑ i∈Ico 70 86,runFastSpatial i :=
  @append_fast_cost 70 82 4 687334894 231125772 (by decide) prefix82 fast82

private theorem fast86 : 228394603 ≤ fastSpatialGroup 86 4 := by decide +kernel

private theorem prefix90 : 1146855269 ≤ ∑ i∈Ico 70 90,runFastSpatial i :=
  @append_fast_cost 70 86 4 918460666 228394603 (by decide) prefix86 fast86

private theorem fast90 : 226850461 ≤ fastSpatialGroup 90 4 := by decide +kernel

private theorem prefix94 : 1373705730 ≤ ∑ i∈Ico 70 94,runFastSpatial i :=
  @append_fast_cost 70 90 4 1146855269 226850461 (by decide) prefix90 fast90

private theorem fast94 : 168050831 ≤ fastSpatialGroup 94 4 := by decide +kernel

private theorem prefix98 : 1541756561 ≤ ∑ i∈Ico 70 98,runFastSpatial i :=
  @append_fast_cost 70 94 4 1373705730 168050831 (by decide) prefix94 fast94

private theorem fast98 : 119920361 ≤ fastSpatialGroup 98 4 := by decide +kernel

private theorem prefix102 : 1661676922 ≤ ∑ i∈Ico 70 102,runFastSpatial i :=
  @append_fast_cost 70 98 4 1541756561 119920361 (by decide) prefix98 fast98

private theorem fast102 : 125521152 ≤ fastSpatialGroup 102 4 := by decide +kernel

private theorem prefix106 : 1787198074 ≤ ∑ i∈Ico 70 106,runFastSpatial i :=
  @append_fast_cost 70 102 4 1661676922 125521152 (by decide) prefix102 fast102

private theorem fast106 : 151066485 ≤ fastSpatialGroup 106 4 := by decide +kernel

private theorem prefix110 : 1938264559 ≤ ∑ i∈Ico 70 110,runFastSpatial i :=
  @append_fast_cost 70 106 4 1787198074 151066485 (by decide) prefix106 fast106

private theorem fast110 : 178300353 ≤ fastSpatialGroup 110 4 := by decide +kernel

private theorem prefix114 : 2116564912 ≤ ∑ i∈Ico 70 114,runFastSpatial i :=
  @append_fast_cost 70 110 4 1938264559 178300353 (by decide) prefix110 fast110

private theorem fast114 : 185968834 ≤ fastSpatialGroup 114 4 := by decide +kernel

private theorem prefix118 : 2302533746 ≤ ∑ i∈Ico 70 118,runFastSpatial i :=
  @append_fast_cost 70 114 4 2116564912 185968834 (by decide) prefix114 fast114

private theorem fast118 : 190373744 ≤ fastSpatialGroup 118 4 := by decide +kernel

private theorem prefix122 : 2492907490 ≤ ∑ i∈Ico 70 122,runFastSpatial i :=
  @append_fast_cost 70 118 4 2302533746 190373744 (by decide) prefix118 fast118

private theorem fast122 : 216928905 ≤ fastSpatialGroup 122 4 := by decide +kernel

private theorem prefix126 : 2709836395 ≤ ∑ i∈Ico 70 126,runFastSpatial i :=
  @append_fast_cost 70 122 4 2492907490 216928905 (by decide) prefix122 fast122

private theorem fast126 : 223163512 ≤ fastSpatialGroup 126 4 := by decide +kernel

private theorem prefix130 : 2932999907 ≤ ∑ i∈Ico 70 130,runFastSpatial i :=
  @append_fast_cost 70 126 4 2709836395 223163512 (by decide) prefix126 fast126

private theorem fast130 : 252839157 ≤ fastSpatialGroup 130 4 := by decide +kernel

private theorem prefix134 : 3185839064 ≤ ∑ i∈Ico 70 134,runFastSpatial i :=
  @append_fast_cost 70 130 4 2932999907 252839157 (by decide) prefix130 fast130

private theorem fast134 : 259869956 ≤ fastSpatialGroup 134 4 := by decide +kernel

private theorem prefix138 : 3445709020 ≤ ∑ i∈Ico 70 138,runFastSpatial i :=
  @append_fast_cost 70 134 4 3185839064 259869956 (by decide) prefix134 fast134

private theorem fast138 : 302707735 ≤ fastSpatialGroup 138 4 := by decide +kernel

private theorem prefix142 : 3748416755 ≤ ∑ i∈Ico 70 142,runFastSpatial i :=
  @append_fast_cost 70 138 4 3445709020 302707735 (by decide) prefix138 fast138

private theorem fast142 : 289583727 ≤ fastSpatialGroup 142 4 := by decide +kernel

private theorem prefix146 : 4038000482 ≤ ∑ i∈Ico 70 146,runFastSpatial i :=
  @append_fast_cost 70 142 4 3748416755 289583727 (by decide) prefix142 fast142

private theorem fast146 : 286958876 ≤ fastSpatialGroup 146 4 := by decide +kernel

private theorem prefix150 : 4324959358 ≤ ∑ i∈Ico 70 150,runFastSpatial i :=
  @append_fast_cost 70 146 4 4038000482 286958876 (by decide) prefix146 fast146

private theorem fast150 : 286462367 ≤ fastSpatialGroup 150 4 := by decide +kernel

private theorem prefix154 : 4611421725 ≤ ∑ i∈Ico 70 154,runFastSpatial i :=
  @append_fast_cost 70 150 4 4324959358 286462367 (by decide) prefix150 fast150

private theorem fast154 : 275015277 ≤ fastSpatialGroup 154 4 := by decide +kernel

private theorem prefix158 : 4886437002 ≤ ∑ i∈Ico 70 158,runFastSpatial i :=
  @append_fast_cost 70 154 4 4611421725 275015277 (by decide) prefix154 fast154

private theorem fast158 : 303762959 ≤ fastSpatialGroup 158 4 := by decide +kernel

private theorem prefix162 : 5190199961 ≤ ∑ i∈Ico 70 162,runFastSpatial i :=
  @append_fast_cost 70 158 4 4886437002 303762959 (by decide) prefix158 fast158

private theorem fast162 : 286429800 ≤ fastSpatialGroup 162 4 := by decide +kernel

private theorem prefix166 : 5476629761 ≤ ∑ i∈Ico 70 166,runFastSpatial i :=
  @append_fast_cost 70 162 4 5190199961 286429800 (by decide) prefix162 fast162

private theorem fast166 : 326833397 ≤ fastSpatialGroup 166 4 := by decide +kernel

private theorem prefix170 : 5803463158 ≤ ∑ i∈Ico 70 170,runFastSpatial i :=
  @append_fast_cost 70 166 4 5476629761 326833397 (by decide) prefix166 fast166

private theorem fast170 : 305544382 ≤ fastSpatialGroup 170 4 := by decide +kernel

private theorem prefix174 : 6109007540 ≤ ∑ i∈Ico 70 174,runFastSpatial i :=
  @append_fast_cost 70 170 4 5803463158 305544382 (by decide) prefix170 fast170

private theorem fast174 : 266023470 ≤ fastSpatialGroup 174 4 := by decide +kernel

private theorem prefix178 : 6375031010 ≤ ∑ i∈Ico 70 178,runFastSpatial i :=
  @append_fast_cost 70 174 4 6109007540 266023470 (by decide) prefix174 fast174

private theorem fast178 : 275272328 ≤ fastSpatialGroup 178 4 := by decide +kernel

private theorem prefix182 : 6650303338 ≤ ∑ i∈Ico 70 182,runFastSpatial i :=
  @append_fast_cost 70 178 4 6375031010 275272328 (by decide) prefix178 fast178

private theorem fast182 : 230397794 ≤ fastSpatialGroup 182 4 := by decide +kernel

private theorem prefix186 : 6880701132 ≤ ∑ i∈Ico 70 186,runFastSpatial i :=
  @append_fast_cost 70 182 4 6650303338 230397794 (by decide) prefix182 fast182

private theorem fast186 : 244977487 ≤ fastSpatialGroup 186 4 := by decide +kernel

private theorem prefix190 : 7125678619 ≤ ∑ i∈Ico 70 190,runFastSpatial i :=
  @append_fast_cost 70 186 4 6880701132 244977487 (by decide) prefix186 fast186

private theorem fast190 : 200848836 ≤ fastSpatialGroup 190 4 := by decide +kernel

private theorem prefix194 : 7326527455 ≤ ∑ i∈Ico 70 194,runFastSpatial i :=
  @append_fast_cost 70 190 4 7125678619 200848836 (by decide) prefix190 fast190

private theorem fast194 : 270850994 ≤ fastSpatialGroup 194 4 := by decide +kernel

private theorem prefix198 : 7597378449 ≤ ∑ i∈Ico 70 198,runFastSpatial i :=
  @append_fast_cost 70 194 4 7326527455 270850994 (by decide) prefix194 fast194

private theorem fast198 : 205092731 ≤ fastSpatialGroup 198 4 := by decide +kernel

private theorem prefix202 : 7802471180 ≤ ∑ i∈Ico 70 202,runFastSpatial i :=
  @append_fast_cost 70 198 4 7597378449 205092731 (by decide) prefix198 fast198

private theorem fast202 : 235868026 ≤ fastSpatialGroup 202 4 := by decide +kernel

private theorem prefix206 : 8038339206 ≤ ∑ i∈Ico 70 206,runFastSpatial i :=
  @append_fast_cost 70 202 4 7802471180 235868026 (by decide) prefix202 fast202

private theorem fast206 : 221368869 ≤ fastSpatialGroup 206 4 := by decide +kernel

private theorem prefix210 : 8259708075 ≤ ∑ i∈Ico 70 210,runFastSpatial i :=
  @append_fast_cost 70 206 4 8038339206 221368869 (by decide) prefix206 fast206

private theorem fast210 : 246280517 ≤ fastSpatialGroup 210 4 := by decide +kernel

private theorem prefix214 : 8505988592 ≤ ∑ i∈Ico 70 214,runFastSpatial i :=
  @append_fast_cost 70 210 4 8259708075 246280517 (by decide) prefix210 fast210

private theorem fast214 : 191175180 ≤ fastSpatialGroup 214 4 := by decide +kernel

private theorem prefix218 : 8697163772 ≤ ∑ i∈Ico 70 218,runFastSpatial i :=
  @append_fast_cost 70 214 4 8505988592 191175180 (by decide) prefix214 fast214

private theorem fast218 : 250101720 ≤ fastSpatialGroup 218 4 := by decide +kernel

private theorem prefix222 : 8947265492 ≤ ∑ i∈Ico 70 222,runFastSpatial i :=
  @append_fast_cost 70 218 4 8697163772 250101720 (by decide) prefix218 fast218

private theorem fast222 : 218998648 ≤ fastSpatialGroup 222 4 := by decide +kernel

private theorem prefix226 : 9166264140 ≤ ∑ i∈Ico 70 226,runFastSpatial i :=
  @append_fast_cost 70 222 4 8947265492 218998648 (by decide) prefix222 fast222

private theorem fast226 : 209572266 ≤ fastSpatialGroup 226 4 := by decide +kernel

private theorem prefix230 : 9375836406 ≤ ∑ i∈Ico 70 230,runFastSpatial i :=
  @append_fast_cost 70 226 4 9166264140 209572266 (by decide) prefix226 fast226

private theorem fast230 : 198251727 ≤ fastSpatialGroup 230 4 := by decide +kernel

private theorem prefix234 : 9574088133 ≤ ∑ i∈Ico 70 234,runFastSpatial i :=
  @append_fast_cost 70 230 4 9375836406 198251727 (by decide) prefix230 fast230

private theorem fast234 : 194893151 ≤ fastSpatialGroup 234 4 := by decide +kernel

private theorem prefix238 : 9768981284 ≤ ∑ i∈Ico 70 238,runFastSpatial i :=
  @append_fast_cost 70 234 4 9574088133 194893151 (by decide) prefix234 fast234

private theorem fast238 : 163162257 ≤ fastSpatialGroup 238 4 := by decide +kernel

private theorem prefix242 : 9932143541 ≤ ∑ i∈Ico 70 242,runFastSpatial i :=
  @append_fast_cost 70 238 4 9768981284 163162257 (by decide) prefix238 fast238

private theorem fast242 : 154483545 ≤ fastSpatialGroup 242 4 := by decide +kernel

private theorem prefix246 : 10086627086 ≤ ∑ i∈Ico 70 246,runFastSpatial i :=
  @append_fast_cost 70 242 4 9932143541 154483545 (by decide) prefix242 fast242

private theorem fast246 : 47308934 ≤ fastSpatialGroup 246 4 := by decide +kernel

private theorem prefix250 : 10133936020 ≤ ∑ i∈Ico 70 250,runFastSpatial i :=
  @append_fast_cost 70 246 4 10086627086 47308934 (by decide) prefix246 fast246

private theorem fast250 : 41425181 ≤ fastSpatialGroup 250 4 := by decide +kernel

private theorem prefix254 : 10175361201 ≤ ∑ i∈Ico 70 254,runFastSpatial i :=
  @append_fast_cost 70 250 4 10133936020 41425181 (by decide) prefix250 fast250

private theorem fast254 : 231166881 ≤ fastSpatialGroup 254 4 := by decide +kernel

private theorem prefix258 : 10406528082 ≤ ∑ i∈Ico 70 258,runFastSpatial i :=
  @append_fast_cost 70 254 4 10175361201 231166881 (by decide) prefix254 fast254

private theorem fast258 : 782900280 ≤ fastSpatialGroup 258 4 := by decide +kernel

private theorem prefix262 : 11189428362 ≤ ∑ i∈Ico 70 262,runFastSpatial i :=
  @append_fast_cost 70 258 4 10406528082 782900280 (by decide) prefix258 fast258

private theorem fast262 : 1062501408 ≤ fastSpatialGroup 262 4 := by decide +kernel

private theorem prefix266 : 12251929770 ≤ ∑ i∈Ico 70 266,runFastSpatial i :=
  @append_fast_cost 70 262 4 11189428362 1062501408 (by decide) prefix262 fast262

private theorem fast266 : 1060857785 ≤ fastSpatialGroup 266 4 := by decide +kernel

private theorem prefix270 : 13312787555 ≤ ∑ i∈Ico 70 270,runFastSpatial i :=
  @append_fast_cost 70 266 4 12251929770 1060857785 (by decide) prefix266 fast266

private theorem fast270 : 1156279964 ≤ fastSpatialGroup 270 4 := by decide +kernel

private theorem prefix274 : 14469067519 ≤ ∑ i∈Ico 70 274,runFastSpatial i :=
  @append_fast_cost 70 270 4 13312787555 1156279964 (by decide) prefix270 fast270

private theorem fast274 : 1469645267 ≤ fastSpatialGroup 274 4 := by decide +kernel

private theorem prefix278 : 15938712786 ≤ ∑ i∈Ico 70 278,runFastSpatial i :=
  @append_fast_cost 70 274 4 14469067519 1469645267 (by decide) prefix274 fast274

private theorem fast278 : 1467777517 ≤ fastSpatialGroup 278 4 := by decide +kernel

private theorem prefix282 : 17406490303 ≤ ∑ i∈Ico 70 282,runFastSpatial i :=
  @append_fast_cost 70 278 4 15938712786 1467777517 (by decide) prefix278 fast278

private theorem fast282 : 1765521956 ≤ fastSpatialGroup 282 4 := by decide +kernel

private theorem prefix286 : 19172012259 ≤ ∑ i∈Ico 70 286,runFastSpatial i :=
  @append_fast_cost 70 282 4 17406490303 1765521956 (by decide) prefix282 fast282

private theorem fast286 : 2071663372 ≤ fastSpatialGroup 286 4 := by decide +kernel

private theorem prefix290 : 21243675631 ≤ ∑ i∈Ico 70 290,runFastSpatial i :=
  @append_fast_cost 70 286 4 19172012259 2071663372 (by decide) prefix286 fast286

private theorem fast290 : 2264241118 ≤ fastSpatialGroup 290 4 := by decide +kernel

private theorem prefix294 : 23507916749 ≤ ∑ i∈Ico 70 294,runFastSpatial i :=
  @append_fast_cost 70 290 4 21243675631 2264241118 (by decide) prefix290 fast290

private theorem fast294 : 1338401572 ≤ fastSpatialGroup 294 2 := by decide +kernel

private theorem prefix296 : 24846318321 ≤ ∑ i∈Ico 70 296,runFastSpatial i :=
  @append_fast_cost 70 294 2 23507916749 1338401572 (by decide) prefix294 fast294

theorem runFastSpatial_total : 24840000000 ≤ ∑ i∈Ico 70 296,runFastSpatial i :=
  (by decide : 24840000000 ≤ 24846318321).trans prefix296

#print axioms runFastSpatial_total

end OppermannP2.D9Terminal.H648
