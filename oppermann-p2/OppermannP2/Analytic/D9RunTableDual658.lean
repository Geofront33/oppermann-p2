import OppermannP2.Analytic.D9RunDualReceipts
import OppermannP2.Analytic.D9RunTableFast658

namespace OppermannP2.D9Terminal.H658

open Finset BrunBudget D9CoarseProfile

set_option maxRecDepth 50000
set_option maxHeartbeats 0
set_option Elab.async false

def runFastSpatial (i : ℕ) : ℕ :=
  RunReceipt.fastSpatialWord Registry658.packedPrice anchor i (runReceipts i)

private def fastSpatialGroup (start count : ℕ) : ℕ :=
  ((List.range' start count).map runFastSpatial).sum

private theorem append_fast_cost {start mid count x y : ℕ} (left : start ≤ mid)
    (lower : x ≤ ∑ i∈Ico start mid,runFastSpatial i) (added : y ≤ fastSpatialGroup mid count) :
    x+y ≤ ∑ i∈Ico start (mid+count),runFastSpatial i := by
  rw [←sum_Ico_consecutive runFastSpatial left (Nat.le_add_right _ _)]
  apply Nat.add_le_add lower
  rw [←List.toFinset_range'_1,List.sum_toFinset _ List.nodup_range',←fastSpatialGroup]
  exact added


private theorem fast70 : 270396134 ≤ fastSpatialGroup 70 4 := by decide +kernel

private theorem prefix74 : 270396134 ≤ ∑ i∈Ico 70 74,runFastSpatial i :=
  @append_fast_cost 70 70 4 0 270396134 (by decide) (by simp only [Ico_self,sum_empty,le_refl]) fast70

private theorem fast74 : 311792789 ≤ fastSpatialGroup 74 4 := by decide +kernel

private theorem prefix78 : 582188923 ≤ ∑ i∈Ico 70 78,runFastSpatial i :=
  @append_fast_cost 70 74 4 270396134 311792789 (by decide) prefix74 fast74

private theorem fast78 : 307738278 ≤ fastSpatialGroup 78 4 := by decide +kernel

private theorem prefix82 : 889927201 ≤ ∑ i∈Ico 70 82,runFastSpatial i :=
  @append_fast_cost 70 78 4 582188923 307738278 (by decide) prefix78 fast78

private theorem fast82 : 304015064 ≤ fastSpatialGroup 82 4 := by decide +kernel

private theorem prefix86 : 1193942265 ≤ ∑ i∈Ico 70 86,runFastSpatial i :=
  @append_fast_cost 70 82 4 889927201 304015064 (by decide) prefix82 fast82

private theorem fast86 : 300577924 ≤ fastSpatialGroup 86 4 := by decide +kernel

private theorem prefix90 : 1494520189 ≤ ∑ i∈Ico 70 90,runFastSpatial i :=
  @append_fast_cost 70 86 4 1193942265 300577924 (by decide) prefix86 fast86

private theorem fast90 : 297646317 ≤ fastSpatialGroup 90 4 := by decide +kernel

private theorem prefix94 : 1792166506 ≤ ∑ i∈Ico 70 94,runFastSpatial i :=
  @append_fast_cost 70 90 4 1494520189 297646317 (by decide) prefix90 fast90

private theorem fast94 : 298421581 ≤ fastSpatialGroup 94 4 := by decide +kernel

private theorem prefix98 : 2090588087 ≤ ∑ i∈Ico 70 98,runFastSpatial i :=
  @append_fast_cost 70 94 4 1792166506 298421581 (by decide) prefix94 fast94

private theorem fast98 : 214480257 ≤ fastSpatialGroup 98 4 := by decide +kernel

private theorem prefix102 : 2305068344 ≤ ∑ i∈Ico 70 102,runFastSpatial i :=
  @append_fast_cost 70 98 4 2090588087 214480257 (by decide) prefix98 fast98

private theorem fast102 : 146946748 ≤ fastSpatialGroup 102 4 := by decide +kernel

private theorem prefix106 : 2452015092 ≤ ∑ i∈Ico 70 106,runFastSpatial i :=
  @append_fast_cost 70 102 4 2305068344 146946748 (by decide) prefix102 fast102

private theorem fast106 : 163359987 ≤ fastSpatialGroup 106 4 := by decide +kernel

private theorem prefix110 : 2615375079 ≤ ∑ i∈Ico 70 110,runFastSpatial i :=
  @append_fast_cost 70 106 4 2452015092 163359987 (by decide) prefix106 fast106

private theorem fast110 : 188756538 ≤ fastSpatialGroup 110 4 := by decide +kernel

private theorem prefix114 : 2804131617 ≤ ∑ i∈Ico 70 114,runFastSpatial i :=
  @append_fast_cost 70 110 4 2615375079 188756538 (by decide) prefix110 fast110

private theorem fast114 : 213732978 ≤ fastSpatialGroup 114 4 := by decide +kernel

private theorem prefix118 : 3017864595 ≤ ∑ i∈Ico 70 118,runFastSpatial i :=
  @append_fast_cost 70 114 4 2804131617 213732978 (by decide) prefix114 fast114

private theorem fast118 : 250494966 ≤ fastSpatialGroup 118 4 := by decide +kernel

private theorem prefix122 : 3268359561 ≤ ∑ i∈Ico 70 122,runFastSpatial i :=
  @append_fast_cost 70 118 4 3017864595 250494966 (by decide) prefix118 fast118

private theorem fast122 : 251064918 ≤ fastSpatialGroup 122 4 := by decide +kernel

private theorem prefix126 : 3519424479 ≤ ∑ i∈Ico 70 126,runFastSpatial i :=
  @append_fast_cost 70 122 4 3268359561 251064918 (by decide) prefix122 fast122

private theorem fast126 : 261899702 ≤ fastSpatialGroup 126 4 := by decide +kernel

private theorem prefix130 : 3781324181 ≤ ∑ i∈Ico 70 130,runFastSpatial i :=
  @append_fast_cost 70 126 4 3519424479 261899702 (by decide) prefix126 fast126

private theorem fast130 : 296900238 ≤ fastSpatialGroup 130 4 := by decide +kernel

private theorem prefix134 : 4078224419 ≤ ∑ i∈Ico 70 134,runFastSpatial i :=
  @append_fast_cost 70 130 4 3781324181 296900238 (by decide) prefix130 fast130

private theorem fast134 : 341956853 ≤ fastSpatialGroup 134 4 := by decide +kernel

private theorem prefix138 : 4420181272 ≤ ∑ i∈Ico 70 138,runFastSpatial i :=
  @append_fast_cost 70 134 4 4078224419 341956853 (by decide) prefix134 fast134

private theorem fast138 : 353397693 ≤ fastSpatialGroup 138 4 := by decide +kernel

private theorem prefix142 : 4773578965 ≤ ∑ i∈Ico 70 142,runFastSpatial i :=
  @append_fast_cost 70 138 4 4420181272 353397693 (by decide) prefix138 fast138

private theorem fast142 : 398173674 ≤ fastSpatialGroup 142 4 := by decide +kernel

private theorem prefix146 : 5171752639 ≤ ∑ i∈Ico 70 146,runFastSpatial i :=
  @append_fast_cost 70 142 4 4773578965 398173674 (by decide) prefix142 fast142

private theorem fast146 : 403502110 ≤ fastSpatialGroup 146 4 := by decide +kernel

private theorem prefix150 : 5575254749 ≤ ∑ i∈Ico 70 150,runFastSpatial i :=
  @append_fast_cost 70 146 4 5171752639 403502110 (by decide) prefix146 fast146

private theorem fast150 : 402314992 ≤ fastSpatialGroup 150 4 := by decide +kernel

private theorem prefix154 : 5977569741 ≤ ∑ i∈Ico 70 154,runFastSpatial i :=
  @append_fast_cost 70 150 4 5575254749 402314992 (by decide) prefix150 fast150

private theorem fast154 : 382207490 ≤ fastSpatialGroup 154 4 := by decide +kernel

private theorem prefix158 : 6359777231 ≤ ∑ i∈Ico 70 158,runFastSpatial i :=
  @append_fast_cost 70 154 4 5977569741 382207490 (by decide) prefix154 fast154

private theorem fast158 : 380279696 ≤ fastSpatialGroup 158 4 := by decide +kernel

private theorem prefix162 : 6740056927 ≤ ∑ i∈Ico 70 162,runFastSpatial i :=
  @append_fast_cost 70 158 4 6359777231 380279696 (by decide) prefix158 fast158

private theorem fast162 : 385675580 ≤ fastSpatialGroup 162 4 := by decide +kernel

private theorem prefix166 : 7125732507 ≤ ∑ i∈Ico 70 166,runFastSpatial i :=
  @append_fast_cost 70 162 4 6740056927 385675580 (by decide) prefix162 fast162

private theorem fast166 : 372998970 ≤ fastSpatialGroup 166 4 := by decide +kernel

private theorem prefix170 : 7498731477 ≤ ∑ i∈Ico 70 170,runFastSpatial i :=
  @append_fast_cost 70 166 4 7125732507 372998970 (by decide) prefix166 fast166

private theorem fast170 : 420423384 ≤ fastSpatialGroup 170 4 := by decide +kernel

private theorem prefix174 : 7919154861 ≤ ∑ i∈Ico 70 174,runFastSpatial i :=
  @append_fast_cost 70 170 4 7498731477 420423384 (by decide) prefix170 fast170

private theorem fast174 : 374591345 ≤ fastSpatialGroup 174 4 := by decide +kernel

private theorem prefix178 : 8293746206 ≤ ∑ i∈Ico 70 178,runFastSpatial i :=
  @append_fast_cost 70 174 4 7919154861 374591345 (by decide) prefix174 fast174

private theorem fast178 : 422860086 ≤ fastSpatialGroup 178 4 := by decide +kernel

private theorem prefix182 : 8716606292 ≤ ∑ i∈Ico 70 182,runFastSpatial i :=
  @append_fast_cost 70 178 4 8293746206 422860086 (by decide) prefix178 fast178

private theorem fast182 : 344528221 ≤ fastSpatialGroup 182 4 := by decide +kernel

private theorem prefix186 : 9061134513 ≤ ∑ i∈Ico 70 186,runFastSpatial i :=
  @append_fast_cost 70 182 4 8716606292 344528221 (by decide) prefix182 fast182

private theorem fast186 : 397411286 ≤ fastSpatialGroup 186 4 := by decide +kernel

private theorem prefix190 : 9458545799 ≤ ∑ i∈Ico 70 190,runFastSpatial i :=
  @append_fast_cost 70 186 4 9061134513 397411286 (by decide) prefix186 fast186

private theorem fast190 : 341275984 ≤ fastSpatialGroup 190 4 := by decide +kernel

private theorem prefix194 : 9799821783 ≤ ∑ i∈Ico 70 194,runFastSpatial i :=
  @append_fast_cost 70 190 4 9458545799 341275984 (by decide) prefix190 fast190

private theorem fast194 : 406429836 ≤ fastSpatialGroup 194 4 := by decide +kernel

private theorem prefix198 : 10206251619 ≤ ∑ i∈Ico 70 198,runFastSpatial i :=
  @append_fast_cost 70 194 4 9799821783 406429836 (by decide) prefix194 fast194

private theorem fast198 : 326594075 ≤ fastSpatialGroup 198 4 := by decide +kernel

private theorem prefix202 : 10532845694 ≤ ∑ i∈Ico 70 202,runFastSpatial i :=
  @append_fast_cost 70 198 4 10206251619 326594075 (by decide) prefix198 fast198

private theorem fast202 : 363969825 ≤ fastSpatialGroup 202 4 := by decide +kernel

private theorem prefix206 : 10896815519 ≤ ∑ i∈Ico 70 206,runFastSpatial i :=
  @append_fast_cost 70 202 4 10532845694 363969825 (by decide) prefix202 fast202

private theorem fast206 : 353999834 ≤ fastSpatialGroup 206 4 := by decide +kernel

private theorem prefix210 : 11250815353 ≤ ∑ i∈Ico 70 210,runFastSpatial i :=
  @append_fast_cost 70 206 4 10896815519 353999834 (by decide) prefix206 fast206

private theorem fast210 : 371419608 ≤ fastSpatialGroup 210 4 := by decide +kernel

private theorem prefix214 : 11622234961 ≤ ∑ i∈Ico 70 214,runFastSpatial i :=
  @append_fast_cost 70 210 4 11250815353 371419608 (by decide) prefix210 fast210

private theorem fast214 : 367004339 ≤ fastSpatialGroup 214 4 := by decide +kernel

private theorem prefix218 : 11989239300 ≤ ∑ i∈Ico 70 218,runFastSpatial i :=
  @append_fast_cost 70 214 4 11622234961 367004339 (by decide) prefix214 fast214

private theorem fast218 : 353577974 ≤ fastSpatialGroup 218 4 := by decide +kernel

private theorem prefix222 : 12342817274 ≤ ∑ i∈Ico 70 222,runFastSpatial i :=
  @append_fast_cost 70 218 4 11989239300 353577974 (by decide) prefix218 fast218

private theorem fast222 : 361708646 ≤ fastSpatialGroup 222 4 := by decide +kernel

private theorem prefix226 : 12704525920 ≤ ∑ i∈Ico 70 226,runFastSpatial i :=
  @append_fast_cost 70 222 4 12342817274 361708646 (by decide) prefix222 fast222

private theorem fast226 : 312071693 ≤ fastSpatialGroup 226 4 := by decide +kernel

private theorem prefix230 : 13016597613 ≤ ∑ i∈Ico 70 230,runFastSpatial i :=
  @append_fast_cost 70 226 4 12704525920 312071693 (by decide) prefix226 fast226

private theorem fast230 : 321851508 ≤ fastSpatialGroup 230 4 := by decide +kernel

private theorem prefix234 : 13338449121 ≤ ∑ i∈Ico 70 234,runFastSpatial i :=
  @append_fast_cost 70 230 4 13016597613 321851508 (by decide) prefix230 fast230

private theorem fast234 : 301769054 ≤ fastSpatialGroup 234 4 := by decide +kernel

private theorem prefix238 : 13640218175 ≤ ∑ i∈Ico 70 238,runFastSpatial i :=
  @append_fast_cost 70 234 4 13338449121 301769054 (by decide) prefix234 fast234

private theorem fast238 : 345311048 ≤ fastSpatialGroup 238 4 := by decide +kernel

private theorem prefix242 : 13985529223 ≤ ∑ i∈Ico 70 242,runFastSpatial i :=
  @append_fast_cost 70 238 4 13640218175 345311048 (by decide) prefix238 fast238

private theorem fast242 : 258922905 ≤ fastSpatialGroup 242 4 := by decide +kernel

private theorem prefix246 : 14244452128 ≤ ∑ i∈Ico 70 246,runFastSpatial i :=
  @append_fast_cost 70 242 4 13985529223 258922905 (by decide) prefix242 fast242

private theorem fast246 : 260929263 ≤ fastSpatialGroup 246 4 := by decide +kernel

private theorem prefix250 : 14505381391 ≤ ∑ i∈Ico 70 250,runFastSpatial i :=
  @append_fast_cost 70 246 4 14244452128 260929263 (by decide) prefix246 fast246

private theorem fast250 : 108154318 ≤ fastSpatialGroup 250 4 := by decide +kernel

private theorem prefix254 : 14613535709 ≤ ∑ i∈Ico 70 254,runFastSpatial i :=
  @append_fast_cost 70 250 4 14505381391 108154318 (by decide) prefix250 fast250

private theorem fast254 : 55114018 ≤ fastSpatialGroup 254 4 := by decide +kernel

private theorem prefix258 : 14668649727 ≤ ∑ i∈Ico 70 258,runFastSpatial i :=
  @append_fast_cost 70 254 4 14613535709 55114018 (by decide) prefix254 fast254

private theorem fast258 : 298138429 ≤ fastSpatialGroup 258 4 := by decide +kernel

private theorem prefix262 : 14966788156 ≤ ∑ i∈Ico 70 262,runFastSpatial i :=
  @append_fast_cost 70 258 4 14668649727 298138429 (by decide) prefix258 fast258

private theorem fast262 : 903656337 ≤ fastSpatialGroup 262 4 := by decide +kernel

private theorem prefix266 : 15870444493 ≤ ∑ i∈Ico 70 266,runFastSpatial i :=
  @append_fast_cost 70 262 4 14966788156 903656337 (by decide) prefix262 fast262

private theorem fast266 : 1050898703 ≤ fastSpatialGroup 266 4 := by decide +kernel

private theorem prefix270 : 16921343196 ≤ ∑ i∈Ico 70 270,runFastSpatial i :=
  @append_fast_cost 70 266 4 15870444493 1050898703 (by decide) prefix266 fast266

private theorem fast270 : 1468142176 ≤ fastSpatialGroup 270 4 := by decide +kernel

private theorem prefix274 : 18389485372 ≤ ∑ i∈Ico 70 274,runFastSpatial i :=
  @append_fast_cost 70 270 4 16921343196 1468142176 (by decide) prefix270 fast270

private theorem fast274 : 1460271792 ≤ fastSpatialGroup 274 4 := by decide +kernel

private theorem prefix278 : 19849757164 ≤ ∑ i∈Ico 70 278,runFastSpatial i :=
  @append_fast_cost 70 274 4 18389485372 1460271792 (by decide) prefix274 fast274

private theorem fast278 : 1451775204 ≤ fastSpatialGroup 278 4 := by decide +kernel

private theorem prefix282 : 21301532368 ≤ ∑ i∈Ico 70 282,runFastSpatial i :=
  @append_fast_cost 70 278 4 19849757164 1451775204 (by decide) prefix278 fast278

private theorem fast282 : 1750057020 ≤ fastSpatialGroup 282 4 := by decide +kernel

private theorem prefix286 : 23051589388 ≤ ∑ i∈Ico 70 286,runFastSpatial i :=
  @append_fast_cost 70 282 4 21301532368 1750057020 (by decide) prefix282 fast282

private theorem fast286 : 2035593217 ≤ fastSpatialGroup 286 4 := by decide +kernel

private theorem prefix290 : 25087182605 ≤ ∑ i∈Ico 70 290,runFastSpatial i :=
  @append_fast_cost 70 286 4 23051589388 2035593217 (by decide) prefix286 fast286

private theorem fast290 : 2067885778 ≤ fastSpatialGroup 290 4 := by decide +kernel

private theorem prefix294 : 27155068383 ≤ ∑ i∈Ico 70 294,runFastSpatial i :=
  @append_fast_cost 70 290 4 25087182605 2067885778 (by decide) prefix290 fast290

private theorem fast294 : 2695812981 ≤ fastSpatialGroup 294 4 := by decide +kernel

private theorem prefix298 : 29850881364 ≤ ∑ i∈Ico 70 298,runFastSpatial i :=
  @append_fast_cost 70 294 4 27155068383 2695812981 (by decide) prefix294 fast294

private theorem fast298 : 2405498969 ≤ fastSpatialGroup 298 3 := by decide +kernel

private theorem prefix301 : 32256380333 ≤ ∑ i∈Ico 70 301,runFastSpatial i :=
  @append_fast_cost 70 298 3 29850881364 2405498969 (by decide) prefix298 fast298

theorem runFastSpatial_total : 32250000000 ≤ ∑ i∈Ico 70 301,runFastSpatial i :=
  (by decide : 32250000000 ≤ 32256380333).trans prefix301

#print axioms runFastSpatial_total

end OppermannP2.D9Terminal.H658
