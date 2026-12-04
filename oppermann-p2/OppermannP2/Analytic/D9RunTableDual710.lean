import OppermannP2.Analytic.D9RunDualReceipts
import OppermannP2.Analytic.D9RunTableFast710

namespace OppermannP2.D9Terminal.H710

open Finset BrunBudget D9CoarseProfile

set_option maxRecDepth 50000
set_option maxHeartbeats 0
set_option Elab.async false

def runFastSpatial (i : ℕ) : ℕ :=
  RunReceipt.fastSpatialWord Registry710.packedPrice anchor i (runReceipts i)

private def fastSpatialGroup (start count : ℕ) : ℕ :=
  ((List.range' start count).map runFastSpatial).sum

private theorem append_fast_cost {start mid count x y : ℕ} (left : start ≤ mid)
    (lower : x ≤ ∑ i∈Ico start mid,runFastSpatial i) (added : y ≤ fastSpatialGroup mid count) :
    x+y ≤ ∑ i∈Ico start (mid+count),runFastSpatial i := by
  rw [←sum_Ico_consecutive runFastSpatial left (Nat.le_add_right _ _)]
  apply Nat.add_le_add lower
  rw [←List.toFinset_range'_1,List.sum_toFinset _ List.nodup_range',←fastSpatialGroup]
  exact added


private theorem fast70 : 186850939 ≤ fastSpatialGroup 70 4 := by decide +kernel

private theorem prefix74 : 186850939 ≤ ∑ i∈Ico 70 74,runFastSpatial i :=
  @append_fast_cost 70 70 4 0 186850939 (by decide) (by simp only [Ico_self,sum_empty,le_refl]) fast70

private theorem fast74 : 216131378 ≤ fastSpatialGroup 74 4 := by decide +kernel

private theorem prefix78 : 402982317 ≤ ∑ i∈Ico 70 78,runFastSpatial i :=
  @append_fast_cost 70 74 4 186850939 216131378 (by decide) prefix74 fast74

private theorem fast78 : 214070330 ≤ fastSpatialGroup 78 4 := by decide +kernel

private theorem prefix82 : 617052647 ≤ ∑ i∈Ico 70 82,runFastSpatial i :=
  @append_fast_cost 70 78 4 402982317 214070330 (by decide) prefix78 fast78

private theorem fast82 : 212212082 ≤ fastSpatialGroup 82 4 := by decide +kernel

private theorem prefix86 : 829264729 ≤ ∑ i∈Ico 70 86,runFastSpatial i :=
  @append_fast_cost 70 82 4 617052647 212212082 (by decide) prefix82 fast82

private theorem fast86 : 210527138 ≤ fastSpatialGroup 86 4 := by decide +kernel

private theorem prefix90 : 1039791867 ≤ ∑ i∈Ico 70 90,runFastSpatial i :=
  @append_fast_cost 70 86 4 829264729 210527138 (by decide) prefix86 fast86

private theorem fast90 : 208989359 ≤ fastSpatialGroup 90 4 := by decide +kernel

private theorem prefix94 : 1248781226 ≤ ∑ i∈Ico 70 94,runFastSpatial i :=
  @append_fast_cost 70 90 4 1039791867 208989359 (by decide) prefix90 fast90

private theorem fast94 : 207579582 ≤ fastSpatialGroup 94 4 := by decide +kernel

private theorem prefix98 : 1456360808 ≤ ∑ i∈Ico 70 98,runFastSpatial i :=
  @append_fast_cost 70 94 4 1248781226 207579582 (by decide) prefix94 fast94

private theorem fast98 : 206341467 ≤ fastSpatialGroup 98 4 := by decide +kernel

private theorem prefix102 : 1662702275 ≤ ∑ i∈Ico 70 102,runFastSpatial i :=
  @append_fast_cost 70 98 4 1456360808 206341467 (by decide) prefix98 fast98

private theorem fast102 : 207430042 ≤ fastSpatialGroup 102 4 := by decide +kernel

private theorem prefix106 : 1870132317 ≤ ∑ i∈Ico 70 106,runFastSpatial i :=
  @append_fast_cost 70 102 4 1662702275 207430042 (by decide) prefix102 fast102

private theorem fast106 : 141962746 ≤ fastSpatialGroup 106 4 := by decide +kernel

private theorem prefix110 : 2012095063 ≤ ∑ i∈Ico 70 110,runFastSpatial i :=
  @append_fast_cost 70 106 4 1870132317 141962746 (by decide) prefix106 fast106

private theorem fast110 : 101076967 ≤ fastSpatialGroup 110 4 := by decide +kernel

private theorem prefix114 : 2113172030 ≤ ∑ i∈Ico 70 114,runFastSpatial i :=
  @append_fast_cost 70 110 4 2012095063 101076967 (by decide) prefix110 fast110

private theorem fast114 : 101102771 ≤ fastSpatialGroup 114 4 := by decide +kernel

private theorem prefix118 : 2214274801 ≤ ∑ i∈Ico 70 118,runFastSpatial i :=
  @append_fast_cost 70 114 4 2113172030 101102771 (by decide) prefix114 fast114

private theorem fast118 : 114189618 ≤ fastSpatialGroup 118 4 := by decide +kernel

private theorem prefix122 : 2328464419 ≤ ∑ i∈Ico 70 122,runFastSpatial i :=
  @append_fast_cost 70 118 4 2214274801 114189618 (by decide) prefix118 fast118

private theorem fast122 : 121628466 ≤ fastSpatialGroup 122 4 := by decide +kernel

private theorem prefix126 : 2450092885 ≤ ∑ i∈Ico 70 126,runFastSpatial i :=
  @append_fast_cost 70 122 4 2328464419 121628466 (by decide) prefix122 fast122

private theorem fast126 : 140210990 ≤ fastSpatialGroup 126 4 := by decide +kernel

private theorem prefix130 : 2590303875 ≤ ∑ i∈Ico 70 130,runFastSpatial i :=
  @append_fast_cost 70 126 4 2450092885 140210990 (by decide) prefix126 fast126

private theorem fast130 : 145001141 ≤ fastSpatialGroup 130 4 := by decide +kernel

private theorem prefix134 : 2735305016 ≤ ∑ i∈Ico 70 134,runFastSpatial i :=
  @append_fast_cost 70 130 4 2590303875 145001141 (by decide) prefix130 fast130

private theorem fast134 : 173585861 ≤ fastSpatialGroup 134 4 := by decide +kernel

private theorem prefix138 : 2908890877 ≤ ∑ i∈Ico 70 138,runFastSpatial i :=
  @append_fast_cost 70 134 4 2735305016 173585861 (by decide) prefix134 fast134

private theorem fast138 : 206344069 ≤ fastSpatialGroup 138 4 := by decide +kernel

private theorem prefix142 : 3115234946 ≤ ∑ i∈Ico 70 142,runFastSpatial i :=
  @append_fast_cost 70 138 4 2908890877 206344069 (by decide) prefix138 fast138

private theorem fast142 : 226414174 ≤ fastSpatialGroup 142 4 := by decide +kernel

private theorem prefix146 : 3341649120 ≤ ∑ i∈Ico 70 146,runFastSpatial i :=
  @append_fast_cost 70 142 4 3115234946 226414174 (by decide) prefix142 fast142

private theorem fast146 : 268203454 ≤ fastSpatialGroup 146 4 := by decide +kernel

private theorem prefix150 : 3609852574 ≤ ∑ i∈Ico 70 150,runFastSpatial i :=
  @append_fast_cost 70 146 4 3341649120 268203454 (by decide) prefix146 fast146

private theorem fast150 : 275444192 ≤ fastSpatialGroup 150 4 := by decide +kernel

private theorem prefix154 : 3885296766 ≤ ∑ i∈Ico 70 154,runFastSpatial i :=
  @append_fast_cost 70 150 4 3609852574 275444192 (by decide) prefix150 fast150

private theorem fast154 : 274807331 ≤ fastSpatialGroup 154 4 := by decide +kernel

private theorem prefix158 : 4160104097 ≤ ∑ i∈Ico 70 158,runFastSpatial i :=
  @append_fast_cost 70 154 4 3885296766 274807331 (by decide) prefix154 fast154

private theorem fast158 : 320098826 ≤ fastSpatialGroup 158 4 := by decide +kernel

private theorem prefix162 : 4480202923 ≤ ∑ i∈Ico 70 162,runFastSpatial i :=
  @append_fast_cost 70 158 4 4160104097 320098826 (by decide) prefix158 fast158

private theorem fast162 : 369324681 ≤ fastSpatialGroup 162 4 := by decide +kernel

private theorem prefix166 : 4849527604 ≤ ∑ i∈Ico 70 166,runFastSpatial i :=
  @append_fast_cost 70 162 4 4480202923 369324681 (by decide) prefix162 fast162

private theorem fast166 : 383651323 ≤ fastSpatialGroup 166 4 := by decide +kernel

private theorem prefix170 : 5233178927 ≤ ∑ i∈Ico 70 170,runFastSpatial i :=
  @append_fast_cost 70 166 4 4849527604 383651323 (by decide) prefix166 fast166

private theorem fast170 : 436585984 ≤ fastSpatialGroup 170 4 := by decide +kernel

private theorem prefix174 : 5669764911 ≤ ∑ i∈Ico 70 174,runFastSpatial i :=
  @append_fast_cost 70 170 4 5233178927 436585984 (by decide) prefix170 fast170

private theorem fast174 : 431434606 ≤ fastSpatialGroup 174 4 := by decide +kernel

private theorem prefix178 : 6101199517 ≤ ∑ i∈Ico 70 178,runFastSpatial i :=
  @append_fast_cost 70 174 4 5669764911 431434606 (by decide) prefix174 fast174

private theorem fast178 : 424138984 ≤ fastSpatialGroup 178 4 := by decide +kernel

private theorem prefix182 : 6525338501 ≤ ∑ i∈Ico 70 182,runFastSpatial i :=
  @append_fast_cost 70 178 4 6101199517 424138984 (by decide) prefix178 fast178

private theorem fast182 : 415842458 ≤ fastSpatialGroup 182 4 := by decide +kernel

private theorem prefix186 : 6941180959 ≤ ∑ i∈Ico 70 186,runFastSpatial i :=
  @append_fast_cost 70 182 4 6525338501 415842458 (by decide) prefix182 fast182

private theorem fast186 : 445728048 ≤ fastSpatialGroup 186 4 := by decide +kernel

private theorem prefix190 : 7386909007 ≤ ∑ i∈Ico 70 190,runFastSpatial i :=
  @append_fast_cost 70 186 4 6941180959 445728048 (by decide) prefix186 fast186

private theorem fast190 : 319810128 ≤ fastSpatialGroup 190 4 := by decide +kernel

private theorem prefix194 : 7706719135 ≤ ∑ i∈Ico 70 194,runFastSpatial i :=
  @append_fast_cost 70 190 4 7386909007 319810128 (by decide) prefix190 fast190

private theorem fast194 : 467018818 ≤ fastSpatialGroup 194 4 := by decide +kernel

private theorem prefix198 : 8173737953 ≤ ∑ i∈Ico 70 198,runFastSpatial i :=
  @append_fast_cost 70 194 4 7706719135 467018818 (by decide) prefix194 fast194

private theorem fast198 : 360617014 ≤ fastSpatialGroup 198 4 := by decide +kernel

private theorem prefix202 : 8534354967 ≤ ∑ i∈Ico 70 202,runFastSpatial i :=
  @append_fast_cost 70 198 4 8173737953 360617014 (by decide) prefix198 fast198

private theorem fast202 : 398134389 ≤ fastSpatialGroup 202 4 := by decide +kernel

private theorem prefix206 : 8932489356 ≤ ∑ i∈Ico 70 206,runFastSpatial i :=
  @append_fast_cost 70 202 4 8534354967 398134389 (by decide) prefix202 fast202

private theorem fast206 : 410102523 ≤ fastSpatialGroup 206 4 := by decide +kernel

private theorem prefix210 : 9342591879 ≤ ∑ i∈Ico 70 210,runFastSpatial i :=
  @append_fast_cost 70 206 4 8932489356 410102523 (by decide) prefix206 fast206

private theorem fast210 : 406355074 ≤ fastSpatialGroup 210 4 := by decide +kernel

private theorem prefix214 : 9748946953 ≤ ∑ i∈Ico 70 214,runFastSpatial i :=
  @append_fast_cost 70 210 4 9342591879 406355074 (by decide) prefix210 fast210

private theorem fast214 : 361492698 ≤ fastSpatialGroup 214 4 := by decide +kernel

private theorem prefix218 : 10110439651 ≤ ∑ i∈Ico 70 218,runFastSpatial i :=
  @append_fast_cost 70 214 4 9748946953 361492698 (by decide) prefix214 fast214

private theorem fast218 : 350128318 ≤ fastSpatialGroup 218 4 := by decide +kernel

private theorem prefix222 : 10460567969 ≤ ∑ i∈Ico 70 222,runFastSpatial i :=
  @append_fast_cost 70 218 4 10110439651 350128318 (by decide) prefix218 fast218

private theorem fast222 : 418819659 ≤ fastSpatialGroup 222 4 := by decide +kernel

private theorem prefix226 : 10879387628 ≤ ∑ i∈Ico 70 226,runFastSpatial i :=
  @append_fast_cost 70 222 4 10460567969 418819659 (by decide) prefix222 fast222

private theorem fast226 : 350485872 ≤ fastSpatialGroup 226 4 := by decide +kernel

private theorem prefix230 : 11229873500 ≤ ∑ i∈Ico 70 230,runFastSpatial i :=
  @append_fast_cost 70 226 4 10879387628 350485872 (by decide) prefix226 fast226

private theorem fast230 : 372591368 ≤ fastSpatialGroup 230 4 := by decide +kernel

private theorem prefix234 : 11602464868 ≤ ∑ i∈Ico 70 234,runFastSpatial i :=
  @append_fast_cost 70 230 4 11229873500 372591368 (by decide) prefix230 fast230

private theorem fast234 : 305296795 ≤ fastSpatialGroup 234 4 := by decide +kernel

private theorem prefix238 : 11907761663 ≤ ∑ i∈Ico 70 238,runFastSpatial i :=
  @append_fast_cost 70 234 4 11602464868 305296795 (by decide) prefix234 fast234

private theorem fast238 : 411421632 ≤ fastSpatialGroup 238 4 := by decide +kernel

private theorem prefix242 : 12319183295 ≤ ∑ i∈Ico 70 242,runFastSpatial i :=
  @append_fast_cost 70 238 4 11907761663 411421632 (by decide) prefix238 fast238

private theorem fast242 : 311167651 ≤ fastSpatialGroup 242 4 := by decide +kernel

private theorem prefix246 : 12630350946 ≤ ∑ i∈Ico 70 246,runFastSpatial i :=
  @append_fast_cost 70 242 4 12319183295 311167651 (by decide) prefix242 fast242

private theorem fast246 : 357393802 ≤ fastSpatialGroup 246 4 := by decide +kernel

private theorem prefix250 : 12987744748 ≤ ∑ i∈Ico 70 250,runFastSpatial i :=
  @append_fast_cost 70 246 4 12630350946 357393802 (by decide) prefix246 fast246

private theorem fast250 : 334828959 ≤ fastSpatialGroup 250 4 := by decide +kernel

private theorem prefix254 : 13322573707 ≤ ∑ i∈Ico 70 254,runFastSpatial i :=
  @append_fast_cost 70 250 4 12987744748 334828959 (by decide) prefix250 fast250

private theorem fast254 : 371816537 ≤ fastSpatialGroup 254 4 := by decide +kernel

private theorem prefix258 : 13694390244 ≤ ∑ i∈Ico 70 258,runFastSpatial i :=
  @append_fast_cost 70 254 4 13322573707 371816537 (by decide) prefix254 fast254

private theorem fast258 : 277635112 ≤ fastSpatialGroup 258 4 := by decide +kernel

private theorem prefix262 : 13972025356 ≤ ∑ i∈Ico 70 262,runFastSpatial i :=
  @append_fast_cost 70 258 4 13694390244 277635112 (by decide) prefix258 fast258

private theorem fast262 : 359889155 ≤ fastSpatialGroup 262 4 := by decide +kernel

private theorem prefix266 : 14331914511 ≤ ∑ i∈Ico 70 266,runFastSpatial i :=
  @append_fast_cost 70 262 4 13972025356 359889155 (by decide) prefix262 fast262

private theorem fast266 : 229077195 ≤ fastSpatialGroup 266 4 := by decide +kernel

private theorem prefix270 : 14560991706 ≤ ∑ i∈Ico 70 270,runFastSpatial i :=
  @append_fast_cost 70 266 4 14331914511 229077195 (by decide) prefix266 fast266

private theorem fast270 : 206569464 ≤ fastSpatialGroup 270 4 := by decide +kernel

private theorem prefix274 : 14767561170 ≤ ∑ i∈Ico 70 274,runFastSpatial i :=
  @append_fast_cost 70 270 4 14560991706 206569464 (by decide) prefix270 fast270

private theorem fast274 : 44401616 ≤ fastSpatialGroup 274 4 := by decide +kernel

private theorem prefix278 : 14811962786 ≤ ∑ i∈Ico 70 278,runFastSpatial i :=
  @append_fast_cost 70 274 4 14767561170 44401616 (by decide) prefix274 fast274

private theorem fast278 : 164631114 ≤ fastSpatialGroup 278 4 := by decide +kernel

private theorem prefix282 : 14976593900 ≤ ∑ i∈Ico 70 282,runFastSpatial i :=
  @append_fast_cost 70 278 4 14811962786 164631114 (by decide) prefix278 fast278

private theorem fast282 : 621325868 ≤ fastSpatialGroup 282 4 := by decide +kernel

private theorem prefix286 : 15597919768 ≤ ∑ i∈Ico 70 286,runFastSpatial i :=
  @append_fast_cost 70 282 4 14976593900 621325868 (by decide) prefix282 fast282

private theorem fast286 : 1238984736 ≤ fastSpatialGroup 286 4 := by decide +kernel

private theorem prefix290 : 16836904504 ≤ ∑ i∈Ico 70 290,runFastSpatial i :=
  @append_fast_cost 70 286 4 15597919768 1238984736 (by decide) prefix286 fast286

private theorem fast290 : 1333269742 ≤ fastSpatialGroup 290 4 := by decide +kernel

private theorem prefix294 : 18170174246 ≤ ∑ i∈Ico 70 294,runFastSpatial i :=
  @append_fast_cost 70 290 4 16836904504 1333269742 (by decide) prefix290 fast290

private theorem fast294 : 1329386490 ≤ fastSpatialGroup 294 4 := by decide +kernel

private theorem prefix298 : 19499560736 ≤ ∑ i∈Ico 70 298,runFastSpatial i :=
  @append_fast_cost 70 294 4 18170174246 1329386490 (by decide) prefix294 fast294

private theorem fast298 : 1463423396 ≤ fastSpatialGroup 298 4 := by decide +kernel

private theorem prefix302 : 20962984132 ≤ ∑ i∈Ico 70 302,runFastSpatial i :=
  @append_fast_cost 70 298 4 19499560736 1463423396 (by decide) prefix298 fast298

private theorem fast302 : 1855067433 ≤ fastSpatialGroup 302 4 := by decide +kernel

private theorem prefix306 : 22818051565 ≤ ∑ i∈Ico 70 306,runFastSpatial i :=
  @append_fast_cost 70 302 4 20962984132 1855067433 (by decide) prefix302 fast302

private theorem fast306 : 1851650212 ≤ fastSpatialGroup 306 4 := by decide +kernel

private theorem prefix310 : 24669701777 ≤ ∑ i∈Ico 70 310,runFastSpatial i :=
  @append_fast_cost 70 306 4 22818051565 1851650212 (by decide) prefix306 fast306

private theorem fast310 : 2065086417 ≤ fastSpatialGroup 310 4 := by decide +kernel

private theorem prefix314 : 26734788194 ≤ ∑ i∈Ico 70 314,runFastSpatial i :=
  @append_fast_cost 70 310 4 24669701777 2065086417 (by decide) prefix310 fast310

private theorem fast314 : 2624059648 ≤ fastSpatialGroup 314 4 := by decide +kernel

private theorem prefix318 : 29358847842 ≤ ∑ i∈Ico 70 318,runFastSpatial i :=
  @append_fast_cost 70 314 4 26734788194 2624059648 (by decide) prefix314 fast314

private theorem fast318 : 2684225721 ≤ fastSpatialGroup 318 4 := by decide +kernel

private theorem prefix322 : 32043073563 ≤ ∑ i∈Ico 70 322,runFastSpatial i :=
  @append_fast_cost 70 318 4 29358847842 2684225721 (by decide) prefix318 fast318

private theorem fast322 : 3492619785 ≤ fastSpatialGroup 322 4 := by decide +kernel

private theorem prefix326 : 35535693348 ≤ ∑ i∈Ico 70 326,runFastSpatial i :=
  @append_fast_cost 70 322 4 32043073563 3492619785 (by decide) prefix322 fast322

private theorem fast326 : 2558163165 ≤ fastSpatialGroup 326 3 := by decide +kernel

private theorem prefix329 : 38093856513 ≤ ∑ i∈Ico 70 329,runFastSpatial i :=
  @append_fast_cost 70 326 3 35535693348 2558163165 (by decide) prefix326 fast326

theorem runFastSpatial_total : 38090000000 ≤ ∑ i∈Ico 70 329,runFastSpatial i :=
  (by decide : 38090000000 ≤ 38093856513).trans prefix329

#print axioms runFastSpatial_total

end OppermannP2.D9Terminal.H710
