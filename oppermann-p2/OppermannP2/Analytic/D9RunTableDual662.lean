import OppermannP2.Analytic.D9RunDualReceipts
import OppermannP2.Analytic.D9RunTableFast662

namespace OppermannP2.D9Terminal.H662

open Finset BrunBudget D9CoarseProfile

set_option maxRecDepth 50000
set_option maxHeartbeats 0
set_option Elab.async false

def runFastSpatial (i : ℕ) : ℕ :=
  RunReceipt.fastSpatialWord Registry662.packedPrice anchor i (runReceipts i)

private def fastSpatialGroup (start count : ℕ) : ℕ :=
  ((List.range' start count).map runFastSpatial).sum

private theorem append_fast_cost {start mid count x y : ℕ} (left : start ≤ mid)
    (lower : x ≤ ∑ i∈Ico start mid,runFastSpatial i) (added : y ≤ fastSpatialGroup mid count) :
    x+y ≤ ∑ i∈Ico start (mid+count),runFastSpatial i := by
  rw [←sum_Ico_consecutive runFastSpatial left (Nat.le_add_right _ _)]
  apply Nat.add_le_add lower
  rw [←List.toFinset_range'_1,List.sum_toFinset _ List.nodup_range',←fastSpatialGroup]
  exact added


private theorem fast70 : 263050214 ≤ fastSpatialGroup 70 4 := by decide +kernel

private theorem prefix74 : 263050214 ≤ ∑ i∈Ico 70 74,runFastSpatial i :=
  @append_fast_cost 70 70 4 0 263050214 (by decide) (by simp only [Ico_self,sum_empty,le_refl]) fast70

private theorem fast74 : 303384486 ≤ fastSpatialGroup 74 4 := by decide +kernel

private theorem prefix78 : 566434700 ≤ ∑ i∈Ico 70 78,runFastSpatial i :=
  @append_fast_cost 70 74 4 263050214 303384486 (by decide) prefix74 fast74

private theorem fast78 : 299508297 ≤ fastSpatialGroup 78 4 := by decide +kernel

private theorem prefix82 : 865942997 ≤ ∑ i∈Ico 70 82,runFastSpatial i :=
  @append_fast_cost 70 78 4 566434700 299508297 (by decide) prefix78 fast78

private theorem fast82 : 295950755 ≤ fastSpatialGroup 82 4 := by decide +kernel

private theorem prefix86 : 1161893752 ≤ ∑ i∈Ico 70 86,runFastSpatial i :=
  @append_fast_cost 70 82 4 865942997 295950755 (by decide) prefix82 fast82

private theorem fast86 : 292666225 ≤ fastSpatialGroup 86 4 := by decide +kernel

private theorem prefix90 : 1454559977 ≤ ∑ i∈Ico 70 90,runFastSpatial i :=
  @append_fast_cost 70 86 4 1161893752 292666225 (by decide) prefix86 fast86

private theorem fast90 : 289750249 ≤ fastSpatialGroup 90 4 := by decide +kernel

private theorem prefix94 : 1744310226 ≤ ∑ i∈Ico 70 94,runFastSpatial i :=
  @append_fast_cost 70 90 4 1454559977 289750249 (by decide) prefix90 fast90

private theorem fast94 : 289696944 ≤ fastSpatialGroup 94 4 := by decide +kernel

private theorem prefix98 : 2034007170 ≤ ∑ i∈Ico 70 98,runFastSpatial i :=
  @append_fast_cost 70 94 4 1744310226 289696944 (by decide) prefix94 fast94

private theorem fast98 : 196784551 ≤ fastSpatialGroup 98 4 := by decide +kernel

private theorem prefix102 : 2230791721 ≤ ∑ i∈Ico 70 102,runFastSpatial i :=
  @append_fast_cost 70 98 4 2034007170 196784551 (by decide) prefix98 fast98

private theorem fast102 : 149766377 ≤ fastSpatialGroup 102 4 := by decide +kernel

private theorem prefix106 : 2380558098 ≤ ∑ i∈Ico 70 106,runFastSpatial i :=
  @append_fast_cost 70 102 4 2230791721 149766377 (by decide) prefix102 fast102

private theorem fast106 : 151301536 ≤ fastSpatialGroup 106 4 := by decide +kernel

private theorem prefix110 : 2531859634 ≤ ∑ i∈Ico 70 110,runFastSpatial i :=
  @append_fast_cost 70 106 4 2380558098 151301536 (by decide) prefix106 fast106

private theorem fast110 : 166194014 ≤ fastSpatialGroup 110 4 := by decide +kernel

private theorem prefix114 : 2698053648 ≤ ∑ i∈Ico 70 114,runFastSpatial i :=
  @append_fast_cost 70 110 4 2531859634 166194014 (by decide) prefix110 fast110

private theorem fast114 : 199678830 ≤ fastSpatialGroup 114 4 := by decide +kernel

private theorem prefix118 : 2897732478 ≤ ∑ i∈Ico 70 118,runFastSpatial i :=
  @append_fast_cost 70 114 4 2698053648 199678830 (by decide) prefix114 fast114

private theorem fast118 : 213652150 ≤ fastSpatialGroup 118 4 := by decide +kernel

private theorem prefix122 : 3111384628 ≤ ∑ i∈Ico 70 122,runFastSpatial i :=
  @append_fast_cost 70 118 4 2897732478 213652150 (by decide) prefix118 fast118

private theorem fast122 : 247210484 ≤ fastSpatialGroup 122 4 := by decide +kernel

private theorem prefix126 : 3358595112 ≤ ∑ i∈Ico 70 126,runFastSpatial i :=
  @append_fast_cost 70 122 4 3111384628 247210484 (by decide) prefix122 fast122

private theorem fast126 : 256287885 ≤ fastSpatialGroup 126 4 := by decide +kernel

private theorem prefix130 : 3614882997 ≤ ∑ i∈Ico 70 130,runFastSpatial i :=
  @append_fast_cost 70 126 4 3358595112 256287885 (by decide) prefix126 fast126

private theorem fast130 : 284758779 ≤ fastSpatialGroup 130 4 := by decide +kernel

private theorem prefix134 : 3899641776 ≤ ∑ i∈Ico 70 134,runFastSpatial i :=
  @append_fast_cost 70 130 4 3614882997 284758779 (by decide) prefix130 fast130

private theorem fast134 : 336395262 ≤ fastSpatialGroup 134 4 := by decide +kernel

private theorem prefix138 : 4236037038 ≤ ∑ i∈Ico 70 138,runFastSpatial i :=
  @append_fast_cost 70 134 4 3899641776 336395262 (by decide) prefix134 fast134

private theorem fast138 : 346956859 ≤ fastSpatialGroup 138 4 := by decide +kernel

private theorem prefix142 : 4582993897 ≤ ∑ i∈Ico 70 142,runFastSpatial i :=
  @append_fast_cost 70 138 4 4236037038 346956859 (by decide) prefix138 fast138

private theorem fast142 : 345213636 ≤ fastSpatialGroup 142 4 := by decide +kernel

private theorem prefix146 : 4928207533 ≤ ∑ i∈Ico 70 146,runFastSpatial i :=
  @append_fast_cost 70 142 4 4582993897 345213636 (by decide) prefix142 fast142

private theorem fast146 : 398582304 ≤ fastSpatialGroup 146 4 := by decide +kernel

private theorem prefix150 : 5326789837 ≤ ∑ i∈Ico 70 150,runFastSpatial i :=
  @append_fast_cost 70 146 4 4928207533 398582304 (by decide) prefix146 fast146

private theorem fast150 : 400187449 ≤ fastSpatialGroup 150 4 := by decide +kernel

private theorem prefix154 : 5726977286 ≤ ∑ i∈Ico 70 154,runFastSpatial i :=
  @append_fast_cost 70 150 4 5326789837 400187449 (by decide) prefix150 fast150

private theorem fast154 : 383875018 ≤ fastSpatialGroup 154 4 := by decide +kernel

private theorem prefix158 : 6110852304 ≤ ∑ i∈Ico 70 158,runFastSpatial i :=
  @append_fast_cost 70 154 4 5726977286 383875018 (by decide) prefix154 fast154

private theorem fast158 : 377031382 ≤ fastSpatialGroup 158 4 := by decide +kernel

private theorem prefix162 : 6487883686 ≤ ∑ i∈Ico 70 162,runFastSpatial i :=
  @append_fast_cost 70 158 4 6110852304 377031382 (by decide) prefix158 fast158

private theorem fast162 : 380157062 ≤ fastSpatialGroup 162 4 := by decide +kernel

private theorem prefix166 : 6868040748 ≤ ∑ i∈Ico 70 166,runFastSpatial i :=
  @append_fast_cost 70 162 4 6487883686 380157062 (by decide) prefix162 fast162

private theorem fast166 : 370667182 ≤ fastSpatialGroup 166 4 := by decide +kernel

private theorem prefix170 : 7238707930 ≤ ∑ i∈Ico 70 170,runFastSpatial i :=
  @append_fast_cost 70 166 4 6868040748 370667182 (by decide) prefix166 fast166

private theorem fast170 : 375484157 ≤ fastSpatialGroup 170 4 := by decide +kernel

private theorem prefix174 : 7614192087 ≤ ∑ i∈Ico 70 174,runFastSpatial i :=
  @append_fast_cost 70 170 4 7238707930 375484157 (by decide) prefix170 fast170

private theorem fast174 : 400250263 ≤ fastSpatialGroup 174 4 := by decide +kernel

private theorem prefix178 : 8014442350 ≤ ∑ i∈Ico 70 178,runFastSpatial i :=
  @append_fast_cost 70 174 4 7614192087 400250263 (by decide) prefix174 fast174

private theorem fast178 : 358480231 ≤ fastSpatialGroup 178 4 := by decide +kernel

private theorem prefix182 : 8372922581 ≤ ∑ i∈Ico 70 182,runFastSpatial i :=
  @append_fast_cost 70 178 4 8014442350 358480231 (by decide) prefix178 fast178

private theorem fast182 : 343566814 ≤ fastSpatialGroup 182 4 := by decide +kernel

private theorem prefix186 : 8716489395 ≤ ∑ i∈Ico 70 186,runFastSpatial i :=
  @append_fast_cost 70 182 4 8372922581 343566814 (by decide) prefix182 fast182

private theorem fast186 : 395577438 ≤ fastSpatialGroup 186 4 := by decide +kernel

private theorem prefix190 : 9112066833 ≤ ∑ i∈Ico 70 190,runFastSpatial i :=
  @append_fast_cost 70 186 4 8716489395 395577438 (by decide) prefix186 fast186

private theorem fast190 : 339649151 ≤ fastSpatialGroup 190 4 := by decide +kernel

private theorem prefix194 : 9451715984 ≤ ∑ i∈Ico 70 194,runFastSpatial i :=
  @append_fast_cost 70 190 4 9112066833 339649151 (by decide) prefix190 fast190

private theorem fast194 : 405810087 ≤ fastSpatialGroup 194 4 := by decide +kernel

private theorem prefix198 : 9857526071 ≤ ∑ i∈Ico 70 198,runFastSpatial i :=
  @append_fast_cost 70 194 4 9451715984 405810087 (by decide) prefix194 fast194

private theorem fast198 : 325896369 ≤ fastSpatialGroup 198 4 := by decide +kernel

private theorem prefix202 : 10183422440 ≤ ∑ i∈Ico 70 202,runFastSpatial i :=
  @append_fast_cost 70 198 4 9857526071 325896369 (by decide) prefix198 fast198

private theorem fast202 : 362622006 ≤ fastSpatialGroup 202 4 := by decide +kernel

private theorem prefix206 : 10546044446 ≤ ∑ i∈Ico 70 206,runFastSpatial i :=
  @append_fast_cost 70 202 4 10183422440 362622006 (by decide) prefix202 fast202

private theorem fast206 : 282938551 ≤ fastSpatialGroup 206 4 := by decide +kernel

private theorem prefix210 : 10828982997 ≤ ∑ i∈Ico 70 210,runFastSpatial i :=
  @append_fast_cost 70 206 4 10546044446 282938551 (by decide) prefix206 fast206

private theorem fast210 : 371300199 ≤ fastSpatialGroup 210 4 := by decide +kernel

private theorem prefix214 : 11200283196 ≤ ∑ i∈Ico 70 214,runFastSpatial i :=
  @append_fast_cost 70 210 4 10828982997 371300199 (by decide) prefix210 fast210

private theorem fast214 : 366903269 ≤ fastSpatialGroup 214 4 := by decide +kernel

private theorem prefix218 : 11567186465 ≤ ∑ i∈Ico 70 218,runFastSpatial i :=
  @append_fast_cost 70 214 4 11200283196 366903269 (by decide) prefix214 fast214

private theorem fast218 : 353640441 ≤ fastSpatialGroup 218 4 := by decide +kernel

private theorem prefix222 : 11920826906 ≤ ∑ i∈Ico 70 222,runFastSpatial i :=
  @append_fast_cost 70 218 4 11567186465 353640441 (by decide) prefix218 fast218

private theorem fast222 : 360741965 ≤ fastSpatialGroup 222 4 := by decide +kernel

private theorem prefix226 : 12281568871 ≤ ∑ i∈Ico 70 226,runFastSpatial i :=
  @append_fast_cost 70 222 4 11920826906 360741965 (by decide) prefix222 fast222

private theorem fast226 : 312449471 ≤ fastSpatialGroup 226 4 := by decide +kernel

private theorem prefix230 : 12594018342 ≤ ∑ i∈Ico 70 230,runFastSpatial i :=
  @append_fast_cost 70 226 4 12281568871 312449471 (by decide) prefix226 fast226

private theorem fast230 : 322311361 ≤ fastSpatialGroup 230 4 := by decide +kernel

private theorem prefix234 : 12916329703 ≤ ∑ i∈Ico 70 234,runFastSpatial i :=
  @append_fast_cost 70 230 4 12594018342 322311361 (by decide) prefix230 fast230

private theorem fast234 : 302396288 ≤ fastSpatialGroup 234 4 := by decide +kernel

private theorem prefix238 : 13218725991 ≤ ∑ i∈Ico 70 238,runFastSpatial i :=
  @append_fast_cost 70 234 4 12916329703 302396288 (by decide) prefix234 fast234

private theorem fast238 : 347766940 ≤ fastSpatialGroup 238 4 := by decide +kernel

private theorem prefix242 : 13566492931 ≤ ∑ i∈Ico 70 242,runFastSpatial i :=
  @append_fast_cost 70 238 4 13218725991 347766940 (by decide) prefix238 fast238

private theorem fast242 : 272292953 ≤ fastSpatialGroup 242 4 := by decide +kernel

private theorem prefix246 : 13838785884 ≤ ∑ i∈Ico 70 246,runFastSpatial i :=
  @append_fast_cost 70 242 4 13566492931 272292953 (by decide) prefix242 fast242

private theorem fast246 : 270250552 ≤ fastSpatialGroup 246 4 := by decide +kernel

private theorem prefix250 : 14109036436 ≤ ∑ i∈Ico 70 250,runFastSpatial i :=
  @append_fast_cost 70 246 4 13838785884 270250552 (by decide) prefix246 fast246

private theorem fast250 : 150245761 ≤ fastSpatialGroup 250 4 := by decide +kernel

private theorem prefix254 : 14259282197 ≤ ∑ i∈Ico 70 254,runFastSpatial i :=
  @append_fast_cost 70 250 4 14109036436 150245761 (by decide) prefix250 fast250

private theorem fast254 : 53901831 ≤ fastSpatialGroup 254 4 := by decide +kernel

private theorem prefix258 : 14313184028 ≤ ∑ i∈Ico 70 258,runFastSpatial i :=
  @append_fast_cost 70 254 4 14259282197 53901831 (by decide) prefix254 fast254

private theorem fast258 : 153695122 ≤ fastSpatialGroup 258 4 := by decide +kernel

private theorem prefix262 : 14466879150 ≤ ∑ i∈Ico 70 262,runFastSpatial i :=
  @append_fast_cost 70 258 4 14313184028 153695122 (by decide) prefix258 fast258

private theorem fast262 : 606055199 ≤ fastSpatialGroup 262 4 := by decide +kernel

private theorem prefix266 : 15072934349 ≤ ∑ i∈Ico 70 266,runFastSpatial i :=
  @append_fast_cost 70 262 4 14466879150 606055199 (by decide) prefix262 fast262

private theorem fast266 : 1041031000 ≤ fastSpatialGroup 266 4 := by decide +kernel

private theorem prefix270 : 16113965349 ≤ ∑ i∈Ico 70 270,runFastSpatial i :=
  @append_fast_cost 70 266 4 15072934349 1041031000 (by decide) prefix266 fast266

private theorem fast270 : 1249797148 ≤ fastSpatialGroup 270 4 := by decide +kernel

private theorem prefix274 : 17363762497 ≤ ∑ i∈Ico 70 274,runFastSpatial i :=
  @append_fast_cost 70 270 4 16113965349 1249797148 (by decide) prefix270 fast270

private theorem fast274 : 1446528358 ≤ fastSpatialGroup 274 4 := by decide +kernel

private theorem prefix278 : 18810290855 ≤ ∑ i∈Ico 70 278,runFastSpatial i :=
  @append_fast_cost 70 274 4 17363762497 1446528358 (by decide) prefix274 fast274

private theorem fast278 : 1445248266 ≤ fastSpatialGroup 278 4 := by decide +kernel

private theorem prefix282 : 20255539121 ≤ ∑ i∈Ico 70 282,runFastSpatial i :=
  @append_fast_cost 70 278 4 18810290855 1445248266 (by decide) prefix278 fast278

private theorem fast282 : 1440275481 ≤ fastSpatialGroup 282 4 := by decide +kernel

private theorem prefix286 : 21695814602 ≤ ∑ i∈Ico 70 286,runFastSpatial i :=
  @append_fast_cost 70 282 4 20255539121 1440275481 (by decide) prefix282 fast282

private theorem fast286 : 2018548541 ≤ fastSpatialGroup 286 4 := by decide +kernel

private theorem prefix290 : 23714363143 ≤ ∑ i∈Ico 70 290,runFastSpatial i :=
  @append_fast_cost 70 286 4 21695814602 2018548541 (by decide) prefix286 fast286

private theorem fast290 : 2030521797 ≤ fastSpatialGroup 290 4 := by decide +kernel

private theorem prefix294 : 25744884940 ≤ ∑ i∈Ico 70 294,runFastSpatial i :=
  @append_fast_cost 70 290 4 23714363143 2030521797 (by decide) prefix290 fast290

private theorem fast294 : 2265778270 ≤ fastSpatialGroup 294 4 := by decide +kernel

private theorem prefix298 : 28010663210 ≤ ∑ i∈Ico 70 298,runFastSpatial i :=
  @append_fast_cost 70 294 4 25744884940 2265778270 (by decide) prefix294 fast294

private theorem fast298 : 2847100354 ≤ fastSpatialGroup 298 4 := by decide +kernel

private theorem prefix302 : 30857763564 ≤ ∑ i∈Ico 70 302,runFastSpatial i :=
  @append_fast_cost 70 298 4 28010663210 2847100354 (by decide) prefix298 fast298

private theorem fast302 : 649092333 ≤ fastSpatialGroup 302 1 := by decide +kernel

private theorem prefix303 : 31506855897 ≤ ∑ i∈Ico 70 303,runFastSpatial i :=
  @append_fast_cost 70 302 1 30857763564 649092333 (by decide) prefix302 fast302

theorem runFastSpatial_total : 31500000000 ≤ ∑ i∈Ico 70 303,runFastSpatial i :=
  (by decide : 31500000000 ≤ 31506855897).trans prefix303

#print axioms runFastSpatial_total

end OppermannP2.D9Terminal.H662
