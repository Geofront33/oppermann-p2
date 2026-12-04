import OppermannP2.Analytic.D9RunDualReceipts
import OppermannP2.Analytic.D9RunTableFast738

namespace OppermannP2.D9Terminal.H738

open Finset BrunBudget D9CoarseProfile

set_option maxRecDepth 50000
set_option maxHeartbeats 0
set_option Elab.async false

def runFastSpatial (i : ℕ) : ℕ :=
  RunReceipt.fastSpatialWord Registry738.packedPrice anchor i (runReceipts i)

private def fastSpatialGroup (start count : ℕ) : ℕ :=
  ((List.range' start count).map runFastSpatial).sum

private theorem append_fast_cost {start mid count x y : ℕ} (left : start ≤ mid)
    (lower : x ≤ ∑ i∈Ico start mid,runFastSpatial i) (added : y ≤ fastSpatialGroup mid count) :
    x+y ≤ ∑ i∈Ico start (mid+count),runFastSpatial i := by
  rw [←sum_Ico_consecutive runFastSpatial left (Nat.le_add_right _ _)]
  apply Nat.add_le_add lower
  rw [←List.toFinset_range'_1,List.sum_toFinset _ List.nodup_range',←fastSpatialGroup]
  exact added


private theorem fast70 : 112585829 ≤ fastSpatialGroup 70 4 := by decide +kernel

private theorem prefix74 : 112585829 ≤ ∑ i∈Ico 70 74,runFastSpatial i :=
  @append_fast_cost 70 70 4 0 112585829 (by decide) (by simp only [Ico_self,sum_empty,le_refl]) fast70

private theorem fast74 : 124457933 ≤ fastSpatialGroup 74 4 := by decide +kernel

private theorem prefix78 : 237043762 ≤ ∑ i∈Ico 70 78,runFastSpatial i :=
  @append_fast_cost 70 74 4 112585829 124457933 (by decide) prefix74 fast74

private theorem fast78 : 123536034 ≤ fastSpatialGroup 78 4 := by decide +kernel

private theorem prefix82 : 360579796 ≤ ∑ i∈Ico 70 82,runFastSpatial i :=
  @append_fast_cost 70 78 4 237043762 123536034 (by decide) prefix78 fast78

private theorem fast82 : 122723745 ≤ fastSpatialGroup 82 4 := by decide +kernel

private theorem prefix86 : 483303541 ≤ ∑ i∈Ico 70 86,runFastSpatial i :=
  @append_fast_cost 70 82 4 360579796 122723745 (by decide) prefix82 fast82

private theorem fast86 : 122004228 ≤ fastSpatialGroup 86 4 := by decide +kernel

private theorem prefix90 : 605307769 ≤ ∑ i∈Ico 70 90,runFastSpatial i :=
  @append_fast_cost 70 86 4 483303541 122004228 (by decide) prefix86 fast86

private theorem fast90 : 121363635 ≤ fastSpatialGroup 90 4 := by decide +kernel

private theorem prefix94 : 726671404 ≤ ∑ i∈Ico 70 94,runFastSpatial i :=
  @append_fast_cost 70 90 4 605307769 121363635 (by decide) prefix90 fast90

private theorem fast94 : 120789528 ≤ fastSpatialGroup 94 4 := by decide +kernel

private theorem prefix98 : 847460932 ≤ ∑ i∈Ico 70 98,runFastSpatial i :=
  @append_fast_cost 70 94 4 726671404 120789528 (by decide) prefix94 fast94

private theorem fast98 : 120271831 ≤ fastSpatialGroup 98 4 := by decide +kernel

private theorem prefix102 : 967732763 ≤ ∑ i∈Ico 70 102,runFastSpatial i :=
  @append_fast_cost 70 98 4 847460932 120271831 (by decide) prefix98 fast98

private theorem fast102 : 119834407 ≤ fastSpatialGroup 102 4 := by decide +kernel

private theorem prefix106 : 1087567170 ≤ ∑ i∈Ico 70 106,runFastSpatial i :=
  @append_fast_cost 70 102 4 967732763 119834407 (by decide) prefix102 fast102

private theorem fast106 : 121270516 ≤ fastSpatialGroup 106 4 := by decide +kernel

private theorem prefix110 : 1208837686 ≤ ∑ i∈Ico 70 110,runFastSpatial i :=
  @append_fast_cost 70 106 4 1087567170 121270516 (by decide) prefix106 fast106

private theorem fast110 : 96669631 ≤ fastSpatialGroup 110 4 := by decide +kernel

private theorem prefix114 : 1305507317 ≤ ∑ i∈Ico 70 114,runFastSpatial i :=
  @append_fast_cost 70 110 4 1208837686 96669631 (by decide) prefix110 fast110

private theorem fast114 : 74399711 ≤ fastSpatialGroup 114 4 := by decide +kernel

private theorem prefix118 : 1379907028 ≤ ∑ i∈Ico 70 118,runFastSpatial i :=
  @append_fast_cost 70 114 4 1305507317 74399711 (by decide) prefix114 fast114

private theorem fast118 : 77570051 ≤ fastSpatialGroup 118 4 := by decide +kernel

private theorem prefix122 : 1457477079 ≤ ∑ i∈Ico 70 122,runFastSpatial i :=
  @append_fast_cost 70 118 4 1379907028 77570051 (by decide) prefix118 fast118

private theorem fast122 : 81587740 ≤ fastSpatialGroup 122 4 := by decide +kernel

private theorem prefix126 : 1539064819 ≤ ∑ i∈Ico 70 126,runFastSpatial i :=
  @append_fast_cost 70 122 4 1457477079 81587740 (by decide) prefix122 fast122

private theorem fast126 : 89242502 ≤ fastSpatialGroup 126 4 := by decide +kernel

private theorem prefix130 : 1628307321 ≤ ∑ i∈Ico 70 130,runFastSpatial i :=
  @append_fast_cost 70 126 4 1539064819 89242502 (by decide) prefix126 fast126

private theorem fast130 : 92321477 ≤ fastSpatialGroup 130 4 := by decide +kernel

private theorem prefix134 : 1720628798 ≤ ∑ i∈Ico 70 134,runFastSpatial i :=
  @append_fast_cost 70 130 4 1628307321 92321477 (by decide) prefix130 fast130

private theorem fast134 : 108166955 ≤ fastSpatialGroup 134 4 := by decide +kernel

private theorem prefix138 : 1828795753 ≤ ∑ i∈Ico 70 138,runFastSpatial i :=
  @append_fast_cost 70 134 4 1720628798 108166955 (by decide) prefix134 fast134

private theorem fast138 : 122587763 ≤ fastSpatialGroup 138 4 := by decide +kernel

private theorem prefix142 : 1951383516 ≤ ∑ i∈Ico 70 142,runFastSpatial i :=
  @append_fast_cost 70 138 4 1828795753 122587763 (by decide) prefix138 fast138

private theorem fast142 : 147374732 ≤ fastSpatialGroup 142 4 := by decide +kernel

private theorem prefix146 : 2098758248 ≤ ∑ i∈Ico 70 146,runFastSpatial i :=
  @append_fast_cost 70 142 4 1951383516 147374732 (by decide) prefix142 fast142

private theorem fast146 : 154074998 ≤ fastSpatialGroup 146 4 := by decide +kernel

private theorem prefix150 : 2252833246 ≤ ∑ i∈Ico 70 150,runFastSpatial i :=
  @append_fast_cost 70 146 4 2098758248 154074998 (by decide) prefix146 fast146

private theorem fast150 : 161583953 ≤ fastSpatialGroup 150 4 := by decide +kernel

private theorem prefix154 : 2414417199 ≤ ∑ i∈Ico 70 154,runFastSpatial i :=
  @append_fast_cost 70 150 4 2252833246 161583953 (by decide) prefix150 fast150

private theorem fast154 : 200729409 ≤ fastSpatialGroup 154 4 := by decide +kernel

private theorem prefix158 : 2615146608 ≤ ∑ i∈Ico 70 158,runFastSpatial i :=
  @append_fast_cost 70 154 4 2414417199 200729409 (by decide) prefix154 fast154

private theorem fast158 : 213119113 ≤ fastSpatialGroup 158 4 := by decide +kernel

private theorem prefix162 : 2828265721 ≤ ∑ i∈Ico 70 162,runFastSpatial i :=
  @append_fast_cost 70 158 4 2615146608 213119113 (by decide) prefix158 fast158

private theorem fast162 : 246557205 ≤ fastSpatialGroup 162 4 := by decide +kernel

private theorem prefix166 : 3074822926 ≤ ∑ i∈Ico 70 166,runFastSpatial i :=
  @append_fast_cost 70 162 4 2828265721 246557205 (by decide) prefix162 fast162

private theorem fast166 : 287630619 ≤ fastSpatialGroup 166 4 := by decide +kernel

private theorem prefix170 : 3362453545 ≤ ∑ i∈Ico 70 170,runFastSpatial i :=
  @append_fast_cost 70 166 4 3074822926 287630619 (by decide) prefix166 fast166

private theorem fast170 : 287168939 ≤ fastSpatialGroup 170 4 := by decide +kernel

private theorem prefix174 : 3649622484 ≤ ∑ i∈Ico 70 174,runFastSpatial i :=
  @append_fast_cost 70 170 4 3362453545 287168939 (by decide) prefix170 fast170

private theorem fast174 : 331796137 ≤ fastSpatialGroup 174 4 := by decide +kernel

private theorem prefix178 : 3981418621 ≤ ∑ i∈Ico 70 178,runFastSpatial i :=
  @append_fast_cost 70 174 4 3649622484 331796137 (by decide) prefix174 fast174

private theorem fast178 : 355698009 ≤ fastSpatialGroup 178 4 := by decide +kernel

private theorem prefix182 : 4337116630 ≤ ∑ i∈Ico 70 182,runFastSpatial i :=
  @append_fast_cost 70 178 4 3981418621 355698009 (by decide) prefix178 fast178

private theorem fast182 : 394047122 ≤ fastSpatialGroup 182 4 := by decide +kernel

private theorem prefix186 : 4731163752 ≤ ∑ i∈Ico 70 186,runFastSpatial i :=
  @append_fast_cost 70 182 4 4337116630 394047122 (by decide) prefix182 fast182

private theorem fast186 : 396552339 ≤ fastSpatialGroup 186 4 := by decide +kernel

private theorem prefix190 : 5127716091 ≤ ∑ i∈Ico 70 190,runFastSpatial i :=
  @append_fast_cost 70 186 4 4731163752 396552339 (by decide) prefix186 fast186

private theorem fast190 : 404323822 ≤ fastSpatialGroup 190 4 := by decide +kernel

private theorem prefix194 : 5532039913 ≤ ∑ i∈Ico 70 194,runFastSpatial i :=
  @append_fast_cost 70 190 4 5127716091 404323822 (by decide) prefix190 fast190

private theorem fast194 : 375858752 ≤ fastSpatialGroup 194 4 := by decide +kernel

private theorem prefix198 : 5907898665 ≤ ∑ i∈Ico 70 198,runFastSpatial i :=
  @append_fast_cost 70 194 4 5532039913 375858752 (by decide) prefix194 fast194

private theorem fast198 : 403337798 ≤ fastSpatialGroup 198 4 := by decide +kernel

private theorem prefix202 : 6311236463 ≤ ∑ i∈Ico 70 202,runFastSpatial i :=
  @append_fast_cost 70 198 4 5907898665 403337798 (by decide) prefix198 fast198

private theorem fast202 : 387750894 ≤ fastSpatialGroup 202 4 := by decide +kernel

private theorem prefix206 : 6698987357 ≤ ∑ i∈Ico 70 206,runFastSpatial i :=
  @append_fast_cost 70 202 4 6311236463 387750894 (by decide) prefix202 fast202

private theorem fast206 : 337213319 ≤ fastSpatialGroup 206 4 := by decide +kernel

private theorem prefix210 : 7036200676 ≤ ∑ i∈Ico 70 210,runFastSpatial i :=
  @append_fast_cost 70 206 4 6698987357 337213319 (by decide) prefix206 fast206

private theorem fast210 : 397593979 ≤ fastSpatialGroup 210 4 := by decide +kernel

private theorem prefix214 : 7433794655 ≤ ∑ i∈Ico 70 214,runFastSpatial i :=
  @append_fast_cost 70 210 4 7036200676 397593979 (by decide) prefix210 fast210

private theorem fast214 : 353965640 ≤ fastSpatialGroup 214 4 := by decide +kernel

private theorem prefix218 : 7787760295 ≤ ∑ i∈Ico 70 218,runFastSpatial i :=
  @append_fast_cost 70 214 4 7433794655 353965640 (by decide) prefix214 fast214

private theorem fast218 : 342529888 ≤ fastSpatialGroup 218 4 := by decide +kernel

private theorem prefix222 : 8130290183 ≤ ∑ i∈Ico 70 222,runFastSpatial i :=
  @append_fast_cost 70 218 4 7787760295 342529888 (by decide) prefix218 fast218

private theorem fast222 : 410541805 ≤ fastSpatialGroup 222 4 := by decide +kernel

private theorem prefix226 : 8540831988 ≤ ∑ i∈Ico 70 226,runFastSpatial i :=
  @append_fast_cost 70 222 4 8130290183 410541805 (by decide) prefix222 fast222

private theorem fast226 : 344810606 ≤ fastSpatialGroup 226 4 := by decide +kernel

private theorem prefix230 : 8885642594 ≤ ∑ i∈Ico 70 230,runFastSpatial i :=
  @append_fast_cost 70 226 4 8540831988 344810606 (by decide) prefix226 fast226

private theorem fast230 : 367155621 ≤ fastSpatialGroup 230 4 := by decide +kernel

private theorem prefix234 : 9252798215 ≤ ∑ i∈Ico 70 234,runFastSpatial i :=
  @append_fast_cost 70 230 4 8885642594 367155621 (by decide) prefix230 fast230

private theorem fast234 : 300601310 ≤ fastSpatialGroup 234 4 := by decide +kernel

private theorem prefix238 : 9553399525 ≤ ∑ i∈Ico 70 238,runFastSpatial i :=
  @append_fast_cost 70 234 4 9252798215 300601310 (by decide) prefix234 fast234

private theorem fast238 : 405788142 ≤ fastSpatialGroup 238 4 := by decide +kernel

private theorem prefix242 : 9959187667 ≤ ∑ i∈Ico 70 242,runFastSpatial i :=
  @append_fast_cost 70 238 4 9553399525 405788142 (by decide) prefix238 fast238

private theorem fast242 : 308460582 ≤ fastSpatialGroup 242 4 := by decide +kernel

private theorem prefix246 : 10267648249 ≤ ∑ i∈Ico 70 246,runFastSpatial i :=
  @append_fast_cost 70 242 4 9959187667 308460582 (by decide) prefix242 fast242

private theorem fast246 : 354903251 ≤ fastSpatialGroup 246 4 := by decide +kernel

private theorem prefix250 : 10622551500 ≤ ∑ i∈Ico 70 250,runFastSpatial i :=
  @append_fast_cost 70 246 4 10267648249 354903251 (by decide) prefix246 fast246

private theorem fast250 : 333277012 ≤ fastSpatialGroup 250 4 := by decide +kernel

private theorem prefix254 : 10955828512 ≤ ∑ i∈Ico 70 254,runFastSpatial i :=
  @append_fast_cost 70 250 4 10622551500 333277012 (by decide) prefix250 fast250

private theorem fast254 : 334075363 ≤ fastSpatialGroup 254 4 := by decide +kernel

private theorem prefix258 : 11289903875 ≤ ∑ i∈Ico 70 258,runFastSpatial i :=
  @append_fast_cost 70 254 4 10955828512 334075363 (by decide) prefix254 fast254

private theorem fast258 : 288371022 ≤ fastSpatialGroup 258 4 := by decide +kernel

private theorem prefix262 : 11578274897 ≤ ∑ i∈Ico 70 262,runFastSpatial i :=
  @append_fast_cost 70 258 4 11289903875 288371022 (by decide) prefix258 fast258

private theorem fast262 : 322292496 ≤ fastSpatialGroup 262 4 := by decide +kernel

private theorem prefix266 : 11900567393 ≤ ∑ i∈Ico 70 266,runFastSpatial i :=
  @append_fast_cost 70 262 4 11578274897 322292496 (by decide) prefix262 fast262

private theorem fast266 : 330453823 ≤ fastSpatialGroup 266 4 := by decide +kernel

private theorem prefix270 : 12231021216 ≤ ∑ i∈Ico 70 270,runFastSpatial i :=
  @append_fast_cost 70 266 4 11900567393 330453823 (by decide) prefix266 fast266

private theorem fast270 : 308354263 ≤ fastSpatialGroup 270 4 := by decide +kernel

private theorem prefix274 : 12539375479 ≤ ∑ i∈Ico 70 274,runFastSpatial i :=
  @append_fast_cost 70 270 4 12231021216 308354263 (by decide) prefix270 fast270

private theorem fast274 : 242921631 ≤ fastSpatialGroup 274 4 := by decide +kernel

private theorem prefix278 : 12782297110 ≤ ∑ i∈Ico 70 278,runFastSpatial i :=
  @append_fast_cost 70 274 4 12539375479 242921631 (by decide) prefix274 fast274

private theorem fast278 : 247464023 ≤ fastSpatialGroup 278 4 := by decide +kernel

private theorem prefix282 : 13029761133 ≤ ∑ i∈Ico 70 282,runFastSpatial i :=
  @append_fast_cost 70 278 4 12782297110 247464023 (by decide) prefix278 fast278

private theorem fast282 : 120140706 ≤ fastSpatialGroup 282 4 := by decide +kernel

private theorem prefix286 : 13149901839 ≤ ∑ i∈Ico 70 286,runFastSpatial i :=
  @append_fast_cost 70 282 4 13029761133 120140706 (by decide) prefix282 fast282

private theorem fast286 : 35568112 ≤ fastSpatialGroup 286 4 := by decide +kernel

private theorem prefix290 : 13185469951 ≤ ∑ i∈Ico 70 290,runFastSpatial i :=
  @append_fast_cost 70 286 4 13149901839 35568112 (by decide) prefix286 fast286

private theorem fast290 : 154716490 ≤ fastSpatialGroup 290 4 := by decide +kernel

private theorem prefix294 : 13340186441 ≤ ∑ i∈Ico 70 294,runFastSpatial i :=
  @append_fast_cost 70 290 4 13185469951 154716490 (by decide) prefix290 fast290

private theorem fast294 : 719747333 ≤ fastSpatialGroup 294 4 := by decide +kernel

private theorem prefix298 : 14059933774 ≤ ∑ i∈Ico 70 298,runFastSpatial i :=
  @append_fast_cost 70 294 4 13340186441 719747333 (by decide) prefix294 fast294

private theorem fast298 : 1240366955 ≤ fastSpatialGroup 298 4 := by decide +kernel

private theorem prefix302 : 15300300729 ≤ ∑ i∈Ico 70 302,runFastSpatial i :=
  @append_fast_cost 70 298 4 14059933774 1240366955 (by decide) prefix298 fast298

private theorem fast302 : 1234384910 ≤ fastSpatialGroup 302 4 := by decide +kernel

private theorem prefix306 : 16534685639 ≤ ∑ i∈Ico 70 306,runFastSpatial i :=
  @append_fast_cost 70 302 4 15300300729 1234384910 (by decide) prefix302 fast302

private theorem fast306 : 1229000043 ≤ fastSpatialGroup 306 4 := by decide +kernel

private theorem prefix310 : 17763685682 ≤ ∑ i∈Ico 70 310,runFastSpatial i :=
  @append_fast_cost 70 306 4 16534685639 1229000043 (by decide) prefix306 fast306

private theorem fast310 : 1477147609 ≤ fastSpatialGroup 310 4 := by decide +kernel

private theorem prefix314 : 19240833291 ≤ ∑ i∈Ico 70 314,runFastSpatial i :=
  @append_fast_cost 70 310 4 17763685682 1477147609 (by decide) prefix310 fast310

private theorem fast314 : 1710610428 ≤ fastSpatialGroup 314 4 := by decide +kernel

private theorem prefix318 : 20951443719 ≤ ∑ i∈Ico 70 318,runFastSpatial i :=
  @append_fast_cost 70 314 4 19240833291 1710610428 (by decide) prefix314 fast314

private theorem fast318 : 1711042228 ≤ fastSpatialGroup 318 4 := by decide +kernel

private theorem prefix322 : 22662485947 ≤ ∑ i∈Ico 70 322,runFastSpatial i :=
  @append_fast_cost 70 318 4 20951443719 1711042228 (by decide) prefix318 fast318

private theorem fast322 : 1710272841 ≤ fastSpatialGroup 322 4 := by decide +kernel

private theorem prefix326 : 24372758788 ≤ ∑ i∈Ico 70 326,runFastSpatial i :=
  @append_fast_cost 70 322 4 22662485947 1710272841 (by decide) prefix322 fast322

private theorem fast326 : 2402880142 ≤ fastSpatialGroup 326 4 := by decide +kernel

private theorem prefix330 : 26775638930 ≤ ∑ i∈Ico 70 330,runFastSpatial i :=
  @append_fast_cost 70 326 4 24372758788 2402880142 (by decide) prefix326 fast326

private theorem fast330 : 2423913710 ≤ fastSpatialGroup 330 4 := by decide +kernel

private theorem prefix334 : 29199552640 ≤ ∑ i∈Ico 70 334,runFastSpatial i :=
  @append_fast_cost 70 330 4 26775638930 2423913710 (by decide) prefix330 fast330

private theorem fast334 : 2709327471 ≤ fastSpatialGroup 334 4 := by decide +kernel

private theorem prefix338 : 31908880111 ≤ ∑ i∈Ico 70 338,runFastSpatial i :=
  @append_fast_cost 70 334 4 29199552640 2709327471 (by decide) prefix334 fast334

private theorem fast338 : 3309052236 ≤ fastSpatialGroup 338 4 := by decide +kernel

private theorem prefix342 : 35217932347 ≤ ∑ i∈Ico 70 342,runFastSpatial i :=
  @append_fast_cost 70 338 4 31908880111 3309052236 (by decide) prefix338 fast338

theorem runFastSpatial_total : 35210000000 ≤ ∑ i∈Ico 70 342,runFastSpatial i :=
  (by decide : 35210000000 ≤ 35217932347).trans prefix342

#print axioms runFastSpatial_total

end OppermannP2.D9Terminal.H738
