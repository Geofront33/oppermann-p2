import OppermannP2.Analytic.D9RunDualReceipts
import OppermannP2.Analytic.D9RunTableFast726

namespace OppermannP2.D9Terminal.H726

open Finset BrunBudget D9CoarseProfile

set_option maxRecDepth 50000
set_option maxHeartbeats 0
set_option Elab.async false

def runFastSpatial (i : ℕ) : ℕ :=
  RunReceipt.fastSpatialWord Registry726.packedPrice anchor i (runReceipts i)

private def fastSpatialGroup (start count : ℕ) : ℕ :=
  ((List.range' start count).map runFastSpatial).sum

private theorem append_fast_cost {start mid count x y : ℕ} (left : start ≤ mid)
    (lower : x ≤ ∑ i∈Ico start mid,runFastSpatial i) (added : y ≤ fastSpatialGroup mid count) :
    x+y ≤ ∑ i∈Ico start (mid+count),runFastSpatial i := by
  rw [←sum_Ico_consecutive runFastSpatial left (Nat.le_add_right _ _)]
  apply Nat.add_le_add lower
  rw [←List.toFinset_range'_1,List.sum_toFinset _ List.nodup_range',←fastSpatialGroup]
  exact added


private theorem fast70 : 123653915 ≤ fastSpatialGroup 70 4 := by decide +kernel

private theorem prefix74 : 123653915 ≤ ∑ i∈Ico 70 74,runFastSpatial i :=
  @append_fast_cost 70 70 4 0 123653915 (by decide) (by simp only [Ico_self,sum_empty,le_refl]) fast70

private theorem fast74 : 136573864 ≤ fastSpatialGroup 74 4 := by decide +kernel

private theorem prefix78 : 260227779 ≤ ∑ i∈Ico 70 78,runFastSpatial i :=
  @append_fast_cost 70 74 4 123653915 136573864 (by decide) prefix74 fast74

private theorem fast78 : 135438009 ≤ fastSpatialGroup 78 4 := by decide +kernel

private theorem prefix82 : 395665788 ≤ ∑ i∈Ico 70 82,runFastSpatial i :=
  @append_fast_cost 70 78 4 260227779 135438009 (by decide) prefix78 fast78

private theorem fast82 : 134424522 ≤ fastSpatialGroup 82 4 := by decide +kernel

private theorem prefix86 : 530090310 ≤ ∑ i∈Ico 70 86,runFastSpatial i :=
  @append_fast_cost 70 82 4 395665788 134424522 (by decide) prefix82 fast82

private theorem fast86 : 133515015 ≤ fastSpatialGroup 86 4 := by decide +kernel

private theorem prefix90 : 663605325 ≤ ∑ i∈Ico 70 90,runFastSpatial i :=
  @append_fast_cost 70 86 4 530090310 133515015 (by decide) prefix86 fast86

private theorem fast90 : 132695582 ≤ fastSpatialGroup 90 4 := by decide +kernel

private theorem prefix94 : 796300907 ≤ ∑ i∈Ico 70 94,runFastSpatial i :=
  @append_fast_cost 70 90 4 663605325 132695582 (by decide) prefix90 fast90

private theorem fast94 : 131951393 ≤ fastSpatialGroup 94 4 := by decide +kernel

private theorem prefix98 : 928252300 ≤ ∑ i∈Ico 70 98,runFastSpatial i :=
  @append_fast_cost 70 94 4 796300907 131951393 (by decide) prefix94 fast94

private theorem fast98 : 131276374 ≤ fastSpatialGroup 98 4 := by decide +kernel

private theorem prefix102 : 1059528674 ≤ ∑ i∈Ico 70 102,runFastSpatial i :=
  @append_fast_cost 70 98 4 928252300 131276374 (by decide) prefix98 fast98

private theorem fast102 : 130905959 ≤ fastSpatialGroup 102 4 := by decide +kernel

private theorem prefix106 : 1190434633 ≤ ∑ i∈Ico 70 106,runFastSpatial i :=
  @append_fast_cost 70 102 4 1059528674 130905959 (by decide) prefix102 fast102

private theorem fast106 : 135901875 ≤ fastSpatialGroup 106 4 := by decide +kernel

private theorem prefix110 : 1326336508 ≤ ∑ i∈Ico 70 110,runFastSpatial i :=
  @append_fast_cost 70 106 4 1190434633 135901875 (by decide) prefix106 fast106

private theorem fast110 : 101467260 ≤ fastSpatialGroup 110 4 := by decide +kernel

private theorem prefix114 : 1427803768 ≤ ∑ i∈Ico 70 114,runFastSpatial i :=
  @append_fast_cost 70 110 4 1326336508 101467260 (by decide) prefix110 fast110

private theorem fast114 : 76847620 ≤ fastSpatialGroup 114 4 := by decide +kernel

private theorem prefix118 : 1504651388 ≤ ∑ i∈Ico 70 118,runFastSpatial i :=
  @append_fast_cost 70 114 4 1427803768 76847620 (by decide) prefix114 fast114

private theorem fast118 : 84383116 ≤ fastSpatialGroup 118 4 := by decide +kernel

private theorem prefix122 : 1589034504 ≤ ∑ i∈Ico 70 122,runFastSpatial i :=
  @append_fast_cost 70 118 4 1504651388 84383116 (by decide) prefix118 fast118

private theorem fast122 : 95515071 ≤ fastSpatialGroup 122 4 := by decide +kernel

private theorem prefix126 : 1684549575 ≤ ∑ i∈Ico 70 126,runFastSpatial i :=
  @append_fast_cost 70 122 4 1589034504 95515071 (by decide) prefix122 fast122

private theorem fast126 : 108072655 ≤ fastSpatialGroup 126 4 := by decide +kernel

private theorem prefix130 : 1792622230 ≤ ∑ i∈Ico 70 130,runFastSpatial i :=
  @append_fast_cost 70 126 4 1684549575 108072655 (by decide) prefix126 fast126

private theorem fast130 : 115231741 ≤ fastSpatialGroup 130 4 := by decide +kernel

private theorem prefix134 : 1907853971 ≤ ∑ i∈Ico 70 134,runFastSpatial i :=
  @append_fast_cost 70 130 4 1792622230 115231741 (by decide) prefix130 fast130

private theorem fast134 : 120887806 ≤ fastSpatialGroup 134 4 := by decide +kernel

private theorem prefix138 : 2028741777 ≤ ∑ i∈Ico 70 138,runFastSpatial i :=
  @append_fast_cost 70 134 4 1907853971 120887806 (by decide) prefix134 fast134

private theorem fast138 : 137625412 ≤ fastSpatialGroup 138 4 := by decide +kernel

private theorem prefix142 : 2166367189 ≤ ∑ i∈Ico 70 142,runFastSpatial i :=
  @append_fast_cost 70 138 4 2028741777 137625412 (by decide) prefix138 fast138

private theorem fast142 : 164896361 ≤ fastSpatialGroup 142 4 := by decide +kernel

private theorem prefix146 : 2331263550 ≤ ∑ i∈Ico 70 146,runFastSpatial i :=
  @append_fast_cost 70 142 4 2166367189 164896361 (by decide) prefix142 fast142

private theorem fast146 : 179388539 ≤ fastSpatialGroup 146 4 := by decide +kernel

private theorem prefix150 : 2510652089 ≤ ∑ i∈Ico 70 150,runFastSpatial i :=
  @append_fast_cost 70 146 4 2331263550 179388539 (by decide) prefix146 fast146

private theorem fast150 : 215416308 ≤ fastSpatialGroup 150 4 := by decide +kernel

private theorem prefix154 : 2726068397 ≤ ∑ i∈Ico 70 154,runFastSpatial i :=
  @append_fast_cost 70 150 4 2510652089 215416308 (by decide) prefix150 fast150

private theorem fast154 : 255367320 ≤ fastSpatialGroup 154 4 := by decide +kernel

private theorem prefix158 : 2981435717 ≤ ∑ i∈Ico 70 158,runFastSpatial i :=
  @append_fast_cost 70 154 4 2726068397 255367320 (by decide) prefix154 fast154

private theorem fast158 : 262441893 ≤ fastSpatialGroup 158 4 := by decide +kernel

private theorem prefix162 : 3243877610 ≤ ∑ i∈Ico 70 162,runFastSpatial i :=
  @append_fast_cost 70 158 4 2981435717 262441893 (by decide) prefix158 fast158

private theorem fast162 : 262004322 ≤ fastSpatialGroup 162 4 := by decide +kernel

private theorem prefix166 : 3505881932 ≤ ∑ i∈Ico 70 166,runFastSpatial i :=
  @append_fast_cost 70 162 4 3243877610 262004322 (by decide) prefix162 fast162

private theorem fast166 : 305365173 ≤ fastSpatialGroup 166 4 := by decide +kernel

private theorem prefix170 : 3811247105 ≤ ∑ i∈Ico 70 170,runFastSpatial i :=
  @append_fast_cost 70 166 4 3505881932 305365173 (by decide) prefix166 fast166

private theorem fast170 : 319667840 ≤ fastSpatialGroup 170 4 := by decide +kernel

private theorem prefix174 : 4130914945 ≤ ∑ i∈Ico 70 174,runFastSpatial i :=
  @append_fast_cost 70 170 4 3811247105 319667840 (by decide) prefix170 fast170

private theorem fast174 : 366409043 ≤ fastSpatialGroup 174 4 := by decide +kernel

private theorem prefix178 : 4497323988 ≤ ∑ i∈Ico 70 178,runFastSpatial i :=
  @append_fast_cost 70 174 4 4130914945 366409043 (by decide) prefix174 fast174

private theorem fast178 : 417190060 ≤ fastSpatialGroup 178 4 := by decide +kernel

private theorem prefix182 : 4914514048 ≤ ∑ i∈Ico 70 182,runFastSpatial i :=
  @append_fast_cost 70 178 4 4497323988 417190060 (by decide) prefix178 fast178

private theorem fast182 : 412482689 ≤ fastSpatialGroup 182 4 := by decide +kernel

private theorem prefix186 : 5326996737 ≤ ∑ i∈Ico 70 186,runFastSpatial i :=
  @append_fast_cost 70 182 4 4914514048 412482689 (by decide) prefix182 fast182

private theorem fast186 : 405533100 ≤ fastSpatialGroup 186 4 := by decide +kernel

private theorem prefix190 : 5732529837 ≤ ∑ i∈Ico 70 190,runFastSpatial i :=
  @append_fast_cost 70 186 4 5326996737 405533100 (by decide) prefix186 fast186

private theorem fast190 : 389850943 ≤ fastSpatialGroup 190 4 := by decide +kernel

private theorem prefix194 : 6122380780 ≤ ∑ i∈Ico 70 194,runFastSpatial i :=
  @append_fast_cost 70 190 4 5732529837 389850943 (by decide) prefix190 fast190

private theorem fast194 : 356542088 ≤ fastSpatialGroup 194 4 := by decide +kernel

private theorem prefix198 : 6478922868 ≤ ∑ i∈Ico 70 198,runFastSpatial i :=
  @append_fast_cost 70 194 4 6122380780 356542088 (by decide) prefix194 fast194

private theorem fast198 : 356266406 ≤ fastSpatialGroup 198 4 := by decide +kernel

private theorem prefix202 : 6835189274 ≤ ∑ i∈Ico 70 202,runFastSpatial i :=
  @append_fast_cost 70 198 4 6478922868 356266406 (by decide) prefix198 fast198

private theorem fast202 : 392726659 ≤ fastSpatialGroup 202 4 := by decide +kernel

private theorem prefix206 : 7227915933 ≤ ∑ i∈Ico 70 206,runFastSpatial i :=
  @append_fast_cost 70 202 4 6835189274 392726659 (by decide) prefix202 fast202

private theorem fast206 : 341485008 ≤ fastSpatialGroup 206 4 := by decide +kernel

private theorem prefix210 : 7569400941 ≤ ∑ i∈Ico 70 210,runFastSpatial i :=
  @append_fast_cost 70 206 4 7227915933 341485008 (by decide) prefix206 fast206

private theorem fast210 : 361015551 ≤ fastSpatialGroup 210 4 := by decide +kernel

private theorem prefix214 : 7930416492 ≤ ∑ i∈Ico 70 214,runFastSpatial i :=
  @append_fast_cost 70 210 4 7569400941 361015551 (by decide) prefix210 fast210

private theorem fast214 : 358229030 ≤ fastSpatialGroup 214 4 := by decide +kernel

private theorem prefix218 : 8288645522 ≤ ∑ i∈Ico 70 218,runFastSpatial i :=
  @append_fast_cost 70 214 4 7930416492 358229030 (by decide) prefix214 fast214

private theorem fast218 : 346399694 ≤ fastSpatialGroup 218 4 := by decide +kernel

private theorem prefix222 : 8635045216 ≤ ∑ i∈Ico 70 222,runFastSpatial i :=
  @append_fast_cost 70 218 4 8288645522 346399694 (by decide) prefix218 fast218

private theorem fast222 : 356239111 ≤ fastSpatialGroup 222 4 := by decide +kernel

private theorem prefix226 : 8991284327 ≤ ∑ i∈Ico 70 226,runFastSpatial i :=
  @append_fast_cost 70 222 4 8635045216 356239111 (by decide) prefix222 fast222

private theorem fast226 : 348402084 ≤ fastSpatialGroup 226 4 := by decide +kernel

private theorem prefix230 : 9339686411 ≤ ∑ i∈Ico 70 230,runFastSpatial i :=
  @append_fast_cost 70 226 4 8991284327 348402084 (by decide) prefix226 fast226

private theorem fast230 : 370864650 ≤ fastSpatialGroup 230 4 := by decide +kernel

private theorem prefix234 : 9710551061 ≤ ∑ i∈Ico 70 234,runFastSpatial i :=
  @append_fast_cost 70 230 4 9339686411 370864650 (by decide) prefix230 fast230

private theorem fast234 : 303376324 ≤ fastSpatialGroup 234 4 := by decide +kernel

private theorem prefix238 : 10013927385 ≤ ∑ i∈Ico 70 238,runFastSpatial i :=
  @append_fast_cost 70 234 4 9710551061 303376324 (by decide) prefix234 fast234

private theorem fast238 : 409389523 ≤ fastSpatialGroup 238 4 := by decide +kernel

private theorem prefix242 : 10423316908 ≤ ∑ i∈Ico 70 242,runFastSpatial i :=
  @append_fast_cost 70 238 4 10013927385 409389523 (by decide) prefix238 fast238

private theorem fast242 : 310942161 ≤ fastSpatialGroup 242 4 := by decide +kernel

private theorem prefix246 : 10734259069 ≤ ∑ i∈Ico 70 246,runFastSpatial i :=
  @append_fast_cost 70 242 4 10423316908 310942161 (by decide) prefix242 fast242

private theorem fast246 : 357556772 ≤ fastSpatialGroup 246 4 := by decide +kernel

private theorem prefix250 : 11091815841 ≤ ∑ i∈Ico 70 250,runFastSpatial i :=
  @append_fast_cost 70 246 4 10734259069 357556772 (by decide) prefix246 fast246

private theorem fast250 : 287367871 ≤ fastSpatialGroup 250 4 := by decide +kernel

private theorem prefix254 : 11379183712 ≤ ∑ i∈Ico 70 254,runFastSpatial i :=
  @append_fast_cost 70 250 4 11091815841 287367871 (by decide) prefix250 fast250

private theorem fast254 : 336066596 ≤ fastSpatialGroup 254 4 := by decide +kernel

private theorem prefix258 : 11715250308 ≤ ∑ i∈Ico 70 258,runFastSpatial i :=
  @append_fast_cost 70 254 4 11379183712 336066596 (by decide) prefix254 fast254

private theorem fast258 : 289772636 ≤ fastSpatialGroup 258 4 := by decide +kernel

private theorem prefix262 : 12005022944 ≤ ∑ i∈Ico 70 262,runFastSpatial i :=
  @append_fast_cost 70 258 4 11715250308 289772636 (by decide) prefix258 fast258

private theorem fast262 : 323511623 ≤ fastSpatialGroup 262 4 := by decide +kernel

private theorem prefix266 : 12328534567 ≤ ∑ i∈Ico 70 266,runFastSpatial i :=
  @append_fast_cost 70 262 4 12005022944 323511623 (by decide) prefix262 fast262

private theorem fast266 : 302602307 ≤ fastSpatialGroup 266 4 := by decide +kernel

private theorem prefix270 : 12631136874 ≤ ∑ i∈Ico 70 270,runFastSpatial i :=
  @append_fast_cost 70 266 4 12328534567 302602307 (by decide) prefix266 fast266

private theorem fast270 : 288656059 ≤ fastSpatialGroup 270 4 := by decide +kernel

private theorem prefix274 : 12919792933 ≤ ∑ i∈Ico 70 274,runFastSpatial i :=
  @append_fast_cost 70 270 4 12631136874 288656059 (by decide) prefix270 fast270

private theorem fast274 : 169534303 ≤ fastSpatialGroup 274 4 := by decide +kernel

private theorem prefix278 : 13089327236 ≤ ∑ i∈Ico 70 278,runFastSpatial i :=
  @append_fast_cost 70 274 4 12919792933 169534303 (by decide) prefix274 fast274

private theorem fast278 : 133218881 ≤ fastSpatialGroup 278 4 := by decide +kernel

private theorem prefix282 : 13222546117 ≤ ∑ i∈Ico 70 282,runFastSpatial i :=
  @append_fast_cost 70 278 4 13089327236 133218881 (by decide) prefix278 fast278

private theorem fast282 : 48566346 ≤ fastSpatialGroup 282 4 := by decide +kernel

private theorem prefix286 : 13271112463 ≤ ∑ i∈Ico 70 286,runFastSpatial i :=
  @append_fast_cost 70 282 4 13222546117 48566346 (by decide) prefix282 fast282

private theorem fast286 : 272350751 ≤ fastSpatialGroup 286 4 := by decide +kernel

private theorem prefix290 : 13543463214 ≤ ∑ i∈Ico 70 290,runFastSpatial i :=
  @append_fast_cost 70 286 4 13271112463 272350751 (by decide) prefix286 fast286

private theorem fast290 : 788214275 ≤ fastSpatialGroup 290 4 := by decide +kernel

private theorem prefix294 : 14331677489 ≤ ∑ i∈Ico 70 294,runFastSpatial i :=
  @append_fast_cost 70 290 4 13543463214 788214275 (by decide) prefix290 fast290

private theorem fast294 : 1285710036 ≤ fastSpatialGroup 294 4 := by decide +kernel

private theorem prefix298 : 15617387525 ≤ ∑ i∈Ico 70 298,runFastSpatial i :=
  @append_fast_cost 70 294 4 14331677489 1285710036 (by decide) prefix294 fast294

private theorem fast298 : 1285904481 ≤ fastSpatialGroup 298 4 := by decide +kernel

private theorem prefix302 : 16903292006 ≤ ∑ i∈Ico 70 302,runFastSpatial i :=
  @append_fast_cost 70 298 4 15617387525 1285904481 (by decide) prefix298 fast298

private theorem fast302 : 1282391203 ≤ fastSpatialGroup 302 4 := by decide +kernel

private theorem prefix306 : 18185683209 ≤ ∑ i∈Ico 70 306,runFastSpatial i :=
  @append_fast_cost 70 302 4 16903292006 1282391203 (by decide) prefix302 fast302

private theorem fast306 : 1411947147 ≤ fastSpatialGroup 306 4 := by decide +kernel

private theorem prefix310 : 19597630356 ≤ ∑ i∈Ico 70 310,runFastSpatial i :=
  @append_fast_cost 70 306 4 18185683209 1411947147 (by decide) prefix306 fast306

private theorem fast310 : 1790112131 ≤ fastSpatialGroup 310 4 := by decide +kernel

private theorem prefix314 : 21387742487 ≤ ∑ i∈Ico 70 314,runFastSpatial i :=
  @append_fast_cost 70 310 4 19597630356 1790112131 (by decide) prefix310 fast310

private theorem fast314 : 1787113114 ≤ fastSpatialGroup 314 4 := by decide +kernel

private theorem prefix318 : 23174855601 ≤ ∑ i∈Ico 70 318,runFastSpatial i :=
  @append_fast_cost 70 314 4 21387742487 1787113114 (by decide) prefix314 fast314

private theorem fast318 : 1806742816 ≤ fastSpatialGroup 318 4 := by decide +kernel

private theorem prefix322 : 24981598417 ≤ ∑ i∈Ico 70 322,runFastSpatial i :=
  @append_fast_cost 70 318 4 23174855601 1806742816 (by decide) prefix318 fast318

private theorem fast322 : 2533417459 ≤ fastSpatialGroup 322 4 := by decide +kernel

private theorem prefix326 : 27515015876 ≤ ∑ i∈Ico 70 326,runFastSpatial i :=
  @append_fast_cost 70 322 4 24981598417 2533417459 (by decide) prefix322 fast322

private theorem fast326 : 2591906890 ≤ fastSpatialGroup 326 4 := by decide +kernel

private theorem prefix330 : 30106922766 ≤ ∑ i∈Ico 70 330,runFastSpatial i :=
  @append_fast_cost 70 326 4 27515015876 2591906890 (by decide) prefix326 fast326

private theorem fast330 : 3373020295 ≤ fastSpatialGroup 330 4 := by decide +kernel

private theorem prefix334 : 33479943061 ≤ ∑ i∈Ico 70 334,runFastSpatial i :=
  @append_fast_cost 70 330 4 30106922766 3373020295 (by decide) prefix330 fast330

private theorem fast334 : 2470866222 ≤ fastSpatialGroup 334 3 := by decide +kernel

private theorem prefix337 : 35950809283 ≤ ∑ i∈Ico 70 337,runFastSpatial i :=
  @append_fast_cost 70 334 3 33479943061 2470866222 (by decide) prefix334 fast334

theorem runFastSpatial_total : 35950000000 ≤ ∑ i∈Ico 70 337,runFastSpatial i :=
  (by decide : 35950000000 ≤ 35950809283).trans prefix337

#print axioms runFastSpatial_total

end OppermannP2.D9Terminal.H726
