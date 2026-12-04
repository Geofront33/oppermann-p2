import OppermannP2.Analytic.D9RunDualReceipts
import OppermannP2.Analytic.D9RunTableFast701

namespace OppermannP2.D9Terminal.H701

open Finset BrunBudget D9CoarseProfile

set_option maxRecDepth 50000
set_option maxHeartbeats 0
set_option Elab.async false

def runFastSpatial (i : ℕ) : ℕ :=
  RunReceipt.fastSpatialWord Registry701.packedPrice anchor i (runReceipts i)

private def fastSpatialGroup (start count : ℕ) : ℕ :=
  ((List.range' start count).map runFastSpatial).sum

private theorem append_fast_cost {start mid count x y : ℕ} (left : start ≤ mid)
    (lower : x ≤ ∑ i∈Ico start mid,runFastSpatial i) (added : y ≤ fastSpatialGroup mid count) :
    x+y ≤ ∑ i∈Ico start (mid+count),runFastSpatial i := by
  rw [←sum_Ico_consecutive runFastSpatial left (Nat.le_add_right _ _)]
  apply Nat.add_le_add lower
  rw [←List.toFinset_range'_1,List.sum_toFinset _ List.nodup_range',←fastSpatialGroup]
  exact added


private theorem fast70 : 209278628 ≤ fastSpatialGroup 70 4 := by decide +kernel

private theorem prefix74 : 209278628 ≤ ∑ i∈Ico 70 74,runFastSpatial i :=
  @append_fast_cost 70 70 4 0 209278628 (by decide) (by simp only [Ico_self,sum_empty,le_refl]) fast70

private theorem fast74 : 230741440 ≤ fastSpatialGroup 74 4 := by decide +kernel

private theorem prefix78 : 440020068 ≤ ∑ i∈Ico 70 78,runFastSpatial i :=
  @append_fast_cost 70 74 4 209278628 230741440 (by decide) prefix74 fast74

private theorem fast78 : 228399564 ≤ fastSpatialGroup 78 4 := by decide +kernel

private theorem prefix82 : 668419632 ≤ ∑ i∈Ico 70 82,runFastSpatial i :=
  @append_fast_cost 70 78 4 440020068 228399564 (by decide) prefix78 fast78

private theorem fast82 : 226276174 ≤ fastSpatialGroup 82 4 := by decide +kernel

private theorem prefix86 : 894695806 ≤ ∑ i∈Ico 70 86,runFastSpatial i :=
  @append_fast_cost 70 82 4 668419632 226276174 (by decide) prefix82 fast82

private theorem fast86 : 224341865 ≤ fastSpatialGroup 86 4 := by decide +kernel

private theorem prefix90 : 1119037671 ≤ ∑ i∈Ico 70 90,runFastSpatial i :=
  @append_fast_cost 70 86 4 894695806 224341865 (by decide) prefix86 fast86

private theorem fast90 : 222567824 ≤ fastSpatialGroup 90 4 := by decide +kernel

private theorem prefix94 : 1341605495 ≤ ∑ i∈Ico 70 94,runFastSpatial i :=
  @append_fast_cost 70 90 4 1119037671 222567824 (by decide) prefix90 fast90

private theorem fast94 : 220938613 ≤ fastSpatialGroup 94 4 := by decide +kernel

private theorem prefix98 : 1562544108 ≤ ∑ i∈Ico 70 98,runFastSpatial i :=
  @append_fast_cost 70 94 4 1341605495 220938613 (by decide) prefix94 fast94

private theorem fast98 : 219676465 ≤ fastSpatialGroup 98 4 := by decide +kernel

private theorem prefix102 : 1782220573 ≤ ∑ i∈Ico 70 102,runFastSpatial i :=
  @append_fast_cost 70 98 4 1562544108 219676465 (by decide) prefix98 fast98

private theorem fast102 : 193068445 ≤ fastSpatialGroup 102 4 := by decide +kernel

private theorem prefix106 : 1975289018 ≤ ∑ i∈Ico 70 106,runFastSpatial i :=
  @append_fast_cost 70 102 4 1782220573 193068445 (by decide) prefix102 fast102

private theorem fast106 : 156075565 ≤ fastSpatialGroup 106 4 := by decide +kernel

private theorem prefix110 : 2131364583 ≤ ∑ i∈Ico 70 110,runFastSpatial i :=
  @append_fast_cost 70 106 4 1975289018 156075565 (by decide) prefix106 fast106

private theorem fast110 : 113319696 ≤ fastSpatialGroup 110 4 := by decide +kernel

private theorem prefix114 : 2244684279 ≤ ∑ i∈Ico 70 114,runFastSpatial i :=
  @append_fast_cost 70 110 4 2131364583 113319696 (by decide) prefix110 fast110

private theorem fast114 : 126922034 ≤ fastSpatialGroup 114 4 := by decide +kernel

private theorem prefix118 : 2371606313 ≤ ∑ i∈Ico 70 118,runFastSpatial i :=
  @append_fast_cost 70 114 4 2244684279 126922034 (by decide) prefix114 fast114

private theorem fast118 : 145478334 ≤ fastSpatialGroup 118 4 := by decide +kernel

private theorem prefix122 : 2517084647 ≤ ∑ i∈Ico 70 122,runFastSpatial i :=
  @append_fast_cost 70 118 4 2371606313 145478334 (by decide) prefix118 fast118

private theorem fast122 : 164720337 ≤ fastSpatialGroup 122 4 := by decide +kernel

private theorem prefix126 : 2681804984 ≤ ∑ i∈Ico 70 126,runFastSpatial i :=
  @append_fast_cost 70 122 4 2517084647 164720337 (by decide) prefix122 fast122

private theorem fast126 : 168174329 ≤ fastSpatialGroup 126 4 := by decide +kernel

private theorem prefix130 : 2849979313 ≤ ∑ i∈Ico 70 130,runFastSpatial i :=
  @append_fast_cost 70 126 4 2681804984 168174329 (by decide) prefix126 fast126

private theorem fast130 : 195370750 ≤ fastSpatialGroup 130 4 := by decide +kernel

private theorem prefix134 : 3045350063 ≤ ∑ i∈Ico 70 134,runFastSpatial i :=
  @append_fast_cost 70 130 4 2849979313 195370750 (by decide) prefix130 fast130

private theorem fast134 : 199477600 ≤ fastSpatialGroup 134 4 := by decide +kernel

private theorem prefix138 : 3244827663 ≤ ∑ i∈Ico 70 138,runFastSpatial i :=
  @append_fast_cost 70 134 4 3045350063 199477600 (by decide) prefix134 fast134

private theorem fast138 : 200182891 ≤ fastSpatialGroup 138 4 := by decide +kernel

private theorem prefix142 : 3445010554 ≤ ∑ i∈Ico 70 142,runFastSpatial i :=
  @append_fast_cost 70 138 4 3244827663 200182891 (by decide) prefix138 fast138

private theorem fast142 : 234947807 ≤ fastSpatialGroup 142 4 := by decide +kernel

private theorem prefix146 : 3679958361 ≤ ∑ i∈Ico 70 146,runFastSpatial i :=
  @append_fast_cost 70 142 4 3445010554 234947807 (by decide) prefix142 fast142

private theorem fast146 : 265925255 ≤ fastSpatialGroup 146 4 := by decide +kernel

private theorem prefix150 : 3945883616 ≤ ∑ i∈Ico 70 150,runFastSpatial i :=
  @append_fast_cost 70 146 4 3679958361 265925255 (by decide) prefix146 fast146

private theorem fast150 : 274537479 ≤ fastSpatialGroup 150 4 := by decide +kernel

private theorem prefix154 : 4220421095 ≤ ∑ i∈Ico 70 154,runFastSpatial i :=
  @append_fast_cost 70 150 4 3945883616 274537479 (by decide) prefix150 fast150

private theorem fast154 : 321867796 ≤ fastSpatialGroup 154 4 := by decide +kernel

private theorem prefix158 : 4542288891 ≤ ∑ i∈Ico 70 158,runFastSpatial i :=
  @append_fast_cost 70 154 4 4220421095 321867796 (by decide) prefix154 fast154

private theorem fast158 : 367145503 ≤ fastSpatialGroup 158 4 := by decide +kernel

private theorem prefix162 : 4909434394 ≤ ∑ i∈Ico 70 162,runFastSpatial i :=
  @append_fast_cost 70 158 4 4542288891 367145503 (by decide) prefix158 fast158

private theorem fast162 : 377825497 ≤ fastSpatialGroup 162 4 := by decide +kernel

private theorem prefix166 : 5287259891 ≤ ∑ i∈Ico 70 166,runFastSpatial i :=
  @append_fast_cost 70 162 4 4909434394 377825497 (by decide) prefix162 fast162

private theorem fast166 : 420009116 ≤ fastSpatialGroup 166 4 := by decide +kernel

private theorem prefix170 : 5707269007 ≤ ∑ i∈Ico 70 170,runFastSpatial i :=
  @append_fast_cost 70 166 4 5287259891 420009116 (by decide) prefix166 fast166

private theorem fast170 : 471337743 ≤ fastSpatialGroup 170 4 := by decide +kernel

private theorem prefix174 : 6178606750 ≤ ∑ i∈Ico 70 174,runFastSpatial i :=
  @append_fast_cost 70 170 4 5707269007 471337743 (by decide) prefix170 fast170

private theorem fast174 : 445911496 ≤ fastSpatialGroup 174 4 := by decide +kernel

private theorem prefix178 : 6624518246 ≤ ∑ i∈Ico 70 178,runFastSpatial i :=
  @append_fast_cost 70 174 4 6178606750 445911496 (by decide) prefix174 fast174

private theorem fast178 : 497638176 ≤ fastSpatialGroup 178 4 := by decide +kernel

private theorem prefix182 : 7122156422 ≤ ∑ i∈Ico 70 182,runFastSpatial i :=
  @append_fast_cost 70 178 4 6624518246 497638176 (by decide) prefix178 fast178

private theorem fast182 : 489939850 ≤ fastSpatialGroup 182 4 := by decide +kernel

private theorem prefix186 : 7612096272 ≤ ∑ i∈Ico 70 186,runFastSpatial i :=
  @append_fast_cost 70 182 4 7122156422 489939850 (by decide) prefix182 fast182

private theorem fast186 : 391222732 ≤ fastSpatialGroup 186 4 := by decide +kernel

private theorem prefix190 : 8003319004 ≤ ∑ i∈Ico 70 190,runFastSpatial i :=
  @append_fast_cost 70 186 4 7612096272 391222732 (by decide) prefix186 fast186

private theorem fast190 : 358796179 ≤ fastSpatialGroup 190 4 := by decide +kernel

private theorem prefix194 : 8362115183 ≤ ∑ i∈Ico 70 194,runFastSpatial i :=
  @append_fast_cost 70 190 4 8003319004 358796179 (by decide) prefix190 fast190

private theorem fast194 : 397575355 ≤ fastSpatialGroup 194 4 := by decide +kernel

private theorem prefix198 : 8759690538 ≤ ∑ i∈Ico 70 198,runFastSpatial i :=
  @append_fast_cost 70 194 4 8362115183 397575355 (by decide) prefix194 fast194

private theorem fast198 : 344053284 ≤ fastSpatialGroup 198 4 := by decide +kernel

private theorem prefix202 : 9103743822 ≤ ∑ i∈Ico 70 202,runFastSpatial i :=
  @append_fast_cost 70 198 4 8759690538 344053284 (by decide) prefix198 fast198

private theorem fast202 : 365333905 ≤ fastSpatialGroup 202 4 := by decide +kernel

private theorem prefix206 : 9469077727 ≤ ∑ i∈Ico 70 206,runFastSpatial i :=
  @append_fast_cost 70 202 4 9103743822 365333905 (by decide) prefix202 fast202

private theorem fast206 : 360239670 ≤ fastSpatialGroup 206 4 := by decide +kernel

private theorem prefix210 : 9829317397 ≤ ∑ i∈Ico 70 210,runFastSpatial i :=
  @append_fast_cost 70 206 4 9469077727 360239670 (by decide) prefix206 fast206

private theorem fast210 : 349245663 ≤ fastSpatialGroup 210 4 := by decide +kernel

private theorem prefix214 : 10178563060 ≤ ∑ i∈Ico 70 214,runFastSpatial i :=
  @append_fast_cost 70 210 4 9829317397 349245663 (by decide) prefix210 fast210

private theorem fast214 : 358798931 ≤ fastSpatialGroup 214 4 := by decide +kernel

private theorem prefix218 : 10537361991 ≤ ∑ i∈Ico 70 218,runFastSpatial i :=
  @append_fast_cost 70 214 4 10178563060 358798931 (by decide) prefix214 fast214

private theorem fast218 : 311948798 ≤ fastSpatialGroup 218 4 := by decide +kernel

private theorem prefix222 : 10849310789 ≤ ∑ i∈Ico 70 222,runFastSpatial i :=
  @append_fast_cost 70 218 4 10537361991 311948798 (by decide) prefix218 fast218

private theorem fast222 : 373011411 ≤ fastSpatialGroup 222 4 := by decide +kernel

private theorem prefix226 : 11222322200 ≤ ∑ i∈Ico 70 226,runFastSpatial i :=
  @append_fast_cost 70 222 4 10849310789 373011411 (by decide) prefix222 fast222

private theorem fast226 : 304320921 ≤ fastSpatialGroup 226 4 := by decide +kernel

private theorem prefix230 : 11526643121 ≤ ∑ i∈Ico 70 230,runFastSpatial i :=
  @append_fast_cost 70 226 4 11222322200 304320921 (by decide) prefix226 fast226

private theorem fast230 : 411813850 ≤ fastSpatialGroup 230 4 := by decide +kernel

private theorem prefix234 : 11938456971 ≤ ∑ i∈Ico 70 234,runFastSpatial i :=
  @append_fast_cost 70 230 4 11526643121 411813850 (by decide) prefix230 fast230

private theorem fast234 : 310802725 ≤ fastSpatialGroup 234 4 := by decide +kernel

private theorem prefix238 : 12249259696 ≤ ∑ i∈Ico 70 238,runFastSpatial i :=
  @append_fast_cost 70 234 4 11938456971 310802725 (by decide) prefix234 fast234

private theorem fast238 : 359066971 ≤ fastSpatialGroup 238 4 := by decide +kernel

private theorem prefix242 : 12608326667 ≤ ∑ i∈Ico 70 242,runFastSpatial i :=
  @append_fast_cost 70 238 4 12249259696 359066971 (by decide) prefix238 fast238

private theorem fast242 : 286848931 ≤ fastSpatialGroup 242 4 := by decide +kernel

private theorem prefix246 : 12895175598 ≤ ∑ i∈Ico 70 246,runFastSpatial i :=
  @append_fast_cost 70 242 4 12608326667 286848931 (by decide) prefix242 fast242

private theorem fast246 : 337354459 ≤ fastSpatialGroup 246 4 := by decide +kernel

private theorem prefix250 : 13232530057 ≤ ∑ i∈Ico 70 250,runFastSpatial i :=
  @append_fast_cost 70 246 4 12895175598 337354459 (by decide) prefix246 fast246

private theorem fast250 : 288286952 ≤ fastSpatialGroup 250 4 := by decide +kernel

private theorem prefix254 : 13520817009 ≤ ∑ i∈Ico 70 254,runFastSpatial i :=
  @append_fast_cost 70 250 4 13232530057 288286952 (by decide) prefix250 fast250

private theorem fast254 : 323638200 ≤ fastSpatialGroup 254 4 := by decide +kernel

private theorem prefix258 : 13844455209 ≤ ∑ i∈Ico 70 258,runFastSpatial i :=
  @append_fast_cost 70 254 4 13520817009 323638200 (by decide) prefix254 fast254

private theorem fast258 : 282168441 ≤ fastSpatialGroup 258 4 := by decide +kernel

private theorem prefix262 : 14126623650 ≤ ∑ i∈Ico 70 262,runFastSpatial i :=
  @append_fast_cost 70 258 4 13844455209 282168441 (by decide) prefix258 fast258

private theorem fast262 : 248626626 ≤ fastSpatialGroup 262 4 := by decide +kernel

private theorem prefix266 : 14375250276 ≤ ∑ i∈Ico 70 266,runFastSpatial i :=
  @append_fast_cost 70 262 4 14126623650 248626626 (by decide) prefix262 fast262

private theorem fast266 : 153611318 ≤ fastSpatialGroup 266 4 := by decide +kernel

private theorem prefix270 : 14528861594 ≤ ∑ i∈Ico 70 270,runFastSpatial i :=
  @append_fast_cost 70 266 4 14375250276 153611318 (by decide) prefix266 fast266

private theorem fast270 : 56732935 ≤ fastSpatialGroup 270 4 := by decide +kernel

private theorem prefix274 : 14585594529 ≤ ∑ i∈Ico 70 274,runFastSpatial i :=
  @append_fast_cost 70 270 4 14528861594 56732935 (by decide) prefix270 fast270

private theorem fast274 : 144777642 ≤ fastSpatialGroup 274 4 := by decide +kernel

private theorem prefix278 : 14730372171 ≤ ∑ i∈Ico 70 278,runFastSpatial i :=
  @append_fast_cost 70 274 4 14585594529 144777642 (by decide) prefix274 fast274

private theorem fast278 : 633396015 ≤ fastSpatialGroup 278 4 := by decide +kernel

private theorem prefix282 : 15363768186 ≤ ∑ i∈Ico 70 282,runFastSpatial i :=
  @append_fast_cost 70 278 4 14730372171 633396015 (by decide) prefix278 fast278

private theorem fast282 : 1265869561 ≤ fastSpatialGroup 282 4 := by decide +kernel

private theorem prefix286 : 16629637747 ≤ ∑ i∈Ico 70 286,runFastSpatial i :=
  @append_fast_cost 70 282 4 15363768186 1265869561 (by decide) prefix282 fast282

private theorem fast286 : 1357310028 ≤ fastSpatialGroup 286 4 := by decide +kernel

private theorem prefix290 : 17986947775 ≤ ∑ i∈Ico 70 290,runFastSpatial i :=
  @append_fast_cost 70 286 4 16629637747 1357310028 (by decide) prefix286 fast286

private theorem fast290 : 1358749421 ≤ fastSpatialGroup 290 4 := by decide +kernel

private theorem prefix294 : 19345697196 ≤ ∑ i∈Ico 70 294,runFastSpatial i :=
  @append_fast_cost 70 290 4 17986947775 1358749421 (by decide) prefix290 fast290

private theorem fast294 : 1760752505 ≤ fastSpatialGroup 294 4 := by decide +kernel

private theorem prefix298 : 21106449701 ≤ ∑ i∈Ico 70 298,runFastSpatial i :=
  @append_fast_cost 70 294 4 19345697196 1760752505 (by decide) prefix294 fast294

private theorem fast298 : 1896006261 ≤ fastSpatialGroup 298 4 := by decide +kernel

private theorem prefix302 : 23002455962 ≤ ∑ i∈Ico 70 302,runFastSpatial i :=
  @append_fast_cost 70 298 4 21106449701 1896006261 (by decide) prefix298 fast298

private theorem fast302 : 1894490936 ≤ fastSpatialGroup 302 4 := by decide +kernel

private theorem prefix306 : 24896946898 ≤ ∑ i∈Ico 70 306,runFastSpatial i :=
  @append_fast_cost 70 302 4 23002455962 1894490936 (by decide) prefix302 fast302

private theorem fast306 : 2102171646 ≤ fastSpatialGroup 306 4 := by decide +kernel

private theorem prefix310 : 26999118544 ≤ ∑ i∈Ico 70 310,runFastSpatial i :=
  @append_fast_cost 70 306 4 24896946898 2102171646 (by decide) prefix306 fast306

private theorem fast310 : 2689201532 ≤ fastSpatialGroup 310 4 := by decide +kernel

private theorem prefix314 : 29688320076 ≤ ∑ i∈Ico 70 314,runFastSpatial i :=
  @append_fast_cost 70 310 4 26999118544 2689201532 (by decide) prefix310 fast310

private theorem fast314 : 3015262174 ≤ fastSpatialGroup 314 4 := by decide +kernel

private theorem prefix318 : 32703582250 ≤ ∑ i∈Ico 70 318,runFastSpatial i :=
  @append_fast_cost 70 314 4 29688320076 3015262174 (by decide) prefix314 fast314

private theorem fast318 : 3580769284 ≤ fastSpatialGroup 318 4 := by decide +kernel

private theorem prefix322 : 36284351534 ≤ ∑ i∈Ico 70 322,runFastSpatial i :=
  @append_fast_cost 70 318 4 32703582250 3580769284 (by decide) prefix318 fast318

private theorem fast322 : 1739102469 ≤ fastSpatialGroup 322 2 := by decide +kernel

private theorem prefix324 : 38023454003 ≤ ∑ i∈Ico 70 324,runFastSpatial i :=
  @append_fast_cost 70 322 2 36284351534 1739102469 (by decide) prefix322 fast322

theorem runFastSpatial_total : 38020000000 ≤ ∑ i∈Ico 70 324,runFastSpatial i :=
  (by decide : 38020000000 ≤ 38023454003).trans prefix324

#print axioms runFastSpatial_total

end OppermannP2.D9Terminal.H701
