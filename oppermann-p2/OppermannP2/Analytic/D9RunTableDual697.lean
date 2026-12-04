import OppermannP2.Analytic.D9RunDualReceipts
import OppermannP2.Analytic.D9RunTableFast697

namespace OppermannP2.D9Terminal.H697

open Finset BrunBudget D9CoarseProfile

set_option maxRecDepth 50000
set_option maxHeartbeats 0
set_option Elab.async false

def runFastSpatial (i : ℕ) : ℕ :=
  RunReceipt.fastSpatialWord Registry697.packedPrice anchor i (runReceipts i)

private def fastSpatialGroup (start count : ℕ) : ℕ :=
  ((List.range' start count).map runFastSpatial).sum

private theorem append_fast_cost {start mid count x y : ℕ} (left : start ≤ mid)
    (lower : x ≤ ∑ i∈Ico start mid,runFastSpatial i) (added : y ≤ fastSpatialGroup mid count) :
    x+y ≤ ∑ i∈Ico start (mid+count),runFastSpatial i := by
  rw [←sum_Ico_consecutive runFastSpatial left (Nat.le_add_right _ _)]
  apply Nat.add_le_add lower
  rw [←List.toFinset_range'_1,List.sum_toFinset _ List.nodup_range',←fastSpatialGroup]
  exact added


private theorem fast70 : 215478032 ≤ fastSpatialGroup 70 4 := by decide +kernel

private theorem prefix74 : 215478032 ≤ ∑ i∈Ico 70 74,runFastSpatial i :=
  @append_fast_cost 70 70 4 0 215478032 (by decide) (by simp only [Ico_self,sum_empty,le_refl]) fast70

private theorem fast74 : 237514064 ≤ fastSpatialGroup 74 4 := by decide +kernel

private theorem prefix78 : 452992096 ≤ ∑ i∈Ico 70 78,runFastSpatial i :=
  @append_fast_cost 70 74 4 215478032 237514064 (by decide) prefix74 fast74

private theorem fast78 : 235035416 ≤ fastSpatialGroup 78 4 := by decide +kernel

private theorem prefix82 : 688027512 ≤ ∑ i∈Ico 70 82,runFastSpatial i :=
  @append_fast_cost 70 78 4 452992096 235035416 (by decide) prefix78 fast78

private theorem fast82 : 232786212 ≤ fastSpatialGroup 82 4 := by decide +kernel

private theorem prefix86 : 920813724 ≤ ∑ i∈Ico 70 86,runFastSpatial i :=
  @append_fast_cost 70 82 4 688027512 232786212 (by decide) prefix82 fast82

private theorem fast86 : 230732315 ≤ fastSpatialGroup 86 4 := by decide +kernel

private theorem prefix90 : 1151546039 ≤ ∑ i∈Ico 70 90,runFastSpatial i :=
  @append_fast_cost 70 86 4 920813724 230732315 (by decide) prefix86 fast86

private theorem fast90 : 228844689 ≤ fastSpatialGroup 90 4 := by decide +kernel

private theorem prefix94 : 1380390728 ≤ ∑ i∈Ico 70 94,runFastSpatial i :=
  @append_fast_cost 70 90 4 1151546039 228844689 (by decide) prefix90 fast90

private theorem fast94 : 227115942 ≤ fastSpatialGroup 94 4 := by decide +kernel

private theorem prefix98 : 1607506670 ≤ ∑ i∈Ico 70 98,runFastSpatial i :=
  @append_fast_cost 70 94 4 1380390728 227115942 (by decide) prefix94 fast94

private theorem fast98 : 226007739 ≤ fastSpatialGroup 98 4 := by decide +kernel

private theorem prefix102 : 1833514409 ≤ ∑ i∈Ico 70 102,runFastSpatial i :=
  @append_fast_cost 70 98 4 1607506670 226007739 (by decide) prefix98 fast98

private theorem fast102 : 199001276 ≤ fastSpatialGroup 102 4 := by decide +kernel

private theorem prefix106 : 2032515685 ≤ ∑ i∈Ico 70 106,runFastSpatial i :=
  @append_fast_cost 70 102 4 1833514409 199001276 (by decide) prefix102 fast102

private theorem fast106 : 102969121 ≤ fastSpatialGroup 106 4 := by decide +kernel

private theorem prefix110 : 2135484806 ≤ ∑ i∈Ico 70 110,runFastSpatial i :=
  @append_fast_cost 70 106 4 2032515685 102969121 (by decide) prefix106 fast106

private theorem fast110 : 141913885 ≤ fastSpatialGroup 110 4 := by decide +kernel

private theorem prefix114 : 2277398691 ≤ ∑ i∈Ico 70 114,runFastSpatial i :=
  @append_fast_cost 70 110 4 2135484806 141913885 (by decide) prefix110 fast110

private theorem fast114 : 148994828 ≤ fastSpatialGroup 114 4 := by decide +kernel

private theorem prefix118 : 2426393519 ≤ ∑ i∈Ico 70 118,runFastSpatial i :=
  @append_fast_cost 70 114 4 2277398691 148994828 (by decide) prefix114 fast114

private theorem fast118 : 145515458 ≤ fastSpatialGroup 118 4 := by decide +kernel

private theorem prefix122 : 2571908977 ≤ ∑ i∈Ico 70 122,runFastSpatial i :=
  @append_fast_cost 70 118 4 2426393519 145515458 (by decide) prefix118 fast118

private theorem fast122 : 167719481 ≤ fastSpatialGroup 122 4 := by decide +kernel

private theorem prefix126 : 2739628458 ≤ ∑ i∈Ico 70 126,runFastSpatial i :=
  @append_fast_cost 70 122 4 2571908977 167719481 (by decide) prefix122 fast122

private theorem fast126 : 177484735 ≤ fastSpatialGroup 126 4 := by decide +kernel

private theorem prefix130 : 2917113193 ≤ ∑ i∈Ico 70 130,runFastSpatial i :=
  @append_fast_cost 70 126 4 2739628458 177484735 (by decide) prefix126 fast126

private theorem fast130 : 196512268 ≤ fastSpatialGroup 130 4 := by decide +kernel

private theorem prefix134 : 3113625461 ≤ ∑ i∈Ico 70 134,runFastSpatial i :=
  @append_fast_cost 70 130 4 2917113193 196512268 (by decide) prefix130 fast130

private theorem fast134 : 230859320 ≤ fastSpatialGroup 134 4 := by decide +kernel

private theorem prefix138 : 3344484781 ≤ ∑ i∈Ico 70 138,runFastSpatial i :=
  @append_fast_cost 70 134 4 3113625461 230859320 (by decide) prefix134 fast134

private theorem fast138 : 236005934 ≤ fastSpatialGroup 138 4 := by decide +kernel

private theorem prefix142 : 3580490715 ≤ ∑ i∈Ico 70 142,runFastSpatial i :=
  @append_fast_cost 70 138 4 3344484781 236005934 (by decide) prefix138 fast138

private theorem fast142 : 262627200 ≤ fastSpatialGroup 142 4 := by decide +kernel

private theorem prefix146 : 3843117915 ≤ ∑ i∈Ico 70 146,runFastSpatial i :=
  @append_fast_cost 70 142 4 3580490715 262627200 (by decide) prefix142 fast142

private theorem fast146 : 277021559 ≤ fastSpatialGroup 146 4 := by decide +kernel

private theorem prefix150 : 4120139474 ≤ ∑ i∈Ico 70 150,runFastSpatial i :=
  @append_fast_cost 70 146 4 3843117915 277021559 (by decide) prefix146 fast146

private theorem fast150 : 285977654 ≤ fastSpatialGroup 150 4 := by decide +kernel

private theorem prefix154 : 4406117128 ≤ ∑ i∈Ico 70 154,runFastSpatial i :=
  @append_fast_cost 70 150 4 4120139474 285977654 (by decide) prefix150 fast150

private theorem fast154 : 324710309 ≤ fastSpatialGroup 154 4 := by decide +kernel

private theorem prefix158 : 4730827437 ≤ ∑ i∈Ico 70 158,runFastSpatial i :=
  @append_fast_cost 70 154 4 4406117128 324710309 (by decide) prefix154 fast154

private theorem fast158 : 380293404 ≤ fastSpatialGroup 158 4 := by decide +kernel

private theorem prefix162 : 5111120841 ≤ ∑ i∈Ico 70 162,runFastSpatial i :=
  @append_fast_cost 70 158 4 4730827437 380293404 (by decide) prefix158 fast158

private theorem fast162 : 399292318 ≤ fastSpatialGroup 162 4 := by decide +kernel

private theorem prefix166 : 5510413159 ≤ ∑ i∈Ico 70 166,runFastSpatial i :=
  @append_fast_cost 70 162 4 5111120841 399292318 (by decide) prefix162 fast162

private theorem fast166 : 469609720 ≤ fastSpatialGroup 166 4 := by decide +kernel

private theorem prefix170 : 5980022879 ≤ ∑ i∈Ico 70 170,runFastSpatial i :=
  @append_fast_cost 70 166 4 5510413159 469609720 (by decide) prefix166 fast166

private theorem fast170 : 493379538 ≤ fastSpatialGroup 170 4 := by decide +kernel

private theorem prefix174 : 6473402417 ≤ ∑ i∈Ico 70 174,runFastSpatial i :=
  @append_fast_cost 70 170 4 5980022879 493379538 (by decide) prefix170 fast170

private theorem fast174 : 504212556 ≤ fastSpatialGroup 174 4 := by decide +kernel

private theorem prefix178 : 6977614973 ≤ ∑ i∈Ico 70 178,runFastSpatial i :=
  @append_fast_cost 70 174 4 6473402417 504212556 (by decide) prefix174 fast174

private theorem fast178 : 501151617 ≤ fastSpatialGroup 178 4 := by decide +kernel

private theorem prefix182 : 7478766590 ≤ ∑ i∈Ico 70 182,runFastSpatial i :=
  @append_fast_cost 70 178 4 6977614973 501151617 (by decide) prefix178 fast178

private theorem fast182 : 487922795 ≤ fastSpatialGroup 182 4 := by decide +kernel

private theorem prefix186 : 7966689385 ≤ ∑ i∈Ico 70 186,runFastSpatial i :=
  @append_fast_cost 70 182 4 7478766590 487922795 (by decide) prefix182 fast182

private theorem fast186 : 388314555 ≤ fastSpatialGroup 186 4 := by decide +kernel

private theorem prefix190 : 8355003940 ≤ ∑ i∈Ico 70 190,runFastSpatial i :=
  @append_fast_cost 70 186 4 7966689385 388314555 (by decide) prefix186 fast186

private theorem fast190 : 359793914 ≤ fastSpatialGroup 190 4 := by decide +kernel

private theorem prefix194 : 8714797854 ≤ ∑ i∈Ico 70 194,runFastSpatial i :=
  @append_fast_cost 70 190 4 8355003940 359793914 (by decide) prefix190 fast190

private theorem fast194 : 399526745 ≤ fastSpatialGroup 194 4 := by decide +kernel

private theorem prefix198 : 9114324599 ≤ ∑ i∈Ico 70 198,runFastSpatial i :=
  @append_fast_cost 70 194 4 8714797854 399526745 (by decide) prefix194 fast194

private theorem fast198 : 344661584 ≤ fastSpatialGroup 198 4 := by decide +kernel

private theorem prefix202 : 9458986183 ≤ ∑ i∈Ico 70 202,runFastSpatial i :=
  @append_fast_cost 70 198 4 9114324599 344661584 (by decide) prefix198 fast198

private theorem fast202 : 366169031 ≤ fastSpatialGroup 202 4 := by decide +kernel

private theorem prefix206 : 9825155214 ≤ ∑ i∈Ico 70 206,runFastSpatial i :=
  @append_fast_cost 70 202 4 9458986183 366169031 (by decide) prefix202 fast202

private theorem fast206 : 360888958 ≤ fastSpatialGroup 206 4 := by decide +kernel

private theorem prefix210 : 10186044172 ≤ ∑ i∈Ico 70 210,runFastSpatial i :=
  @append_fast_cost 70 206 4 9825155214 360888958 (by decide) prefix206 fast206

private theorem fast210 : 350805556 ≤ fastSpatialGroup 210 4 := by decide +kernel

private theorem prefix214 : 10536849728 ≤ ∑ i∈Ico 70 214,runFastSpatial i :=
  @append_fast_cost 70 210 4 10186044172 350805556 (by decide) prefix210 fast210

private theorem fast214 : 419414431 ≤ fastSpatialGroup 214 4 := by decide +kernel

private theorem prefix218 : 10956264159 ≤ ∑ i∈Ico 70 218,runFastSpatial i :=
  @append_fast_cost 70 214 4 10536849728 419414431 (by decide) prefix214 fast214

private theorem fast218 : 350581024 ≤ fastSpatialGroup 218 4 := by decide +kernel

private theorem prefix222 : 11306845183 ≤ ∑ i∈Ico 70 222,runFastSpatial i :=
  @append_fast_cost 70 218 4 10956264159 350581024 (by decide) prefix218 fast218

private theorem fast222 : 323355837 ≤ fastSpatialGroup 222 4 := by decide +kernel

private theorem prefix226 : 11630201020 ≤ ∑ i∈Ico 70 226,runFastSpatial i :=
  @append_fast_cost 70 222 4 11306845183 323355837 (by decide) prefix222 fast222

private theorem fast226 : 305323689 ≤ fastSpatialGroup 226 4 := by decide +kernel

private theorem prefix230 : 11935524709 ≤ ∑ i∈Ico 70 230,runFastSpatial i :=
  @append_fast_cost 70 226 4 11630201020 305323689 (by decide) prefix226 fast226

private theorem fast230 : 412889129 ≤ fastSpatialGroup 230 4 := by decide +kernel

private theorem prefix234 : 12348413838 ≤ ∑ i∈Ico 70 234,runFastSpatial i :=
  @append_fast_cost 70 230 4 11935524709 412889129 (by decide) prefix230 fast230

private theorem fast234 : 310682993 ≤ fastSpatialGroup 234 4 := by decide +kernel

private theorem prefix238 : 12659096831 ≤ ∑ i∈Ico 70 238,runFastSpatial i :=
  @append_fast_cost 70 234 4 12348413838 310682993 (by decide) prefix234 fast234

private theorem fast238 : 358855497 ≤ fastSpatialGroup 238 4 := by decide +kernel

private theorem prefix242 : 13017952328 ≤ ∑ i∈Ico 70 242,runFastSpatial i :=
  @append_fast_cost 70 238 4 12659096831 358855497 (by decide) prefix238 fast238

private theorem fast242 : 287497498 ≤ fastSpatialGroup 242 4 := by decide +kernel

private theorem prefix246 : 13305449826 ≤ ∑ i∈Ico 70 246,runFastSpatial i :=
  @append_fast_cost 70 242 4 13017952328 287497498 (by decide) prefix242 fast242

private theorem fast246 : 373780829 ≤ fastSpatialGroup 246 4 := by decide +kernel

private theorem prefix250 : 13679230655 ≤ ∑ i∈Ico 70 250,runFastSpatial i :=
  @append_fast_cost 70 246 4 13305449826 373780829 (by decide) prefix246 fast246

private theorem fast250 : 287622792 ≤ fastSpatialGroup 250 4 := by decide +kernel

private theorem prefix254 : 13966853447 ≤ ∑ i∈Ico 70 254,runFastSpatial i :=
  @append_fast_cost 70 250 4 13679230655 287622792 (by decide) prefix250 fast250

private theorem fast254 : 313956571 ≤ fastSpatialGroup 254 4 := by decide +kernel

private theorem prefix258 : 14280810018 ≤ ∑ i∈Ico 70 258,runFastSpatial i :=
  @append_fast_cost 70 254 4 13966853447 313956571 (by decide) prefix254 fast254

private theorem fast258 : 261634727 ≤ fastSpatialGroup 258 4 := by decide +kernel

private theorem prefix262 : 14542444745 ≤ ∑ i∈Ico 70 262,runFastSpatial i :=
  @append_fast_cost 70 258 4 14280810018 261634727 (by decide) prefix258 fast258

private theorem fast262 : 215871534 ≤ fastSpatialGroup 262 4 := by decide +kernel

private theorem prefix266 : 14758316279 ≤ ∑ i∈Ico 70 266,runFastSpatial i :=
  @append_fast_cost 70 262 4 14542444745 215871534 (by decide) prefix262 fast262

private theorem fast266 : 99261753 ≤ fastSpatialGroup 266 4 := by decide +kernel

private theorem prefix270 : 14857578032 ≤ ∑ i∈Ico 70 270,runFastSpatial i :=
  @append_fast_cost 70 266 4 14758316279 99261753 (by decide) prefix266 fast266

private theorem fast270 : 50880109 ≤ fastSpatialGroup 270 4 := by decide +kernel

private theorem prefix274 : 14908458141 ≤ ∑ i∈Ico 70 274,runFastSpatial i :=
  @append_fast_cost 70 270 4 14857578032 50880109 (by decide) prefix270 fast270

private theorem fast274 : 284032855 ≤ fastSpatialGroup 274 4 := by decide +kernel

private theorem prefix278 : 15192490996 ≤ ∑ i∈Ico 70 278,runFastSpatial i :=
  @append_fast_cost 70 274 4 14908458141 284032855 (by decide) prefix274 fast274

private theorem fast278 : 1009514119 ≤ fastSpatialGroup 278 4 := by decide +kernel

private theorem prefix282 : 16202005115 ≤ ∑ i∈Ico 70 282,runFastSpatial i :=
  @append_fast_cost 70 278 4 15192490996 1009514119 (by decide) prefix278 fast278

private theorem fast282 : 1375129625 ≤ fastSpatialGroup 282 4 := by decide +kernel

private theorem prefix286 : 17577134740 ≤ ∑ i∈Ico 70 286,runFastSpatial i :=
  @append_fast_cost 70 282 4 16202005115 1375129625 (by decide) prefix282 fast282

private theorem fast286 : 1370534275 ≤ fastSpatialGroup 286 4 := by decide +kernel

private theorem prefix290 : 18947669015 ≤ ∑ i∈Ico 70 290,runFastSpatial i :=
  @append_fast_cost 70 286 4 17577134740 1370534275 (by decide) prefix286 fast286

private theorem fast290 : 1508171813 ≤ fastSpatialGroup 290 4 := by decide +kernel

private theorem prefix294 : 20455840828 ≤ ∑ i∈Ico 70 294,runFastSpatial i :=
  @append_fast_cost 70 290 4 18947669015 1508171813 (by decide) prefix290 fast290

private theorem fast294 : 1912253261 ≤ fastSpatialGroup 294 4 := by decide +kernel

private theorem prefix298 : 22368094089 ≤ ∑ i∈Ico 70 298,runFastSpatial i :=
  @append_fast_cost 70 294 4 20455840828 1912253261 (by decide) prefix294 fast294

private theorem fast298 : 1905821753 ≤ fastSpatialGroup 298 4 := by decide +kernel

private theorem prefix302 : 24273915842 ≤ ∑ i∈Ico 70 302,runFastSpatial i :=
  @append_fast_cost 70 298 4 22368094089 1905821753 (by decide) prefix298 fast298

private theorem fast302 : 1920986200 ≤ fastSpatialGroup 302 4 := by decide +kernel

private theorem prefix306 : 26194902042 ≤ ∑ i∈Ico 70 306,runFastSpatial i :=
  @append_fast_cost 70 302 4 24273915842 1920986200 (by decide) prefix302 fast302

private theorem fast306 : 2505968028 ≤ fastSpatialGroup 306 4 := by decide +kernel

private theorem prefix310 : 28700870070 ≤ ∑ i∈Ico 70 310,runFastSpatial i :=
  @append_fast_cost 70 306 4 26194902042 2505968028 (by decide) prefix306 fast306

private theorem fast310 : 2743024668 ≤ fastSpatialGroup 310 4 := by decide +kernel

private theorem prefix314 : 31443894738 ≤ ∑ i∈Ico 70 314,runFastSpatial i :=
  @append_fast_cost 70 310 4 28700870070 2743024668 (by decide) prefix310 fast310

private theorem fast314 : 3335372068 ≤ fastSpatialGroup 314 4 := by decide +kernel

private theorem prefix318 : 34779266806 ≤ ∑ i∈Ico 70 318,runFastSpatial i :=
  @append_fast_cost 70 314 4 31443894738 3335372068 (by decide) prefix314 fast314

private theorem fast318 : 3700458036 ≤ fastSpatialGroup 318 4 := by decide +kernel

private theorem prefix322 : 38479724842 ≤ ∑ i∈Ico 70 322,runFastSpatial i :=
  @append_fast_cost 70 318 4 34779266806 3700458036 (by decide) prefix318 fast318

theorem runFastSpatial_total : 38470000000 ≤ ∑ i∈Ico 70 322,runFastSpatial i :=
  (by decide : 38470000000 ≤ 38479724842).trans prefix322

#print axioms runFastSpatial_total

end OppermannP2.D9Terminal.H697
