import OppermannP2.Analytic.D9RunDualReceipts
import OppermannP2.Analytic.D9RunTableFast689

namespace OppermannP2.D9Terminal.H689

open Finset BrunBudget D9CoarseProfile

set_option maxRecDepth 50000
set_option maxHeartbeats 0
set_option Elab.async false

def runFastSpatial (i : ℕ) : ℕ :=
  RunReceipt.fastSpatialWord Registry689.packedPrice anchor i (runReceipts i)

private def fastSpatialGroup (start count : ℕ) : ℕ :=
  ((List.range' start count).map runFastSpatial).sum

private theorem append_fast_cost {start mid count x y : ℕ} (left : start ≤ mid)
    (lower : x ≤ ∑ i∈Ico start mid,runFastSpatial i) (added : y ≤ fastSpatialGroup mid count) :
    x+y ≤ ∑ i∈Ico start (mid+count),runFastSpatial i := by
  rw [←sum_Ico_consecutive runFastSpatial left (Nat.le_add_right _ _)]
  apply Nat.add_le_add lower
  rw [←List.toFinset_range'_1,List.sum_toFinset _ List.nodup_range',←fastSpatialGroup]
  exact added


private theorem fast70 : 228117101 ≤ fastSpatialGroup 70 4 := by decide +kernel

private theorem prefix74 : 228117101 ≤ ∑ i∈Ico 70 74,runFastSpatial i :=
  @append_fast_cost 70 70 4 0 228117101 (by decide) (by simp only [Ico_self,sum_empty,le_refl]) fast70

private theorem fast74 : 251301101 ≤ fastSpatialGroup 74 4 := by decide +kernel

private theorem prefix78 : 479418202 ≤ ∑ i∈Ico 70 78,runFastSpatial i :=
  @append_fast_cost 70 74 4 228117101 251301101 (by decide) prefix74 fast74

private theorem fast78 : 248527574 ≤ fastSpatialGroup 78 4 := by decide +kernel

private theorem prefix82 : 727945776 ≤ ∑ i∈Ico 70 82,runFastSpatial i :=
  @append_fast_cost 70 78 4 479418202 248527574 (by decide) prefix78 fast78

private theorem fast82 : 246000825 ≤ fastSpatialGroup 82 4 := by decide +kernel

private theorem prefix86 : 973946601 ≤ ∑ i∈Ico 70 86,runFastSpatial i :=
  @append_fast_cost 70 82 4 727945776 246000825 (by decide) prefix82 fast82

private theorem fast86 : 243683568 ≤ fastSpatialGroup 86 4 := by decide +kernel

private theorem prefix90 : 1217630169 ≤ ∑ i∈Ico 70 90,runFastSpatial i :=
  @append_fast_cost 70 86 4 973946601 243683568 (by decide) prefix86 fast86

private theorem fast90 : 241548081 ≤ fastSpatialGroup 90 4 := by decide +kernel

private theorem prefix94 : 1459178250 ≤ ∑ i∈Ico 70 94,runFastSpatial i :=
  @append_fast_cost 70 90 4 1217630169 241548081 (by decide) prefix90 fast90

private theorem fast94 : 239628246 ≤ fastSpatialGroup 94 4 := by decide +kernel

private theorem prefix98 : 1698806496 ≤ ∑ i∈Ico 70 98,runFastSpatial i :=
  @append_fast_cost 70 94 4 1459178250 239628246 (by decide) prefix94 fast94

private theorem fast98 : 239818660 ≤ fastSpatialGroup 98 4 := by decide +kernel

private theorem prefix102 : 1938625156 ≤ ∑ i∈Ico 70 102,runFastSpatial i :=
  @append_fast_cost 70 98 4 1698806496 239818660 (by decide) prefix98 fast98

private theorem fast102 : 183912619 ≤ fastSpatialGroup 102 4 := by decide +kernel

private theorem prefix106 : 2122537775 ≤ ∑ i∈Ico 70 106,runFastSpatial i :=
  @append_fast_cost 70 102 4 1938625156 183912619 (by decide) prefix102 fast102

private theorem fast106 : 141662820 ≤ fastSpatialGroup 106 4 := by decide +kernel

private theorem prefix110 : 2264200595 ≤ ∑ i∈Ico 70 110,runFastSpatial i :=
  @append_fast_cost 70 106 4 2122537775 141662820 (by decide) prefix106 fast106

private theorem fast110 : 153353030 ≤ fastSpatialGroup 110 4 := by decide +kernel

private theorem prefix114 : 2417553625 ≤ ∑ i∈Ico 70 114,runFastSpatial i :=
  @append_fast_cost 70 110 4 2264200595 153353030 (by decide) prefix110 fast110

private theorem fast114 : 149532388 ≤ fastSpatialGroup 114 4 := by decide +kernel

private theorem prefix118 : 2567086013 ≤ ∑ i∈Ico 70 118,runFastSpatial i :=
  @append_fast_cost 70 114 4 2417553625 149532388 (by decide) prefix114 fast114

private theorem fast118 : 172241607 ≤ fastSpatialGroup 118 4 := by decide +kernel

private theorem prefix122 : 2739327620 ≤ ∑ i∈Ico 70 122,runFastSpatial i :=
  @append_fast_cost 70 118 4 2567086013 172241607 (by decide) prefix118 fast118

private theorem fast122 : 200887016 ≤ fastSpatialGroup 122 4 := by decide +kernel

private theorem prefix126 : 2940214636 ≤ ∑ i∈Ico 70 126,runFastSpatial i :=
  @append_fast_cost 70 122 4 2739327620 200887016 (by decide) prefix122 fast122

private theorem fast126 : 201569702 ≤ fastSpatialGroup 126 4 := by decide +kernel

private theorem prefix130 : 3141784338 ≤ ∑ i∈Ico 70 130,runFastSpatial i :=
  @append_fast_cost 70 126 4 2940214636 201569702 (by decide) prefix126 fast126

private theorem fast130 : 236668498 ≤ fastSpatialGroup 130 4 := by decide +kernel

private theorem prefix134 : 3378452836 ≤ ∑ i∈Ico 70 134,runFastSpatial i :=
  @append_fast_cost 70 130 4 3141784338 236668498 (by decide) prefix130 fast130

private theorem fast134 : 241814771 ≤ fastSpatialGroup 134 4 := by decide +kernel

private theorem prefix138 : 3620267607 ≤ ∑ i∈Ico 70 138,runFastSpatial i :=
  @append_fast_cost 70 134 4 3378452836 241814771 (by decide) prefix134 fast134

private theorem fast138 : 268948186 ≤ fastSpatialGroup 138 4 := by decide +kernel

private theorem prefix142 : 3889215793 ≤ ∑ i∈Ico 70 142,runFastSpatial i :=
  @append_fast_cost 70 138 4 3620267607 268948186 (by decide) prefix138 fast138

private theorem fast142 : 283552639 ≤ fastSpatialGroup 142 4 := by decide +kernel

private theorem prefix146 : 4172768432 ≤ ∑ i∈Ico 70 146,runFastSpatial i :=
  @append_fast_cost 70 142 4 3889215793 283552639 (by decide) prefix142 fast142

private theorem fast146 : 327193163 ≤ fastSpatialGroup 146 4 := by decide +kernel

private theorem prefix150 : 4499961595 ≤ ∑ i∈Ico 70 150,runFastSpatial i :=
  @append_fast_cost 70 146 4 4172768432 327193163 (by decide) prefix146 fast146

private theorem fast150 : 332058605 ≤ fastSpatialGroup 150 4 := by decide +kernel

private theorem prefix154 : 4832020200 ≤ ∑ i∈Ico 70 154,runFastSpatial i :=
  @append_fast_cost 70 150 4 4499961595 332058605 (by decide) prefix150 fast150

private theorem fast154 : 388726514 ≤ fastSpatialGroup 154 4 := by decide +kernel

private theorem prefix158 : 5220746714 ≤ ∑ i∈Ico 70 158,runFastSpatial i :=
  @append_fast_cost 70 154 4 4832020200 388726514 (by decide) prefix154 fast154

private theorem fast158 : 407966301 ≤ fastSpatialGroup 158 4 := by decide +kernel

private theorem prefix162 : 5628713015 ≤ ∑ i∈Ico 70 162,runFastSpatial i :=
  @append_fast_cost 70 158 4 5220746714 407966301 (by decide) prefix158 fast158

private theorem fast162 : 479604980 ≤ fastSpatialGroup 162 4 := by decide +kernel

private theorem prefix166 : 6108317995 ≤ ∑ i∈Ico 70 166,runFastSpatial i :=
  @append_fast_cost 70 162 4 5628713015 479604980 (by decide) prefix162 fast162

private theorem fast166 : 503668631 ≤ fastSpatialGroup 166 4 := by decide +kernel

private theorem prefix170 : 6611986626 ≤ ∑ i∈Ico 70 170,runFastSpatial i :=
  @append_fast_cost 70 166 4 6108317995 503668631 (by decide) prefix166 fast166

private theorem fast170 : 514514199 ≤ fastSpatialGroup 170 4 := by decide +kernel

private theorem prefix174 : 7126500825 ≤ ∑ i∈Ico 70 174,runFastSpatial i :=
  @append_fast_cost 70 170 4 6611986626 514514199 (by decide) prefix170 fast170

private theorem fast174 : 509990708 ≤ fastSpatialGroup 174 4 := by decide +kernel

private theorem prefix178 : 7636491533 ≤ ∑ i∈Ico 70 178,runFastSpatial i :=
  @append_fast_cost 70 174 4 7126500825 509990708 (by decide) prefix174 fast174

private theorem fast178 : 506385281 ≤ fastSpatialGroup 178 4 := by decide +kernel

private theorem prefix182 : 8142876814 ≤ ∑ i∈Ico 70 182,runFastSpatial i :=
  @append_fast_cost 70 178 4 7636491533 506385281 (by decide) prefix178 fast178

private theorem fast182 : 475312224 ≤ fastSpatialGroup 182 4 := by decide +kernel

private theorem prefix186 : 8618189038 ≤ ∑ i∈Ico 70 186,runFastSpatial i :=
  @append_fast_cost 70 182 4 8142876814 475312224 (by decide) prefix182 fast182

private theorem fast186 : 451519381 ≤ fastSpatialGroup 186 4 := by decide +kernel

private theorem prefix190 : 9069708419 ≤ ∑ i∈Ico 70 190,runFastSpatial i :=
  @append_fast_cost 70 186 4 8618189038 451519381 (by decide) prefix186 fast186

private theorem fast190 : 361041729 ≤ fastSpatialGroup 190 4 := by decide +kernel

private theorem prefix194 : 9430750148 ≤ ∑ i∈Ico 70 194,runFastSpatial i :=
  @append_fast_cost 70 190 4 9069708419 361041729 (by decide) prefix190 fast190

private theorem fast194 : 399737596 ≤ fastSpatialGroup 194 4 := by decide +kernel

private theorem prefix198 : 9830487744 ≤ ∑ i∈Ico 70 198,runFastSpatial i :=
  @append_fast_cost 70 194 4 9430750148 399737596 (by decide) prefix194 fast194

private theorem fast198 : 345698021 ≤ fastSpatialGroup 198 4 := by decide +kernel

private theorem prefix202 : 10176185765 ≤ ∑ i∈Ico 70 202,runFastSpatial i :=
  @append_fast_cost 70 198 4 9830487744 345698021 (by decide) prefix198 fast198

private theorem fast202 : 366779797 ≤ fastSpatialGroup 202 4 := by decide +kernel

private theorem prefix206 : 10542965562 ≤ ∑ i∈Ico 70 206,runFastSpatial i :=
  @append_fast_cost 70 202 4 10176185765 366779797 (by decide) prefix202 fast202

private theorem fast206 : 361400282 ≤ fastSpatialGroup 206 4 := by decide +kernel

private theorem prefix210 : 10904365844 ≤ ∑ i∈Ico 70 210,runFastSpatial i :=
  @append_fast_cost 70 206 4 10542965562 361400282 (by decide) prefix206 fast206

private theorem fast210 : 405043954 ≤ fastSpatialGroup 210 4 := by decide +kernel

private theorem prefix214 : 11309409798 ≤ ∑ i∈Ico 70 214,runFastSpatial i :=
  @append_fast_cost 70 210 4 10904365844 405043954 (by decide) prefix210 fast210

private theorem fast214 : 418549525 ≤ fastSpatialGroup 214 4 := by decide +kernel

private theorem prefix218 : 11727959323 ≤ ∑ i∈Ico 70 218,runFastSpatial i :=
  @append_fast_cost 70 214 4 11309409798 418549525 (by decide) prefix214 fast214

private theorem fast218 : 350154254 ≤ fastSpatialGroup 218 4 := by decide +kernel

private theorem prefix222 : 12078113577 ≤ ∑ i∈Ico 70 222,runFastSpatial i :=
  @append_fast_cost 70 218 4 11727959323 350154254 (by decide) prefix218 fast218

private theorem fast222 : 372645226 ≤ fastSpatialGroup 222 4 := by decide +kernel

private theorem prefix226 : 12450758803 ≤ ∑ i∈Ico 70 226,runFastSpatial i :=
  @append_fast_cost 70 222 4 12078113577 372645226 (by decide) prefix222 fast222

private theorem fast226 : 303557369 ≤ fastSpatialGroup 226 4 := by decide +kernel

private theorem prefix230 : 12754316172 ≤ ∑ i∈Ico 70 230,runFastSpatial i :=
  @append_fast_cost 70 226 4 12450758803 303557369 (by decide) prefix226 fast226

private theorem fast230 : 410366081 ≤ fastSpatialGroup 230 4 := by decide +kernel

private theorem prefix234 : 13164682253 ≤ ∑ i∈Ico 70 234,runFastSpatial i :=
  @append_fast_cost 70 230 4 12754316172 410366081 (by decide) prefix230 fast230

private theorem fast234 : 309190895 ≤ fastSpatialGroup 234 4 := by decide +kernel

private theorem prefix238 : 13473873148 ≤ ∑ i∈Ico 70 238,runFastSpatial i :=
  @append_fast_cost 70 234 4 13164682253 309190895 (by decide) prefix234 fast234

private theorem fast238 : 356699091 ≤ fastSpatialGroup 238 4 := by decide +kernel

private theorem prefix242 : 13830572239 ≤ ∑ i∈Ico 70 242,runFastSpatial i :=
  @append_fast_cost 70 238 4 13473873148 356699091 (by decide) prefix238 fast238

private theorem fast242 : 331901349 ≤ fastSpatialGroup 242 4 := by decide +kernel

private theorem prefix246 : 14162473588 ≤ ∑ i∈Ico 70 246,runFastSpatial i :=
  @append_fast_cost 70 242 4 13830572239 331901349 (by decide) prefix242 fast242

private theorem fast246 : 369526160 ≤ fastSpatialGroup 246 4 := by decide +kernel

private theorem prefix250 : 14531999748 ≤ ∑ i∈Ico 70 250,runFastSpatial i :=
  @append_fast_cost 70 246 4 14162473588 369526160 (by decide) prefix246 fast246

private theorem fast250 : 274350863 ≤ fastSpatialGroup 250 4 := by decide +kernel

private theorem prefix254 : 14806350611 ≤ ∑ i∈Ico 70 254,runFastSpatial i :=
  @append_fast_cost 70 250 4 14531999748 274350863 (by decide) prefix250 fast250

private theorem fast254 : 352820518 ≤ fastSpatialGroup 254 4 := by decide +kernel

private theorem prefix258 : 15159171129 ≤ ∑ i∈Ico 70 258,runFastSpatial i :=
  @append_fast_cost 70 254 4 14806350611 352820518 (by decide) prefix254 fast254

private theorem fast258 : 209333144 ≤ fastSpatialGroup 258 4 := by decide +kernel

private theorem prefix262 : 15368504273 ≤ ∑ i∈Ico 70 262,runFastSpatial i :=
  @append_fast_cost 70 258 4 15159171129 209333144 (by decide) prefix258 fast258

private theorem fast262 : 179309893 ≤ fastSpatialGroup 262 4 := by decide +kernel

private theorem prefix266 : 15547814166 ≤ ∑ i∈Ico 70 266,runFastSpatial i :=
  @append_fast_cost 70 262 4 15368504273 179309893 (by decide) prefix262 fast262

private theorem fast266 : 49145712 ≤ fastSpatialGroup 266 4 := by decide +kernel

private theorem prefix270 : 15596959878 ≤ ∑ i∈Ico 70 270,runFastSpatial i :=
  @append_fast_cost 70 266 4 15547814166 49145712 (by decide) prefix266 fast266

private theorem fast270 : 229989142 ≤ fastSpatialGroup 270 4 := by decide +kernel

private theorem prefix274 : 15826949020 ≤ ∑ i∈Ico 70 274,runFastSpatial i :=
  @append_fast_cost 70 270 4 15596959878 229989142 (by decide) prefix270 fast270

private theorem fast274 : 796171593 ≤ fastSpatialGroup 274 4 := by decide +kernel

private theorem prefix278 : 16623120613 ≤ ∑ i∈Ico 70 278,runFastSpatial i :=
  @append_fast_cost 70 274 4 15826949020 796171593 (by decide) prefix274 fast274

private theorem fast278 : 1381794112 ≤ fastSpatialGroup 278 4 := by decide +kernel

private theorem prefix282 : 18004914725 ≤ ∑ i∈Ico 70 282,runFastSpatial i :=
  @append_fast_cost 70 278 4 16623120613 1381794112 (by decide) prefix278 fast278

private theorem fast282 : 1375339865 ≤ fastSpatialGroup 282 4 := by decide +kernel

private theorem prefix286 : 19380254590 ≤ ∑ i∈Ico 70 286,runFastSpatial i :=
  @append_fast_cost 70 282 4 18004914725 1375339865 (by decide) prefix282 fast282

private theorem fast286 : 1511066973 ≤ fastSpatialGroup 286 4 := by decide +kernel

private theorem prefix290 : 20891321563 ≤ ∑ i∈Ico 70 290,runFastSpatial i :=
  @append_fast_cost 70 286 4 19380254590 1511066973 (by decide) prefix286 fast286

private theorem fast290 : 1912653442 ≤ fastSpatialGroup 290 4 := by decide +kernel

private theorem prefix294 : 22803975005 ≤ ∑ i∈Ico 70 294,runFastSpatial i :=
  @append_fast_cost 70 290 4 20891321563 1912653442 (by decide) prefix290 fast290

private theorem fast294 : 1902271842 ≤ fastSpatialGroup 294 4 := by decide +kernel

private theorem prefix298 : 24706246847 ≤ ∑ i∈Ico 70 298,runFastSpatial i :=
  @append_fast_cost 70 294 4 22803975005 1902271842 (by decide) prefix294 fast294

private theorem fast298 : 1912655064 ≤ fastSpatialGroup 298 4 := by decide +kernel

private theorem prefix302 : 26618901911 ≤ ∑ i∈Ico 70 302,runFastSpatial i :=
  @append_fast_cost 70 298 4 24706246847 1912655064 (by decide) prefix298 fast298

private theorem fast302 : 2487335261 ≤ fastSpatialGroup 302 4 := by decide +kernel

private theorem prefix306 : 29106237172 ≤ ∑ i∈Ico 70 306,runFastSpatial i :=
  @append_fast_cost 70 302 4 26618901911 2487335261 (by decide) prefix302 fast302

private theorem fast306 : 2712579125 ≤ fastSpatialGroup 306 4 := by decide +kernel

private theorem prefix310 : 31818816297 ≤ ∑ i∈Ico 70 310,runFastSpatial i :=
  @append_fast_cost 70 306 4 29106237172 2712579125 (by decide) prefix306 fast306

private theorem fast310 : 3281935077 ≤ fastSpatialGroup 310 4 := by decide +kernel

private theorem prefix314 : 35100751374 ≤ ∑ i∈Ico 70 314,runFastSpatial i :=
  @append_fast_cost 70 310 4 31818816297 3281935077 (by decide) prefix310 fast310

private theorem fast314 : 2766206246 ≤ fastSpatialGroup 314 3 := by decide +kernel

private theorem prefix317 : 37866957620 ≤ ∑ i∈Ico 70 317,runFastSpatial i :=
  @append_fast_cost 70 314 3 35100751374 2766206246 (by decide) prefix314 fast314

theorem runFastSpatial_total : 37860000000 ≤ ∑ i∈Ico 70 317,runFastSpatial i :=
  (by decide : 37860000000 ≤ 37866957620).trans prefix317

#print axioms runFastSpatial_total

end OppermannP2.D9Terminal.H689
