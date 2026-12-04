import OppermannP2.Analytic.D9RunDualReceipts
import OppermannP2.Analytic.D9RunTableFast693

namespace OppermannP2.D9Terminal.H693

open Finset BrunBudget D9CoarseProfile

set_option maxRecDepth 50000
set_option maxHeartbeats 0
set_option Elab.async false

def runFastSpatial (i : ℕ) : ℕ :=
  RunReceipt.fastSpatialWord Registry693.packedPrice anchor i (runReceipts i)

private def fastSpatialGroup (start count : ℕ) : ℕ :=
  ((List.range' start count).map runFastSpatial).sum

private theorem append_fast_cost {start mid count x y : ℕ} (left : start ≤ mid)
    (lower : x ≤ ∑ i∈Ico start mid,runFastSpatial i) (added : y ≤ fastSpatialGroup mid count) :
    x+y ≤ ∑ i∈Ico start (mid+count),runFastSpatial i := by
  rw [←sum_Ico_consecutive runFastSpatial left (Nat.le_add_right _ _)]
  apply Nat.add_le_add lower
  rw [←List.toFinset_range'_1,List.sum_toFinset _ List.nodup_range',←fastSpatialGroup]
  exact added


private theorem fast70 : 221817234 ≤ fastSpatialGroup 70 4 := by decide +kernel

private theorem prefix74 : 221817234 ≤ ∑ i∈Ico 70 74,runFastSpatial i :=
  @append_fast_cost 70 70 4 0 221817234 (by decide) (by simp only [Ico_self,sum_empty,le_refl]) fast70

private theorem fast74 : 244436687 ≤ fastSpatialGroup 74 4 := by decide +kernel

private theorem prefix78 : 466253921 ≤ ∑ i∈Ico 70 78,runFastSpatial i :=
  @append_fast_cost 70 74 4 221817234 244436687 (by decide) prefix74 fast74

private theorem fast78 : 241818976 ≤ fastSpatialGroup 78 4 := by decide +kernel

private theorem prefix82 : 708072897 ≤ ∑ i∈Ico 70 82,runFastSpatial i :=
  @append_fast_cost 70 78 4 466253921 241818976 (by decide) prefix78 fast78

private theorem fast82 : 239439052 ≤ fastSpatialGroup 82 4 := by decide +kernel

private theorem prefix86 : 947511949 ≤ ∑ i∈Ico 70 86,runFastSpatial i :=
  @append_fast_cost 70 82 4 708072897 239439052 (by decide) prefix82 fast82

private theorem fast86 : 237261946 ≤ fastSpatialGroup 86 4 := by decide +kernel

private theorem prefix90 : 1184773895 ≤ ∑ i∈Ico 70 90,runFastSpatial i :=
  @append_fast_cost 70 86 4 947511949 237261946 (by decide) prefix86 fast86

private theorem fast90 : 235259354 ≤ fastSpatialGroup 90 4 := by decide +kernel

private theorem prefix94 : 1420033249 ≤ ∑ i∈Ico 70 94,runFastSpatial i :=
  @append_fast_cost 70 90 4 1184773895 235259354 (by decide) prefix90 fast90

private theorem fast94 : 233435509 ≤ fastSpatialGroup 94 4 := by decide +kernel

private theorem prefix98 : 1653468758 ≤ ∑ i∈Ico 70 98,runFastSpatial i :=
  @append_fast_cost 70 94 4 1420033249 233435509 (by decide) prefix94 fast94

private theorem fast98 : 232732000 ≤ fastSpatialGroup 98 4 := by decide +kernel

private theorem prefix102 : 1886200758 ≤ ∑ i∈Ico 70 102,runFastSpatial i :=
  @append_fast_cost 70 98 4 1653468758 232732000 (by decide) prefix98 fast98

private theorem fast102 : 206946831 ≤ fastSpatialGroup 102 4 := by decide +kernel

private theorem prefix106 : 2093147589 ≤ ∑ i∈Ico 70 106,runFastSpatial i :=
  @append_fast_cost 70 102 4 1886200758 206946831 (by decide) prefix102 fast102

private theorem fast106 : 126898935 ≤ fastSpatialGroup 106 4 := by decide +kernel

private theorem prefix110 : 2220046524 ≤ ∑ i∈Ico 70 110,runFastSpatial i :=
  @append_fast_cost 70 106 4 2093147589 126898935 (by decide) prefix106 fast106

private theorem fast110 : 144937844 ≤ fastSpatialGroup 110 4 := by decide +kernel

private theorem prefix114 : 2364984368 ≤ ∑ i∈Ico 70 114,runFastSpatial i :=
  @append_fast_cost 70 110 4 2220046524 144937844 (by decide) prefix110 fast110

private theorem fast114 : 149722318 ≤ fastSpatialGroup 114 4 := by decide +kernel

private theorem prefix118 : 2514706686 ≤ ∑ i∈Ico 70 118,runFastSpatial i :=
  @append_fast_cost 70 114 4 2364984368 149722318 (by decide) prefix114 fast114

private theorem fast118 : 169421968 ≤ fastSpatialGroup 118 4 := by decide +kernel

private theorem prefix122 : 2684128654 ≤ ∑ i∈Ico 70 122,runFastSpatial i :=
  @append_fast_cost 70 118 4 2514706686 169421968 (by decide) prefix118 fast118

private theorem fast122 : 172882830 ≤ fastSpatialGroup 122 4 := by decide +kernel

private theorem prefix126 : 2857011484 ≤ ∑ i∈Ico 70 126,runFastSpatial i :=
  @append_fast_cost 70 122 4 2684128654 172882830 (by decide) prefix122 fast122

private theorem fast126 : 200737955 ≤ fastSpatialGroup 126 4 := by decide +kernel

private theorem prefix130 : 3057749439 ≤ ∑ i∈Ico 70 130,runFastSpatial i :=
  @append_fast_cost 70 126 4 2857011484 200737955 (by decide) prefix126 fast126

private theorem fast130 : 204863331 ≤ fastSpatialGroup 130 4 := by decide +kernel

private theorem prefix134 : 3262612770 ≤ ∑ i∈Ico 70 134,runFastSpatial i :=
  @append_fast_cost 70 130 4 3057749439 204863331 (by decide) prefix130 fast130

private theorem fast134 : 234132702 ≤ fastSpatialGroup 134 4 := by decide +kernel

private theorem prefix138 : 3496745472 ≤ ∑ i∈Ico 70 138,runFastSpatial i :=
  @append_fast_cost 70 134 4 3262612770 234132702 (by decide) prefix134 fast134

private theorem fast138 : 241091366 ≤ fastSpatialGroup 138 4 := by decide +kernel

private theorem prefix142 : 3737836838 ≤ ∑ i∈Ico 70 142,runFastSpatial i :=
  @append_fast_cost 70 138 4 3496745472 241091366 (by decide) prefix138 fast138

private theorem fast142 : 272774018 ≤ fastSpatialGroup 142 4 := by decide +kernel

private theorem prefix146 : 4010610856 ≤ ∑ i∈Ico 70 146,runFastSpatial i :=
  @append_fast_cost 70 142 4 3737836838 272774018 (by decide) prefix142 fast142

private theorem fast146 : 315760458 ≤ fastSpatialGroup 146 4 := by decide +kernel

private theorem prefix150 : 4326371314 ≤ ∑ i∈Ico 70 150,runFastSpatial i :=
  @append_fast_cost 70 146 4 4010610856 315760458 (by decide) prefix146 fast146

private theorem fast150 : 329917999 ≤ fastSpatialGroup 150 4 := by decide +kernel

private theorem prefix154 : 4656289313 ≤ ∑ i∈Ico 70 154,runFastSpatial i :=
  @append_fast_cost 70 150 4 4326371314 329917999 (by decide) prefix150 fast150

private theorem fast154 : 376196728 ≤ fastSpatialGroup 154 4 := by decide +kernel

private theorem prefix158 : 5032486041 ≤ ∑ i∈Ico 70 158,runFastSpatial i :=
  @append_fast_cost 70 154 4 4656289313 376196728 (by decide) prefix154 fast154

private theorem fast158 : 387019342 ≤ fastSpatialGroup 158 4 := by decide +kernel

private theorem prefix162 : 5419505383 ≤ ∑ i∈Ico 70 162,runFastSpatial i :=
  @append_fast_cost 70 158 4 5032486041 387019342 (by decide) prefix158 fast158

private theorem fast162 : 430100128 ≤ fastSpatialGroup 162 4 := by decide +kernel

private theorem prefix166 : 5849605511 ≤ ∑ i∈Ico 70 166,runFastSpatial i :=
  @append_fast_cost 70 162 4 5419505383 430100128 (by decide) prefix162 fast162

private theorem fast166 : 482528663 ≤ fastSpatialGroup 166 4 := by decide +kernel

private theorem prefix170 : 6332134174 ≤ ∑ i∈Ico 70 170,runFastSpatial i :=
  @append_fast_cost 70 166 4 5849605511 482528663 (by decide) prefix166 fast166

private theorem fast170 : 503500055 ≤ fastSpatialGroup 170 4 := by decide +kernel

private theorem prefix174 : 6835634229 ≤ ∑ i∈Ico 70 174,runFastSpatial i :=
  @append_fast_cost 70 170 4 6332134174 503500055 (by decide) prefix170 fast170

private theorem fast174 : 509099326 ≤ fastSpatialGroup 174 4 := by decide +kernel

private theorem prefix178 : 7344733555 ≤ ∑ i∈Ico 70 178,runFastSpatial i :=
  @append_fast_cost 70 174 4 6835634229 509099326 (by decide) prefix174 fast174

private theorem fast178 : 509139147 ≤ fastSpatialGroup 178 4 := by decide +kernel

private theorem prefix182 : 7853872702 ≤ ∑ i∈Ico 70 182,runFastSpatial i :=
  @append_fast_cost 70 178 4 7344733555 509139147 (by decide) prefix178 fast178

private theorem fast182 : 459990397 ≤ fastSpatialGroup 182 4 := by decide +kernel

private theorem prefix186 : 8313863099 ≤ ∑ i∈Ico 70 186,runFastSpatial i :=
  @append_fast_cost 70 182 4 7853872702 459990397 (by decide) prefix182 fast182

private theorem fast186 : 429987718 ≤ fastSpatialGroup 186 4 := by decide +kernel

private theorem prefix190 : 8743850817 ≤ ∑ i∈Ico 70 190,runFastSpatial i :=
  @append_fast_cost 70 186 4 8313863099 429987718 (by decide) prefix186 fast186

private theorem fast190 : 360785576 ≤ fastSpatialGroup 190 4 := by decide +kernel

private theorem prefix194 : 9104636393 ≤ ∑ i∈Ico 70 194,runFastSpatial i :=
  @append_fast_cost 70 190 4 8743850817 360785576 (by decide) prefix190 fast190

private theorem fast194 : 400427305 ≤ fastSpatialGroup 194 4 := by decide +kernel

private theorem prefix198 : 9505063698 ≤ ∑ i∈Ico 70 198,runFastSpatial i :=
  @append_fast_cost 70 194 4 9104636393 400427305 (by decide) prefix194 fast194

private theorem fast198 : 346511362 ≤ fastSpatialGroup 198 4 := by decide +kernel

private theorem prefix202 : 9851575060 ≤ ∑ i∈Ico 70 202,runFastSpatial i :=
  @append_fast_cost 70 198 4 9505063698 346511362 (by decide) prefix198 fast198

private theorem fast202 : 409157518 ≤ fastSpatialGroup 202 4 := by decide +kernel

private theorem prefix206 : 10260732578 ≤ ∑ i∈Ico 70 206,runFastSpatial i :=
  @append_fast_cost 70 202 4 9851575060 409157518 (by decide) prefix202 fast202

private theorem fast206 : 361521078 ≤ fastSpatialGroup 206 4 := by decide +kernel

private theorem prefix210 : 10622253656 ≤ ∑ i∈Ico 70 210,runFastSpatial i :=
  @append_fast_cost 70 206 4 10260732578 361521078 (by decide) prefix206 fast206

private theorem fast210 : 351312077 ≤ fastSpatialGroup 210 4 := by decide +kernel

private theorem prefix214 : 10973565733 ≤ ∑ i∈Ico 70 214,runFastSpatial i :=
  @append_fast_cost 70 210 4 10622253656 351312077 (by decide) prefix210 fast210

private theorem fast214 : 420145891 ≤ fastSpatialGroup 214 4 := by decide +kernel

private theorem prefix218 : 11393711624 ≤ ∑ i∈Ico 70 218,runFastSpatial i :=
  @append_fast_cost 70 214 4 10973565733 420145891 (by decide) prefix214 fast214

private theorem fast218 : 351778308 ≤ fastSpatialGroup 218 4 := by decide +kernel

private theorem prefix222 : 11745489932 ≤ ∑ i∈Ico 70 222,runFastSpatial i :=
  @append_fast_cost 70 218 4 11393711624 351778308 (by decide) prefix218 fast218

private theorem fast222 : 373291546 ≤ fastSpatialGroup 222 4 := by decide +kernel

private theorem prefix226 : 12118781478 ≤ ∑ i∈Ico 70 226,runFastSpatial i :=
  @append_fast_cost 70 222 4 11745489932 373291546 (by decide) prefix222 fast222

private theorem fast226 : 305448486 ≤ fastSpatialGroup 226 4 := by decide +kernel

private theorem prefix230 : 12424229964 ≤ ∑ i∈Ico 70 230,runFastSpatial i :=
  @append_fast_cost 70 226 4 12118781478 305448486 (by decide) prefix226 fast226

private theorem fast230 : 413024540 ≤ fastSpatialGroup 230 4 := by decide +kernel

private theorem prefix234 : 12837254504 ≤ ∑ i∈Ico 70 234,runFastSpatial i :=
  @append_fast_cost 70 230 4 12424229964 413024540 (by decide) prefix230 fast230

private theorem fast234 : 311442374 ≤ fastSpatialGroup 234 4 := by decide +kernel

private theorem prefix238 : 13148696878 ≤ ∑ i∈Ico 70 238,runFastSpatial i :=
  @append_fast_cost 70 234 4 12837254504 311442374 (by decide) prefix234 fast234

private theorem fast238 : 358382943 ≤ fastSpatialGroup 238 4 := by decide +kernel

private theorem prefix242 : 13507079821 ≤ ∑ i∈Ico 70 242,runFastSpatial i :=
  @append_fast_cost 70 238 4 13148696878 358382943 (by decide) prefix238 fast238

private theorem fast242 : 333999865 ≤ fastSpatialGroup 242 4 := by decide +kernel

private theorem prefix246 : 13841079686 ≤ ∑ i∈Ico 70 246,runFastSpatial i :=
  @append_fast_cost 70 242 4 13507079821 333999865 (by decide) prefix242 fast242

private theorem fast246 : 337185285 ≤ fastSpatialGroup 246 4 := by decide +kernel

private theorem prefix250 : 14178264971 ≤ ∑ i∈Ico 70 250,runFastSpatial i :=
  @append_fast_cost 70 246 4 13841079686 337185285 (by decide) prefix246 fast246

private theorem fast250 : 287908346 ≤ fastSpatialGroup 250 4 := by decide +kernel

private theorem prefix254 : 14466173317 ≤ ∑ i∈Ico 70 254,runFastSpatial i :=
  @append_fast_cost 70 250 4 14178264971 287908346 (by decide) prefix250 fast250

private theorem fast254 : 362835687 ≤ fastSpatialGroup 254 4 := by decide +kernel

private theorem prefix258 : 14829009004 ≤ ∑ i∈Ico 70 258,runFastSpatial i :=
  @append_fast_cost 70 254 4 14466173317 362835687 (by decide) prefix254 fast254

private theorem fast258 : 261277692 ≤ fastSpatialGroup 258 4 := by decide +kernel

private theorem prefix262 : 15090286696 ≤ ∑ i∈Ico 70 262,runFastSpatial i :=
  @append_fast_cost 70 258 4 14829009004 261277692 (by decide) prefix258 fast258

private theorem fast262 : 236018774 ≤ fastSpatialGroup 262 4 := by decide +kernel

private theorem prefix266 : 15326305470 ≤ ∑ i∈Ico 70 266,runFastSpatial i :=
  @append_fast_cost 70 262 4 15090286696 236018774 (by decide) prefix262 fast262

private theorem fast266 : 69257652 ≤ fastSpatialGroup 266 4 := by decide +kernel

private theorem prefix270 : 15395563122 ≤ ∑ i∈Ico 70 270,runFastSpatial i :=
  @append_fast_cost 70 266 4 15326305470 69257652 (by decide) prefix266 fast266

private theorem fast270 : 111603436 ≤ fastSpatialGroup 270 4 := by decide +kernel

private theorem prefix274 : 15507166558 ≤ ∑ i∈Ico 70 274,runFastSpatial i :=
  @append_fast_cost 70 270 4 15395563122 111603436 (by decide) prefix270 fast270

private theorem fast274 : 467483733 ≤ fastSpatialGroup 274 4 := by decide +kernel

private theorem prefix278 : 15974650291 ≤ ∑ i∈Ico 70 278,runFastSpatial i :=
  @append_fast_cost 70 274 4 15507166558 467483733 (by decide) prefix274 fast274

private theorem fast278 : 1191923877 ≤ fastSpatialGroup 278 4 := by decide +kernel

private theorem prefix282 : 17166574168 ≤ ∑ i∈Ico 70 282,runFastSpatial i :=
  @append_fast_cost 70 278 4 15974650291 1191923877 (by decide) prefix278 fast278

private theorem fast282 : 1382887626 ≤ fastSpatialGroup 282 4 := by decide +kernel

private theorem prefix286 : 18549461794 ≤ ∑ i∈Ico 70 286,runFastSpatial i :=
  @append_fast_cost 70 282 4 17166574168 1382887626 (by decide) prefix282 fast282

private theorem fast286 : 1384219989 ≤ fastSpatialGroup 286 4 := by decide +kernel

private theorem prefix290 : 19933681783 ≤ ∑ i∈Ico 70 290,runFastSpatial i :=
  @append_fast_cost 70 286 4 18549461794 1384219989 (by decide) prefix286 fast286

private theorem fast290 : 1793584814 ≤ fastSpatialGroup 290 4 := by decide +kernel

private theorem prefix294 : 21727266597 ≤ ∑ i∈Ico 70 294,runFastSpatial i :=
  @append_fast_cost 70 290 4 19933681783 1793584814 (by decide) prefix290 fast290

private theorem fast294 : 1931188264 ≤ fastSpatialGroup 294 4 := by decide +kernel

private theorem prefix298 : 23658454861 ≤ ∑ i∈Ico 70 298,runFastSpatial i :=
  @append_fast_cost 70 294 4 21727266597 1931188264 (by decide) prefix294 fast294

private theorem fast298 : 1929472554 ≤ fastSpatialGroup 298 4 := by decide +kernel

private theorem prefix302 : 25587927415 ≤ ∑ i∈Ico 70 302,runFastSpatial i :=
  @append_fast_cost 70 298 4 23658454861 1929472554 (by decide) prefix298 fast298

private theorem fast302 : 2140795478 ≤ fastSpatialGroup 302 4 := by decide +kernel

private theorem prefix306 : 27728722893 ≤ ∑ i∈Ico 70 306,runFastSpatial i :=
  @append_fast_cost 70 302 4 25587927415 2140795478 (by decide) prefix302 fast302

private theorem fast306 : 2738386858 ≤ fastSpatialGroup 306 4 := by decide +kernel

private theorem prefix310 : 30467109751 ≤ ∑ i∈Ico 70 310,runFastSpatial i :=
  @append_fast_cost 70 306 4 27728722893 2738386858 (by decide) prefix306 fast306

private theorem fast310 : 3070149039 ≤ fastSpatialGroup 310 4 := by decide +kernel

private theorem prefix314 : 33537258790 ≤ ∑ i∈Ico 70 314,runFastSpatial i :=
  @append_fast_cost 70 310 4 30467109751 3070149039 (by decide) prefix310 fast310

private theorem fast314 : 3645659644 ≤ fastSpatialGroup 314 4 := by decide +kernel

private theorem prefix318 : 37182918434 ≤ ∑ i∈Ico 70 318,runFastSpatial i :=
  @append_fast_cost 70 314 4 33537258790 3645659644 (by decide) prefix314 fast314

private theorem fast318 : 1770518608 ≤ fastSpatialGroup 318 2 := by decide +kernel

private theorem prefix320 : 38953437042 ≤ ∑ i∈Ico 70 320,runFastSpatial i :=
  @append_fast_cost 70 318 2 37182918434 1770518608 (by decide) prefix318 fast318

theorem runFastSpatial_total : 38950000000 ≤ ∑ i∈Ico 70 320,runFastSpatial i :=
  (by decide : 38950000000 ≤ 38953437042).trans prefix320

#print axioms runFastSpatial_total

end OppermannP2.D9Terminal.H693
