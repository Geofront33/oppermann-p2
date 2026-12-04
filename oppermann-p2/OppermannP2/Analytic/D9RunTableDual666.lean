import OppermannP2.Analytic.D9RunDualReceipts
import OppermannP2.Analytic.D9RunTableFast666

namespace OppermannP2.D9Terminal.H666

open Finset BrunBudget D9CoarseProfile

set_option maxRecDepth 50000
set_option maxHeartbeats 0
set_option Elab.async false

def runFastSpatial (i : ℕ) : ℕ :=
  RunReceipt.fastSpatialWord Registry666.packedPrice anchor i (runReceipts i)

private def fastSpatialGroup (start count : ℕ) : ℕ :=
  ((List.range' start count).map runFastSpatial).sum

private theorem append_fast_cost {start mid count x y : ℕ} (left : start ≤ mid)
    (lower : x ≤ ∑ i∈Ico start mid,runFastSpatial i) (added : y ≤ fastSpatialGroup mid count) :
    x+y ≤ ∑ i∈Ico start (mid+count),runFastSpatial i := by
  rw [←sum_Ico_consecutive runFastSpatial left (Nat.le_add_right _ _)]
  apply Nat.add_le_add lower
  rw [←List.toFinset_range'_1,List.sum_toFinset _ List.nodup_range',←fastSpatialGroup]
  exact added


private theorem fast70 : 255981360 ≤ fastSpatialGroup 70 4 := by decide +kernel

private theorem prefix74 : 255981360 ≤ ∑ i∈Ico 70 74,runFastSpatial i :=
  @append_fast_cost 70 70 4 0 255981360 (by decide) (by simp only [Ico_self,sum_empty,le_refl]) fast70

private theorem fast74 : 295301365 ≤ fastSpatialGroup 74 4 := by decide +kernel

private theorem prefix78 : 551282725 ≤ ∑ i∈Ico 70 78,runFastSpatial i :=
  @append_fast_cost 70 74 4 255981360 295301365 (by decide) prefix74 fast74

private theorem fast78 : 291605622 ≤ fastSpatialGroup 78 4 := by decide +kernel

private theorem prefix82 : 842888347 ≤ ∑ i∈Ico 70 82,runFastSpatial i :=
  @append_fast_cost 70 78 4 551282725 291605622 (by decide) prefix78 fast78

private theorem fast82 : 288217461 ≤ fastSpatialGroup 82 4 := by decide +kernel

private theorem prefix86 : 1131105808 ≤ ∑ i∈Ico 70 86,runFastSpatial i :=
  @append_fast_cost 70 82 4 842888347 288217461 (by decide) prefix82 fast82

private theorem fast86 : 285092541 ≤ fastSpatialGroup 86 4 := by decide +kernel

private theorem prefix90 : 1416198349 ≤ ∑ i∈Ico 70 90,runFastSpatial i :=
  @append_fast_cost 70 86 4 1131105808 285092541 (by decide) prefix86 fast86

private theorem fast90 : 282260432 ≤ fastSpatialGroup 90 4 := by decide +kernel

private theorem prefix94 : 1698458781 ≤ ∑ i∈Ico 70 94,runFastSpatial i :=
  @append_fast_cost 70 90 4 1416198349 282260432 (by decide) prefix90 fast90

private theorem fast94 : 281504900 ≤ fastSpatialGroup 94 4 := by decide +kernel

private theorem prefix98 : 1979963681 ≤ ∑ i∈Ico 70 98,runFastSpatial i :=
  @append_fast_cost 70 94 4 1698458781 281504900 (by decide) prefix94 fast94

private theorem fast98 : 185585769 ≤ fastSpatialGroup 98 4 := by decide +kernel

private theorem prefix102 : 2165549450 ≤ ∑ i∈Ico 70 102,runFastSpatial i :=
  @append_fast_cost 70 98 4 1979963681 185585769 (by decide) prefix98 fast98

private theorem fast102 : 134737990 ≤ fastSpatialGroup 102 4 := by decide +kernel

private theorem prefix106 : 2300287440 ≤ ∑ i∈Ico 70 106,runFastSpatial i :=
  @append_fast_cost 70 102 4 2165549450 134737990 (by decide) prefix102 fast102

private theorem fast106 : 134660096 ≤ fastSpatialGroup 106 4 := by decide +kernel

private theorem prefix110 : 2434947536 ≤ ∑ i∈Ico 70 110,runFastSpatial i :=
  @append_fast_cost 70 106 4 2300287440 134660096 (by decide) prefix106 fast106

private theorem fast110 : 158491564 ≤ fastSpatialGroup 110 4 := by decide +kernel

private theorem prefix114 : 2593439100 ≤ ∑ i∈Ico 70 114,runFastSpatial i :=
  @append_fast_cost 70 110 4 2434947536 158491564 (by decide) prefix110 fast110

private theorem fast114 : 183335312 ≤ fastSpatialGroup 114 4 := by decide +kernel

private theorem prefix118 : 2776774412 ≤ ∑ i∈Ico 70 118,runFastSpatial i :=
  @append_fast_cost 70 114 4 2593439100 183335312 (by decide) prefix114 fast114

private theorem fast118 : 207727715 ≤ fastSpatialGroup 118 4 := by decide +kernel

private theorem prefix122 : 2984502127 ≤ ∑ i∈Ico 70 122,runFastSpatial i :=
  @append_fast_cost 70 118 4 2776774412 207727715 (by decide) prefix118 fast118

private theorem fast122 : 243610878 ≤ fastSpatialGroup 122 4 := by decide +kernel

private theorem prefix126 : 3228113005 ≤ ∑ i∈Ico 70 126,runFastSpatial i :=
  @append_fast_cost 70 122 4 2984502127 243610878 (by decide) prefix122 fast122

private theorem fast126 : 244305143 ≤ fastSpatialGroup 126 4 := by decide +kernel

private theorem prefix130 : 3472418148 ≤ ∑ i∈Ico 70 130,runFastSpatial i :=
  @append_fast_cost 70 126 4 3228113005 244305143 (by decide) prefix126 fast126

private theorem fast130 : 254986899 ≤ fastSpatialGroup 130 4 := by decide +kernel

private theorem prefix134 : 3727405047 ≤ ∑ i∈Ico 70 134,runFastSpatial i :=
  @append_fast_cost 70 130 4 3472418148 254986899 (by decide) prefix130 fast130

private theorem fast134 : 289208225 ≤ fastSpatialGroup 134 4 := by decide +kernel

private theorem prefix138 : 4016613272 ≤ ∑ i∈Ico 70 138,runFastSpatial i :=
  @append_fast_cost 70 134 4 3727405047 289208225 (by decide) prefix134 fast134

private theorem fast138 : 333257795 ≤ fastSpatialGroup 138 4 := by decide +kernel

private theorem prefix142 : 4349871067 ≤ ∑ i∈Ico 70 142,runFastSpatial i :=
  @append_fast_cost 70 138 4 4016613272 333257795 (by decide) prefix138 fast138

private theorem fast142 : 344569965 ≤ fastSpatialGroup 142 4 := by decide +kernel

private theorem prefix146 : 4694441032 ≤ ∑ i∈Ico 70 146,runFastSpatial i :=
  @append_fast_cost 70 142 4 4349871067 344569965 (by decide) prefix142 fast142

private theorem fast146 : 388406762 ≤ fastSpatialGroup 146 4 := by decide +kernel

private theorem prefix150 : 5082847794 ≤ ∑ i∈Ico 70 150,runFastSpatial i :=
  @append_fast_cost 70 146 4 4694441032 388406762 (by decide) prefix146 fast146

private theorem fast150 : 393772706 ≤ fastSpatialGroup 150 4 := by decide +kernel

private theorem prefix154 : 5476620500 ≤ ∑ i∈Ico 70 154,runFastSpatial i :=
  @append_fast_cost 70 150 4 5082847794 393772706 (by decide) prefix150 fast150

private theorem fast154 : 392778253 ≤ fastSpatialGroup 154 4 := by decide +kernel

private theorem prefix158 : 5869398753 ≤ ∑ i∈Ico 70 158,runFastSpatial i :=
  @append_fast_cost 70 154 4 5476620500 392778253 (by decide) prefix154 fast154

private theorem fast158 : 373298514 ≤ fastSpatialGroup 158 4 := by decide +kernel

private theorem prefix162 : 6242697267 ≤ ∑ i∈Ico 70 162,runFastSpatial i :=
  @append_fast_cost 70 158 4 5869398753 373298514 (by decide) prefix158 fast158

private theorem fast162 : 371558083 ≤ fastSpatialGroup 162 4 := by decide +kernel

private theorem prefix166 : 6614255350 ≤ ∑ i∈Ico 70 166,runFastSpatial i :=
  @append_fast_cost 70 162 4 6242697267 371558083 (by decide) prefix162 fast162

private theorem fast166 : 376982221 ≤ fastSpatialGroup 166 4 := by decide +kernel

private theorem prefix170 : 6991237571 ≤ ∑ i∈Ico 70 170,runFastSpatial i :=
  @append_fast_cost 70 166 4 6614255350 376982221 (by decide) prefix166 fast166

private theorem fast170 : 367238584 ≤ fastSpatialGroup 170 4 := by decide +kernel

private theorem prefix174 : 7358476155 ≤ ∑ i∈Ico 70 174,runFastSpatial i :=
  @append_fast_cost 70 170 4 6991237571 367238584 (by decide) prefix170 fast170

private theorem fast174 : 401173629 ≤ fastSpatialGroup 174 4 := by decide +kernel

private theorem prefix178 : 7759649784 ≤ ∑ i∈Ico 70 178,runFastSpatial i :=
  @append_fast_cost 70 174 4 7358476155 401173629 (by decide) prefix174 fast174

private theorem fast178 : 405592417 ≤ fastSpatialGroup 178 4 := by decide +kernel

private theorem prefix182 : 8165242201 ≤ ∑ i∈Ico 70 182,runFastSpatial i :=
  @append_fast_cost 70 178 4 7759649784 405592417 (by decide) prefix178 fast178

private theorem fast182 : 342539110 ≤ fastSpatialGroup 182 4 := by decide +kernel

private theorem prefix186 : 8507781311 ≤ ∑ i∈Ico 70 186,runFastSpatial i :=
  @append_fast_cost 70 182 4 8165242201 342539110 (by decide) prefix182 fast182

private theorem fast186 : 395437927 ≤ fastSpatialGroup 186 4 := by decide +kernel

private theorem prefix190 : 8903219238 ≤ ∑ i∈Ico 70 190,runFastSpatial i :=
  @append_fast_cost 70 186 4 8507781311 395437927 (by decide) prefix186 fast186

private theorem fast190 : 339749018 ≤ fastSpatialGroup 190 4 := by decide +kernel

private theorem prefix194 : 9242968256 ≤ ∑ i∈Ico 70 194,runFastSpatial i :=
  @append_fast_cost 70 190 4 8903219238 339749018 (by decide) prefix190 fast190

private theorem fast194 : 405861560 ≤ fastSpatialGroup 194 4 := by decide +kernel

private theorem prefix198 : 9648829816 ≤ ∑ i∈Ico 70 198,runFastSpatial i :=
  @append_fast_cost 70 194 4 9242968256 405861560 (by decide) prefix194 fast194

private theorem fast198 : 325364139 ≤ fastSpatialGroup 198 4 := by decide +kernel

private theorem prefix202 : 9974193955 ≤ ∑ i∈Ico 70 202,runFastSpatial i :=
  @append_fast_cost 70 198 4 9648829816 325364139 (by decide) prefix198 fast198

private theorem fast202 : 363042934 ≤ fastSpatialGroup 202 4 := by decide +kernel

private theorem prefix206 : 10337236889 ≤ ∑ i∈Ico 70 206,runFastSpatial i :=
  @append_fast_cost 70 202 4 9974193955 363042934 (by decide) prefix202 fast202

private theorem fast206 : 283388308 ≤ fastSpatialGroup 206 4 := by decide +kernel

private theorem prefix210 : 10620625197 ≤ ∑ i∈Ico 70 210,runFastSpatial i :=
  @append_fast_cost 70 206 4 10337236889 283388308 (by decide) prefix206 fast206

private theorem fast210 : 371957900 ≤ fastSpatialGroup 210 4 := by decide +kernel

private theorem prefix214 : 10992583097 ≤ ∑ i∈Ico 70 214,runFastSpatial i :=
  @append_fast_cost 70 210 4 10620625197 371957900 (by decide) prefix210 fast210

private theorem fast214 : 367858263 ≤ fastSpatialGroup 214 4 := by decide +kernel

private theorem prefix218 : 11360441360 ≤ ∑ i∈Ico 70 218,runFastSpatial i :=
  @append_fast_cost 70 214 4 10992583097 367858263 (by decide) prefix214 fast214

private theorem fast218 : 313120118 ≤ fastSpatialGroup 218 4 := by decide +kernel

private theorem prefix222 : 11673561478 ≤ ∑ i∈Ico 70 222,runFastSpatial i :=
  @append_fast_cost 70 218 4 11360441360 313120118 (by decide) prefix218 fast218

private theorem fast222 : 298739677 ≤ fastSpatialGroup 222 4 := by decide +kernel

private theorem prefix226 : 11972301155 ≤ ∑ i∈Ico 70 226,runFastSpatial i :=
  @append_fast_cost 70 222 4 11673561478 298739677 (by decide) prefix222 fast222

private theorem fast226 : 313648313 ≤ fastSpatialGroup 226 4 := by decide +kernel

private theorem prefix230 : 12285949468 ≤ ∑ i∈Ico 70 230,runFastSpatial i :=
  @append_fast_cost 70 226 4 11972301155 313648313 (by decide) prefix226 fast226

private theorem fast230 : 322962351 ≤ fastSpatialGroup 230 4 := by decide +kernel

private theorem prefix234 : 12608911819 ≤ ∑ i∈Ico 70 234,runFastSpatial i :=
  @append_fast_cost 70 230 4 12285949468 322962351 (by decide) prefix230 fast230

private theorem fast234 : 303152189 ≤ fastSpatialGroup 234 4 := by decide +kernel

private theorem prefix238 : 12912064008 ≤ ∑ i∈Ico 70 238,runFastSpatial i :=
  @append_fast_cost 70 234 4 12608911819 303152189 (by decide) prefix234 fast234

private theorem fast238 : 353168460 ≤ fastSpatialGroup 238 4 := by decide +kernel

private theorem prefix242 : 13265232468 ≤ ∑ i∈Ico 70 242,runFastSpatial i :=
  @append_fast_cost 70 238 4 12912064008 353168460 (by decide) prefix238 fast238

private theorem fast242 : 247968301 ≤ fastSpatialGroup 242 4 := by decide +kernel

private theorem prefix246 : 13513200769 ≤ ∑ i∈Ico 70 246,runFastSpatial i :=
  @append_fast_cost 70 242 4 13265232468 247968301 (by decide) prefix242 fast242

private theorem fast246 : 292049078 ≤ fastSpatialGroup 246 4 := by decide +kernel

private theorem prefix250 : 13805249847 ≤ ∑ i∈Ico 70 250,runFastSpatial i :=
  @append_fast_cost 70 246 4 13513200769 292049078 (by decide) prefix246 fast246

private theorem fast250 : 181491844 ≤ fastSpatialGroup 250 4 := by decide +kernel

private theorem prefix254 : 13986741691 ≤ ∑ i∈Ico 70 254,runFastSpatial i :=
  @append_fast_cost 70 250 4 13805249847 181491844 (by decide) prefix250 fast250

private theorem fast254 : 78596653 ≤ fastSpatialGroup 254 4 := by decide +kernel

private theorem prefix258 : 14065338344 ≤ ∑ i∈Ico 70 258,runFastSpatial i :=
  @append_fast_cost 70 254 4 13986741691 78596653 (by decide) prefix254 fast254

private theorem fast258 : 64230700 ≤ fastSpatialGroup 258 4 := by decide +kernel

private theorem prefix262 : 14129569044 ≤ ∑ i∈Ico 70 262,runFastSpatial i :=
  @append_fast_cost 70 258 4 14065338344 64230700 (by decide) prefix258 fast258

private theorem fast262 : 351913808 ≤ fastSpatialGroup 262 4 := by decide +kernel

private theorem prefix266 : 14481482852 ≤ ∑ i∈Ico 70 266,runFastSpatial i :=
  @append_fast_cost 70 262 4 14129569044 351913808 (by decide) prefix262 fast262

private theorem fast266 : 965815314 ≤ fastSpatialGroup 266 4 := by decide +kernel

private theorem prefix270 : 15447298166 ≤ ∑ i∈Ico 70 270,runFastSpatial i :=
  @append_fast_cost 70 266 4 14481482852 965815314 (by decide) prefix266 fast266

private theorem fast270 : 1038192468 ≤ fastSpatialGroup 270 4 := by decide +kernel

private theorem prefix274 : 16485490634 ≤ ∑ i∈Ico 70 274,runFastSpatial i :=
  @append_fast_cost 70 270 4 15447298166 1038192468 (by decide) prefix270 fast270

private theorem fast274 : 1451594227 ≤ fastSpatialGroup 274 4 := by decide +kernel

private theorem prefix278 : 17937084861 ≤ ∑ i∈Ico 70 278,runFastSpatial i :=
  @append_fast_cost 70 274 4 16485490634 1451594227 (by decide) prefix274 fast274

private theorem fast278 : 1445185311 ≤ fastSpatialGroup 278 4 := by decide +kernel

private theorem prefix282 : 19382270172 ≤ ∑ i∈Ico 70 282,runFastSpatial i :=
  @append_fast_cost 70 278 4 17937084861 1445185311 (by decide) prefix278 fast278

private theorem fast282 : 1438364236 ≤ fastSpatialGroup 282 4 := by decide +kernel

private theorem prefix286 : 20820634408 ≤ ∑ i∈Ico 70 286,runFastSpatial i :=
  @append_fast_cost 70 282 4 19382270172 1438364236 (by decide) prefix282 fast282

private theorem fast286 : 1736266011 ≤ fastSpatialGroup 286 4 := by decide +kernel

private theorem prefix290 : 22556900419 ≤ ∑ i∈Ico 70 290,runFastSpatial i :=
  @append_fast_cost 70 286 4 20820634408 1736266011 (by decide) prefix286 fast286

private theorem fast290 : 2022640798 ≤ fastSpatialGroup 290 4 := by decide +kernel

private theorem prefix294 : 24579541217 ≤ ∑ i∈Ico 70 294,runFastSpatial i :=
  @append_fast_cost 70 290 4 22556900419 2022640798 (by decide) prefix290 fast290

private theorem fast294 : 2058788853 ≤ fastSpatialGroup 294 4 := by decide +kernel

private theorem prefix298 : 26638330070 ≤ ∑ i∈Ico 70 298,runFastSpatial i :=
  @append_fast_cost 70 294 4 24579541217 2058788853 (by decide) prefix294 fast294

private theorem fast298 : 2690965297 ≤ fastSpatialGroup 298 4 := by decide +kernel

private theorem prefix302 : 29329295367 ≤ ∑ i∈Ico 70 302,runFastSpatial i :=
  @append_fast_cost 70 298 4 26638330070 2690965297 (by decide) prefix298 fast298

private theorem fast302 : 2739576513 ≤ fastSpatialGroup 302 4 := by decide +kernel

private theorem prefix306 : 32068871880 ≤ ∑ i∈Ico 70 306,runFastSpatial i :=
  @append_fast_cost 70 302 4 29329295367 2739576513 (by decide) prefix302 fast302

theorem runFastSpatial_total : 32060000000 ≤ ∑ i∈Ico 70 306,runFastSpatial i :=
  (by decide : 32060000000 ≤ 32068871880).trans prefix306

#print axioms runFastSpatial_total

end OppermannP2.D9Terminal.H666
