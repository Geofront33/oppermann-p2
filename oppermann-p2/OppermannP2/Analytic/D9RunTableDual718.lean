import OppermannP2.Analytic.D9RunDualReceipts
import OppermannP2.Analytic.D9RunTableFast718

namespace OppermannP2.D9Terminal.H718

open Finset BrunBudget D9CoarseProfile

set_option maxRecDepth 50000
set_option maxHeartbeats 0
set_option Elab.async false

def runFastSpatial (i : ℕ) : ℕ :=
  RunReceipt.fastSpatialWord Registry718.packedPrice anchor i (runReceipts i)

private def fastSpatialGroup (start count : ℕ) : ℕ :=
  ((List.range' start count).map runFastSpatial).sum

private theorem append_fast_cost {start mid count x y : ℕ} (left : start ≤ mid)
    (lower : x ≤ ∑ i∈Ico start mid,runFastSpatial i) (added : y ≤ fastSpatialGroup mid count) :
    x+y ≤ ∑ i∈Ico start (mid+count),runFastSpatial i := by
  rw [←sum_Ico_consecutive runFastSpatial left (Nat.le_add_right _ _)]
  apply Nat.add_le_add lower
  rw [←List.toFinset_range'_1,List.sum_toFinset _ List.nodup_range',←fastSpatialGroup]
  exact added


private theorem fast70 : 131409779 ≤ fastSpatialGroup 70 4 := by decide +kernel

private theorem prefix74 : 131409779 ≤ ∑ i∈Ico 70 74,runFastSpatial i :=
  @append_fast_cost 70 70 4 0 131409779 (by decide) (by simp only [Ico_self,sum_empty,le_refl]) fast70

private theorem fast74 : 145055676 ≤ fastSpatialGroup 74 4 := by decide +kernel

private theorem prefix78 : 276465455 ≤ ∑ i∈Ico 70 78,runFastSpatial i :=
  @append_fast_cost 70 74 4 131409779 145055676 (by decide) prefix74 fast74

private theorem fast78 : 143758817 ≤ fastSpatialGroup 78 4 := by decide +kernel

private theorem prefix82 : 420224272 ≤ ∑ i∈Ico 70 82,runFastSpatial i :=
  @append_fast_cost 70 78 4 276465455 143758817 (by decide) prefix78 fast78

private theorem fast82 : 142594352 ≤ fastSpatialGroup 82 4 := by decide +kernel

private theorem prefix86 : 562818624 ≤ ∑ i∈Ico 70 86,runFastSpatial i :=
  @append_fast_cost 70 82 4 420224272 142594352 (by decide) prefix82 fast82

private theorem fast86 : 198733909 ≤ fastSpatialGroup 86 4 := by decide +kernel

private theorem prefix90 : 761552533 ≤ ∑ i∈Ico 70 90,runFastSpatial i :=
  @append_fast_cost 70 86 4 562818624 198733909 (by decide) prefix86 fast86

private theorem fast90 : 197398149 ≤ fastSpatialGroup 90 4 := by decide +kernel

private theorem prefix94 : 958950682 ≤ ∑ i∈Ico 70 94,runFastSpatial i :=
  @append_fast_cost 70 90 4 761552533 197398149 (by decide) prefix90 fast90

private theorem fast94 : 196179019 ≤ fastSpatialGroup 94 4 := by decide +kernel

private theorem prefix98 : 1155129701 ≤ ∑ i∈Ico 70 98,runFastSpatial i :=
  @append_fast_cost 70 94 4 958950682 196179019 (by decide) prefix94 fast94

private theorem fast98 : 195075842 ≤ fastSpatialGroup 98 4 := by decide +kernel

private theorem prefix102 : 1350205543 ≤ ∑ i∈Ico 70 102,runFastSpatial i :=
  @append_fast_cost 70 98 4 1155129701 195075842 (by decide) prefix98 fast98

private theorem fast102 : 167165055 ≤ fastSpatialGroup 102 4 := by decide +kernel

private theorem prefix106 : 1517370598 ≤ ∑ i∈Ico 70 106,runFastSpatial i :=
  @append_fast_cost 70 102 4 1350205543 167165055 (by decide) prefix102 fast102

private theorem fast106 : 126134217 ≤ fastSpatialGroup 106 4 := by decide +kernel

private theorem prefix110 : 1643504815 ≤ ∑ i∈Ico 70 110,runFastSpatial i :=
  @append_fast_cost 70 106 4 1517370598 126134217 (by decide) prefix106 fast106

private theorem fast110 : 81331399 ≤ fastSpatialGroup 110 4 := by decide +kernel

private theorem prefix114 : 1724836214 ≤ ∑ i∈Ico 70 114,runFastSpatial i :=
  @append_fast_cost 70 110 4 1643504815 81331399 (by decide) prefix110 fast110

private theorem fast114 : 87035892 ≤ fastSpatialGroup 114 4 := by decide +kernel

private theorem prefix118 : 1811872106 ≤ ∑ i∈Ico 70 118,runFastSpatial i :=
  @append_fast_cost 70 114 4 1724836214 87035892 (by decide) prefix114 fast114

private theorem fast118 : 98205367 ≤ fastSpatialGroup 118 4 := by decide +kernel

private theorem prefix122 : 1910077473 ≤ ∑ i∈Ico 70 122,runFastSpatial i :=
  @append_fast_cost 70 118 4 1811872106 98205367 (by decide) prefix118 fast118

private theorem fast122 : 111052469 ≤ fastSpatialGroup 122 4 := by decide +kernel

private theorem prefix126 : 2021129942 ≤ ∑ i∈Ico 70 126,runFastSpatial i :=
  @append_fast_cost 70 122 4 1910077473 111052469 (by decide) prefix122 fast122

private theorem fast126 : 118350232 ≤ fastSpatialGroup 126 4 := by decide +kernel

private theorem prefix130 : 2139480174 ≤ ∑ i∈Ico 70 130,runFastSpatial i :=
  @append_fast_cost 70 126 4 2021129942 118350232 (by decide) prefix126 fast126

private theorem fast130 : 136497124 ≤ fastSpatialGroup 130 4 := by decide +kernel

private theorem prefix134 : 2275977298 ≤ ∑ i∈Ico 70 134,runFastSpatial i :=
  @append_fast_cost 70 130 4 2139480174 136497124 (by decide) prefix130 fast130

private theorem fast134 : 141224795 ≤ fastSpatialGroup 134 4 := by decide +kernel

private theorem prefix138 : 2417202093 ≤ ∑ i∈Ico 70 138,runFastSpatial i :=
  @append_fast_cost 70 134 4 2275977298 141224795 (by decide) prefix134 fast134

private theorem fast138 : 169140015 ≤ fastSpatialGroup 138 4 := by decide +kernel

private theorem prefix142 : 2586342108 ≤ ∑ i∈Ico 70 142,runFastSpatial i :=
  @append_fast_cost 70 138 4 2417202093 169140015 (by decide) prefix138 fast138

private theorem fast142 : 183934324 ≤ fastSpatialGroup 142 4 := by decide +kernel

private theorem prefix146 : 2770276432 ≤ ∑ i∈Ico 70 146,runFastSpatial i :=
  @append_fast_cost 70 142 4 2586342108 183934324 (by decide) prefix142 fast142

private theorem fast146 : 220791580 ≤ fastSpatialGroup 146 4 := by decide +kernel

private theorem prefix150 : 2991068012 ≤ ∑ i∈Ico 70 150,runFastSpatial i :=
  @append_fast_cost 70 146 4 2770276432 220791580 (by decide) prefix146 fast146

private theorem fast150 : 261643865 ≤ fastSpatialGroup 150 4 := by decide +kernel

private theorem prefix154 : 3252711877 ≤ ∑ i∈Ico 70 154,runFastSpatial i :=
  @append_fast_cost 70 150 4 2991068012 261643865 (by decide) prefix150 fast150

private theorem fast154 : 268802989 ≤ fastSpatialGroup 154 4 := by decide +kernel

private theorem prefix158 : 3521514866 ≤ ∑ i∈Ico 70 158,runFastSpatial i :=
  @append_fast_cost 70 154 4 3252711877 268802989 (by decide) prefix154 fast154

private theorem fast158 : 268270544 ≤ fastSpatialGroup 158 4 := by decide +kernel

private theorem prefix162 : 3789785410 ≤ ∑ i∈Ico 70 162,runFastSpatial i :=
  @append_fast_cost 70 158 4 3521514866 268270544 (by decide) prefix158 fast158

private theorem fast162 : 312578100 ≤ fastSpatialGroup 162 4 := by decide +kernel

private theorem prefix166 : 4102363510 ≤ ∑ i∈Ico 70 166,runFastSpatial i :=
  @append_fast_cost 70 162 4 3789785410 312578100 (by decide) prefix162 fast162

private theorem fast166 : 360755741 ≤ fastSpatialGroup 166 4 := by decide +kernel

private theorem prefix170 : 4463119251 ≤ ∑ i∈Ico 70 170,runFastSpatial i :=
  @append_fast_cost 70 166 4 4102363510 360755741 (by decide) prefix166 fast166

private theorem fast170 : 374855987 ≤ fastSpatialGroup 170 4 := by decide +kernel

private theorem prefix174 : 4837975238 ≤ ∑ i∈Ico 70 174,runFastSpatial i :=
  @append_fast_cost 70 170 4 4463119251 374855987 (by decide) prefix170 fast170

private theorem fast174 : 426694895 ≤ fastSpatialGroup 174 4 := by decide +kernel

private theorem prefix178 : 5264670133 ≤ ∑ i∈Ico 70 178,runFastSpatial i :=
  @append_fast_cost 70 174 4 4837975238 426694895 (by decide) prefix174 fast174

private theorem fast178 : 421770469 ≤ fastSpatialGroup 178 4 := by decide +kernel

private theorem prefix182 : 5686440602 ≤ ∑ i∈Ico 70 182,runFastSpatial i :=
  @append_fast_cost 70 178 4 5264670133 421770469 (by decide) prefix178 fast178

private theorem fast182 : 414715436 ≤ fastSpatialGroup 182 4 := by decide +kernel

private theorem prefix186 : 6101156038 ≤ ∑ i∈Ico 70 186,runFastSpatial i :=
  @append_fast_cost 70 182 4 5686440602 414715436 (by decide) prefix182 fast182

private theorem fast186 : 405679069 ≤ fastSpatialGroup 186 4 := by decide +kernel

private theorem prefix190 : 6506835107 ≤ ∑ i∈Ico 70 190,runFastSpatial i :=
  @append_fast_cost 70 186 4 6101156038 405679069 (by decide) prefix186 fast186

private theorem fast190 : 404861498 ≤ fastSpatialGroup 190 4 := by decide +kernel

private theorem prefix194 : 6911696605 ≤ ∑ i∈Ico 70 194,runFastSpatial i :=
  @append_fast_cost 70 190 4 6506835107 404861498 (by decide) prefix190 fast190

private theorem fast194 : 445738405 ≤ fastSpatialGroup 194 4 := by decide +kernel

private theorem prefix198 : 7357435010 ≤ ∑ i∈Ico 70 198,runFastSpatial i :=
  @append_fast_cost 70 194 4 6911696605 445738405 (by decide) prefix194 fast194

private theorem fast198 : 358132936 ≤ fastSpatialGroup 198 4 := by decide +kernel

private theorem prefix202 : 7715567946 ≤ ∑ i∈Ico 70 202,runFastSpatial i :=
  @append_fast_cost 70 198 4 7357435010 358132936 (by decide) prefix198 fast198

private theorem fast202 : 395418564 ≤ fastSpatialGroup 202 4 := by decide +kernel

private theorem prefix206 : 8110986510 ≤ ∑ i∈Ico 70 206,runFastSpatial i :=
  @append_fast_cost 70 202 4 7715567946 395418564 (by decide) prefix202 fast202

private theorem fast206 : 343817229 ≤ fastSpatialGroup 206 4 := by decide +kernel

private theorem prefix210 : 8454803739 ≤ ∑ i∈Ico 70 210,runFastSpatial i :=
  @append_fast_cost 70 206 4 8110986510 343817229 (by decide) prefix206 fast206

private theorem fast210 : 404745026 ≤ fastSpatialGroup 210 4 := by decide +kernel

private theorem prefix214 : 8859548765 ≤ ∑ i∈Ico 70 214,runFastSpatial i :=
  @append_fast_cost 70 210 4 8454803739 404745026 (by decide) prefix210 fast210

private theorem fast214 : 359440134 ≤ fastSpatialGroup 214 4 := by decide +kernel

private theorem prefix218 : 9218988899 ≤ ∑ i∈Ico 70 218,runFastSpatial i :=
  @append_fast_cost 70 214 4 8859548765 359440134 (by decide) prefix214 fast214

private theorem fast218 : 348357533 ≤ fastSpatialGroup 218 4 := by decide +kernel

private theorem prefix222 : 9567346432 ≤ ∑ i∈Ico 70 222,runFastSpatial i :=
  @append_fast_cost 70 218 4 9218988899 348357533 (by decide) prefix218 fast218

private theorem fast222 : 417052711 ≤ fastSpatialGroup 222 4 := by decide +kernel

private theorem prefix226 : 9984399143 ≤ ∑ i∈Ico 70 226,runFastSpatial i :=
  @append_fast_cost 70 222 4 9567346432 417052711 (by decide) prefix222 fast222

private theorem fast226 : 349919042 ≤ fastSpatialGroup 226 4 := by decide +kernel

private theorem prefix230 : 10334318185 ≤ ∑ i∈Ico 70 230,runFastSpatial i :=
  @append_fast_cost 70 226 4 9984399143 349919042 (by decide) prefix226 fast226

private theorem fast230 : 371126389 ≤ fastSpatialGroup 230 4 := by decide +kernel

private theorem prefix234 : 10705444574 ≤ ∑ i∈Ico 70 234,runFastSpatial i :=
  @append_fast_cost 70 230 4 10334318185 371126389 (by decide) prefix230 fast230

private theorem fast234 : 304448246 ≤ fastSpatialGroup 234 4 := by decide +kernel

private theorem prefix238 : 11009892820 ≤ ∑ i∈Ico 70 238,runFastSpatial i :=
  @append_fast_cost 70 234 4 10705444574 304448246 (by decide) prefix234 fast234

private theorem fast238 : 410531230 ≤ fastSpatialGroup 238 4 := by decide +kernel

private theorem prefix242 : 11420424050 ≤ ∑ i∈Ico 70 242,runFastSpatial i :=
  @append_fast_cost 70 238 4 11009892820 410531230 (by decide) prefix238 fast238

private theorem fast242 : 311548146 ≤ fastSpatialGroup 242 4 := by decide +kernel

private theorem prefix246 : 11731972196 ≤ ∑ i∈Ico 70 246,runFastSpatial i :=
  @append_fast_cost 70 242 4 11420424050 311548146 (by decide) prefix242 fast242

private theorem fast246 : 356906118 ≤ fastSpatialGroup 246 4 := by decide +kernel

private theorem prefix250 : 12088878314 ≤ ∑ i∈Ico 70 250,runFastSpatial i :=
  @append_fast_cost 70 246 4 11731972196 356906118 (by decide) prefix246 fast246

private theorem fast250 : 334719646 ≤ fastSpatialGroup 250 4 := by decide +kernel

private theorem prefix254 : 12423597960 ≤ ∑ i∈Ico 70 254,runFastSpatial i :=
  @append_fast_cost 70 250 4 12088878314 334719646 (by decide) prefix250 fast250

private theorem fast254 : 335921712 ≤ fastSpatialGroup 254 4 := by decide +kernel

private theorem prefix258 : 12759519672 ≤ ∑ i∈Ico 70 258,runFastSpatial i :=
  @append_fast_cost 70 254 4 12423597960 335921712 (by decide) prefix254 fast254

private theorem fast258 : 289438105 ≤ fastSpatialGroup 258 4 := by decide +kernel

private theorem prefix262 : 13048957777 ≤ ∑ i∈Ico 70 262,runFastSpatial i :=
  @append_fast_cost 70 258 4 12759519672 289438105 (by decide) prefix258 fast258

private theorem fast262 : 373229395 ≤ fastSpatialGroup 262 4 := by decide +kernel

private theorem prefix266 : 13422187172 ≤ ∑ i∈Ico 70 266,runFastSpatial i :=
  @append_fast_cost 70 262 4 13048957777 373229395 (by decide) prefix262 fast262

private theorem fast266 : 262832096 ≤ fastSpatialGroup 266 4 := by decide +kernel

private theorem prefix270 : 13685019268 ≤ ∑ i∈Ico 70 270,runFastSpatial i :=
  @append_fast_cost 70 266 4 13422187172 262832096 (by decide) prefix266 fast266

private theorem fast270 : 274441029 ≤ fastSpatialGroup 270 4 := by decide +kernel

private theorem prefix274 : 13959460297 ≤ ∑ i∈Ico 70 274,runFastSpatial i :=
  @append_fast_cost 70 270 4 13685019268 274441029 (by decide) prefix270 fast270

private theorem fast274 : 107998743 ≤ fastSpatialGroup 274 4 := by decide +kernel

private theorem prefix278 : 14067459040 ≤ ∑ i∈Ico 70 278,runFastSpatial i :=
  @append_fast_cost 70 274 4 13959460297 107998743 (by decide) prefix274 fast274

private theorem fast278 : 41634094 ≤ fastSpatialGroup 278 4 := by decide +kernel

private theorem prefix282 : 14109093134 ≤ ∑ i∈Ico 70 282,runFastSpatial i :=
  @append_fast_cost 70 278 4 14067459040 41634094 (by decide) prefix278 fast278

private theorem fast282 : 194800360 ≤ fastSpatialGroup 282 4 := by decide +kernel

private theorem prefix286 : 14303893494 ≤ ∑ i∈Ico 70 286,runFastSpatial i :=
  @append_fast_cost 70 282 4 14109093134 194800360 (by decide) prefix282 fast282

private theorem fast286 : 755349403 ≤ fastSpatialGroup 286 4 := by decide +kernel

private theorem prefix290 : 15059242897 ≤ ∑ i∈Ico 70 290,runFastSpatial i :=
  @append_fast_cost 70 286 4 14303893494 755349403 (by decide) prefix286 fast286

private theorem fast290 : 1216532877 ≤ fastSpatialGroup 290 4 := by decide +kernel

private theorem prefix294 : 16275775774 ≤ ∑ i∈Ico 70 294,runFastSpatial i :=
  @append_fast_cost 70 290 4 15059242897 1216532877 (by decide) prefix290 fast290

private theorem fast294 : 1309229136 ≤ fastSpatialGroup 294 4 := by decide +kernel

private theorem prefix298 : 17585004910 ≤ ∑ i∈Ico 70 298,runFastSpatial i :=
  @append_fast_cost 70 294 4 16275775774 1309229136 (by decide) prefix294 fast294

private theorem fast298 : 1305535678 ≤ fastSpatialGroup 298 4 := by decide +kernel

private theorem prefix302 : 18890540588 ≤ ∑ i∈Ico 70 302,runFastSpatial i :=
  @append_fast_cost 70 298 4 17585004910 1305535678 (by decide) prefix298 fast298

private theorem fast302 : 1437300454 ≤ fastSpatialGroup 302 4 := by decide +kernel

private theorem prefix306 : 20327841042 ≤ ∑ i∈Ico 70 306,runFastSpatial i :=
  @append_fast_cost 70 302 4 18890540588 1437300454 (by decide) prefix302 fast302

private theorem fast306 : 1822106552 ≤ fastSpatialGroup 306 4 := by decide +kernel

private theorem prefix310 : 22149947594 ≤ ∑ i∈Ico 70 310,runFastSpatial i :=
  @append_fast_cost 70 306 4 20327841042 1822106552 (by decide) prefix306 fast306

private theorem fast310 : 1818904143 ≤ fastSpatialGroup 310 4 := by decide +kernel

private theorem prefix314 : 23968851737 ≤ ∑ i∈Ico 70 314,runFastSpatial i :=
  @append_fast_cost 70 310 4 22149947594 1818904143 (by decide) prefix310 fast310

private theorem fast314 : 2028735185 ≤ fastSpatialGroup 314 4 := by decide +kernel

private theorem prefix318 : 25997586922 ≤ ∑ i∈Ico 70 318,runFastSpatial i :=
  @append_fast_cost 70 314 4 23968851737 2028735185 (by decide) prefix314 fast314

private theorem fast318 : 2578074140 ≤ fastSpatialGroup 318 4 := by decide +kernel

private theorem prefix322 : 28575661062 ≤ ∑ i∈Ico 70 322,runFastSpatial i :=
  @append_fast_cost 70 318 4 25997586922 2578074140 (by decide) prefix318 fast318

private theorem fast322 : 2637392705 ≤ fastSpatialGroup 322 4 := by decide +kernel

private theorem prefix326 : 31213053767 ≤ ∑ i∈Ico 70 326,runFastSpatial i :=
  @append_fast_cost 70 322 4 28575661062 2637392705 (by decide) prefix322 fast322

private theorem fast326 : 3431951459 ≤ fastSpatialGroup 326 4 := by decide +kernel

private theorem prefix330 : 34645005226 ≤ ∑ i∈Ico 70 330,runFastSpatial i :=
  @append_fast_cost 70 326 4 31213053767 3431951459 (by decide) prefix326 fast326

private theorem fast330 : 2513883079 ≤ fastSpatialGroup 330 3 := by decide +kernel

private theorem prefix333 : 37158888305 ≤ ∑ i∈Ico 70 333,runFastSpatial i :=
  @append_fast_cost 70 330 3 34645005226 2513883079 (by decide) prefix330 fast330

theorem runFastSpatial_total : 37150000000 ≤ ∑ i∈Ico 70 333,runFastSpatial i :=
  (by decide : 37150000000 ≤ 37158888305).trans prefix333

#print axioms runFastSpatial_total

end OppermannP2.D9Terminal.H718
