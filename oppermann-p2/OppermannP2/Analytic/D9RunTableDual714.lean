import OppermannP2.Analytic.D9RunDualReceipts
import OppermannP2.Analytic.D9RunTableFast714

namespace OppermannP2.D9Terminal.H714

open Finset BrunBudget D9CoarseProfile

set_option maxRecDepth 50000
set_option maxHeartbeats 0
set_option Elab.async false

def runFastSpatial (i : ℕ) : ℕ :=
  RunReceipt.fastSpatialWord Registry714.packedPrice anchor i (runReceipts i)

private def fastSpatialGroup (start count : ℕ) : ℕ :=
  ((List.range' start count).map runFastSpatial).sum

private theorem append_fast_cost {start mid count x y : ℕ} (left : start ≤ mid)
    (lower : x ≤ ∑ i∈Ico start mid,runFastSpatial i) (added : y ≤ fastSpatialGroup mid count) :
    x+y ≤ ∑ i∈Ico start (mid+count),runFastSpatial i := by
  rw [←sum_Ico_consecutive runFastSpatial left (Nat.le_add_right _ _)]
  apply Nat.add_le_add lower
  rw [←List.toFinset_range'_1,List.sum_toFinset _ List.nodup_range',←fastSpatialGroup]
  exact added


private theorem fast70 : 181349889 ≤ fastSpatialGroup 70 4 := by decide +kernel

private theorem prefix74 : 181349889 ≤ ∑ i∈Ico 70 74,runFastSpatial i :=
  @append_fast_cost 70 70 4 0 181349889 (by decide) (by simp only [Ico_self,sum_empty,le_refl]) fast70

private theorem fast74 : 209824223 ≤ fastSpatialGroup 74 4 := by decide +kernel

private theorem prefix78 : 391174112 ≤ ∑ i∈Ico 70 78,runFastSpatial i :=
  @append_fast_cost 70 74 4 181349889 209824223 (by decide) prefix74 fast74

private theorem fast78 : 207886298 ≤ fastSpatialGroup 78 4 := by decide +kernel

private theorem prefix82 : 599060410 ≤ ∑ i∈Ico 70 82,runFastSpatial i :=
  @append_fast_cost 70 78 4 391174112 207886298 (by decide) prefix78 fast78

private theorem fast82 : 206143433 ≤ fastSpatialGroup 82 4 := by decide +kernel

private theorem prefix86 : 805203843 ≤ ∑ i∈Ico 70 86,runFastSpatial i :=
  @append_fast_cost 70 82 4 599060410 206143433 (by decide) prefix82 fast82

private theorem fast86 : 204566523 ≤ fastSpatialGroup 86 4 := by decide +kernel

private theorem prefix90 : 1009770366 ≤ ∑ i∈Ico 70 90,runFastSpatial i :=
  @append_fast_cost 70 86 4 805203843 204566523 (by decide) prefix86 fast86

private theorem fast90 : 203131626 ≤ fastSpatialGroup 90 4 := by decide +kernel

private theorem prefix94 : 1212901992 ≤ ∑ i∈Ico 70 94,runFastSpatial i :=
  @append_fast_cost 70 90 4 1009770366 203131626 (by decide) prefix90 fast90

private theorem fast94 : 201817608 ≤ fastSpatialGroup 94 4 := by decide +kernel

private theorem prefix98 : 1414719600 ≤ ∑ i∈Ico 70 98,runFastSpatial i :=
  @append_fast_cost 70 94 4 1212901992 201817608 (by decide) prefix94 fast94

private theorem fast98 : 200640584 ≤ fastSpatialGroup 98 4 := by decide +kernel

private theorem prefix102 : 1615360184 ≤ ∑ i∈Ico 70 102,runFastSpatial i :=
  @append_fast_cost 70 98 4 1414719600 200640584 (by decide) prefix98 fast98

private theorem fast102 : 200866364 ≤ fastSpatialGroup 102 4 := by decide +kernel

private theorem prefix106 : 1816226548 ≤ ∑ i∈Ico 70 106,runFastSpatial i :=
  @append_fast_cost 70 102 4 1615360184 200866364 (by decide) prefix102 fast102

private theorem fast106 : 132306459 ≤ fastSpatialGroup 106 4 := by decide +kernel

private theorem prefix110 : 1948533007 ≤ ∑ i∈Ico 70 110,runFastSpatial i :=
  @append_fast_cost 70 106 4 1816226548 132306459 (by decide) prefix106 fast106

private theorem fast110 : 100897587 ≤ fastSpatialGroup 110 4 := by decide +kernel

private theorem prefix114 : 2049430594 ≤ ∑ i∈Ico 70 114,runFastSpatial i :=
  @append_fast_cost 70 110 4 1948533007 100897587 (by decide) prefix110 fast110

private theorem fast114 : 97284307 ≤ fastSpatialGroup 114 4 := by decide +kernel

private theorem prefix118 : 2146714901 ≤ ∑ i∈Ico 70 118,runFastSpatial i :=
  @append_fast_cost 70 114 4 2049430594 97284307 (by decide) prefix114 fast114

private theorem fast118 : 100322016 ≤ fastSpatialGroup 118 4 := by decide +kernel

private theorem prefix122 : 2247036917 ≤ ∑ i∈Ico 70 122,runFastSpatial i :=
  @append_fast_cost 70 118 4 2146714901 100322016 (by decide) prefix118 fast118

private theorem fast122 : 117371129 ≤ fastSpatialGroup 122 4 := by decide +kernel

private theorem prefix126 : 2364408046 ≤ ∑ i∈Ico 70 126,runFastSpatial i :=
  @append_fast_cost 70 122 4 2247036917 117371129 (by decide) prefix122 fast122

private theorem fast126 : 132841327 ≤ fastSpatialGroup 126 4 := by decide +kernel

private theorem prefix130 : 2497249373 ≤ ∑ i∈Ico 70 130,runFastSpatial i :=
  @append_fast_cost 70 126 4 2364408046 132841327 (by decide) prefix126 fast126

private theorem fast130 : 143109303 ≤ fastSpatialGroup 130 4 := by decide +kernel

private theorem prefix134 : 2640358676 ≤ ∑ i∈Ico 70 134,runFastSpatial i :=
  @append_fast_cost 70 130 4 2497249373 143109303 (by decide) prefix130 fast130

private theorem fast134 : 166558035 ≤ fastSpatialGroup 134 4 := by decide +kernel

private theorem prefix138 : 2806916711 ≤ ∑ i∈Ico 70 138,runFastSpatial i :=
  @append_fast_cost 70 134 4 2640358676 166558035 (by decide) prefix134 fast134

private theorem fast138 : 174485427 ≤ fastSpatialGroup 138 4 := by decide +kernel

private theorem prefix142 : 2981402138 ≤ ∑ i∈Ico 70 142,runFastSpatial i :=
  @append_fast_cost 70 138 4 2806916711 174485427 (by decide) prefix138 fast138

private theorem fast142 : 199114109 ≤ fastSpatialGroup 142 4 := by decide +kernel

private theorem prefix146 : 3180516247 ≤ ∑ i∈Ico 70 146,runFastSpatial i :=
  @append_fast_cost 70 142 4 2981402138 199114109 (by decide) prefix142 fast142

private theorem fast146 : 229689370 ≤ fastSpatialGroup 146 4 := by decide +kernel

private theorem prefix150 : 3410205617 ≤ ∑ i∈Ico 70 150,runFastSpatial i :=
  @append_fast_cost 70 146 4 3180516247 229689370 (by decide) prefix146 fast146

private theorem fast150 : 265492785 ≤ fastSpatialGroup 150 4 := by decide +kernel

private theorem prefix154 : 3675698402 ≤ ∑ i∈Ico 70 154,runFastSpatial i :=
  @append_fast_cost 70 150 4 3410205617 265492785 (by decide) prefix150 fast150

private theorem fast154 : 274094493 ≤ fastSpatialGroup 154 4 := by decide +kernel

private theorem prefix158 : 3949792895 ≤ ∑ i∈Ico 70 158,runFastSpatial i :=
  @append_fast_cost 70 154 4 3675698402 274094493 (by decide) prefix154 fast154

private theorem fast158 : 308710289 ≤ fastSpatialGroup 158 4 := by decide +kernel

private theorem prefix162 : 4258503184 ≤ ∑ i∈Ico 70 162,runFastSpatial i :=
  @append_fast_cost 70 158 4 3949792895 308710289 (by decide) prefix158 fast158

private theorem fast162 : 356410551 ≤ fastSpatialGroup 162 4 := by decide +kernel

private theorem prefix166 : 4614913735 ≤ ∑ i∈Ico 70 166,runFastSpatial i :=
  @append_fast_cost 70 162 4 4258503184 356410551 (by decide) prefix162 fast162

private theorem fast166 : 381814717 ≤ fastSpatialGroup 166 4 := by decide +kernel

private theorem prefix170 : 4996728452 ≤ ∑ i∈Ico 70 170,runFastSpatial i :=
  @append_fast_cost 70 166 4 4614913735 381814717 (by decide) prefix166 fast166

private theorem fast170 : 379690135 ≤ fastSpatialGroup 170 4 := by decide +kernel

private theorem prefix174 : 5376418587 ≤ ∑ i∈Ico 70 174,runFastSpatial i :=
  @append_fast_cost 70 170 4 4996728452 379690135 (by decide) prefix170 fast170

private theorem fast174 : 425119565 ≤ fastSpatialGroup 174 4 := by decide +kernel

private theorem prefix178 : 5801538152 ≤ ∑ i∈Ico 70 178,runFastSpatial i :=
  @append_fast_cost 70 174 4 5376418587 425119565 (by decide) prefix174 fast174

private theorem fast178 : 433197614 ≤ fastSpatialGroup 178 4 := by decide +kernel

private theorem prefix182 : 6234735766 ≤ ∑ i∈Ico 70 182,runFastSpatial i :=
  @append_fast_cost 70 178 4 5801538152 433197614 (by decide) prefix178 fast178

private theorem fast182 : 410750616 ≤ fastSpatialGroup 182 4 := by decide +kernel

private theorem prefix186 : 6645486382 ≤ ∑ i∈Ico 70 186,runFastSpatial i :=
  @append_fast_cost 70 182 4 6234735766 410750616 (by decide) prefix182 fast182

private theorem fast186 : 398538731 ≤ fastSpatialGroup 186 4 := by decide +kernel

private theorem prefix190 : 7044025113 ≤ ∑ i∈Ico 70 190,runFastSpatial i :=
  @append_fast_cost 70 186 4 6645486382 398538731 (by decide) prefix186 fast186

private theorem fast190 : 390054860 ≤ fastSpatialGroup 190 4 := by decide +kernel

private theorem prefix194 : 7434079973 ≤ ∑ i∈Ico 70 194,runFastSpatial i :=
  @append_fast_cost 70 190 4 7044025113 390054860 (by decide) prefix190 fast190

private theorem fast194 : 465894516 ≤ fastSpatialGroup 194 4 := by decide +kernel

private theorem prefix198 : 7899974489 ≤ ∑ i∈Ico 70 198,runFastSpatial i :=
  @append_fast_cost 70 194 4 7434079973 465894516 (by decide) prefix194 fast194

private theorem fast198 : 359701812 ≤ fastSpatialGroup 198 4 := by decide +kernel

private theorem prefix202 : 8259676301 ≤ ∑ i∈Ico 70 202,runFastSpatial i :=
  @append_fast_cost 70 198 4 7899974489 359701812 (by decide) prefix198 fast198

private theorem fast202 : 396288458 ≤ fastSpatialGroup 202 4 := by decide +kernel

private theorem prefix206 : 8655964759 ≤ ∑ i∈Ico 70 206,runFastSpatial i :=
  @append_fast_cost 70 202 4 8259676301 396288458 (by decide) prefix202 fast202

private theorem fast206 : 344439255 ≤ fastSpatialGroup 206 4 := by decide +kernel

private theorem prefix210 : 9000404014 ≤ ∑ i∈Ico 70 210,runFastSpatial i :=
  @append_fast_cost 70 206 4 8655964759 344439255 (by decide) prefix206 fast206

private theorem fast210 : 405655930 ≤ fastSpatialGroup 210 4 := by decide +kernel

private theorem prefix214 : 9406059944 ≤ ∑ i∈Ico 70 214,runFastSpatial i :=
  @append_fast_cost 70 210 4 9000404014 405655930 (by decide) prefix210 fast210

private theorem fast214 : 360938067 ≤ fastSpatialGroup 214 4 := by decide +kernel

private theorem prefix218 : 9766998011 ≤ ∑ i∈Ico 70 218,runFastSpatial i :=
  @append_fast_cost 70 214 4 9406059944 360938067 (by decide) prefix214 fast214

private theorem fast218 : 403398540 ≤ fastSpatialGroup 218 4 := by decide +kernel

private theorem prefix222 : 10170396551 ≤ ∑ i∈Ico 70 222,runFastSpatial i :=
  @append_fast_cost 70 218 4 9766998011 403398540 (by decide) prefix218 fast218

private theorem fast222 : 417593633 ≤ fastSpatialGroup 222 4 := by decide +kernel

private theorem prefix226 : 10587990184 ≤ ∑ i∈Ico 70 226,runFastSpatial i :=
  @append_fast_cost 70 222 4 10170396551 417593633 (by decide) prefix222 fast222

private theorem fast226 : 350193271 ≤ fastSpatialGroup 226 4 := by decide +kernel

private theorem prefix230 : 10938183455 ≤ ∑ i∈Ico 70 230,runFastSpatial i :=
  @append_fast_cost 70 226 4 10587990184 350193271 (by decide) prefix226 fast226

private theorem fast230 : 372547788 ≤ fastSpatialGroup 230 4 := by decide +kernel

private theorem prefix234 : 11310731243 ≤ ∑ i∈Ico 70 234,runFastSpatial i :=
  @append_fast_cost 70 230 4 10938183455 372547788 (by decide) prefix230 fast230

private theorem fast234 : 304395143 ≤ fastSpatialGroup 234 4 := by decide +kernel

private theorem prefix238 : 11615126386 ≤ ∑ i∈Ico 70 238,runFastSpatial i :=
  @append_fast_cost 70 234 4 11310731243 304395143 (by decide) prefix234 fast234

private theorem fast238 : 410489557 ≤ fastSpatialGroup 238 4 := by decide +kernel

private theorem prefix242 : 12025615943 ≤ ∑ i∈Ico 70 242,runFastSpatial i :=
  @append_fast_cost 70 238 4 11615126386 410489557 (by decide) prefix238 fast238

private theorem fast242 : 311399689 ≤ fastSpatialGroup 242 4 := by decide +kernel

private theorem prefix246 : 12337015632 ≤ ∑ i∈Ico 70 246,runFastSpatial i :=
  @append_fast_cost 70 242 4 12025615943 311399689 (by decide) prefix242 fast242

private theorem fast246 : 357743351 ≤ fastSpatialGroup 246 4 := by decide +kernel

private theorem prefix250 : 12694758983 ≤ ∑ i∈Ico 70 250,runFastSpatial i :=
  @append_fast_cost 70 246 4 12337015632 357743351 (by decide) prefix246 fast246

private theorem fast250 : 335145802 ≤ fastSpatialGroup 250 4 := by decide +kernel

private theorem prefix254 : 13029904785 ≤ ∑ i∈Ico 70 254,runFastSpatial i :=
  @append_fast_cost 70 250 4 12694758983 335145802 (by decide) prefix250 fast250

private theorem fast254 : 371580808 ≤ fastSpatialGroup 254 4 := by decide +kernel

private theorem prefix258 : 13401485593 ≤ ∑ i∈Ico 70 258,runFastSpatial i :=
  @append_fast_cost 70 254 4 13029904785 371580808 (by decide) prefix254 fast254

private theorem fast258 : 288745068 ≤ fastSpatialGroup 258 4 := by decide +kernel

private theorem prefix262 : 13690230661 ≤ ∑ i∈Ico 70 262,runFastSpatial i :=
  @append_fast_cost 70 258 4 13401485593 288745068 (by decide) prefix258 fast258

private theorem fast262 : 364378176 ≤ fastSpatialGroup 262 4 := by decide +kernel

private theorem prefix266 : 14054608837 ≤ ∑ i∈Ico 70 266,runFastSpatial i :=
  @append_fast_cost 70 262 4 13690230661 364378176 (by decide) prefix262 fast262

private theorem fast266 : 244581736 ≤ fastSpatialGroup 266 4 := by decide +kernel

private theorem prefix270 : 14299190573 ≤ ∑ i∈Ico 70 270,runFastSpatial i :=
  @append_fast_cost 70 266 4 14054608837 244581736 (by decide) prefix266 fast266

private theorem fast270 : 235665047 ≤ fastSpatialGroup 270 4 := by decide +kernel

private theorem prefix274 : 14534855620 ≤ ∑ i∈Ico 70 274,runFastSpatial i :=
  @append_fast_cost 70 270 4 14299190573 235665047 (by decide) prefix270 fast270

private theorem fast274 : 82059802 ≤ fastSpatialGroup 274 4 := by decide +kernel

private theorem prefix278 : 14616915422 ≤ ∑ i∈Ico 70 278,runFastSpatial i :=
  @append_fast_cost 70 274 4 14534855620 82059802 (by decide) prefix274 fast274

private theorem fast278 : 75103199 ≤ fastSpatialGroup 278 4 := by decide +kernel

private theorem prefix282 : 14692018621 ≤ ∑ i∈Ico 70 282,runFastSpatial i :=
  @append_fast_cost 70 278 4 14616915422 75103199 (by decide) prefix278 fast278

private theorem fast282 : 408060372 ≤ fastSpatialGroup 282 4 := by decide +kernel

private theorem prefix286 : 15100078993 ≤ ∑ i∈Ico 70 286,runFastSpatial i :=
  @append_fast_cost 70 282 4 14692018621 408060372 (by decide) prefix282 fast282

private theorem fast286 : 974236292 ≤ fastSpatialGroup 286 4 := by decide +kernel

private theorem prefix290 : 16074315285 ≤ ∑ i∈Ico 70 290,runFastSpatial i :=
  @append_fast_cost 70 286 4 15100078993 974236292 (by decide) prefix286 fast286

private theorem fast290 : 1320984159 ≤ fastSpatialGroup 290 4 := by decide +kernel

private theorem prefix294 : 17395299444 ≤ ∑ i∈Ico 70 294,runFastSpatial i :=
  @append_fast_cost 70 290 4 16074315285 1320984159 (by decide) prefix290 fast290

private theorem fast294 : 1316464617 ≤ fastSpatialGroup 294 4 := by decide +kernel

private theorem prefix298 : 18711764061 ≤ ∑ i∈Ico 70 298,runFastSpatial i :=
  @append_fast_cost 70 294 4 17395299444 1316464617 (by decide) prefix294 fast294

private theorem fast298 : 1318557503 ≤ fastSpatialGroup 298 4 := by decide +kernel

private theorem prefix302 : 20030321564 ≤ ∑ i∈Ico 70 302,runFastSpatial i :=
  @append_fast_cost 70 298 4 18711764061 1318557503 (by decide) prefix298 fast298

private theorem fast302 : 1708558049 ≤ fastSpatialGroup 302 4 := by decide +kernel

private theorem prefix306 : 21738879613 ≤ ∑ i∈Ico 70 306,runFastSpatial i :=
  @append_fast_cost 70 302 4 20030321564 1708558049 (by decide) prefix302 fast302

private theorem fast306 : 1840555088 ≤ fastSpatialGroup 306 4 := by decide +kernel

private theorem prefix310 : 23579434701 ≤ ∑ i∈Ico 70 310,runFastSpatial i :=
  @append_fast_cost 70 306 4 21738879613 1840555088 (by decide) prefix306 fast306

private theorem fast310 : 1843585542 ≤ fastSpatialGroup 310 4 := by decide +kernel

private theorem prefix314 : 25423020243 ≤ ∑ i∈Ico 70 314,runFastSpatial i :=
  @append_fast_cost 70 310 4 23579434701 1843585542 (by decide) prefix310 fast310

private theorem fast314 : 2419194672 ≤ fastSpatialGroup 314 4 := by decide +kernel

private theorem prefix318 : 27842214915 ≤ ∑ i∈Ico 70 318,runFastSpatial i :=
  @append_fast_cost 70 314 4 25423020243 2419194672 (by decide) prefix314 fast314

private theorem fast318 : 2628551396 ≤ fastSpatialGroup 318 4 := by decide +kernel

private theorem prefix322 : 30470766311 ≤ ∑ i∈Ico 70 322,runFastSpatial i :=
  @append_fast_cost 70 318 4 27842214915 2628551396 (by decide) prefix318 fast318

private theorem fast322 : 2951598224 ≤ fastSpatialGroup 322 4 := by decide +kernel

private theorem prefix326 : 33422364535 ≤ ∑ i∈Ico 70 326,runFastSpatial i :=
  @append_fast_cost 70 322 4 30470766311 2951598224 (by decide) prefix322 fast322

private theorem fast326 : 3625814098 ≤ fastSpatialGroup 326 4 := by decide +kernel

private theorem prefix330 : 37048178633 ≤ ∑ i∈Ico 70 330,runFastSpatial i :=
  @append_fast_cost 70 326 4 33422364535 3625814098 (by decide) prefix326 fast326

private theorem fast330 : 753996128 ≤ fastSpatialGroup 330 1 := by decide +kernel

private theorem prefix331 : 37802174761 ≤ ∑ i∈Ico 70 331,runFastSpatial i :=
  @append_fast_cost 70 330 1 37048178633 753996128 (by decide) prefix330 fast330

theorem runFastSpatial_total : 37800000000 ≤ ∑ i∈Ico 70 331,runFastSpatial i :=
  (by decide : 37800000000 ≤ 37802174761).trans prefix331

#print axioms runFastSpatial_total

end OppermannP2.D9Terminal.H714
