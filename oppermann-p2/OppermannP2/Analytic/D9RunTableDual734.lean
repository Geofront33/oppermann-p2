import OppermannP2.Analytic.D9RunDualReceipts
import OppermannP2.Analytic.D9RunTableFast734

namespace OppermannP2.D9Terminal.H734

open Finset BrunBudget D9CoarseProfile

set_option maxRecDepth 50000
set_option maxHeartbeats 0
set_option Elab.async false

def runFastSpatial (i : ℕ) : ℕ :=
  RunReceipt.fastSpatialWord Registry734.packedPrice anchor i (runReceipts i)

private def fastSpatialGroup (start count : ℕ) : ℕ :=
  ((List.range' start count).map runFastSpatial).sum

private theorem append_fast_cost {start mid count x y : ℕ} (left : start ≤ mid)
    (lower : x ≤ ∑ i∈Ico start mid,runFastSpatial i) (added : y ≤ fastSpatialGroup mid count) :
    x+y ≤ ∑ i∈Ico start (mid+count),runFastSpatial i := by
  rw [←sum_Ico_consecutive runFastSpatial left (Nat.le_add_right _ _)]
  apply Nat.add_le_add lower
  rw [←List.toFinset_range'_1,List.sum_toFinset _ List.nodup_range',←fastSpatialGroup]
  exact added


private theorem fast70 : 116241977 ≤ fastSpatialGroup 70 4 := by decide +kernel

private theorem prefix74 : 116241977 ≤ ∑ i∈Ico 70 74,runFastSpatial i :=
  @append_fast_cost 70 70 4 0 116241977 (by decide) (by simp only [Ico_self,sum_empty,le_refl]) fast70

private theorem fast74 : 128466033 ≤ fastSpatialGroup 74 4 := by decide +kernel

private theorem prefix78 : 244708010 ≤ ∑ i∈Ico 70 78,runFastSpatial i :=
  @append_fast_cost 70 74 4 116241977 128466033 (by decide) prefix74 fast74

private theorem fast78 : 127479161 ≤ fastSpatialGroup 78 4 := by decide +kernel

private theorem prefix82 : 372187171 ≤ ∑ i∈Ico 70 82,runFastSpatial i :=
  @append_fast_cost 70 78 4 244708010 127479161 (by decide) prefix78 fast78

private theorem fast82 : 126606095 ≤ fastSpatialGroup 82 4 := by decide +kernel

private theorem prefix86 : 498793266 ≤ ∑ i∈Ico 70 86,runFastSpatial i :=
  @append_fast_cost 70 82 4 372187171 126606095 (by decide) prefix82 fast82

private theorem fast86 : 125829799 ≤ fastSpatialGroup 86 4 := by decide +kernel

private theorem prefix90 : 624623065 ≤ ∑ i∈Ico 70 90,runFastSpatial i :=
  @append_fast_cost 70 86 4 498793266 125829799 (by decide) prefix86 fast86

private theorem fast90 : 125135444 ≤ fastSpatialGroup 90 4 := by decide +kernel

private theorem prefix94 : 749758509 ≤ ∑ i∈Ico 70 94,runFastSpatial i :=
  @append_fast_cost 70 90 4 624623065 125135444 (by decide) prefix90 fast90

private theorem fast94 : 124510961 ≤ fastSpatialGroup 94 4 := by decide +kernel

private theorem prefix98 : 874269470 ≤ ∑ i∈Ico 70 98,runFastSpatial i :=
  @append_fast_cost 70 94 4 749758509 124510961 (by decide) prefix94 fast94

private theorem fast98 : 123945704 ≤ fastSpatialGroup 98 4 := by decide +kernel

private theorem prefix102 : 998215174 ≤ ∑ i∈Ico 70 102,runFastSpatial i :=
  @append_fast_cost 70 98 4 874269470 123945704 (by decide) prefix98 fast98

private theorem fast102 : 123496039 ≤ fastSpatialGroup 102 4 := by decide +kernel

private theorem prefix106 : 1121711213 ≤ ∑ i∈Ico 70 106,runFastSpatial i :=
  @append_fast_cost 70 102 4 998215174 123496039 (by decide) prefix102 fast102

private theorem fast106 : 125182825 ≤ fastSpatialGroup 106 4 := by decide +kernel

private theorem prefix110 : 1246894038 ≤ ∑ i∈Ico 70 110,runFastSpatial i :=
  @append_fast_cost 70 106 4 1121711213 125182825 (by decide) prefix106 fast106

private theorem fast110 : 78453082 ≤ fastSpatialGroup 110 4 := by decide +kernel

private theorem prefix114 : 1325347120 ≤ ∑ i∈Ico 70 114,runFastSpatial i :=
  @append_fast_cost 70 110 4 1246894038 78453082 (by decide) prefix110 fast110

private theorem fast114 : 67072826 ≤ fastSpatialGroup 114 4 := by decide +kernel

private theorem prefix118 : 1392419946 ≤ ∑ i∈Ico 70 118,runFastSpatial i :=
  @append_fast_cost 70 114 4 1325347120 67072826 (by decide) prefix114 fast114

private theorem fast118 : 78950042 ≤ fastSpatialGroup 118 4 := by decide +kernel

private theorem prefix122 : 1471369988 ≤ ∑ i∈Ico 70 122,runFastSpatial i :=
  @append_fast_cost 70 118 4 1392419946 78950042 (by decide) prefix118 fast118

private theorem fast122 : 82069592 ≤ fastSpatialGroup 122 4 := by decide +kernel

private theorem prefix126 : 1553439580 ≤ ∑ i∈Ico 70 126,runFastSpatial i :=
  @append_fast_cost 70 122 4 1471369988 82069592 (by decide) prefix122 fast122

private theorem fast126 : 92961063 ≤ fastSpatialGroup 126 4 := by decide +kernel

private theorem prefix130 : 1646400643 ≤ ∑ i∈Ico 70 130,runFastSpatial i :=
  @append_fast_cost 70 126 4 1553439580 92961063 (by decide) prefix126 fast126

private theorem fast130 : 105237606 ≤ fastSpatialGroup 130 4 := by decide +kernel

private theorem prefix134 : 1751638249 ≤ ∑ i∈Ico 70 134,runFastSpatial i :=
  @append_fast_cost 70 130 4 1646400643 105237606 (by decide) prefix130 fast130

private theorem fast134 : 112261461 ≤ fastSpatialGroup 134 4 := by decide +kernel

private theorem prefix138 : 1863899710 ≤ ∑ i∈Ico 70 138,runFastSpatial i :=
  @append_fast_cost 70 134 4 1751638249 112261461 (by decide) prefix134 fast134

private theorem fast138 : 117823167 ≤ fastSpatialGroup 138 4 := by decide +kernel

private theorem prefix142 : 1981722877 ≤ ∑ i∈Ico 70 142,runFastSpatial i :=
  @append_fast_cost 70 138 4 1863899710 117823167 (by decide) prefix138 fast138

private theorem fast142 : 134188893 ≤ fastSpatialGroup 142 4 := by decide +kernel

private theorem prefix146 : 2115911770 ≤ ∑ i∈Ico 70 146,runFastSpatial i :=
  @append_fast_cost 70 142 4 1981722877 134188893 (by decide) prefix142 fast142

private theorem fast146 : 145141590 ≤ fastSpatialGroup 146 4 := by decide +kernel

private theorem prefix150 : 2261053360 ≤ ∑ i∈Ico 70 150,runFastSpatial i :=
  @append_fast_cost 70 146 4 2115911770 145141590 (by decide) prefix146 fast146

private theorem fast150 : 175042879 ≤ fastSpatialGroup 150 4 := by decide +kernel

private theorem prefix154 : 2436096239 ≤ ∑ i∈Ico 70 154,runFastSpatial i :=
  @append_fast_cost 70 150 4 2261053360 175042879 (by decide) prefix150 fast150

private theorem fast154 : 210271991 ≤ fastSpatialGroup 154 4 := by decide +kernel

private theorem prefix158 : 2646368230 ≤ ∑ i∈Ico 70 158,runFastSpatial i :=
  @append_fast_cost 70 154 4 2436096239 210271991 (by decide) prefix154 fast154

private theorem fast158 : 223471737 ≤ fastSpatialGroup 158 4 := by decide +kernel

private theorem prefix162 : 2869839967 ≤ ∑ i∈Ico 70 162,runFastSpatial i :=
  @append_fast_cost 70 158 4 2646368230 223471737 (by decide) prefix158 fast158

private theorem fast162 : 256344433 ≤ fastSpatialGroup 162 4 := by decide +kernel

private theorem prefix166 : 3126184400 ≤ ∑ i∈Ico 70 166,runFastSpatial i :=
  @append_fast_cost 70 162 4 2869839967 256344433 (by decide) prefix162 fast162

private theorem fast166 : 255993877 ≤ fastSpatialGroup 166 4 := by decide +kernel

private theorem prefix170 : 3382178277 ≤ ∑ i∈Ico 70 170,runFastSpatial i :=
  @append_fast_cost 70 166 4 3126184400 255993877 (by decide) prefix166 fast166

private theorem fast170 : 298440268 ≤ fastSpatialGroup 170 4 := by decide +kernel

private theorem prefix174 : 3680618545 ≤ ∑ i∈Ico 70 174,runFastSpatial i :=
  @append_fast_cost 70 170 4 3382178277 298440268 (by decide) prefix170 fast170

private theorem fast174 : 312504523 ≤ fastSpatialGroup 174 4 := by decide +kernel

private theorem prefix178 : 3993123068 ≤ ∑ i∈Ico 70 178,runFastSpatial i :=
  @append_fast_cost 70 174 4 3680618545 312504523 (by decide) prefix174 fast174

private theorem fast178 : 358290112 ≤ fastSpatialGroup 178 4 := by decide +kernel

private theorem prefix182 : 4351413180 ≤ ∑ i∈Ico 70 182,runFastSpatial i :=
  @append_fast_cost 70 178 4 3993123068 358290112 (by decide) prefix178 fast178

private theorem fast182 : 408049694 ≤ fastSpatialGroup 182 4 := by decide +kernel

private theorem prefix186 : 4759462874 ≤ ∑ i∈Ico 70 186,runFastSpatial i :=
  @append_fast_cost 70 182 4 4351413180 408049694 (by decide) prefix182 fast182

private theorem fast186 : 403551877 ≤ fastSpatialGroup 186 4 := by decide +kernel

private theorem prefix190 : 5163014751 ≤ ∑ i∈Ico 70 190,runFastSpatial i :=
  @append_fast_cost 70 186 4 4759462874 403551877 (by decide) prefix186 fast186

private theorem fast190 : 396604534 ≤ fastSpatialGroup 190 4 := by decide +kernel

private theorem prefix194 : 5559619285 ≤ ∑ i∈Ico 70 194,runFastSpatial i :=
  @append_fast_cost 70 190 4 5163014751 396604534 (by decide) prefix190 fast190

private theorem fast194 : 418887831 ≤ fastSpatialGroup 194 4 := by decide +kernel

private theorem prefix198 : 5978507116 ≤ ∑ i∈Ico 70 198,runFastSpatial i :=
  @append_fast_cost 70 194 4 5559619285 418887831 (by decide) prefix194 fast194

private theorem fast198 : 355043125 ≤ fastSpatialGroup 198 4 := by decide +kernel

private theorem prefix202 : 6333550241 ≤ ∑ i∈Ico 70 202,runFastSpatial i :=
  @append_fast_cost 70 198 4 5978507116 355043125 (by decide) prefix198 fast198

private theorem fast202 : 390950427 ≤ fastSpatialGroup 202 4 := by decide +kernel

private theorem prefix206 : 6724500668 ≤ ∑ i∈Ico 70 206,runFastSpatial i :=
  @append_fast_cost 70 202 4 6333550241 390950427 (by decide) prefix202 fast202

private theorem fast206 : 339067499 ≤ fastSpatialGroup 206 4 := by decide +kernel

private theorem prefix210 : 7063568167 ≤ ∑ i∈Ico 70 210,runFastSpatial i :=
  @append_fast_cost 70 206 4 6724500668 339067499 (by decide) prefix206 fast206

private theorem fast210 : 358834160 ≤ fastSpatialGroup 210 4 := by decide +kernel

private theorem prefix214 : 7422402327 ≤ ∑ i∈Ico 70 214,runFastSpatial i :=
  @append_fast_cost 70 210 4 7063568167 358834160 (by decide) prefix210 fast210

private theorem fast214 : 356060618 ≤ fastSpatialGroup 214 4 := by decide +kernel

private theorem prefix218 : 7778462945 ≤ ∑ i∈Ico 70 218,runFastSpatial i :=
  @append_fast_cost 70 214 4 7422402327 356060618 (by decide) prefix214 fast214

private theorem fast218 : 345473586 ≤ fastSpatialGroup 218 4 := by decide +kernel

private theorem prefix222 : 8123936531 ≤ ∑ i∈Ico 70 222,runFastSpatial i :=
  @append_fast_cost 70 218 4 7778462945 345473586 (by decide) prefix218 fast218

private theorem fast222 : 354161967 ≤ fastSpatialGroup 222 4 := by decide +kernel

private theorem prefix226 : 8478098498 ≤ ∑ i∈Ico 70 226,runFastSpatial i :=
  @append_fast_cost 70 222 4 8123936531 354161967 (by decide) prefix222 fast222

private theorem fast226 : 308746110 ≤ fastSpatialGroup 226 4 := by decide +kernel

private theorem prefix230 : 8786844608 ≤ ∑ i∈Ico 70 230,runFastSpatial i :=
  @append_fast_cost 70 226 4 8478098498 308746110 (by decide) prefix226 fast226

private theorem fast230 : 319976195 ≤ fastSpatialGroup 230 4 := by decide +kernel

private theorem prefix234 : 9106820803 ≤ ∑ i∈Ico 70 234,runFastSpatial i :=
  @append_fast_cost 70 230 4 8786844608 319976195 (by decide) prefix230 fast230

private theorem fast234 : 303136394 ≤ fastSpatialGroup 234 4 := by decide +kernel

private theorem prefix238 : 9409957197 ≤ ∑ i∈Ico 70 238,runFastSpatial i :=
  @append_fast_cost 70 234 4 9106820803 303136394 (by decide) prefix234 fast234

private theorem fast238 : 409062297 ≤ fastSpatialGroup 238 4 := by decide +kernel

private theorem prefix242 : 9819019494 ≤ ∑ i∈Ico 70 242,runFastSpatial i :=
  @append_fast_cost 70 238 4 9409957197 409062297 (by decide) prefix238 fast238

private theorem fast242 : 310186632 ≤ fastSpatialGroup 242 4 := by decide +kernel

private theorem prefix246 : 10129206126 ≤ ∑ i∈Ico 70 246,runFastSpatial i :=
  @append_fast_cost 70 242 4 9819019494 310186632 (by decide) prefix242 fast242

private theorem fast246 : 356934649 ≤ fastSpatialGroup 246 4 := by decide +kernel

private theorem prefix250 : 10486140775 ≤ ∑ i∈Ico 70 250,runFastSpatial i :=
  @append_fast_cost 70 246 4 10129206126 356934649 (by decide) prefix246 fast246

private theorem fast250 : 288012879 ≤ fastSpatialGroup 250 4 := by decide +kernel

private theorem prefix254 : 10774153654 ≤ ∑ i∈Ico 70 254,runFastSpatial i :=
  @append_fast_cost 70 250 4 10486140775 288012879 (by decide) prefix250 fast250

private theorem fast254 : 335859785 ≤ fastSpatialGroup 254 4 := by decide +kernel

private theorem prefix258 : 11110013439 ≤ ∑ i∈Ico 70 258,runFastSpatial i :=
  @append_fast_cost 70 254 4 10774153654 335859785 (by decide) prefix254 fast254

private theorem fast258 : 289894966 ≤ fastSpatialGroup 258 4 := by decide +kernel

private theorem prefix262 : 11399908405 ≤ ∑ i∈Ico 70 262,runFastSpatial i :=
  @append_fast_cost 70 258 4 11110013439 289894966 (by decide) prefix258 fast258

private theorem fast262 : 324038292 ≤ fastSpatialGroup 262 4 := by decide +kernel

private theorem prefix266 : 11723946697 ≤ ∑ i∈Ico 70 266,runFastSpatial i :=
  @append_fast_cost 70 262 4 11399908405 324038292 (by decide) prefix262 fast262

private theorem fast266 : 289322502 ≤ fastSpatialGroup 266 4 := by decide +kernel

private theorem prefix270 : 12013269199 ≤ ∑ i∈Ico 70 270,runFastSpatial i :=
  @append_fast_cost 70 266 4 11723946697 289322502 (by decide) prefix266 fast266

private theorem fast270 : 301913537 ≤ fastSpatialGroup 270 4 := by decide +kernel

private theorem prefix274 : 12315182736 ≤ ∑ i∈Ico 70 274,runFastSpatial i :=
  @append_fast_cost 70 270 4 12013269199 301913537 (by decide) prefix270 fast270

private theorem fast274 : 231788915 ≤ fastSpatialGroup 274 4 := by decide +kernel

private theorem prefix278 : 12546971651 ≤ ∑ i∈Ico 70 278,runFastSpatial i :=
  @append_fast_cost 70 274 4 12315182736 231788915 (by decide) prefix274 fast274

private theorem fast278 : 205578010 ≤ fastSpatialGroup 278 4 := by decide +kernel

private theorem prefix282 : 12752549661 ≤ ∑ i∈Ico 70 282,runFastSpatial i :=
  @append_fast_cost 70 278 4 12546971651 205578010 (by decide) prefix278 fast278

private theorem fast282 : 63234101 ≤ fastSpatialGroup 282 4 := by decide +kernel

private theorem prefix286 : 12815783762 ≤ ∑ i∈Ico 70 286,runFastSpatial i :=
  @append_fast_cost 70 282 4 12752549661 63234101 (by decide) prefix282 fast282

private theorem fast286 : 59137191 ≤ fastSpatialGroup 286 4 := by decide +kernel

private theorem prefix290 : 12874920953 ≤ ∑ i∈Ico 70 290,runFastSpatial i :=
  @append_fast_cost 70 286 4 12815783762 59137191 (by decide) prefix286 fast286

private theorem fast290 : 311804047 ≤ fastSpatialGroup 290 4 := by decide +kernel

private theorem prefix294 : 13186725000 ≤ ∑ i∈Ico 70 294,runFastSpatial i :=
  @append_fast_cost 70 290 4 12874920953 311804047 (by decide) prefix290 fast290

private theorem fast294 : 838429821 ≤ fastSpatialGroup 294 4 := by decide +kernel

private theorem prefix298 : 14025154821 ≤ ∑ i∈Ico 70 298,runFastSpatial i :=
  @append_fast_cost 70 294 4 13186725000 838429821 (by decide) prefix294 fast294

private theorem fast298 : 1262962533 ≤ fastSpatialGroup 298 4 := by decide +kernel

private theorem prefix302 : 15288117354 ≤ ∑ i∈Ico 70 302,runFastSpatial i :=
  @append_fast_cost 70 298 4 14025154821 1262962533 (by decide) prefix298 fast298

private theorem fast302 : 1263266265 ≤ fastSpatialGroup 302 4 := by decide +kernel

private theorem prefix306 : 16551383619 ≤ ∑ i∈Ico 70 306,runFastSpatial i :=
  @append_fast_cost 70 302 4 15288117354 1263266265 (by decide) prefix302 fast302

private theorem fast306 : 1259924189 ≤ fastSpatialGroup 306 4 := by decide +kernel

private theorem prefix310 : 17811307808 ≤ ∑ i∈Ico 70 310,runFastSpatial i :=
  @append_fast_cost 70 306 4 16551383619 1259924189 (by decide) prefix306 fast306

private theorem fast310 : 1387331993 ≤ fastSpatialGroup 310 4 := by decide +kernel

private theorem prefix314 : 19198639801 ≤ ∑ i∈Ico 70 314,runFastSpatial i :=
  @append_fast_cost 70 310 4 17811307808 1387331993 (by decide) prefix310 fast310

private theorem fast314 : 1759044659 ≤ fastSpatialGroup 314 4 := by decide +kernel

private theorem prefix318 : 20957684460 ≤ ∑ i∈Ico 70 318,runFastSpatial i :=
  @append_fast_cost 70 314 4 19198639801 1759044659 (by decide) prefix314 fast314

private theorem fast318 : 1756238902 ≤ fastSpatialGroup 318 4 := by decide +kernel

private theorem prefix322 : 22713923362 ≤ ∑ i∈Ico 70 322,runFastSpatial i :=
  @append_fast_cost 70 318 4 20957684460 1756238902 (by decide) prefix318 fast318

private theorem fast322 : 1775668724 ≤ fastSpatialGroup 322 4 := by decide +kernel

private theorem prefix326 : 24489592086 ≤ ∑ i∈Ico 70 326,runFastSpatial i :=
  @append_fast_cost 70 322 4 22713923362 1775668724 (by decide) prefix322 fast322

private theorem fast326 : 2490036354 ≤ fastSpatialGroup 326 4 := by decide +kernel

private theorem prefix330 : 26979628440 ≤ ∑ i∈Ico 70 330,runFastSpatial i :=
  @append_fast_cost 70 326 4 24489592086 2490036354 (by decide) prefix326 fast326

private theorem fast330 : 2547714454 ≤ fastSpatialGroup 330 4 := by decide +kernel

private theorem prefix334 : 29527342894 ≤ ∑ i∈Ico 70 334,runFastSpatial i :=
  @append_fast_cost 70 330 4 26979628440 2547714454 (by decide) prefix330 fast330

private theorem fast334 : 3315757325 ≤ fastSpatialGroup 334 4 := by decide +kernel

private theorem prefix338 : 32843100219 ≤ ∑ i∈Ico 70 338,runFastSpatial i :=
  @append_fast_cost 70 334 4 29527342894 3315757325 (by decide) prefix334 fast334

private theorem fast338 : 2429062785 ≤ fastSpatialGroup 338 3 := by decide +kernel

private theorem prefix341 : 35272163004 ≤ ∑ i∈Ico 70 341,runFastSpatial i :=
  @append_fast_cost 70 338 3 32843100219 2429062785 (by decide) prefix338 fast338

theorem runFastSpatial_total : 35270000000 ≤ ∑ i∈Ico 70 341,runFastSpatial i :=
  (by decide : 35270000000 ≤ 35272163004).trans prefix341

#print axioms runFastSpatial_total

end OppermannP2.D9Terminal.H734
