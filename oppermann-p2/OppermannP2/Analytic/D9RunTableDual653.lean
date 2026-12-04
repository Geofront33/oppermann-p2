import OppermannP2.Analytic.D9RunDualReceipts
import OppermannP2.Analytic.D9RunTableFast653

namespace OppermannP2.D9Terminal.H653

open Finset BrunBudget D9CoarseProfile

set_option maxRecDepth 50000
set_option maxHeartbeats 0
set_option Elab.async false

def runFastSpatial (i : ℕ) : ℕ :=
  RunReceipt.fastSpatialWord Registry653.packedPrice anchor i (runReceipts i)

private def fastSpatialGroup (start count : ℕ) : ℕ :=
  ((List.range' start count).map runFastSpatial).sum

private theorem append_fast_cost {start mid count x y : ℕ} (left : start ≤ mid)
    (lower : x ≤ ∑ i∈Ico start mid,runFastSpatial i) (added : y ≤ fastSpatialGroup mid count) :
    x+y ≤ ∑ i∈Ico start (mid+count),runFastSpatial i := by
  rw [←sum_Ico_consecutive runFastSpatial left (Nat.le_add_right _ _)]
  apply Nat.add_le_add lower
  rw [←List.toFinset_range'_1,List.sum_toFinset _ List.nodup_range',←fastSpatialGroup]
  exact added


private theorem fast70 : 293262442 ≤ fastSpatialGroup 70 4 := by decide +kernel

private theorem prefix74 : 293262442 ≤ ∑ i∈Ico 70 74,runFastSpatial i :=
  @append_fast_cost 70 70 4 0 293262442 (by decide) (by simp only [Ico_self,sum_empty,le_refl]) fast70

private theorem fast74 : 322388958 ≤ fastSpatialGroup 74 4 := by decide +kernel

private theorem prefix78 : 615651400 ≤ ∑ i∈Ico 70 78,runFastSpatial i :=
  @append_fast_cost 70 74 4 293262442 322388958 (by decide) prefix74 fast74

private theorem fast78 : 318123027 ≤ fastSpatialGroup 78 4 := by decide +kernel

private theorem prefix82 : 933774427 ≤ ∑ i∈Ico 70 82,runFastSpatial i :=
  @append_fast_cost 70 78 4 615651400 318123027 (by decide) prefix78 fast78

private theorem fast82 : 314199609 ≤ fastSpatialGroup 82 4 := by decide +kernel

private theorem prefix86 : 1247974036 ≤ ∑ i∈Ico 70 86,runFastSpatial i :=
  @append_fast_cost 70 82 4 933774427 314199609 (by decide) prefix82 fast82

private theorem fast86 : 310577180 ≤ fastSpatialGroup 86 4 := by decide +kernel

private theorem prefix90 : 1558551216 ≤ ∑ i∈Ico 70 90,runFastSpatial i :=
  @append_fast_cost 70 86 4 1247974036 310577180 (by decide) prefix86 fast86

private theorem fast90 : 307589978 ≤ fastSpatialGroup 90 4 := by decide +kernel

private theorem prefix94 : 1866141194 ≤ ∑ i∈Ico 70 94,runFastSpatial i :=
  @append_fast_cost 70 90 4 1558551216 307589978 (by decide) prefix90 fast90

private theorem fast94 : 268821648 ≤ fastSpatialGroup 94 4 := by decide +kernel

private theorem prefix98 : 2134962842 ≤ ∑ i∈Ico 70 98,runFastSpatial i :=
  @append_fast_cost 70 94 4 1866141194 268821648 (by decide) prefix94 fast94

private theorem fast98 : 212190693 ≤ fastSpatialGroup 98 4 := by decide +kernel

private theorem prefix102 : 2347153535 ≤ ∑ i∈Ico 70 102,runFastSpatial i :=
  @append_fast_cost 70 98 4 2134962842 212190693 (by decide) prefix98 fast98

private theorem fast102 : 163565981 ≤ fastSpatialGroup 102 4 := by decide +kernel

private theorem prefix106 : 2510719516 ≤ ∑ i∈Ico 70 106,runFastSpatial i :=
  @append_fast_cost 70 102 4 2347153535 163565981 (by decide) prefix102 fast102

private theorem fast106 : 184686828 ≤ fastSpatialGroup 106 4 := by decide +kernel

private theorem prefix110 : 2695406344 ≤ ∑ i∈Ico 70 110,runFastSpatial i :=
  @append_fast_cost 70 106 4 2510719516 184686828 (by decide) prefix106 fast106

private theorem fast110 : 208784151 ≤ fastSpatialGroup 110 4 := by decide +kernel

private theorem prefix114 : 2904190495 ≤ ∑ i∈Ico 70 114,runFastSpatial i :=
  @append_fast_cost 70 110 4 2695406344 208784151 (by decide) prefix110 fast110

private theorem fast114 : 212958878 ≤ fastSpatialGroup 114 4 := by decide +kernel

private theorem prefix118 : 3117149373 ≤ ∑ i∈Ico 70 118,runFastSpatial i :=
  @append_fast_cost 70 114 4 2904190495 212958878 (by decide) prefix114 fast114

private theorem fast118 : 246126311 ≤ fastSpatialGroup 118 4 := by decide +kernel

private theorem prefix122 : 3363275684 ≤ ∑ i∈Ico 70 122,runFastSpatial i :=
  @append_fast_cost 70 118 4 3117149373 246126311 (by decide) prefix118 fast118

private theorem fast122 : 252155838 ≤ fastSpatialGroup 122 4 := by decide +kernel

private theorem prefix126 : 3615431522 ≤ ∑ i∈Ico 70 126,runFastSpatial i :=
  @append_fast_cost 70 122 4 3363275684 252155838 (by decide) prefix122 fast122

private theorem fast126 : 253089614 ≤ fastSpatialGroup 126 4 := by decide +kernel

private theorem prefix130 : 3868521136 ≤ ∑ i∈Ico 70 130,runFastSpatial i :=
  @append_fast_cost 70 126 4 3615431522 253089614 (by decide) prefix126 fast126

private theorem fast130 : 297680450 ≤ fastSpatialGroup 130 4 := by decide +kernel

private theorem prefix134 : 4166201586 ≤ ∑ i∈Ico 70 134,runFastSpatial i :=
  @append_fast_cost 70 130 4 3868521136 297680450 (by decide) prefix130 fast130

private theorem fast134 : 341999650 ≤ fastSpatialGroup 134 4 := by decide +kernel

private theorem prefix138 : 4508201236 ≤ ∑ i∈Ico 70 138,runFastSpatial i :=
  @append_fast_cost 70 134 4 4166201586 341999650 (by decide) prefix134 fast134

private theorem fast138 : 355188929 ≤ fastSpatialGroup 138 4 := by decide +kernel

private theorem prefix142 : 4863390165 ≤ ∑ i∈Ico 70 142,runFastSpatial i :=
  @append_fast_cost 70 138 4 4508201236 355188929 (by decide) prefix138 fast138

private theorem fast142 : 430053031 ≤ fastSpatialGroup 142 4 := by decide +kernel

private theorem prefix146 : 5293443196 ≤ ∑ i∈Ico 70 146,runFastSpatial i :=
  @append_fast_cost 70 142 4 4863390165 430053031 (by decide) prefix142 fast142

private theorem fast146 : 435207605 ≤ fastSpatialGroup 146 4 := by decide +kernel

private theorem prefix150 : 5728650801 ≤ ∑ i∈Ico 70 150,runFastSpatial i :=
  @append_fast_cost 70 146 4 5293443196 435207605 (by decide) prefix146 fast146

private theorem fast150 : 457141667 ≤ fastSpatialGroup 150 4 := by decide +kernel

private theorem prefix154 : 6185792468 ≤ ∑ i∈Ico 70 154,runFastSpatial i :=
  @append_fast_cost 70 150 4 5728650801 457141667 (by decide) prefix150 fast150

private theorem fast154 : 462398223 ≤ fastSpatialGroup 154 4 := by decide +kernel

private theorem prefix158 : 6648190691 ≤ ∑ i∈Ico 70 158,runFastSpatial i :=
  @append_fast_cost 70 154 4 6185792468 462398223 (by decide) prefix154 fast154

private theorem fast158 : 454337601 ≤ fastSpatialGroup 158 4 := by decide +kernel

private theorem prefix162 : 7102528292 ≤ ∑ i∈Ico 70 162,runFastSpatial i :=
  @append_fast_cost 70 158 4 6648190691 454337601 (by decide) prefix158 fast158

private theorem fast162 : 428555479 ≤ fastSpatialGroup 162 4 := by decide +kernel

private theorem prefix166 : 7531083771 ≤ ∑ i∈Ico 70 166,runFastSpatial i :=
  @append_fast_cost 70 162 4 7102528292 428555479 (by decide) prefix162 fast162

private theorem fast166 : 433054289 ≤ fastSpatialGroup 166 4 := by decide +kernel

private theorem prefix170 : 7964138060 ≤ ∑ i∈Ico 70 170,runFastSpatial i :=
  @append_fast_cost 70 166 4 7531083771 433054289 (by decide) prefix166 fast166

private theorem fast170 : 458830048 ≤ fastSpatialGroup 170 4 := by decide +kernel

private theorem prefix174 : 8422968108 ≤ ∑ i∈Ico 70 174,runFastSpatial i :=
  @append_fast_cost 70 170 4 7964138060 458830048 (by decide) prefix170 fast170

private theorem fast174 : 327264117 ≤ fastSpatialGroup 174 4 := by decide +kernel

private theorem prefix178 : 8750232225 ≤ ∑ i∈Ico 70 178,runFastSpatial i :=
  @append_fast_cost 70 174 4 8422968108 327264117 (by decide) prefix174 fast174

private theorem fast178 : 397381429 ≤ fastSpatialGroup 178 4 := by decide +kernel

private theorem prefix182 : 9147613654 ≤ ∑ i∈Ico 70 182,runFastSpatial i :=
  @append_fast_cost 70 178 4 8750232225 397381429 (by decide) prefix178 fast178

private theorem fast182 : 300720400 ≤ fastSpatialGroup 182 4 := by decide +kernel

private theorem prefix186 : 9448334054 ≤ ∑ i∈Ico 70 186,runFastSpatial i :=
  @append_fast_cost 70 182 4 9147613654 300720400 (by decide) prefix182 fast182

private theorem fast186 : 407937985 ≤ fastSpatialGroup 186 4 := by decide +kernel

private theorem prefix190 : 9856272039 ≤ ∑ i∈Ico 70 190,runFastSpatial i :=
  @append_fast_cost 70 186 4 9448334054 407937985 (by decide) prefix186 fast186

private theorem fast190 : 325082864 ≤ fastSpatialGroup 190 4 := by decide +kernel

private theorem prefix194 : 10181354903 ≤ ∑ i∈Ico 70 194,runFastSpatial i :=
  @append_fast_cost 70 190 4 9856272039 325082864 (by decide) prefix190 fast190

private theorem fast194 : 364712030 ≤ fastSpatialGroup 194 4 := by decide +kernel

private theorem prefix198 : 10546066933 ≤ ∑ i∈Ico 70 198,runFastSpatial i :=
  @append_fast_cost 70 194 4 10181354903 364712030 (by decide) prefix194 fast194

private theorem fast198 : 282720019 ≤ fastSpatialGroup 198 4 := by decide +kernel

private theorem prefix202 : 10828786952 ≤ ∑ i∈Ico 70 202,runFastSpatial i :=
  @append_fast_cost 70 198 4 10546066933 282720019 (by decide) prefix198 fast198

private theorem fast202 : 373779117 ≤ fastSpatialGroup 202 4 := by decide +kernel

private theorem prefix206 : 11202566069 ≤ ∑ i∈Ico 70 206,runFastSpatial i :=
  @append_fast_cost 70 202 4 10828786952 373779117 (by decide) prefix202 fast202

private theorem fast206 : 325958797 ≤ fastSpatialGroup 206 4 := by decide +kernel

private theorem prefix210 : 11528524866 ≤ ∑ i∈Ico 70 210,runFastSpatial i :=
  @append_fast_cost 70 206 4 11202566069 325958797 (by decide) prefix206 fast206

private theorem fast210 : 314003051 ≤ fastSpatialGroup 210 4 := by decide +kernel

private theorem prefix214 : 11842527917 ≤ ∑ i∈Ico 70 214,runFastSpatial i :=
  @append_fast_cost 70 210 4 11528524866 314003051 (by decide) prefix210 fast210

private theorem fast214 : 298936325 ≤ fastSpatialGroup 214 4 := by decide +kernel

private theorem prefix218 : 12141464242 ≤ ∑ i∈Ico 70 218,runFastSpatial i :=
  @append_fast_cost 70 214 4 11842527917 298936325 (by decide) prefix214 fast214

private theorem fast218 : 314268240 ≤ fastSpatialGroup 218 4 := by decide +kernel

private theorem prefix222 : 12455732482 ≤ ∑ i∈Ico 70 222,runFastSpatial i :=
  @append_fast_cost 70 218 4 12141464242 314268240 (by decide) prefix218 fast218

private theorem fast222 : 323520257 ≤ fastSpatialGroup 222 4 := by decide +kernel

private theorem prefix226 : 12779252739 ≤ ∑ i∈Ico 70 226,runFastSpatial i :=
  @append_fast_cost 70 222 4 12455732482 323520257 (by decide) prefix222 fast222

private theorem fast226 : 266811389 ≤ fastSpatialGroup 226 4 := by decide +kernel

private theorem prefix230 : 13046064128 ≤ ∑ i∈Ico 70 230,runFastSpatial i :=
  @append_fast_cost 70 226 4 12779252739 266811389 (by decide) prefix226 fast226

private theorem fast230 : 354785971 ≤ fastSpatialGroup 230 4 := by decide +kernel

private theorem prefix234 : 13400850099 ≤ ∑ i∈Ico 70 234,runFastSpatial i :=
  @append_fast_cost 70 230 4 13046064128 354785971 (by decide) prefix230 fast230

private theorem fast234 : 271864944 ≤ fastSpatialGroup 234 4 := by decide +kernel

private theorem prefix238 : 13672715043 ≤ ∑ i∈Ico 70 238,runFastSpatial i :=
  @append_fast_cost 70 234 4 13400850099 271864944 (by decide) prefix234 fast234

private theorem fast238 : 276633557 ≤ fastSpatialGroup 238 4 := by decide +kernel

private theorem prefix242 : 13949348600 ≤ ∑ i∈Ico 70 242,runFastSpatial i :=
  @append_fast_cost 70 238 4 13672715043 276633557 (by decide) prefix238 fast238

private theorem fast242 : 211479281 ≤ fastSpatialGroup 242 4 := by decide +kernel

private theorem prefix246 : 14160827881 ≤ ∑ i∈Ico 70 246,runFastSpatial i :=
  @append_fast_cost 70 242 4 13949348600 211479281 (by decide) prefix242 fast242

private theorem fast246 : 177192196 ≤ fastSpatialGroup 246 4 := by decide +kernel

private theorem prefix250 : 14338020077 ≤ ∑ i∈Ico 70 250,runFastSpatial i :=
  @append_fast_cost 70 246 4 14160827881 177192196 (by decide) prefix246 fast246

private theorem fast250 : 56337078 ≤ fastSpatialGroup 250 4 := by decide +kernel

private theorem prefix254 : 14394357155 ≤ ∑ i∈Ico 70 254,runFastSpatial i :=
  @append_fast_cost 70 250 4 14338020077 56337078 (by decide) prefix250 fast250

private theorem fast254 : 129021841 ≤ fastSpatialGroup 254 4 := by decide +kernel

private theorem prefix258 : 14523378996 ≤ ∑ i∈Ico 70 258,runFastSpatial i :=
  @append_fast_cost 70 254 4 14394357155 129021841 (by decide) prefix254 fast254

private theorem fast258 : 618616390 ≤ fastSpatialGroup 258 4 := by decide +kernel

private theorem prefix262 : 15141995386 ≤ ∑ i∈Ico 70 262,runFastSpatial i :=
  @append_fast_cost 70 258 4 14523378996 618616390 (by decide) prefix258 fast258

private theorem fast262 : 1065601642 ≤ fastSpatialGroup 262 4 := by decide +kernel

private theorem prefix266 : 16207597028 ≤ ∑ i∈Ico 70 266,runFastSpatial i :=
  @append_fast_cost 70 262 4 15141995386 1065601642 (by decide) prefix262 fast262

private theorem fast266 : 1488649697 ≤ fastSpatialGroup 266 4 := by decide +kernel

private theorem prefix270 : 17696246725 ≤ ∑ i∈Ico 70 270,runFastSpatial i :=
  @append_fast_cost 70 266 4 16207597028 1488649697 (by decide) prefix266 fast266

private theorem fast270 : 1480704519 ≤ fastSpatialGroup 270 4 := by decide +kernel

private theorem prefix274 : 19176951244 ≤ ∑ i∈Ico 70 274,runFastSpatial i :=
  @append_fast_cost 70 270 4 17696246725 1480704519 (by decide) prefix270 fast270

private theorem fast274 : 1471556522 ≤ fastSpatialGroup 274 4 := by decide +kernel

private theorem prefix278 : 20648507766 ≤ ∑ i∈Ico 70 278,runFastSpatial i :=
  @append_fast_cost 70 274 4 19176951244 1471556522 (by decide) prefix274 fast274

private theorem fast278 : 1770051256 ≤ fastSpatialGroup 278 4 := by decide +kernel

private theorem prefix282 : 22418559022 ≤ ∑ i∈Ico 70 282,runFastSpatial i :=
  @append_fast_cost 70 278 4 20648507766 1770051256 (by decide) prefix278 fast278

private theorem fast282 : 2055441124 ≤ fastSpatialGroup 282 4 := by decide +kernel

private theorem prefix286 : 24474000146 ≤ ∑ i∈Ico 70 286,runFastSpatial i :=
  @append_fast_cost 70 282 4 22418559022 2055441124 (by decide) prefix282 fast282

private theorem fast286 : 2083414714 ≤ fastSpatialGroup 286 4 := by decide +kernel

private theorem prefix290 : 26557414860 ≤ ∑ i∈Ico 70 290,runFastSpatial i :=
  @append_fast_cost 70 286 4 24474000146 2083414714 (by decide) prefix286 fast286

private theorem fast290 : 2715532148 ≤ fastSpatialGroup 290 4 := by decide +kernel

private theorem prefix294 : 29272947008 ≤ ∑ i∈Ico 70 294,runFastSpatial i :=
  @append_fast_cost 70 290 4 26557414860 2715532148 (by decide) prefix290 fast290

private theorem fast294 : 2905759584 ≤ fastSpatialGroup 294 4 := by decide +kernel

private theorem prefix298 : 32178706592 ≤ ∑ i∈Ico 70 298,runFastSpatial i :=
  @append_fast_cost 70 294 4 29272947008 2905759584 (by decide) prefix294 fast294

private theorem fast298 : 640306862 ≤ fastSpatialGroup 298 1 := by decide +kernel

private theorem prefix299 : 32819013454 ≤ ∑ i∈Ico 70 299,runFastSpatial i :=
  @append_fast_cost 70 298 1 32178706592 640306862 (by decide) prefix298 fast298

theorem runFastSpatial_total : 32810000000 ≤ ∑ i∈Ico 70 299,runFastSpatial i :=
  (by decide : 32810000000 ≤ 32819013454).trans prefix299

#print axioms runFastSpatial_total

end OppermannP2.D9Terminal.H653
