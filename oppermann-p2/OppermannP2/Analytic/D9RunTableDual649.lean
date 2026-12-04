import OppermannP2.Analytic.D9RunDualReceipts
import OppermannP2.Analytic.D9RunTableFast649

namespace OppermannP2.D9Terminal.H649

open Finset BrunBudget D9CoarseProfile

set_option maxRecDepth 50000
set_option maxHeartbeats 0
set_option Elab.async false

def runFastSpatial (i : ℕ) : ℕ :=
  RunReceipt.fastSpatialWord Registry649.packedPrice anchor i (runReceipts i)

private def fastSpatialGroup (start count : ℕ) : ℕ :=
  ((List.range' start count).map runFastSpatial).sum

private theorem append_fast_cost {start mid count x y : ℕ} (left : start ≤ mid)
    (lower : x ≤ ∑ i∈Ico start mid,runFastSpatial i) (added : y ≤ fastSpatialGroup mid count) :
    x+y ≤ ∑ i∈Ico start (mid+count),runFastSpatial i := by
  rw [←sum_Ico_consecutive runFastSpatial left (Nat.le_add_right _ _)]
  apply Nat.add_le_add lower
  rw [←List.toFinset_range'_1,List.sum_toFinset _ List.nodup_range',←fastSpatialGroup]
  exact added


private theorem fast70 : 301090170 ≤ fastSpatialGroup 70 4 := by decide +kernel

private theorem prefix74 : 301090170 ≤ ∑ i∈Ico 70 74,runFastSpatial i :=
  @append_fast_cost 70 70 4 0 301090170 (by decide) (by simp only [Ico_self,sum_empty,le_refl]) fast70

private theorem fast74 : 330906401 ≤ fastSpatialGroup 74 4 := by decide +kernel

private theorem prefix78 : 631996571 ≤ ∑ i∈Ico 70 78,runFastSpatial i :=
  @append_fast_cost 70 74 4 301090170 330906401 (by decide) prefix74 fast74

private theorem fast78 : 326434800 ≤ fastSpatialGroup 78 4 := by decide +kernel

private theorem prefix82 : 958431371 ≤ ∑ i∈Ico 70 82,runFastSpatial i :=
  @append_fast_cost 70 78 4 631996571 326434800 (by decide) prefix78 fast78

private theorem fast82 : 322317471 ≤ fastSpatialGroup 82 4 := by decide +kernel

private theorem prefix86 : 1280748842 ≤ ∑ i∈Ico 70 86,runFastSpatial i :=
  @append_fast_cost 70 82 4 958431371 322317471 (by decide) prefix82 fast82

private theorem fast86 : 318518641 ≤ fastSpatialGroup 86 4 := by decide +kernel

private theorem prefix90 : 1599267483 ≤ ∑ i∈Ico 70 90,runFastSpatial i :=
  @append_fast_cost 70 86 4 1280748842 318518641 (by decide) prefix86 fast86

private theorem fast90 : 315741864 ≤ fastSpatialGroup 90 4 := by decide +kernel

private theorem prefix94 : 1915009347 ≤ ∑ i∈Ico 70 94,runFastSpatial i :=
  @append_fast_cost 70 90 4 1599267483 315741864 (by decide) prefix90 fast90

private theorem fast94 : 232559056 ≤ fastSpatialGroup 94 4 := by decide +kernel

private theorem prefix98 : 2147568403 ≤ ∑ i∈Ico 70 98,runFastSpatial i :=
  @append_fast_cost 70 94 4 1915009347 232559056 (by decide) prefix94 fast94

private theorem fast98 : 138031764 ≤ fastSpatialGroup 98 4 := by decide +kernel

private theorem prefix102 : 2285600167 ≤ ∑ i∈Ico 70 102,runFastSpatial i :=
  @append_fast_cost 70 98 4 2147568403 138031764 (by decide) prefix98 fast98

private theorem fast102 : 148208832 ≤ fastSpatialGroup 102 4 := by decide +kernel

private theorem prefix106 : 2433808999 ≤ ∑ i∈Ico 70 106,runFastSpatial i :=
  @append_fast_cost 70 102 4 2285600167 148208832 (by decide) prefix102 fast102

private theorem fast106 : 164465670 ≤ fastSpatialGroup 106 4 := by decide +kernel

private theorem prefix110 : 2598274669 ≤ ∑ i∈Ico 70 110,runFastSpatial i :=
  @append_fast_cost 70 106 4 2433808999 164465670 (by decide) prefix106 fast106

private theorem fast110 : 189703364 ≤ fastSpatialGroup 110 4 := by decide +kernel

private theorem prefix114 : 2787978033 ≤ ∑ i∈Ico 70 114,runFastSpatial i :=
  @append_fast_cost 70 110 4 2598274669 189703364 (by decide) prefix110 fast110

private theorem fast114 : 201126243 ≤ fastSpatialGroup 114 4 := by decide +kernel

private theorem prefix118 : 2989104276 ≤ ∑ i∈Ico 70 118,runFastSpatial i :=
  @append_fast_cost 70 114 4 2787978033 201126243 (by decide) prefix114 fast114

private theorem fast118 : 197728520 ≤ fastSpatialGroup 118 4 := by decide +kernel

private theorem prefix122 : 3186832796 ≤ ∑ i∈Ico 70 122,runFastSpatial i :=
  @append_fast_cost 70 118 4 2989104276 197728520 (by decide) prefix118 fast118

private theorem fast122 : 225956107 ≤ fastSpatialGroup 122 4 := by decide +kernel

private theorem prefix126 : 3412788903 ≤ ∑ i∈Ico 70 126,runFastSpatial i :=
  @append_fast_cost 70 122 4 3186832796 225956107 (by decide) prefix122 fast122

private theorem fast126 : 241006264 ≤ fastSpatialGroup 126 4 := by decide +kernel

private theorem prefix130 : 3653795167 ≤ ∑ i∈Ico 70 130,runFastSpatial i :=
  @append_fast_cost 70 126 4 3412788903 241006264 (by decide) prefix126 fast126

private theorem fast130 : 269945385 ≤ fastSpatialGroup 130 4 := by decide +kernel

private theorem prefix134 : 3923740552 ≤ ∑ i∈Ico 70 134,runFastSpatial i :=
  @append_fast_cost 70 130 4 3653795167 269945385 (by decide) prefix130 fast130

private theorem fast134 : 282524018 ≤ fastSpatialGroup 134 4 := by decide +kernel

private theorem prefix138 : 4206264570 ≤ ∑ i∈Ico 70 138,runFastSpatial i :=
  @append_fast_cost 70 134 4 3923740552 282524018 (by decide) prefix134 fast134

private theorem fast138 : 338637007 ≤ fastSpatialGroup 138 4 := by decide +kernel

private theorem prefix142 : 4544901577 ≤ ∑ i∈Ico 70 142,runFastSpatial i :=
  @append_fast_cost 70 138 4 4206264570 338637007 (by decide) prefix138 fast138

private theorem fast142 : 341694902 ≤ fastSpatialGroup 142 4 := by decide +kernel

private theorem prefix146 : 4886596479 ≤ ∑ i∈Ico 70 146,runFastSpatial i :=
  @append_fast_cost 70 142 4 4544901577 341694902 (by decide) prefix142 fast142

private theorem fast146 : 370397770 ≤ fastSpatialGroup 146 4 := by decide +kernel

private theorem prefix150 : 5256994249 ≤ ∑ i∈Ico 70 150,runFastSpatial i :=
  @append_fast_cost 70 146 4 4886596479 370397770 (by decide) prefix146 fast146

private theorem fast150 : 370700450 ≤ fastSpatialGroup 150 4 := by decide +kernel

private theorem prefix154 : 5627694699 ≤ ∑ i∈Ico 70 154,runFastSpatial i :=
  @append_fast_cost 70 150 4 5256994249 370700450 (by decide) prefix150 fast150

private theorem fast154 : 362488541 ≤ fastSpatialGroup 154 4 := by decide +kernel

private theorem prefix158 : 5990183240 ≤ ∑ i∈Ico 70 158,runFastSpatial i :=
  @append_fast_cost 70 154 4 5627694699 362488541 (by decide) prefix154 fast154

private theorem fast158 : 398870185 ≤ fastSpatialGroup 158 4 := by decide +kernel

private theorem prefix162 : 6389053425 ≤ ∑ i∈Ico 70 162,runFastSpatial i :=
  @append_fast_cost 70 158 4 5990183240 398870185 (by decide) prefix158 fast158

private theorem fast162 : 347333383 ≤ fastSpatialGroup 162 4 := by decide +kernel

private theorem prefix166 : 6736386808 ≤ ∑ i∈Ico 70 166,runFastSpatial i :=
  @append_fast_cost 70 162 4 6389053425 347333383 (by decide) prefix162 fast162

private theorem fast166 : 374808967 ≤ fastSpatialGroup 166 4 := by decide +kernel

private theorem prefix170 : 7111195775 ≤ ∑ i∈Ico 70 170,runFastSpatial i :=
  @append_fast_cost 70 166 4 6736386808 374808967 (by decide) prefix166 fast166

private theorem fast170 : 342551279 ≤ fastSpatialGroup 170 4 := by decide +kernel

private theorem prefix174 : 7453747054 ≤ ∑ i∈Ico 70 174,runFastSpatial i :=
  @append_fast_cost 70 170 4 7111195775 342551279 (by decide) prefix170 fast170

private theorem fast174 : 295168796 ≤ fastSpatialGroup 174 4 := by decide +kernel

private theorem prefix178 : 7748915850 ≤ ∑ i∈Ico 70 178,runFastSpatial i :=
  @append_fast_cost 70 174 4 7453747054 295168796 (by decide) prefix174 fast174

private theorem fast178 : 344253495 ≤ fastSpatialGroup 178 4 := by decide +kernel

private theorem prefix182 : 8093169345 ≤ ∑ i∈Ico 70 182,runFastSpatial i :=
  @append_fast_cost 70 178 4 7748915850 344253495 (by decide) prefix178 fast178

private theorem fast182 : 266265564 ≤ fastSpatialGroup 182 4 := by decide +kernel

private theorem prefix186 : 8359434909 ≤ ∑ i∈Ico 70 186,runFastSpatial i :=
  @append_fast_cost 70 182 4 8093169345 266265564 (by decide) prefix182 fast182

private theorem fast186 : 302444940 ≤ fastSpatialGroup 186 4 := by decide +kernel

private theorem prefix190 : 8661879849 ≤ ∑ i∈Ico 70 190,runFastSpatial i :=
  @append_fast_cost 70 186 4 8359434909 302444940 (by decide) prefix186 fast186

private theorem fast190 : 230097827 ≤ fastSpatialGroup 190 4 := by decide +kernel

private theorem prefix194 : 8891977676 ≤ ∑ i∈Ico 70 194,runFastSpatial i :=
  @append_fast_cost 70 190 4 8661879849 230097827 (by decide) prefix190 fast190

private theorem fast194 : 328180587 ≤ fastSpatialGroup 194 4 := by decide +kernel

private theorem prefix198 : 9220158263 ≤ ∑ i∈Ico 70 198,runFastSpatial i :=
  @append_fast_cost 70 194 4 8891977676 328180587 (by decide) prefix194 fast194

private theorem fast198 : 250496592 ≤ fastSpatialGroup 198 4 := by decide +kernel

private theorem prefix202 : 9470654855 ≤ ∑ i∈Ico 70 202,runFastSpatial i :=
  @append_fast_cost 70 198 4 9220158263 250496592 (by decide) prefix198 fast198

private theorem fast202 : 276274322 ≤ fastSpatialGroup 202 4 := by decide +kernel

private theorem prefix206 : 9746929177 ≤ ∑ i∈Ico 70 206,runFastSpatial i :=
  @append_fast_cost 70 202 4 9470654855 276274322 (by decide) prefix202 fast202

private theorem fast206 : 282383193 ≤ fastSpatialGroup 206 4 := by decide +kernel

private theorem prefix210 : 10029312370 ≤ ∑ i∈Ico 70 210,runFastSpatial i :=
  @append_fast_cost 70 206 4 9746929177 282383193 (by decide) prefix206 fast206

private theorem fast210 : 280097342 ≤ fastSpatialGroup 210 4 := by decide +kernel

private theorem prefix214 : 10309409712 ≤ ∑ i∈Ico 70 214,runFastSpatial i :=
  @append_fast_cost 70 210 4 10029312370 280097342 (by decide) prefix210 fast210

private theorem fast214 : 247086821 ≤ fastSpatialGroup 214 4 := by decide +kernel

private theorem prefix218 : 10556496533 ≤ ∑ i∈Ico 70 218,runFastSpatial i :=
  @append_fast_cost 70 214 4 10309409712 247086821 (by decide) prefix214 fast214

private theorem fast218 : 275224525 ≤ fastSpatialGroup 218 4 := by decide +kernel

private theorem prefix222 : 10831721058 ≤ ∑ i∈Ico 70 222,runFastSpatial i :=
  @append_fast_cost 70 218 4 10556496533 275224525 (by decide) prefix218 fast218

private theorem fast222 : 283116289 ≤ fastSpatialGroup 222 4 := by decide +kernel

private theorem prefix226 : 11114837347 ≤ ∑ i∈Ico 70 226,runFastSpatial i :=
  @append_fast_cost 70 222 4 10831721058 283116289 (by decide) prefix222 fast222

private theorem fast226 : 235304983 ≤ fastSpatialGroup 226 4 := by decide +kernel

private theorem prefix230 : 11350142330 ≤ ∑ i∈Ico 70 230,runFastSpatial i :=
  @append_fast_cost 70 226 4 11114837347 235304983 (by decide) prefix226 fast226

private theorem fast230 : 249096520 ≤ fastSpatialGroup 230 4 := by decide +kernel

private theorem prefix234 : 11599238850 ≤ ∑ i∈Ico 70 234,runFastSpatial i :=
  @append_fast_cost 70 230 4 11350142330 249096520 (by decide) prefix230 fast230

private theorem fast234 : 221038074 ≤ fastSpatialGroup 234 4 := by decide +kernel

private theorem prefix238 : 11820276924 ≤ ∑ i∈Ico 70 238,runFastSpatial i :=
  @append_fast_cost 70 234 4 11599238850 221038074 (by decide) prefix234 fast234

private theorem fast238 : 224131802 ≤ fastSpatialGroup 238 4 := by decide +kernel

private theorem prefix242 : 12044408726 ≤ ∑ i∈Ico 70 242,runFastSpatial i :=
  @append_fast_cost 70 238 4 11820276924 224131802 (by decide) prefix238 fast238

private theorem fast242 : 178476723 ≤ fastSpatialGroup 242 4 := by decide +kernel

private theorem prefix246 : 12222885449 ≤ ∑ i∈Ico 70 246,runFastSpatial i :=
  @append_fast_cost 70 242 4 12044408726 178476723 (by decide) prefix242 fast242

private theorem fast246 : 74036732 ≤ fastSpatialGroup 246 4 := by decide +kernel

private theorem prefix250 : 12296922181 ≤ ∑ i∈Ico 70 250,runFastSpatial i :=
  @append_fast_cost 70 246 4 12222885449 74036732 (by decide) prefix246 fast246

private theorem fast250 : 43689567 ≤ fastSpatialGroup 250 4 := by decide +kernel

private theorem prefix254 : 12340611748 ≤ ∑ i∈Ico 70 254,runFastSpatial i :=
  @append_fast_cost 70 250 4 12296922181 43689567 (by decide) prefix250 fast250

private theorem fast254 : 235208748 ≤ fastSpatialGroup 254 4 := by decide +kernel

private theorem prefix258 : 12575820496 ≤ ∑ i∈Ico 70 258,runFastSpatial i :=
  @append_fast_cost 70 254 4 12340611748 235208748 (by decide) prefix254 fast254

private theorem fast258 : 779534429 ≤ fastSpatialGroup 258 4 := by decide +kernel

private theorem prefix262 : 13355354925 ≤ ∑ i∈Ico 70 262,runFastSpatial i :=
  @append_fast_cost 70 258 4 12575820496 779534429 (by decide) prefix258 fast258

private theorem fast262 : 1059226110 ≤ fastSpatialGroup 262 4 := by decide +kernel

private theorem prefix266 : 14414581035 ≤ ∑ i∈Ico 70 266,runFastSpatial i :=
  @append_fast_cost 70 262 4 13355354925 1059226110 (by decide) prefix262 fast262

private theorem fast266 : 1052669025 ≤ fastSpatialGroup 266 4 := by decide +kernel

private theorem prefix270 : 15467250060 ≤ ∑ i∈Ico 70 270,runFastSpatial i :=
  @append_fast_cost 70 266 4 14414581035 1052669025 (by decide) prefix266 fast266

private theorem fast270 : 1153864805 ≤ fastSpatialGroup 270 4 := by decide +kernel

private theorem prefix274 : 16621114865 ≤ ∑ i∈Ico 70 274,runFastSpatial i :=
  @append_fast_cost 70 270 4 15467250060 1153864805 (by decide) prefix270 fast270

private theorem fast274 : 1456031057 ≤ fastSpatialGroup 274 4 := by decide +kernel

private theorem prefix278 : 18077145922 ≤ ∑ i∈Ico 70 278,runFastSpatial i :=
  @append_fast_cost 70 274 4 16621114865 1456031057 (by decide) prefix274 fast274

private theorem fast278 : 1451662487 ≤ fastSpatialGroup 278 4 := by decide +kernel

private theorem prefix282 : 19528808409 ≤ ∑ i∈Ico 70 282,runFastSpatial i :=
  @append_fast_cost 70 278 4 18077145922 1451662487 (by decide) prefix278 fast278

private theorem fast282 : 1755688530 ≤ fastSpatialGroup 282 4 := by decide +kernel

private theorem prefix286 : 21284496939 ≤ ∑ i∈Ico 70 286,runFastSpatial i :=
  @append_fast_cost 70 282 4 19528808409 1755688530 (by decide) prefix282 fast282

private theorem fast286 : 2041661798 ≤ fastSpatialGroup 286 4 := by decide +kernel

private theorem prefix290 : 23326158737 ≤ ∑ i∈Ico 70 290,runFastSpatial i :=
  @append_fast_cost 70 286 4 21284496939 2041661798 (by decide) prefix286 fast286

private theorem fast290 : 2275942383 ≤ fastSpatialGroup 290 4 := by decide +kernel

private theorem prefix294 : 25602101120 ≤ ∑ i∈Ico 70 294,runFastSpatial i :=
  @append_fast_cost 70 290 4 23326158737 2275942383 (by decide) prefix290 fast290

private theorem fast294 : 1380510843 ≤ fastSpatialGroup 294 2 := by decide +kernel

private theorem prefix296 : 26982611963 ≤ ∑ i∈Ico 70 296,runFastSpatial i :=
  @append_fast_cost 70 294 2 25602101120 1380510843 (by decide) prefix294 fast294

theorem runFastSpatial_total : 26980000000 ≤ ∑ i∈Ico 70 296,runFastSpatial i :=
  (by decide : 26980000000 ≤ 26982611963).trans prefix296

#print axioms runFastSpatial_total

end OppermannP2.D9Terminal.H649
