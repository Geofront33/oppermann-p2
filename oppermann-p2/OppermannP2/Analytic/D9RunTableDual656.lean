import OppermannP2.Analytic.D9RunDualReceipts
import OppermannP2.Analytic.D9RunTableFast656

namespace OppermannP2.D9Terminal.H656

open Finset BrunBudget D9CoarseProfile

set_option maxRecDepth 50000
set_option maxHeartbeats 0
set_option Elab.async false

def runFastSpatial (i : ℕ) : ℕ :=
  RunReceipt.fastSpatialWord Registry656.packedPrice anchor i (runReceipts i)

private def fastSpatialGroup (start count : ℕ) : ℕ :=
  ((List.range' start count).map runFastSpatial).sum

private theorem append_fast_cost {start mid count x y : ℕ} (left : start ≤ mid)
    (lower : x ≤ ∑ i∈Ico start mid,runFastSpatial i) (added : y ≤ fastSpatialGroup mid count) :
    x+y ≤ ∑ i∈Ico start (mid+count),runFastSpatial i := by
  rw [←sum_Ico_consecutive runFastSpatial left (Nat.le_add_right _ _)]
  apply Nat.add_le_add lower
  rw [←List.toFinset_range'_1,List.sum_toFinset _ List.nodup_range',←fastSpatialGroup]
  exact added


private theorem fast70 : 274132213 ≤ fastSpatialGroup 70 4 := by decide +kernel

private theorem prefix74 : 274132213 ≤ ∑ i∈Ico 70 74,runFastSpatial i :=
  @append_fast_cost 70 70 4 0 274132213 (by decide) (by simp only [Ico_self,sum_empty,le_refl]) fast70

private theorem fast74 : 316068984 ≤ fastSpatialGroup 74 4 := by decide +kernel

private theorem prefix78 : 590201197 ≤ ∑ i∈Ico 70 78,runFastSpatial i :=
  @append_fast_cost 70 74 4 274132213 316068984 (by decide) prefix74 fast74

private theorem fast78 : 311924761 ≤ fastSpatialGroup 78 4 := by decide +kernel

private theorem prefix82 : 902125958 ≤ ∑ i∈Ico 70 82,runFastSpatial i :=
  @append_fast_cost 70 78 4 590201197 311924761 (by decide) prefix78 fast78

private theorem fast82 : 308116594 ≤ fastSpatialGroup 82 4 := by decide +kernel

private theorem prefix86 : 1210242552 ≤ ∑ i∈Ico 70 86,runFastSpatial i :=
  @append_fast_cost 70 82 4 902125958 308116594 (by decide) prefix82 fast82

private theorem fast86 : 304600361 ≤ fastSpatialGroup 86 4 := by decide +kernel

private theorem prefix90 : 1514842913 ≤ ∑ i∈Ico 70 90,runFastSpatial i :=
  @append_fast_cost 70 86 4 1210242552 304600361 (by decide) prefix86 fast86

private theorem fast90 : 301583433 ≤ fastSpatialGroup 90 4 := by decide +kernel

private theorem prefix94 : 1816426346 ≤ ∑ i∈Ico 70 94,runFastSpatial i :=
  @append_fast_cost 70 90 4 1514842913 301583433 (by decide) prefix90 fast90

private theorem fast94 : 303247628 ≤ fastSpatialGroup 94 4 := by decide +kernel

private theorem prefix98 : 2119673974 ≤ ∑ i∈Ico 70 98,runFastSpatial i :=
  @append_fast_cost 70 94 4 1816426346 303247628 (by decide) prefix94 fast94

private theorem fast98 : 225896828 ≤ fastSpatialGroup 98 4 := by decide +kernel

private theorem prefix102 : 2345570802 ≤ ∑ i∈Ico 70 102,runFastSpatial i :=
  @append_fast_cost 70 98 4 2119673974 225896828 (by decide) prefix98 fast98

private theorem fast102 : 153634035 ≤ fastSpatialGroup 102 4 := by decide +kernel

private theorem prefix106 : 2499204837 ≤ ∑ i∈Ico 70 106,runFastSpatial i :=
  @append_fast_cost 70 102 4 2345570802 153634035 (by decide) prefix102 fast102

private theorem fast106 : 163304649 ≤ fastSpatialGroup 106 4 := by decide +kernel

private theorem prefix110 : 2662509486 ≤ ∑ i∈Ico 70 110,runFastSpatial i :=
  @append_fast_cost 70 106 4 2499204837 163304649 (by decide) prefix106 fast106

private theorem fast110 : 196355056 ≤ fastSpatialGroup 110 4 := by decide +kernel

private theorem prefix114 : 2858864542 ≤ ∑ i∈Ico 70 114,runFastSpatial i :=
  @append_fast_cost 70 110 4 2662509486 196355056 (by decide) prefix110 fast110

private theorem fast114 : 220252387 ≤ fastSpatialGroup 114 4 := by decide +kernel

private theorem prefix118 : 3079116929 ≤ ∑ i∈Ico 70 118,runFastSpatial i :=
  @append_fast_cost 70 114 4 2858864542 220252387 (by decide) prefix114 fast114

private theorem fast118 : 255136984 ≤ fastSpatialGroup 118 4 := by decide +kernel

private theorem prefix122 : 3334253913 ≤ ∑ i∈Ico 70 122,runFastSpatial i :=
  @append_fast_cost 70 118 4 3079116929 255136984 (by decide) prefix118 fast118

private theorem fast122 : 253456883 ≤ fastSpatialGroup 122 4 := by decide +kernel

private theorem prefix126 : 3587710796 ≤ ∑ i∈Ico 70 126,runFastSpatial i :=
  @append_fast_cost 70 122 4 3334253913 253456883 (by decide) prefix122 fast122

private theorem fast126 : 291983225 ≤ fastSpatialGroup 126 4 := by decide +kernel

private theorem prefix130 : 3879694021 ≤ ∑ i∈Ico 70 130,runFastSpatial i :=
  @append_fast_cost 70 126 4 3587710796 291983225 (by decide) prefix126 fast126

private theorem fast130 : 311113636 ≤ fastSpatialGroup 130 4 := by decide +kernel

private theorem prefix134 : 4190807657 ≤ ∑ i∈Ico 70 134,runFastSpatial i :=
  @append_fast_cost 70 130 4 3879694021 311113636 (by decide) prefix130 fast130

private theorem fast134 : 343048752 ≤ fastSpatialGroup 134 4 := by decide +kernel

private theorem prefix138 : 4533856409 ≤ ∑ i∈Ico 70 138,runFastSpatial i :=
  @append_fast_cost 70 134 4 4190807657 343048752 (by decide) prefix134 fast134

private theorem fast138 : 351256357 ≤ fastSpatialGroup 138 4 := by decide +kernel

private theorem prefix142 : 4885112766 ≤ ∑ i∈Ico 70 142,runFastSpatial i :=
  @append_fast_cost 70 138 4 4533856409 351256357 (by decide) prefix138 fast138

private theorem fast142 : 413221839 ≤ fastSpatialGroup 142 4 := by decide +kernel

private theorem prefix146 : 5298334605 ≤ ∑ i∈Ico 70 146,runFastSpatial i :=
  @append_fast_cost 70 142 4 4885112766 413221839 (by decide) prefix142 fast142

private theorem fast146 : 400586119 ≤ fastSpatialGroup 146 4 := by decide +kernel

private theorem prefix150 : 5698920724 ≤ ∑ i∈Ico 70 150,runFastSpatial i :=
  @append_fast_cost 70 146 4 5298334605 400586119 (by decide) prefix146 fast146

private theorem fast150 : 395572103 ≤ fastSpatialGroup 150 4 := by decide +kernel

private theorem prefix154 : 6094492827 ≤ ∑ i∈Ico 70 154,runFastSpatial i :=
  @append_fast_cost 70 150 4 5698920724 395572103 (by decide) prefix150 fast150

private theorem fast154 : 393789304 ≤ fastSpatialGroup 154 4 := by decide +kernel

private theorem prefix158 : 6488282131 ≤ ∑ i∈Ico 70 158,runFastSpatial i :=
  @append_fast_cost 70 154 4 6094492827 393789304 (by decide) prefix154 fast154

private theorem fast158 : 379723744 ≤ fastSpatialGroup 158 4 := by decide +kernel

private theorem prefix162 : 6868005875 ≤ ∑ i∈Ico 70 162,runFastSpatial i :=
  @append_fast_cost 70 158 4 6488282131 379723744 (by decide) prefix158 fast158

private theorem fast162 : 380008074 ≤ fastSpatialGroup 162 4 := by decide +kernel

private theorem prefix166 : 7248013949 ≤ ∑ i∈Ico 70 166,runFastSpatial i :=
  @append_fast_cost 70 162 4 6868005875 380008074 (by decide) prefix162 fast162

private theorem fast166 : 389537492 ≤ fastSpatialGroup 166 4 := by decide +kernel

private theorem prefix170 : 7637551441 ≤ ∑ i∈Ico 70 170,runFastSpatial i :=
  @append_fast_cost 70 166 4 7248013949 389537492 (by decide) prefix166 fast166

private theorem fast170 : 426894438 ≤ fastSpatialGroup 170 4 := by decide +kernel

private theorem prefix174 : 8064445879 ≤ ∑ i∈Ico 70 174,runFastSpatial i :=
  @append_fast_cost 70 170 4 7637551441 426894438 (by decide) prefix170 fast170

private theorem fast174 : 396992033 ≤ fastSpatialGroup 174 4 := by decide +kernel

private theorem prefix178 : 8461437912 ≤ ∑ i∈Ico 70 178,runFastSpatial i :=
  @append_fast_cost 70 174 4 8064445879 396992033 (by decide) prefix174 fast174

private theorem fast178 : 424219710 ≤ fastSpatialGroup 178 4 := by decide +kernel

private theorem prefix182 : 8885657622 ≤ ∑ i∈Ico 70 182,runFastSpatial i :=
  @append_fast_cost 70 178 4 8461437912 424219710 (by decide) prefix178 fast178

private theorem fast182 : 345287915 ≤ fastSpatialGroup 182 4 := by decide +kernel

private theorem prefix186 : 9230945537 ≤ ∑ i∈Ico 70 186,runFastSpatial i :=
  @append_fast_cost 70 182 4 8885657622 345287915 (by decide) prefix182 fast182

private theorem fast186 : 397478596 ≤ fastSpatialGroup 186 4 := by decide +kernel

private theorem prefix190 : 9628424133 ≤ ∑ i∈Ico 70 190,runFastSpatial i :=
  @append_fast_cost 70 186 4 9230945537 397478596 (by decide) prefix186 fast186

private theorem fast190 : 341119084 ≤ fastSpatialGroup 190 4 := by decide +kernel

private theorem prefix194 : 9969543217 ≤ ∑ i∈Ico 70 194,runFastSpatial i :=
  @append_fast_cost 70 190 4 9628424133 341119084 (by decide) prefix190 fast190

private theorem fast194 : 407461692 ≤ fastSpatialGroup 194 4 := by decide +kernel

private theorem prefix198 : 10377004909 ≤ ∑ i∈Ico 70 198,runFastSpatial i :=
  @append_fast_cost 70 194 4 9969543217 407461692 (by decide) prefix194 fast194

private theorem fast198 : 327090410 ≤ fastSpatialGroup 198 4 := by decide +kernel

private theorem prefix202 : 10704095319 ≤ ∑ i∈Ico 70 202,runFastSpatial i :=
  @append_fast_cost 70 198 4 10377004909 327090410 (by decide) prefix198 fast198

private theorem fast202 : 363809867 ≤ fastSpatialGroup 202 4 := by decide +kernel

private theorem prefix206 : 11067905186 ≤ ∑ i∈Ico 70 206,runFastSpatial i :=
  @append_fast_cost 70 202 4 10704095319 363809867 (by decide) prefix202 fast202

private theorem fast206 : 283757928 ≤ fastSpatialGroup 206 4 := by decide +kernel

private theorem prefix210 : 11351663114 ≤ ∑ i∈Ico 70 210,runFastSpatial i :=
  @append_fast_cost 70 206 4 11067905186 283757928 (by decide) prefix206 fast206

private theorem fast210 : 372188766 ≤ fastSpatialGroup 210 4 := by decide +kernel

private theorem prefix214 : 11723851880 ≤ ∑ i∈Ico 70 214,runFastSpatial i :=
  @append_fast_cost 70 210 4 11351663114 372188766 (by decide) prefix210 fast210

private theorem fast214 : 367606853 ≤ fastSpatialGroup 214 4 := by decide +kernel

private theorem prefix218 : 12091458733 ≤ ∑ i∈Ico 70 218,runFastSpatial i :=
  @append_fast_cost 70 214 4 11723851880 367606853 (by decide) prefix214 fast214

private theorem fast218 : 354075605 ≤ fastSpatialGroup 218 4 := by decide +kernel

private theorem prefix222 : 12445534338 ≤ ∑ i∈Ico 70 222,runFastSpatial i :=
  @append_fast_cost 70 218 4 12091458733 354075605 (by decide) prefix218 fast218

private theorem fast222 : 360985992 ≤ fastSpatialGroup 222 4 := by decide +kernel

private theorem prefix226 : 12806520330 ≤ ∑ i∈Ico 70 226,runFastSpatial i :=
  @append_fast_cost 70 222 4 12445534338 360985992 (by decide) prefix222 fast222

private theorem fast226 : 312433889 ≤ fastSpatialGroup 226 4 := by decide +kernel

private theorem prefix230 : 13118954219 ≤ ∑ i∈Ico 70 230,runFastSpatial i :=
  @append_fast_cost 70 226 4 12806520330 312433889 (by decide) prefix226 fast226

private theorem fast230 : 322108296 ≤ fastSpatialGroup 230 4 := by decide +kernel

private theorem prefix234 : 13441062515 ≤ ∑ i∈Ico 70 234,runFastSpatial i :=
  @append_fast_cost 70 230 4 13118954219 322108296 (by decide) prefix230 fast230

private theorem fast234 : 301864334 ≤ fastSpatialGroup 234 4 := by decide +kernel

private theorem prefix238 : 13742926849 ≤ ∑ i∈Ico 70 238,runFastSpatial i :=
  @append_fast_cost 70 234 4 13441062515 301864334 (by decide) prefix234 fast234

private theorem fast238 : 381468327 ≤ fastSpatialGroup 238 4 := by decide +kernel

private theorem prefix242 : 14124395176 ≤ ∑ i∈Ico 70 242,runFastSpatial i :=
  @append_fast_cost 70 238 4 13742926849 381468327 (by decide) prefix238 fast238

private theorem fast242 : 245739406 ≤ fastSpatialGroup 242 4 := by decide +kernel

private theorem prefix246 : 14370134582 ≤ ∑ i∈Ico 70 246,runFastSpatial i :=
  @append_fast_cost 70 242 4 14124395176 245739406 (by decide) prefix242 fast242

private theorem fast246 : 204248877 ≤ fastSpatialGroup 246 4 := by decide +kernel

private theorem prefix250 : 14574383459 ≤ ∑ i∈Ico 70 250,runFastSpatial i :=
  @append_fast_cost 70 246 4 14370134582 204248877 (by decide) prefix246 fast246

private theorem fast250 : 114699740 ≤ fastSpatialGroup 250 4 := by decide +kernel

private theorem prefix254 : 14689083199 ≤ ∑ i∈Ico 70 254,runFastSpatial i :=
  @append_fast_cost 70 250 4 14574383459 114699740 (by decide) prefix250 fast250

private theorem fast254 : 72504999 ≤ fastSpatialGroup 254 4 := by decide +kernel

private theorem prefix258 : 14761588198 ≤ ∑ i∈Ico 70 258,runFastSpatial i :=
  @append_fast_cost 70 254 4 14689083199 72504999 (by decide) prefix254 fast254

private theorem fast258 : 355906391 ≤ fastSpatialGroup 258 4 := by decide +kernel

private theorem prefix262 : 15117494589 ≤ ∑ i∈Ico 70 262,runFastSpatial i :=
  @append_fast_cost 70 258 4 14761588198 355906391 (by decide) prefix258 fast258

private theorem fast262 : 984135579 ≤ fastSpatialGroup 262 4 := by decide +kernel

private theorem prefix266 : 16101630168 ≤ ∑ i∈Ico 70 266,runFastSpatial i :=
  @append_fast_cost 70 262 4 15117494589 984135579 (by decide) prefix262 fast262

private theorem fast266 : 1162725606 ≤ fastSpatialGroup 266 4 := by decide +kernel

private theorem prefix270 : 17264355774 ≤ ∑ i∈Ico 70 270,runFastSpatial i :=
  @append_fast_cost 70 266 4 16101630168 1162725606 (by decide) prefix266 fast266

private theorem fast270 : 1471891018 ≤ fastSpatialGroup 270 4 := by decide +kernel

private theorem prefix274 : 18736246792 ≤ ∑ i∈Ico 70 274,runFastSpatial i :=
  @append_fast_cost 70 270 4 17264355774 1471891018 (by decide) prefix270 fast270

private theorem fast274 : 1463278299 ≤ fastSpatialGroup 274 4 := by decide +kernel

private theorem prefix278 : 20199525091 ≤ ∑ i∈Ico 70 278,runFastSpatial i :=
  @append_fast_cost 70 274 4 18736246792 1463278299 (by decide) prefix274 fast274

private theorem fast278 : 1463975824 ≤ fastSpatialGroup 278 4 := by decide +kernel

private theorem prefix282 : 21663500915 ≤ ∑ i∈Ico 70 282,runFastSpatial i :=
  @append_fast_cost 70 278 4 20199525091 1463975824 (by decide) prefix278 fast278

private theorem fast282 : 1896916917 ≤ fastSpatialGroup 282 4 := by decide +kernel

private theorem prefix286 : 23560417832 ≤ ∑ i∈Ico 70 286,runFastSpatial i :=
  @append_fast_cost 70 282 4 21663500915 1896916917 (by decide) prefix282 fast282

private theorem fast286 : 2059802399 ≤ fastSpatialGroup 286 4 := by decide +kernel

private theorem prefix290 : 25620220231 ≤ ∑ i∈Ico 70 290,runFastSpatial i :=
  @append_fast_cost 70 286 4 23560417832 2059802399 (by decide) prefix286 fast286

private theorem fast290 : 2079925761 ≤ fastSpatialGroup 290 4 := by decide +kernel

private theorem prefix294 : 27700145992 ≤ ∑ i∈Ico 70 294,runFastSpatial i :=
  @append_fast_cost 70 290 4 25620220231 2079925761 (by decide) prefix290 fast290

private theorem fast294 : 2927600177 ≤ fastSpatialGroup 294 4 := by decide +kernel

private theorem prefix298 : 30627746169 ≤ ∑ i∈Ico 70 298,runFastSpatial i :=
  @append_fast_cost 70 294 4 27700145992 2927600177 (by decide) prefix294 fast294

private theorem fast298 : 1675289167 ≤ fastSpatialGroup 298 2 := by decide +kernel

private theorem prefix300 : 32303035336 ≤ ∑ i∈Ico 70 300,runFastSpatial i :=
  @append_fast_cost 70 298 2 30627746169 1675289167 (by decide) prefix298 fast298

theorem runFastSpatial_total : 32300000000 ≤ ∑ i∈Ico 70 300,runFastSpatial i :=
  (by decide : 32300000000 ≤ 32303035336).trans prefix300

#print axioms runFastSpatial_total

end OppermannP2.D9Terminal.H656
