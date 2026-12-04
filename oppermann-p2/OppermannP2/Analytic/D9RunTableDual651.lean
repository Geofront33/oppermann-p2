import OppermannP2.Analytic.D9RunDualReceipts
import OppermannP2.Analytic.D9RunTableFast651

namespace OppermannP2.D9Terminal.H651

open Finset BrunBudget D9CoarseProfile

set_option maxRecDepth 50000
set_option maxHeartbeats 0
set_option Elab.async false

def runFastSpatial (i : ℕ) : ℕ :=
  RunReceipt.fastSpatialWord Registry651.packedPrice anchor i (runReceipts i)

private def fastSpatialGroup (start count : ℕ) : ℕ :=
  ((List.range' start count).map runFastSpatial).sum

private theorem append_fast_cost {start mid count x y : ℕ} (left : start ≤ mid)
    (lower : x ≤ ∑ i∈Ico start mid,runFastSpatial i) (added : y ≤ fastSpatialGroup mid count) :
    x+y ≤ ∑ i∈Ico start (mid+count),runFastSpatial i := by
  rw [←sum_Ico_consecutive runFastSpatial left (Nat.le_add_right _ _)]
  apply Nat.add_le_add lower
  rw [←List.toFinset_range'_1,List.sum_toFinset _ List.nodup_range',←fastSpatialGroup]
  exact added


private theorem fast70 : 201827578 ≤ fastSpatialGroup 70 4 := by decide +kernel

private theorem prefix74 : 201827578 ≤ ∑ i∈Ico 70 74,runFastSpatial i :=
  @append_fast_cost 70 70 4 0 201827578 (by decide) (by simp only [Ico_self,sum_empty,le_refl]) fast70

private theorem fast74 : 232632111 ≤ fastSpatialGroup 74 4 := by decide +kernel

private theorem prefix78 : 434459689 ≤ ∑ i∈Ico 70 78,runFastSpatial i :=
  @append_fast_cost 70 74 4 201827578 232632111 (by decide) prefix74 fast74

private theorem fast78 : 229498687 ≤ fastSpatialGroup 78 4 := by decide +kernel

private theorem prefix82 : 663958376 ≤ ∑ i∈Ico 70 82,runFastSpatial i :=
  @append_fast_cost 70 78 4 434459689 229498687 (by decide) prefix78 fast78

private theorem fast82 : 272200208 ≤ fastSpatialGroup 82 4 := by decide +kernel

private theorem prefix86 : 936158584 ≤ ∑ i∈Ico 70 86,runFastSpatial i :=
  @append_fast_cost 70 82 4 663958376 272200208 (by decide) prefix82 fast82

private theorem fast86 : 314337877 ≤ fastSpatialGroup 86 4 := by decide +kernel

private theorem prefix90 : 1250496461 ≤ ∑ i∈Ico 70 90,runFastSpatial i :=
  @append_fast_cost 70 86 4 936158584 314337877 (by decide) prefix86 fast86

private theorem fast90 : 222212825 ≤ fastSpatialGroup 90 4 := by decide +kernel

private theorem prefix94 : 1472709286 ≤ ∑ i∈Ico 70 94,runFastSpatial i :=
  @append_fast_cost 70 90 4 1250496461 222212825 (by decide) prefix90 fast90

private theorem fast94 : 229362251 ≤ fastSpatialGroup 94 4 := by decide +kernel

private theorem prefix98 : 1702071537 ≤ ∑ i∈Ico 70 98,runFastSpatial i :=
  @append_fast_cost 70 94 4 1472709286 229362251 (by decide) prefix94 fast94

private theorem fast98 : 133287902 ≤ fastSpatialGroup 98 4 := by decide +kernel

private theorem prefix102 : 1835359439 ≤ ∑ i∈Ico 70 102,runFastSpatial i :=
  @append_fast_cost 70 98 4 1702071537 133287902 (by decide) prefix98 fast98

private theorem fast102 : 151918341 ≤ fastSpatialGroup 102 4 := by decide +kernel

private theorem prefix106 : 1987277780 ≤ ∑ i∈Ico 70 106,runFastSpatial i :=
  @append_fast_cost 70 102 4 1835359439 151918341 (by decide) prefix102 fast102

private theorem fast106 : 147204760 ≤ fastSpatialGroup 106 4 := by decide +kernel

private theorem prefix110 : 2134482540 ≤ ∑ i∈Ico 70 110,runFastSpatial i :=
  @append_fast_cost 70 106 4 1987277780 147204760 (by decide) prefix106 fast106

private theorem fast110 : 170168119 ≤ fastSpatialGroup 110 4 := by decide +kernel

private theorem prefix114 : 2304650659 ≤ ∑ i∈Ico 70 114,runFastSpatial i :=
  @append_fast_cost 70 110 4 2134482540 170168119 (by decide) prefix110 fast110

private theorem fast114 : 173626991 ≤ fastSpatialGroup 114 4 := by decide +kernel

private theorem prefix118 : 2478277650 ≤ ∑ i∈Ico 70 118,runFastSpatial i :=
  @append_fast_cost 70 114 4 2304650659 173626991 (by decide) prefix114 fast114

private theorem fast118 : 197868761 ≤ fastSpatialGroup 118 4 := by decide +kernel

private theorem prefix122 : 2676146411 ≤ ∑ i∈Ico 70 122,runFastSpatial i :=
  @append_fast_cost 70 118 4 2478277650 197868761 (by decide) prefix118 fast118

private theorem fast122 : 203430694 ≤ fastSpatialGroup 122 4 := by decide +kernel

private theorem prefix126 : 2879577105 ≤ ∑ i∈Ico 70 126,runFastSpatial i :=
  @append_fast_cost 70 122 4 2676146411 203430694 (by decide) prefix122 fast122

private theorem fast126 : 230320861 ≤ fastSpatialGroup 126 4 := by decide +kernel

private theorem prefix130 : 3109897966 ≤ ∑ i∈Ico 70 130,runFastSpatial i :=
  @append_fast_cost 70 126 4 2879577105 230320861 (by decide) prefix126 fast126

private theorem fast130 : 238439911 ≤ fastSpatialGroup 130 4 := by decide +kernel

private theorem prefix134 : 3348337877 ≤ ∑ i∈Ico 70 134,runFastSpatial i :=
  @append_fast_cost 70 130 4 3109897966 238439911 (by decide) prefix130 fast130

private theorem fast134 : 283527946 ≤ fastSpatialGroup 134 4 := by decide +kernel

private theorem prefix138 : 3631865823 ≤ ∑ i∈Ico 70 138,runFastSpatial i :=
  @append_fast_cost 70 134 4 3348337877 283527946 (by decide) prefix134 fast134

private theorem fast138 : 286873042 ≤ fastSpatialGroup 138 4 := by decide +kernel

private theorem prefix142 : 3918738865 ≤ ∑ i∈Ico 70 142,runFastSpatial i :=
  @append_fast_cost 70 138 4 3631865823 286873042 (by decide) prefix138 fast138

private theorem fast142 : 334586767 ≤ fastSpatialGroup 142 4 := by decide +kernel

private theorem prefix146 : 4253325632 ≤ ∑ i∈Ico 70 146,runFastSpatial i :=
  @append_fast_cost 70 142 4 3918738865 334586767 (by decide) prefix142 fast142

private theorem fast146 : 371270832 ≤ fastSpatialGroup 146 4 := by decide +kernel

private theorem prefix150 : 4624596464 ≤ ∑ i∈Ico 70 150,runFastSpatial i :=
  @append_fast_cost 70 146 4 4253325632 371270832 (by decide) prefix146 fast146

private theorem fast150 : 374905015 ≤ fastSpatialGroup 150 4 := by decide +kernel

private theorem prefix154 : 4999501479 ≤ ∑ i∈Ico 70 154,runFastSpatial i :=
  @append_fast_cost 70 150 4 4624596464 374905015 (by decide) prefix150 fast150

private theorem fast154 : 355489510 ≤ fastSpatialGroup 154 4 := by decide +kernel

private theorem prefix158 : 5354990989 ≤ ∑ i∈Ico 70 158,runFastSpatial i :=
  @append_fast_cost 70 154 4 4999501479 355489510 (by decide) prefix154 fast154

private theorem fast158 : 355848746 ≤ fastSpatialGroup 158 4 := by decide +kernel

private theorem prefix162 : 5710839735 ≤ ∑ i∈Ico 70 162,runFastSpatial i :=
  @append_fast_cost 70 158 4 5354990989 355848746 (by decide) prefix158 fast158

private theorem fast162 : 351534014 ≤ fastSpatialGroup 162 4 := by decide +kernel

private theorem prefix166 : 6062373749 ≤ ∑ i∈Ico 70 166,runFastSpatial i :=
  @append_fast_cost 70 162 4 5710839735 351534014 (by decide) prefix162 fast162

private theorem fast166 : 333405238 ≤ fastSpatialGroup 166 4 := by decide +kernel

private theorem prefix170 : 6395778987 ≤ ∑ i∈Ico 70 170,runFastSpatial i :=
  @append_fast_cost 70 166 4 6062373749 333405238 (by decide) prefix166 fast166

private theorem fast170 : 308206080 ≤ fastSpatialGroup 170 4 := by decide +kernel

private theorem prefix174 : 6703985067 ≤ ∑ i∈Ico 70 174,runFastSpatial i :=
  @append_fast_cost 70 170 4 6395778987 308206080 (by decide) prefix170 fast170

private theorem fast174 : 298283014 ≤ fastSpatialGroup 174 4 := by decide +kernel

private theorem prefix178 : 7002268081 ≤ ∑ i∈Ico 70 178,runFastSpatial i :=
  @append_fast_cost 70 174 4 6703985067 298283014 (by decide) prefix174 fast174

private theorem fast178 : 287237280 ≤ fastSpatialGroup 178 4 := by decide +kernel

private theorem prefix182 : 7289505361 ≤ ∑ i∈Ico 70 182,runFastSpatial i :=
  @append_fast_cost 70 178 4 7002268081 287237280 (by decide) prefix178 fast178

private theorem fast182 : 265683124 ≤ fastSpatialGroup 182 4 := by decide +kernel

private theorem prefix186 : 7555188485 ≤ ∑ i∈Ico 70 186,runFastSpatial i :=
  @append_fast_cost 70 182 4 7289505361 265683124 (by decide) prefix182 fast182

private theorem fast186 : 302562129 ≤ fastSpatialGroup 186 4 := by decide +kernel

private theorem prefix190 : 7857750614 ≤ ∑ i∈Ico 70 190,runFastSpatial i :=
  @append_fast_cost 70 186 4 7555188485 302562129 (by decide) prefix186 fast186

private theorem fast190 : 229529538 ≤ fastSpatialGroup 190 4 := by decide +kernel

private theorem prefix194 : 8087280152 ≤ ∑ i∈Ico 70 194,runFastSpatial i :=
  @append_fast_cost 70 190 4 7857750614 229529538 (by decide) prefix190 fast190

private theorem fast194 : 327408730 ≤ fastSpatialGroup 194 4 := by decide +kernel

private theorem prefix198 : 8414688882 ≤ ∑ i∈Ico 70 198,runFastSpatial i :=
  @append_fast_cost 70 194 4 8087280152 327408730 (by decide) prefix194 fast194

private theorem fast198 : 250032308 ≤ fastSpatialGroup 198 4 := by decide +kernel

private theorem prefix202 : 8664721190 ≤ ∑ i∈Ico 70 202,runFastSpatial i :=
  @append_fast_cost 70 198 4 8414688882 250032308 (by decide) prefix198 fast198

private theorem fast202 : 276583752 ≤ fastSpatialGroup 202 4 := by decide +kernel

private theorem prefix206 : 8941304942 ≤ ∑ i∈Ico 70 206,runFastSpatial i :=
  @append_fast_cost 70 202 4 8664721190 276583752 (by decide) prefix202 fast202

private theorem fast206 : 237601461 ≤ fastSpatialGroup 206 4 := by decide +kernel

private theorem prefix210 : 9178906403 ≤ ∑ i∈Ico 70 210,runFastSpatial i :=
  @append_fast_cost 70 206 4 8941304942 237601461 (by decide) prefix206 fast206

private theorem fast210 : 251400677 ≤ fastSpatialGroup 210 4 := by decide +kernel

private theorem prefix214 : 9430307080 ≤ ∑ i∈Ico 70 214,runFastSpatial i :=
  @append_fast_cost 70 210 4 9178906403 251400677 (by decide) prefix210 fast210

private theorem fast214 : 246703482 ≤ fastSpatialGroup 214 4 := by decide +kernel

private theorem prefix218 : 9677010562 ≤ ∑ i∈Ico 70 218,runFastSpatial i :=
  @append_fast_cost 70 214 4 9430307080 246703482 (by decide) prefix214 fast214

private theorem fast218 : 238255644 ≤ fastSpatialGroup 218 4 := by decide +kernel

private theorem prefix222 : 9915266206 ≤ ∑ i∈Ico 70 222,runFastSpatial i :=
  @append_fast_cost 70 218 4 9677010562 238255644 (by decide) prefix218 fast218

private theorem fast222 : 283479872 ≤ fastSpatialGroup 222 4 := by decide +kernel

private theorem prefix226 : 10198746078 ≤ ∑ i∈Ico 70 226,runFastSpatial i :=
  @append_fast_cost 70 222 4 9915266206 283479872 (by decide) prefix222 fast222

private theorem fast226 : 235169680 ≤ fastSpatialGroup 226 4 := by decide +kernel

private theorem prefix230 : 10433915758 ≤ ∑ i∈Ico 70 230,runFastSpatial i :=
  @append_fast_cost 70 226 4 10198746078 235169680 (by decide) prefix226 fast226

private theorem fast230 : 248852168 ≤ fastSpatialGroup 230 4 := by decide +kernel

private theorem prefix234 : 10682767926 ≤ ∑ i∈Ico 70 234,runFastSpatial i :=
  @append_fast_cost 70 230 4 10433915758 248852168 (by decide) prefix230 fast230

private theorem fast234 : 197057333 ≤ fastSpatialGroup 234 4 := by decide +kernel

private theorem prefix238 : 10879825259 ≤ ∑ i∈Ico 70 238,runFastSpatial i :=
  @append_fast_cost 70 234 4 10682767926 197057333 (by decide) prefix234 fast234

private theorem fast238 : 241876673 ≤ fastSpatialGroup 238 4 := by decide +kernel

private theorem prefix242 : 11121701932 ≤ ∑ i∈Ico 70 242,runFastSpatial i :=
  @append_fast_cost 70 238 4 10879825259 241876673 (by decide) prefix238 fast238

private theorem fast242 : 159139768 ≤ fastSpatialGroup 242 4 := by decide +kernel

private theorem prefix246 : 11280841700 ≤ ∑ i∈Ico 70 246,runFastSpatial i :=
  @append_fast_cost 70 242 4 11121701932 159139768 (by decide) prefix242 fast242

private theorem fast246 : 114616255 ≤ fastSpatialGroup 246 4 := by decide +kernel

private theorem prefix250 : 11395457955 ≤ ∑ i∈Ico 70 250,runFastSpatial i :=
  @append_fast_cost 70 246 4 11280841700 114616255 (by decide) prefix246 fast246

private theorem fast250 : 31734343 ≤ fastSpatialGroup 250 4 := by decide +kernel

private theorem prefix254 : 11427192298 ≤ ∑ i∈Ico 70 254,runFastSpatial i :=
  @append_fast_cost 70 250 4 11395457955 31734343 (by decide) prefix250 fast250

private theorem fast254 : 171670116 ≤ fastSpatialGroup 254 4 := by decide +kernel

private theorem prefix258 : 11598862414 ≤ ∑ i∈Ico 70 258,runFastSpatial i :=
  @append_fast_cost 70 254 4 11427192298 171670116 (by decide) prefix254 fast254

private theorem fast258 : 609336858 ≤ fastSpatialGroup 258 4 := by decide +kernel

private theorem prefix262 : 12208199272 ≤ ∑ i∈Ico 70 262,runFastSpatial i :=
  @append_fast_cost 70 258 4 11598862414 609336858 (by decide) prefix258 fast258

private theorem fast262 : 1052340284 ≤ fastSpatialGroup 262 4 := by decide +kernel

private theorem prefix266 : 13260539556 ≤ ∑ i∈Ico 70 266,runFastSpatial i :=
  @append_fast_cost 70 262 4 12208199272 1052340284 (by decide) prefix262 fast262

private theorem fast266 : 1050154436 ≤ fastSpatialGroup 266 4 := by decide +kernel

private theorem prefix270 : 14310693992 ≤ ∑ i∈Ico 70 270,runFastSpatial i :=
  @append_fast_cost 70 266 4 13260539556 1050154436 (by decide) prefix266 fast266

private theorem fast270 : 1043510822 ≤ fastSpatialGroup 270 4 := by decide +kernel

private theorem prefix274 : 15354204814 ≤ ∑ i∈Ico 70 274,runFastSpatial i :=
  @append_fast_cost 70 270 4 14310693992 1043510822 (by decide) prefix270 fast270

private theorem fast274 : 1351667226 ≤ fastSpatialGroup 274 4 := by decide +kernel

private theorem prefix278 : 16705872040 ≤ ∑ i∈Ico 70 278,runFastSpatial i :=
  @append_fast_cost 70 274 4 15354204814 1351667226 (by decide) prefix274 fast274

private theorem fast278 : 1447321737 ≤ fastSpatialGroup 278 4 := by decide +kernel

private theorem prefix282 : 18153193777 ≤ ∑ i∈Ico 70 282,runFastSpatial i :=
  @append_fast_cost 70 278 4 16705872040 1447321737 (by decide) prefix278 fast278

private theorem fast282 : 1448687975 ≤ fastSpatialGroup 282 4 := by decide +kernel

private theorem prefix286 : 19601881752 ≤ ∑ i∈Ico 70 286,runFastSpatial i :=
  @append_fast_cost 70 282 4 18153193777 1448687975 (by decide) prefix282 fast282

private theorem fast286 : 1758399443 ≤ fastSpatialGroup 286 4 := by decide +kernel

private theorem prefix290 : 21360281195 ≤ ∑ i∈Ico 70 290,runFastSpatial i :=
  @append_fast_cost 70 286 4 19601881752 1758399443 (by decide) prefix286 fast286

private theorem fast290 : 2045515208 ≤ fastSpatialGroup 290 4 := by decide +kernel

private theorem prefix294 : 23405796403 ≤ ∑ i∈Ico 70 294,runFastSpatial i :=
  @append_fast_cost 70 290 4 21360281195 2045515208 (by decide) prefix290 fast290

private theorem fast294 : 1687855660 ≤ fastSpatialGroup 294 3 := by decide +kernel

private theorem prefix297 : 25093652063 ≤ ∑ i∈Ico 70 297,runFastSpatial i :=
  @append_fast_cost 70 294 3 23405796403 1687855660 (by decide) prefix294 fast294

theorem runFastSpatial_total : 25090000000 ≤ ∑ i∈Ico 70 297,runFastSpatial i :=
  (by decide : 25090000000 ≤ 25093652063).trans prefix297

#print axioms runFastSpatial_total

end OppermannP2.D9Terminal.H651
