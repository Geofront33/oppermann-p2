import OppermannP2.Analytic.D9RunDualReceipts
import OppermannP2.Analytic.D9RunTableFast752

namespace OppermannP2.D9Terminal.H752

open Finset BrunBudget D9CoarseProfile

set_option maxRecDepth 50000
set_option maxHeartbeats 0
set_option Elab.async false

def runFastSpatial (i : ℕ) : ℕ :=
  RunReceipt.fastSpatialWord Registry752.packedPrice anchor i (runReceipts i)

private def fastSpatialGroup (start count : ℕ) : ℕ :=
  ((List.range' start count).map runFastSpatial).sum

private theorem append_fast_cost {start mid count x y : ℕ} (left : start ≤ mid)
    (lower : x ≤ ∑ i∈Ico start mid,runFastSpatial i) (added : y ≤ fastSpatialGroup mid count) :
    x+y ≤ ∑ i∈Ico start (mid+count),runFastSpatial i := by
  rw [←sum_Ico_consecutive runFastSpatial left (Nat.le_add_right _ _)]
  apply Nat.add_le_add lower
  rw [←List.toFinset_range'_1,List.sum_toFinset _ List.nodup_range',←fastSpatialGroup]
  exact added


private theorem fast83 : 393703898 ≤ fastSpatialGroup 83 4 := by decide +kernel

private theorem prefix87 : 393703898 ≤ ∑ i∈Ico 83 87,runFastSpatial i :=
  @append_fast_cost 83 83 4 0 393703898 (by decide) (by simp only [Ico_self,sum_empty,le_refl]) fast83

private theorem fast87 : 454617583 ≤ fastSpatialGroup 87 4 := by decide +kernel

private theorem prefix91 : 848321481 ≤ ∑ i∈Ico 83 91,runFastSpatial i :=
  @append_fast_cost 83 87 4 393703898 454617583 (by decide) prefix87 fast87

private theorem fast91 : 449117820 ≤ fastSpatialGroup 91 4 := by decide +kernel

private theorem prefix95 : 1297439301 ≤ ∑ i∈Ico 83 95,runFastSpatial i :=
  @append_fast_cost 83 91 4 848321481 449117820 (by decide) prefix91 fast91

private theorem fast95 : 443989312 ≤ fastSpatialGroup 95 4 := by decide +kernel

private theorem prefix99 : 1741428613 ≤ ∑ i∈Ico 83 99,runFastSpatial i :=
  @append_fast_cost 83 95 4 1297439301 443989312 (by decide) prefix95 fast95

private theorem fast99 : 439184622 ≤ fastSpatialGroup 99 4 := by decide +kernel

private theorem prefix103 : 2180613235 ≤ ∑ i∈Ico 83 103,runFastSpatial i :=
  @append_fast_cost 83 99 4 1741428613 439184622 (by decide) prefix99 fast99

private theorem fast103 : 434682542 ≤ fastSpatialGroup 103 4 := by decide +kernel

private theorem prefix107 : 2615295777 ≤ ∑ i∈Ico 83 107,runFastSpatial i :=
  @append_fast_cost 83 103 4 2180613235 434682542 (by decide) prefix103 fast103

private theorem fast107 : 431004493 ≤ fastSpatialGroup 107 4 := by decide +kernel

private theorem prefix111 : 3046300270 ≤ ∑ i∈Ico 83 111,runFastSpatial i :=
  @append_fast_cost 83 107 4 2615295777 431004493 (by decide) prefix107 fast107

private theorem fast111 : 376313074 ≤ fastSpatialGroup 111 4 := by decide +kernel

private theorem prefix115 : 3422613344 ≤ ∑ i∈Ico 83 115,runFastSpatial i :=
  @append_fast_cost 83 111 4 3046300270 376313074 (by decide) prefix111 fast111

private theorem fast115 : 234301052 ≤ fastSpatialGroup 115 4 := by decide +kernel

private theorem prefix119 : 3656914396 ≤ ∑ i∈Ico 83 119,runFastSpatial i :=
  @append_fast_cost 83 115 4 3422613344 234301052 (by decide) prefix115 fast115

private theorem fast119 : 236993583 ≤ fastSpatialGroup 119 4 := by decide +kernel

private theorem prefix123 : 3893907979 ≤ ∑ i∈Ico 83 123,runFastSpatial i :=
  @append_fast_cost 83 119 4 3656914396 236993583 (by decide) prefix119 fast119

private theorem fast123 : 224473294 ≤ fastSpatialGroup 123 4 := by decide +kernel

private theorem prefix127 : 4118381273 ≤ ∑ i∈Ico 83 127,runFastSpatial i :=
  @append_fast_cost 83 123 4 3893907979 224473294 (by decide) prefix123 fast123

private theorem fast127 : 258691879 ≤ fastSpatialGroup 127 4 := by decide +kernel

private theorem prefix131 : 4377073152 ≤ ∑ i∈Ico 83 131,runFastSpatial i :=
  @append_fast_cost 83 127 4 4118381273 258691879 (by decide) prefix127 fast127

private theorem fast131 : 272447783 ≤ fastSpatialGroup 131 4 := by decide +kernel

private theorem prefix135 : 4649520935 ≤ ∑ i∈Ico 83 135,runFastSpatial i :=
  @append_fast_cost 83 131 4 4377073152 272447783 (by decide) prefix131 fast131

private theorem fast135 : 265764492 ≤ fastSpatialGroup 135 4 := by decide +kernel

private theorem prefix139 : 4915285427 ≤ ∑ i∈Ico 83 139,runFastSpatial i :=
  @append_fast_cost 83 135 4 4649520935 265764492 (by decide) prefix135 fast135

private theorem fast139 : 303602436 ≤ fastSpatialGroup 139 4 := by decide +kernel

private theorem prefix143 : 5218887863 ≤ ∑ i∈Ico 83 143,runFastSpatial i :=
  @append_fast_cost 83 139 4 4915285427 303602436 (by decide) prefix139 fast139

private theorem fast143 : 321849044 ≤ fastSpatialGroup 143 4 := by decide +kernel

private theorem prefix147 : 5540736907 ≤ ∑ i∈Ico 83 147,runFastSpatial i :=
  @append_fast_cost 83 143 4 5218887863 321849044 (by decide) prefix143 fast143

private theorem fast147 : 359589646 ≤ fastSpatialGroup 147 4 := by decide +kernel

private theorem prefix151 : 5900326553 ≤ ∑ i∈Ico 83 151,runFastSpatial i :=
  @append_fast_cost 83 147 4 5540736907 359589646 (by decide) prefix147 fast147

private theorem fast151 : 374587254 ≤ fastSpatialGroup 151 4 := by decide +kernel

private theorem prefix155 : 6274913807 ≤ ∑ i∈Ico 83 155,runFastSpatial i :=
  @append_fast_cost 83 151 4 5900326553 374587254 (by decide) prefix151 fast151

private theorem fast155 : 446349001 ≤ fastSpatialGroup 155 4 := by decide +kernel

private theorem prefix159 : 6721262808 ≤ ∑ i∈Ico 83 159,runFastSpatial i :=
  @append_fast_cost 83 155 4 6274913807 446349001 (by decide) prefix155 fast155

private theorem fast159 : 463458022 ≤ fastSpatialGroup 159 4 := by decide +kernel

private theorem prefix163 : 7184720830 ≤ ∑ i∈Ico 83 163,runFastSpatial i :=
  @append_fast_cost 83 159 4 6721262808 463458022 (by decide) prefix159 fast159

private theorem fast163 : 512210631 ≤ fastSpatialGroup 163 4 := by decide +kernel

private theorem prefix167 : 7696931461 ≤ ∑ i∈Ico 83 167,runFastSpatial i :=
  @append_fast_cost 83 163 4 7184720830 512210631 (by decide) prefix163 fast163

private theorem fast167 : 512151328 ≤ fastSpatialGroup 167 4 := by decide +kernel

private theorem prefix171 : 8209082789 ≤ ∑ i∈Ico 83 171,runFastSpatial i :=
  @append_fast_cost 83 167 4 7696931461 512151328 (by decide) prefix167 fast167

private theorem fast171 : 502614184 ≤ fastSpatialGroup 171 4 := by decide +kernel

private theorem prefix175 : 8711696973 ≤ ∑ i∈Ico 83 175,runFastSpatial i :=
  @append_fast_cost 83 171 4 8209082789 502614184 (by decide) prefix171 fast171

private theorem fast175 : 494870757 ≤ fastSpatialGroup 175 4 := by decide +kernel

private theorem prefix179 : 9206567730 ≤ ∑ i∈Ico 83 179,runFastSpatial i :=
  @append_fast_cost 83 175 4 8711696973 494870757 (by decide) prefix175 fast175

private theorem fast179 : 483971396 ≤ fastSpatialGroup 179 4 := by decide +kernel

private theorem prefix183 : 9690539126 ≤ ∑ i∈Ico 83 183,runFastSpatial i :=
  @append_fast_cost 83 179 4 9206567730 483971396 (by decide) prefix179 fast179

private theorem fast183 : 526705094 ≤ fastSpatialGroup 183 4 := by decide +kernel

private theorem prefix187 : 10217244220 ≤ ∑ i∈Ico 83 187,runFastSpatial i :=
  @append_fast_cost 83 183 4 9690539126 526705094 (by decide) prefix183 fast183

private theorem fast187 : 524303983 ≤ fastSpatialGroup 187 4 := by decide +kernel

private theorem prefix191 : 10741548203 ≤ ∑ i∈Ico 83 191,runFastSpatial i :=
  @append_fast_cost 83 187 4 10217244220 524303983 (by decide) prefix187 fast187

private theorem fast191 : 519061998 ≤ fastSpatialGroup 191 4 := by decide +kernel

private theorem prefix195 : 11260610201 ≤ ∑ i∈Ico 83 195,runFastSpatial i :=
  @append_fast_cost 83 191 4 10741548203 519061998 (by decide) prefix191 fast191

private theorem fast195 : 496941198 ≤ fastSpatialGroup 195 4 := by decide +kernel

private theorem prefix199 : 11757551399 ≤ ∑ i∈Ico 83 199,runFastSpatial i :=
  @append_fast_cost 83 195 4 11260610201 496941198 (by decide) prefix195 fast195

private theorem fast199 : 457899639 ≤ fastSpatialGroup 199 4 := by decide +kernel

private theorem prefix203 : 12215451038 ≤ ∑ i∈Ico 83 203,runFastSpatial i :=
  @append_fast_cost 83 199 4 11757551399 457899639 (by decide) prefix199 fast199

private theorem fast203 : 455431079 ≤ fastSpatialGroup 203 4 := by decide +kernel

private theorem prefix207 : 12670882117 ≤ ∑ i∈Ico 83 207,runFastSpatial i :=
  @append_fast_cost 83 203 4 12215451038 455431079 (by decide) prefix203 fast203

private theorem fast207 : 512085907 ≤ fastSpatialGroup 207 4 := by decide +kernel

private theorem prefix211 : 13182968024 ≤ ∑ i∈Ico 83 211,runFastSpatial i :=
  @append_fast_cost 83 207 4 12670882117 512085907 (by decide) prefix207 fast207

private theorem fast211 : 430279795 ≤ fastSpatialGroup 211 4 := by decide +kernel

private theorem prefix215 : 13613247819 ≤ ∑ i∈Ico 83 215,runFastSpatial i :=
  @append_fast_cost 83 211 4 13182968024 430279795 (by decide) prefix211 fast211

private theorem fast215 : 458415410 ≤ fastSpatialGroup 215 4 := by decide +kernel

private theorem prefix219 : 14071663229 ≤ ∑ i∈Ico 83 219,runFastSpatial i :=
  @append_fast_cost 83 215 4 13613247819 458415410 (by decide) prefix215 fast215

private theorem fast219 : 377313524 ≤ fastSpatialGroup 219 4 := by decide +kernel

private theorem prefix223 : 14448976753 ≤ ∑ i∈Ico 83 223,runFastSpatial i :=
  @append_fast_cost 83 219 4 14071663229 377313524 (by decide) prefix219 fast219

private theorem fast223 : 509782860 ≤ fastSpatialGroup 223 4 := by decide +kernel

private theorem prefix227 : 14958759613 ≤ ∑ i∈Ico 83 227,runFastSpatial i :=
  @append_fast_cost 83 223 4 14448976753 509782860 (by decide) prefix223 fast223

private theorem fast227 : 387743700 ≤ fastSpatialGroup 227 4 := by decide +kernel

private theorem prefix231 : 15346503313 ≤ ∑ i∈Ico 83 231,runFastSpatial i :=
  @append_fast_cost 83 227 4 14958759613 387743700 (by decide) prefix227 fast227

private theorem fast231 : 447103315 ≤ fastSpatialGroup 231 4 := by decide +kernel

private theorem prefix235 : 15793606628 ≤ ∑ i∈Ico 83 235,runFastSpatial i :=
  @append_fast_cost 83 231 4 15346503313 447103315 (by decide) prefix231 fast231

private theorem fast235 : 361881298 ≤ fastSpatialGroup 235 4 := by decide +kernel

private theorem prefix239 : 16155487926 ≤ ∑ i∈Ico 83 239,runFastSpatial i :=
  @append_fast_cost 83 235 4 15793606628 361881298 (by decide) prefix235 fast235

private theorem fast239 : 423030807 ≤ fastSpatialGroup 239 4 := by decide +kernel

private theorem prefix243 : 16578518733 ≤ ∑ i∈Ico 83 243,runFastSpatial i :=
  @append_fast_cost 83 239 4 16155487926 423030807 (by decide) prefix239 fast239

private theorem fast243 : 366515098 ≤ fastSpatialGroup 243 4 := by decide +kernel

private theorem prefix247 : 16945033831 ≤ ∑ i∈Ico 83 247,runFastSpatial i :=
  @append_fast_cost 83 243 4 16578518733 366515098 (by decide) prefix243 fast243

private theorem fast247 : 411246920 ≤ fastSpatialGroup 247 4 := by decide +kernel

private theorem prefix251 : 17356280751 ≤ ∑ i∈Ico 83 251,runFastSpatial i :=
  @append_fast_cost 83 247 4 16945033831 411246920 (by decide) prefix247 fast247

private theorem fast251 : 423365308 ≤ fastSpatialGroup 251 4 := by decide +kernel

private theorem prefix255 : 17779646059 ≤ ∑ i∈Ico 83 255,runFastSpatial i :=
  @append_fast_cost 83 251 4 17356280751 423365308 (by decide) prefix251 fast251

private theorem fast255 : 407324473 ≤ fastSpatialGroup 255 4 := by decide +kernel

private theorem prefix259 : 18186970532 ≤ ∑ i∈Ico 83 259,runFastSpatial i :=
  @append_fast_cost 83 255 4 17779646059 407324473 (by decide) prefix255 fast255

private theorem fast259 : 387138564 ≤ fastSpatialGroup 259 4 := by decide +kernel

private theorem prefix263 : 18574109096 ≤ ∑ i∈Ico 83 263,runFastSpatial i :=
  @append_fast_cost 83 259 4 18186970532 387138564 (by decide) prefix259 fast259

private theorem fast263 : 359021851 ≤ fastSpatialGroup 263 4 := by decide +kernel

private theorem prefix267 : 18933130947 ≤ ∑ i∈Ico 83 267,runFastSpatial i :=
  @append_fast_cost 83 263 4 18574109096 359021851 (by decide) prefix263 fast263

private theorem fast267 : 420550810 ≤ fastSpatialGroup 267 4 := by decide +kernel

private theorem prefix271 : 19353681757 ≤ ∑ i∈Ico 83 271,runFastSpatial i :=
  @append_fast_cost 83 267 4 18933130947 420550810 (by decide) prefix267 fast267

private theorem fast271 : 347714768 ≤ fastSpatialGroup 271 4 := by decide +kernel

private theorem prefix275 : 19701396525 ≤ ∑ i∈Ico 83 275,runFastSpatial i :=
  @append_fast_cost 83 271 4 19353681757 347714768 (by decide) prefix271 fast271

private theorem fast275 : 384210033 ≤ fastSpatialGroup 275 4 := by decide +kernel

private theorem prefix279 : 20085606558 ≤ ∑ i∈Ico 83 279,runFastSpatial i :=
  @append_fast_cost 83 275 4 19701396525 384210033 (by decide) prefix275 fast275

private theorem fast279 : 318345271 ≤ fastSpatialGroup 279 4 := by decide +kernel

private theorem prefix283 : 20403951829 ≤ ∑ i∈Ico 83 283,runFastSpatial i :=
  @append_fast_cost 83 279 4 20085606558 318345271 (by decide) prefix279 fast279

private theorem fast283 : 284855472 ≤ fastSpatialGroup 283 4 := by decide +kernel

private theorem prefix287 : 20688807301 ≤ ∑ i∈Ico 83 287,runFastSpatial i :=
  @append_fast_cost 83 283 4 20403951829 284855472 (by decide) prefix283 fast283

private theorem fast287 : 198203482 ≤ fastSpatialGroup 287 4 := by decide +kernel

private theorem prefix291 : 20887010783 ≤ ∑ i∈Ico 83 291,runFastSpatial i :=
  @append_fast_cost 83 287 4 20688807301 198203482 (by decide) prefix287 fast287

private theorem fast291 : 48375069 ≤ fastSpatialGroup 291 4 := by decide +kernel

private theorem prefix295 : 20935385852 ≤ ∑ i∈Ico 83 295,runFastSpatial i :=
  @append_fast_cost 83 291 4 20887010783 48375069 (by decide) prefix291 fast291

private theorem fast295 : 125041592 ≤ fastSpatialGroup 295 4 := by decide +kernel

private theorem prefix299 : 21060427444 ≤ ∑ i∈Ico 83 299,runFastSpatial i :=
  @append_fast_cost 83 295 4 20935385852 125041592 (by decide) prefix295 fast295

private theorem fast299 : 645721555 ≤ fastSpatialGroup 299 4 := by decide +kernel

private theorem prefix303 : 21706148999 ≤ ∑ i∈Ico 83 303,runFastSpatial i :=
  @append_fast_cost 83 299 4 21060427444 645721555 (by decide) prefix299 fast299

private theorem fast303 : 1288749421 ≤ fastSpatialGroup 303 4 := by decide +kernel

private theorem prefix307 : 22994898420 ≤ ∑ i∈Ico 83 307,runFastSpatial i :=
  @append_fast_cost 83 303 4 21706148999 1288749421 (by decide) prefix303 fast303

private theorem fast307 : 1377661211 ≤ fastSpatialGroup 307 4 := by decide +kernel

private theorem prefix311 : 24372559631 ≤ ∑ i∈Ico 83 311,runFastSpatial i :=
  @append_fast_cost 83 307 4 22994898420 1377661211 (by decide) prefix307 fast307

private theorem fast311 : 1373546948 ≤ fastSpatialGroup 311 4 := by decide +kernel

private theorem prefix315 : 25746106579 ≤ ∑ i∈Ico 83 315,runFastSpatial i :=
  @append_fast_cost 83 311 4 24372559631 1373546948 (by decide) prefix311 fast311

private theorem fast315 : 1773927699 ≤ fastSpatialGroup 315 4 := by decide +kernel

private theorem prefix319 : 27520034278 ≤ ∑ i∈Ico 83 319,runFastSpatial i :=
  @append_fast_cost 83 315 4 25746106579 1773927699 (by decide) prefix315 fast315

private theorem fast319 : 1902461105 ≤ fastSpatialGroup 319 4 := by decide +kernel

private theorem prefix323 : 29422495383 ≤ ∑ i∈Ico 83 323,runFastSpatial i :=
  @append_fast_cost 83 319 4 27520034278 1902461105 (by decide) prefix319 fast319

private theorem fast323 : 1889130888 ≤ fastSpatialGroup 323 4 := by decide +kernel

private theorem prefix327 : 31311626271 ≤ ∑ i∈Ico 83 327,runFastSpatial i :=
  @append_fast_cost 83 323 4 29422495383 1889130888 (by decide) prefix323 fast323

private theorem fast327 : 2073534214 ≤ fastSpatialGroup 327 4 := by decide +kernel

private theorem prefix331 : 33385160485 ≤ ∑ i∈Ico 83 331,runFastSpatial i :=
  @append_fast_cost 83 327 4 31311626271 2073534214 (by decide) prefix327 fast327

private theorem fast331 : 2621525688 ≤ fastSpatialGroup 331 4 := by decide +kernel

private theorem prefix335 : 36006686173 ≤ ∑ i∈Ico 83 335,runFastSpatial i :=
  @append_fast_cost 83 331 4 33385160485 2621525688 (by decide) prefix331 fast331

private theorem fast335 : 2620578520 ≤ fastSpatialGroup 335 4 := by decide +kernel

private theorem prefix339 : 38627264693 ≤ ∑ i∈Ico 83 339,runFastSpatial i :=
  @append_fast_cost 83 335 4 36006686173 2620578520 (by decide) prefix335 fast335

private theorem fast339 : 3171118034 ≤ fastSpatialGroup 339 4 := by decide +kernel

private theorem prefix343 : 41798382727 ≤ ∑ i∈Ico 83 343,runFastSpatial i :=
  @append_fast_cost 83 339 4 38627264693 3171118034 (by decide) prefix339 fast339

private theorem fast343 : 3637417365 ≤ fastSpatialGroup 343 4 := by decide +kernel

private theorem prefix347 : 45435800092 ≤ ∑ i∈Ico 83 347,runFastSpatial i :=
  @append_fast_cost 83 343 4 41798382727 3637417365 (by decide) prefix343 fast343

theorem runFastSpatial_total : 45430000000 ≤ ∑ i∈Ico 83 347,runFastSpatial i :=
  (by decide : 45430000000 ≤ 45435800092).trans prefix347

#print axioms runFastSpatial_total

end OppermannP2.D9Terminal.H752
