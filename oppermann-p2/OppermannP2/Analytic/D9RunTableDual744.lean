import OppermannP2.Analytic.D9RunDualReceipts
import OppermannP2.Analytic.D9RunTableFast744

namespace OppermannP2.D9Terminal.H744

open Finset BrunBudget D9CoarseProfile

set_option maxRecDepth 50000
set_option maxHeartbeats 0
set_option Elab.async false

def runFastSpatial (i : ℕ) : ℕ :=
  RunReceipt.fastSpatialWord Registry744.packedPrice anchor i (runReceipts i)

private def fastSpatialGroup (start count : ℕ) : ℕ :=
  ((List.range' start count).map runFastSpatial).sum

private theorem append_fast_cost {start mid count x y : ℕ} (left : start ≤ mid)
    (lower : x ≤ ∑ i∈Ico start mid,runFastSpatial i) (added : y ≤ fastSpatialGroup mid count) :
    x+y ≤ ∑ i∈Ico start (mid+count),runFastSpatial i := by
  rw [←sum_Ico_consecutive runFastSpatial left (Nat.le_add_right _ _)]
  apply Nat.add_le_add lower
  rw [←List.toFinset_range'_1,List.sum_toFinset _ List.nodup_range',←fastSpatialGroup]
  exact added


private theorem fast83 : 411950607 ≤ fastSpatialGroup 83 4 := by decide +kernel

private theorem prefix87 : 411950607 ≤ ∑ i∈Ico 83 87,runFastSpatial i :=
  @append_fast_cost 83 83 4 0 411950607 (by decide) (by simp only [Ico_self,sum_empty,le_refl]) fast83

private theorem fast87 : 475555007 ≤ fastSpatialGroup 87 4 := by decide +kernel

private theorem prefix91 : 887505614 ≤ ∑ i∈Ico 83 91,runFastSpatial i :=
  @append_fast_cost 83 87 4 411950607 475555007 (by decide) prefix87 fast87

private theorem fast91 : 469658964 ≤ fastSpatialGroup 91 4 := by decide +kernel

private theorem prefix95 : 1357164578 ≤ ∑ i∈Ico 83 95,runFastSpatial i :=
  @append_fast_cost 83 91 4 887505614 469658964 (by decide) prefix91 fast91

private theorem fast95 : 464155308 ≤ fastSpatialGroup 95 4 := by decide +kernel

private theorem prefix99 : 1821319886 ≤ ∑ i∈Ico 83 99,runFastSpatial i :=
  @append_fast_cost 83 95 4 1357164578 464155308 (by decide) prefix95 fast95

private theorem fast99 : 458995012 ≤ fastSpatialGroup 99 4 := by decide +kernel

private theorem prefix103 : 2280314898 ≤ ∑ i∈Ico 83 103,runFastSpatial i :=
  @append_fast_cost 83 99 4 1821319886 458995012 (by decide) prefix99 fast99

private theorem fast103 : 454203557 ≤ fastSpatialGroup 103 4 := by decide +kernel

private theorem prefix107 : 2734518455 ≤ ∑ i∈Ico 83 107,runFastSpatial i :=
  @append_fast_cost 83 103 4 2280314898 454203557 (by decide) prefix103 fast103

private theorem fast107 : 451952426 ≤ fastSpatialGroup 107 4 := by decide +kernel

private theorem prefix111 : 3186470881 ≤ ∑ i∈Ico 83 111,runFastSpatial i :=
  @append_fast_cost 83 107 4 2734518455 451952426 (by decide) prefix107 fast107

private theorem fast111 : 289879073 ≤ fastSpatialGroup 111 4 := by decide +kernel

private theorem prefix115 : 3476349954 ≤ ∑ i∈Ico 83 115,runFastSpatial i :=
  @append_fast_cost 83 111 4 3186470881 289879073 (by decide) prefix111 fast111

private theorem fast115 : 233666740 ≤ fastSpatialGroup 115 4 := by decide +kernel

private theorem prefix119 : 3710016694 ≤ ∑ i∈Ico 83 119,runFastSpatial i :=
  @append_fast_cost 83 115 4 3476349954 233666740 (by decide) prefix115 fast115

private theorem fast119 : 231106199 ≤ fastSpatialGroup 119 4 := by decide +kernel

private theorem prefix123 : 3941122893 ≤ ∑ i∈Ico 83 123,runFastSpatial i :=
  @append_fast_cost 83 119 4 3710016694 231106199 (by decide) prefix119 fast119

private theorem fast123 : 240115635 ≤ fastSpatialGroup 123 4 := by decide +kernel

private theorem prefix127 : 4181238528 ≤ ∑ i∈Ico 83 127,runFastSpatial i :=
  @append_fast_cost 83 123 4 3941122893 240115635 (by decide) prefix123 fast123

private theorem fast127 : 279590733 ≤ fastSpatialGroup 127 4 := by decide +kernel

private theorem prefix131 : 4460829261 ≤ ∑ i∈Ico 83 131,runFastSpatial i :=
  @append_fast_cost 83 127 4 4181238528 279590733 (by decide) prefix127 fast127

private theorem fast131 : 272603115 ≤ fastSpatialGroup 131 4 := by decide +kernel

private theorem prefix135 : 4733432376 ≤ ∑ i∈Ico 83 135,runFastSpatial i :=
  @append_fast_cost 83 131 4 4460829261 272603115 (by decide) prefix131 fast131

private theorem fast135 : 278613018 ≤ fastSpatialGroup 135 4 := by decide +kernel

private theorem prefix139 : 5012045394 ≤ ∑ i∈Ico 83 139,runFastSpatial i :=
  @append_fast_cost 83 135 4 4733432376 278613018 (by decide) prefix135 fast135

private theorem fast139 : 329847531 ≤ fastSpatialGroup 139 4 := by decide +kernel

private theorem prefix143 : 5341892925 ≤ ∑ i∈Ico 83 143,runFastSpatial i :=
  @append_fast_cost 83 139 4 5012045394 329847531 (by decide) prefix139 fast139

private theorem fast143 : 328626670 ≤ fastSpatialGroup 143 4 := by decide +kernel

private theorem prefix147 : 5670519595 ≤ ∑ i∈Ico 83 147,runFastSpatial i :=
  @append_fast_cost 83 143 4 5341892925 328626670 (by decide) prefix143 fast143

private theorem fast147 : 336160415 ≤ fastSpatialGroup 147 4 := by decide +kernel

private theorem prefix151 : 6006680010 ≤ ∑ i∈Ico 83 151,runFastSpatial i :=
  @append_fast_cost 83 147 4 5670519595 336160415 (by decide) prefix147 fast147

private theorem fast151 : 408237676 ≤ fastSpatialGroup 151 4 := by decide +kernel

private theorem prefix155 : 6414917686 ≤ ∑ i∈Ico 83 155,runFastSpatial i :=
  @append_fast_cost 83 151 4 6006680010 408237676 (by decide) prefix151 fast151

private theorem fast155 : 474259172 ≤ fastSpatialGroup 155 4 := by decide +kernel

private theorem prefix159 : 6889176858 ≤ ∑ i∈Ico 83 159,runFastSpatial i :=
  @append_fast_cost 83 155 4 6414917686 474259172 (by decide) prefix155 fast155

private theorem fast159 : 523975310 ≤ fastSpatialGroup 159 4 := by decide +kernel

private theorem prefix163 : 7413152168 ≤ ∑ i∈Ico 83 163,runFastSpatial i :=
  @append_fast_cost 83 159 4 6889176858 523975310 (by decide) prefix159 fast159

private theorem fast163 : 523747277 ≤ fastSpatialGroup 163 4 := by decide +kernel

private theorem prefix167 : 7936899445 ≤ ∑ i∈Ico 83 167,runFastSpatial i :=
  @append_fast_cost 83 163 4 7413152168 523747277 (by decide) prefix163 fast163

private theorem fast167 : 513835528 ≤ fastSpatialGroup 167 4 := by decide +kernel

private theorem prefix171 : 8450734973 ≤ ∑ i∈Ico 83 171,runFastSpatial i :=
  @append_fast_cost 83 167 4 7936899445 513835528 (by decide) prefix167 fast167

private theorem fast171 : 505770269 ≤ fastSpatialGroup 171 4 := by decide +kernel

private theorem prefix175 : 8956505242 ≤ ∑ i∈Ico 83 175,runFastSpatial i :=
  @append_fast_cost 83 171 4 8450734973 505770269 (by decide) prefix171 fast171

private theorem fast175 : 494489475 ≤ fastSpatialGroup 175 4 := by decide +kernel

private theorem prefix179 : 9450994717 ≤ ∑ i∈Ico 83 179,runFastSpatial i :=
  @append_fast_cost 83 175 4 8956505242 494489475 (by decide) prefix175 fast175

private theorem fast179 : 485320817 ≤ fastSpatialGroup 179 4 := by decide +kernel

private theorem prefix183 : 9936315534 ≤ ∑ i∈Ico 83 183,runFastSpatial i :=
  @append_fast_cost 83 179 4 9450994717 485320817 (by decide) prefix179 fast179

private theorem fast183 : 477480072 ≤ fastSpatialGroup 183 4 := by decide +kernel

private theorem prefix187 : 10413795606 ≤ ∑ i∈Ico 83 187,runFastSpatial i :=
  @append_fast_cost 83 183 4 9936315534 477480072 (by decide) prefix183 fast183

private theorem fast187 : 467070620 ≤ fastSpatialGroup 187 4 := by decide +kernel

private theorem prefix191 : 10880866226 ≤ ∑ i∈Ico 83 191,runFastSpatial i :=
  @append_fast_cost 83 187 4 10413795606 467070620 (by decide) prefix187 fast187

private theorem fast191 : 458558350 ≤ fastSpatialGroup 191 4 := by decide +kernel

private theorem prefix195 : 11339424576 ≤ ∑ i∈Ico 83 195,runFastSpatial i :=
  @append_fast_cost 83 191 4 10880866226 458558350 (by decide) prefix191 fast191

private theorem fast195 : 495707721 ≤ fastSpatialGroup 195 4 := by decide +kernel

private theorem prefix199 : 11835132297 ≤ ∑ i∈Ico 83 199,runFastSpatial i :=
  @append_fast_cost 83 195 4 11339424576 495707721 (by decide) prefix195 fast195

private theorem fast199 : 409288885 ≤ fastSpatialGroup 199 4 := by decide +kernel

private theorem prefix203 : 12244421182 ≤ ∑ i∈Ico 83 203,runFastSpatial i :=
  @append_fast_cost 83 199 4 11835132297 409288885 (by decide) prefix199 fast199

private theorem fast203 : 428784904 ≤ fastSpatialGroup 203 4 := by decide +kernel

private theorem prefix207 : 12673206086 ≤ ∑ i∈Ico 83 207,runFastSpatial i :=
  @append_fast_cost 83 203 4 12244421182 428784904 (by decide) prefix203 fast203

private theorem fast207 : 441156055 ≤ fastSpatialGroup 207 4 := by decide +kernel

private theorem prefix211 : 13114362141 ≤ ∑ i∈Ico 83 211,runFastSpatial i :=
  @append_fast_cost 83 207 4 12673206086 441156055 (by decide) prefix207 fast207

private theorem fast211 : 384718659 ≤ fastSpatialGroup 211 4 := by decide +kernel

private theorem prefix215 : 13499080800 ≤ ∑ i∈Ico 83 215,runFastSpatial i :=
  @append_fast_cost 83 211 4 13114362141 384718659 (by decide) prefix211 fast211

private theorem fast215 : 398201475 ≤ fastSpatialGroup 215 4 := by decide +kernel

private theorem prefix219 : 13897282275 ≤ ∑ i∈Ico 83 219,runFastSpatial i :=
  @append_fast_cost 83 215 4 13499080800 398201475 (by decide) prefix215 fast215

private theorem fast219 : 378000402 ≤ fastSpatialGroup 219 4 := by decide +kernel

private theorem prefix223 : 14275282677 ≤ ∑ i∈Ico 83 223,runFastSpatial i :=
  @append_fast_cost 83 219 4 13897282275 378000402 (by decide) prefix219 fast219

private theorem fast223 : 510744137 ≤ fastSpatialGroup 223 4 := by decide +kernel

private theorem prefix227 : 14786026814 ≤ ∑ i∈Ico 83 227,runFastSpatial i :=
  @append_fast_cost 83 223 4 14275282677 510744137 (by decide) prefix223 fast223

private theorem fast227 : 389066618 ≤ fastSpatialGroup 227 4 := by decide +kernel

private theorem prefix231 : 15175093432 ≤ ∑ i∈Ico 83 231,runFastSpatial i :=
  @append_fast_cost 83 227 4 14786026814 389066618 (by decide) prefix227 fast227

private theorem fast231 : 448374957 ≤ fastSpatialGroup 231 4 := by decide +kernel

private theorem prefix235 : 15623468389 ≤ ∑ i∈Ico 83 235,runFastSpatial i :=
  @append_fast_cost 83 231 4 15175093432 448374957 (by decide) prefix231 fast231

private theorem fast235 : 361683980 ≤ fastSpatialGroup 235 4 := by decide +kernel

private theorem prefix239 : 15985152369 ≤ ∑ i∈Ico 83 239,runFastSpatial i :=
  @append_fast_cost 83 235 4 15623468389 361683980 (by decide) prefix235 fast235

private theorem fast239 : 423874067 ≤ fastSpatialGroup 239 4 := by decide +kernel

private theorem prefix243 : 16409026436 ≤ ∑ i∈Ico 83 243,runFastSpatial i :=
  @append_fast_cost 83 239 4 15985152369 423874067 (by decide) prefix239 fast239

private theorem fast243 : 366967338 ≤ fastSpatialGroup 243 4 := by decide +kernel

private theorem prefix247 : 16775993774 ≤ ∑ i∈Ico 83 247,runFastSpatial i :=
  @append_fast_cost 83 243 4 16409026436 366967338 (by decide) prefix243 fast243

private theorem fast247 : 411370629 ≤ fastSpatialGroup 247 4 := by decide +kernel

private theorem prefix251 : 17187364403 ≤ ∑ i∈Ico 83 251,runFastSpatial i :=
  @append_fast_cost 83 247 4 16775993774 411370629 (by decide) prefix247 fast247

private theorem fast251 : 423104920 ≤ fastSpatialGroup 251 4 := by decide +kernel

private theorem prefix255 : 17610469323 ≤ ∑ i∈Ico 83 255,runFastSpatial i :=
  @append_fast_cost 83 251 4 17187364403 423104920 (by decide) prefix251 fast251

private theorem fast255 : 363557159 ≤ fastSpatialGroup 255 4 := by decide +kernel

private theorem prefix259 : 17974026482 ≤ ∑ i∈Ico 83 259,runFastSpatial i :=
  @append_fast_cost 83 255 4 17610469323 363557159 (by decide) prefix255 fast255

private theorem fast259 : 322171574 ≤ fastSpatialGroup 259 4 := by decide +kernel

private theorem prefix263 : 18296198056 ≤ ∑ i∈Ico 83 263,runFastSpatial i :=
  @append_fast_cost 83 259 4 17974026482 322171574 (by decide) prefix259 fast259

private theorem fast263 : 357836590 ≤ fastSpatialGroup 263 4 := by decide +kernel

private theorem prefix267 : 18654034646 ≤ ∑ i∈Ico 83 267,runFastSpatial i :=
  @append_fast_cost 83 263 4 18296198056 357836590 (by decide) prefix263 fast263

private theorem fast267 : 418846639 ≤ fastSpatialGroup 267 4 := by decide +kernel

private theorem prefix271 : 19072881285 ≤ ∑ i∈Ico 83 271,runFastSpatial i :=
  @append_fast_cost 83 267 4 18654034646 418846639 (by decide) prefix267 fast267

private theorem fast271 : 344678777 ≤ fastSpatialGroup 271 4 := by decide +kernel

private theorem prefix275 : 19417560062 ≤ ∑ i∈Ico 83 275,runFastSpatial i :=
  @append_fast_cost 83 271 4 19072881285 344678777 (by decide) prefix271 fast271

private theorem fast275 : 353780442 ≤ fastSpatialGroup 275 4 := by decide +kernel

private theorem prefix279 : 19771340504 ≤ ∑ i∈Ico 83 279,runFastSpatial i :=
  @append_fast_cost 83 275 4 19417560062 353780442 (by decide) prefix275 fast275

private theorem fast279 : 276292801 ≤ fastSpatialGroup 279 4 := by decide +kernel

private theorem prefix283 : 20047633305 ≤ ∑ i∈Ico 83 283,runFastSpatial i :=
  @append_fast_cost 83 279 4 19771340504 276292801 (by decide) prefix279 fast279

private theorem fast283 : 182778266 ≤ fastSpatialGroup 283 4 := by decide +kernel

private theorem prefix287 : 20230411571 ≤ ∑ i∈Ico 83 287,runFastSpatial i :=
  @append_fast_cost 83 283 4 20047633305 182778266 (by decide) prefix283 fast283

private theorem fast287 : 75402804 ≤ fastSpatialGroup 287 4 := by decide +kernel

private theorem prefix291 : 20305814375 ≤ ∑ i∈Ico 83 291,runFastSpatial i :=
  @append_fast_cost 83 287 4 20230411571 75402804 (by decide) prefix287 fast287

private theorem fast291 : 90619450 ≤ fastSpatialGroup 291 4 := by decide +kernel

private theorem prefix295 : 20396433825 ≤ ∑ i∈Ico 83 295,runFastSpatial i :=
  @append_fast_cost 83 291 4 20305814375 90619450 (by decide) prefix291 fast291

private theorem fast295 : 473567490 ≤ fastSpatialGroup 295 4 := by decide +kernel

private theorem prefix299 : 20870001315 ≤ ∑ i∈Ico 83 299,runFastSpatial i :=
  @append_fast_cost 83 295 4 20396433825 473567490 (by decide) prefix295 fast295

private theorem fast299 : 1207640553 ≤ fastSpatialGroup 299 4 := by decide +kernel

private theorem prefix303 : 22077641868 ≤ ∑ i∈Ico 83 303,runFastSpatial i :=
  @append_fast_cost 83 299 4 20870001315 1207640553 (by decide) prefix299 fast299

private theorem fast303 : 1396973654 ≤ fastSpatialGroup 303 4 := by decide +kernel

private theorem prefix307 : 23474615522 ≤ ∑ i∈Ico 83 307,runFastSpatial i :=
  @append_fast_cost 83 303 4 22077641868 1396973654 (by decide) prefix303 fast303

private theorem fast307 : 1392256762 ≤ fastSpatialGroup 307 4 := by decide +kernel

private theorem prefix311 : 24866872284 ≤ ∑ i∈Ico 83 311,runFastSpatial i :=
  @append_fast_cost 83 307 4 23474615522 1392256762 (by decide) prefix307 fast307

private theorem fast311 : 1382695790 ≤ fastSpatialGroup 311 4 := by decide +kernel

private theorem prefix315 : 26249568074 ≤ ∑ i∈Ico 83 315,runFastSpatial i :=
  @append_fast_cost 83 311 4 24866872284 1382695790 (by decide) prefix311 fast311

private theorem fast315 : 1926577328 ≤ fastSpatialGroup 315 4 := by decide +kernel

private theorem prefix319 : 28176145402 ≤ ∑ i∈Ico 83 319,runFastSpatial i :=
  @append_fast_cost 83 315 4 26249568074 1926577328 (by decide) prefix315 fast315

private theorem fast319 : 1911985571 ≤ fastSpatialGroup 319 4 := by decide +kernel

private theorem prefix323 : 30088130973 ≤ ∑ i∈Ico 83 323,runFastSpatial i :=
  @append_fast_cost 83 319 4 28176145402 1911985571 (by decide) prefix319 fast319

private theorem fast323 : 1900221392 ≤ fastSpatialGroup 323 4 := by decide +kernel

private theorem prefix327 : 31988352365 ≤ ∑ i∈Ico 83 327,runFastSpatial i :=
  @append_fast_cost 83 323 4 30088130973 1900221392 (by decide) prefix323 fast323

private theorem fast327 : 2284591880 ≤ fastSpatialGroup 327 4 := by decide +kernel

private theorem prefix331 : 34272944245 ≤ ∑ i∈Ico 83 331,runFastSpatial i :=
  @append_fast_cost 83 327 4 31988352365 2284591880 (by decide) prefix327 fast327

private theorem fast331 : 2645754842 ≤ fastSpatialGroup 331 4 := by decide +kernel

private theorem prefix335 : 36918699087 ≤ ∑ i∈Ico 83 335,runFastSpatial i :=
  @append_fast_cost 83 331 4 34272944245 2645754842 (by decide) prefix331 fast331

private theorem fast335 : 2672181200 ≤ fastSpatialGroup 335 4 := by decide +kernel

private theorem prefix339 : 39590880287 ≤ ∑ i∈Ico 83 339,runFastSpatial i :=
  @append_fast_cost 83 335 4 36918699087 2672181200 (by decide) prefix335 fast335

private theorem fast339 : 3416705852 ≤ fastSpatialGroup 339 4 := by decide +kernel

private theorem prefix343 : 43007586139 ≤ ∑ i∈Ico 83 343,runFastSpatial i :=
  @append_fast_cost 83 339 4 39590880287 3416705852 (by decide) prefix339 fast339

theorem runFastSpatial_total : 43000000000 ≤ ∑ i∈Ico 83 343,runFastSpatial i :=
  (by decide : 43000000000 ≤ 43007586139).trans prefix343

#print axioms runFastSpatial_total

end OppermannP2.D9Terminal.H744
