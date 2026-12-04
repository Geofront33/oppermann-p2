import FiveSharedRows146To441Rows146To151
import FiveSharedRows146To441Rows152To157
import FiveSharedRows146To441Rows158To163
import FiveSharedRows146To441Rows164To169
import FiveSharedRows146To441Rows170To175
import FiveSharedRows146To441Rows176To181
import FiveSharedRows146To441Rows182To187
import FiveSharedRows146To441Rows188To193
import FiveSharedRows146To441Rows194To199
import FiveSharedRows146To441Rows200To205
import FiveSharedRows146To441Rows206To211
import FiveSharedRows146To441Rows212To217
import FiveSharedRows146To441Rows218To223
import FiveSharedRows146To441Rows224To229
import FiveSharedRows146To441Rows230To235
import FiveSharedRows146To441Rows236To241
import FiveSharedRows146To441Rows242To247
import FiveSharedRows146To441Rows248To253
import FiveSharedRows146To441Rows254To259
import FiveSharedRows146To441Rows260To265
import FiveSharedRows146To441Rows266To271
import FiveSharedRows146To441Rows272To277
import FiveSharedRows146To441Rows278To283
import FiveSharedRows146To441Rows284To289
import FiveSharedRows146To441Rows290To295
import FiveSharedRows146To441Rows296To301
import FiveSharedRows146To441Rows302To307
import FiveSharedRows146To441Rows308To313
import FiveSharedRows146To441Rows314To319
import FiveSharedRows146To441Rows320To325
import FiveSharedRows146To441Rows326To331
import FiveSharedRows146To441Rows332To337
import FiveSharedRows146To441Rows338To343
import FiveSharedRows146To441Rows344To349
import FiveSharedRows146To441Rows350To355
import FiveSharedRows146To441Rows356To361
import FiveSharedRows146To441Rows362To367
import FiveSharedRows146To441Rows368To373
import FiveSharedRows146To441Rows374To379
import FiveSharedRows146To441Rows380To385
import FiveSharedRows146To441Rows386To391
import FiveSharedRows146To441Rows392To397
import FiveSharedRows146To441Rows398To403
import FiveSharedRows146To441Rows404To409
import FiveSharedRows146To441Rows410To415
import FiveSharedRows146To441Rows416To421
import FiveSharedRows146To441Rows422To427
import FiveSharedRows146To441Rows428To433
import FiveSharedRows146To441Rows434To439
import FiveSharedRows146To441Rows440To441
import OppermannP2.HalfTerminalFiveHorizonVerified
import FiveArchiveThrough2428

open OppermannP2 OppermannP2.HalfTerminalFive
open OppermannP2.HalfTerminalFive.SharedBatch
open Finset
open LegendreP2.Elementary (up)
open HalfTerminalQuadratic (centeredFee lowWord lowWordFromBank lowWord_eq_bank middleWord)
open private receiptWord from OppermannP2.HalfTerminalFiveMomentBudget

set_option Elab.async false
set_option maxRecDepth 90000
set_option maxHeartbeats 0
set_option exponentiation.threshold 200000000

namespace FiveSharedRows146To441

open private large from OppermannP2.HalfTerminalFiveHorizonVerified

theorem holdsAt {n : ℕ} (band : InFiniteScore 28320 29504 n) : HoldsAt n := by
  by_cases before146 : (n+1)^128≤2^28324
  · have inside : InFiniteScore 28320 28324 n := ⟨band.1, before146⟩
    exact Row146.holds inside (fun _ _ => FiveArchiveThrough2428.observed
      (large (i:=146) (by decide) inside) (by decide) inside)
  by_cases before147 : (n+1)^128≤2^28328
  · have inside : InFiniteScore 28324 28328 n := ⟨(lt_of_not_ge before146).le, before147⟩
    exact Row147.holds inside (fun _ _ => FiveArchiveThrough2428.observed
      (large (i:=147) (by decide) inside) (by decide) inside)
  by_cases before148 : (n+1)^128≤2^28332
  · have inside : InFiniteScore 28328 28332 n := ⟨(lt_of_not_ge before147).le, before148⟩
    exact Row148.holds inside (fun _ _ => FiveArchiveThrough2428.observed
      (large (i:=148) (by decide) inside) (by decide) inside)
  by_cases before149 : (n+1)^128≤2^28336
  · have inside : InFiniteScore 28332 28336 n := ⟨(lt_of_not_ge before148).le, before149⟩
    exact Row149.holds inside (fun _ _ => FiveArchiveThrough2428.observed
      (large (i:=149) (by decide) inside) (by decide) inside)
  by_cases before150 : (n+1)^128≤2^28340
  · have inside : InFiniteScore 28336 28340 n := ⟨(lt_of_not_ge before149).le, before150⟩
    exact Row150.holds inside (fun _ _ => FiveArchiveThrough2428.observed
      (large (i:=150) (by decide) inside) (by decide) inside)
  by_cases before151 : (n+1)^128≤2^28344
  · have inside : InFiniteScore 28340 28344 n := ⟨(lt_of_not_ge before150).le, before151⟩
    exact Row151.holds inside (fun _ _ => FiveArchiveThrough2428.observed
      (large (i:=151) (by decide) inside) (by decide) inside)
  by_cases before152 : (n+1)^128≤2^28348
  · have inside : InFiniteScore 28344 28348 n := ⟨(lt_of_not_ge before151).le, before152⟩
    exact Row152.holds inside (fun _ _ => FiveArchiveThrough2428.observed
      (large (i:=152) (by decide) inside) (by decide) inside)
  by_cases before153 : (n+1)^128≤2^28352
  · have inside : InFiniteScore 28348 28352 n := ⟨(lt_of_not_ge before152).le, before153⟩
    exact Row153.holds inside (fun _ _ => FiveArchiveThrough2428.observed
      (large (i:=153) (by decide) inside) (by decide) inside)
  by_cases before154 : (n+1)^128≤2^28356
  · have inside : InFiniteScore 28352 28356 n := ⟨(lt_of_not_ge before153).le, before154⟩
    exact Row154.holds inside (fun _ _ => FiveArchiveThrough2428.observed
      (large (i:=154) (by decide) inside) (by decide) inside)
  by_cases before155 : (n+1)^128≤2^28360
  · have inside : InFiniteScore 28356 28360 n := ⟨(lt_of_not_ge before154).le, before155⟩
    exact Row155.holds inside (fun _ _ => FiveArchiveThrough2428.observed
      (large (i:=155) (by decide) inside) (by decide) inside)
  by_cases before156 : (n+1)^128≤2^28364
  · have inside : InFiniteScore 28360 28364 n := ⟨(lt_of_not_ge before155).le, before156⟩
    exact Row156.holds inside (fun _ _ => FiveArchiveThrough2428.observed
      (large (i:=156) (by decide) inside) (by decide) inside)
  by_cases before157 : (n+1)^128≤2^28368
  · have inside : InFiniteScore 28364 28368 n := ⟨(lt_of_not_ge before156).le, before157⟩
    exact Row157.holds inside (fun _ _ => FiveArchiveThrough2428.observed
      (large (i:=157) (by decide) inside) (by decide) inside)
  by_cases before158 : (n+1)^128≤2^28372
  · have inside : InFiniteScore 28368 28372 n := ⟨(lt_of_not_ge before157).le, before158⟩
    exact Row158.holds inside (fun _ _ => FiveArchiveThrough2428.observed
      (large (i:=158) (by decide) inside) (by decide) inside)
  by_cases before159 : (n+1)^128≤2^28376
  · have inside : InFiniteScore 28372 28376 n := ⟨(lt_of_not_ge before158).le, before159⟩
    exact Row159.holds inside (fun _ _ => FiveArchiveThrough2428.observed
      (large (i:=159) (by decide) inside) (by decide) inside)
  by_cases before160 : (n+1)^128≤2^28380
  · have inside : InFiniteScore 28376 28380 n := ⟨(lt_of_not_ge before159).le, before160⟩
    exact Row160.holds inside (fun _ _ => FiveArchiveThrough2428.observed
      (large (i:=160) (by decide) inside) (by decide) inside)
  by_cases before161 : (n+1)^128≤2^28384
  · have inside : InFiniteScore 28380 28384 n := ⟨(lt_of_not_ge before160).le, before161⟩
    exact Row161.holds inside (fun _ _ => FiveArchiveThrough2428.observed
      (large (i:=161) (by decide) inside) (by decide) inside)
  by_cases before162 : (n+1)^128≤2^28388
  · have inside : InFiniteScore 28384 28388 n := ⟨(lt_of_not_ge before161).le, before162⟩
    exact Row162.holds inside (fun _ _ => FiveArchiveThrough2428.observed
      (large (i:=162) (by decide) inside) (by decide) inside)
  by_cases before163 : (n+1)^128≤2^28392
  · have inside : InFiniteScore 28388 28392 n := ⟨(lt_of_not_ge before162).le, before163⟩
    exact Row163.holds inside (fun _ _ => FiveArchiveThrough2428.observed
      (large (i:=163) (by decide) inside) (by decide) inside)
  by_cases before164 : (n+1)^128≤2^28396
  · have inside : InFiniteScore 28392 28396 n := ⟨(lt_of_not_ge before163).le, before164⟩
    exact Row164.holds inside (fun _ _ => FiveArchiveThrough2428.observed
      (large (i:=164) (by decide) inside) (by decide) inside)
  by_cases before165 : (n+1)^128≤2^28400
  · have inside : InFiniteScore 28396 28400 n := ⟨(lt_of_not_ge before164).le, before165⟩
    exact Row165.holds inside (fun _ _ => FiveArchiveThrough2428.observed
      (large (i:=165) (by decide) inside) (by decide) inside)
  by_cases before166 : (n+1)^128≤2^28404
  · have inside : InFiniteScore 28400 28404 n := ⟨(lt_of_not_ge before165).le, before166⟩
    exact Row166.holds inside (fun _ _ => FiveArchiveThrough2428.observed
      (large (i:=166) (by decide) inside) (by decide) inside)
  by_cases before167 : (n+1)^128≤2^28408
  · have inside : InFiniteScore 28404 28408 n := ⟨(lt_of_not_ge before166).le, before167⟩
    exact Row167.holds inside (fun _ _ => FiveArchiveThrough2428.observed
      (large (i:=167) (by decide) inside) (by decide) inside)
  by_cases before168 : (n+1)^128≤2^28412
  · have inside : InFiniteScore 28408 28412 n := ⟨(lt_of_not_ge before167).le, before168⟩
    exact Row168.holds inside (fun _ _ => FiveArchiveThrough2428.observed
      (large (i:=168) (by decide) inside) (by decide) inside)
  by_cases before169 : (n+1)^128≤2^28416
  · have inside : InFiniteScore 28412 28416 n := ⟨(lt_of_not_ge before168).le, before169⟩
    exact Row169.holds inside (fun _ _ => FiveArchiveThrough2428.observed
      (large (i:=169) (by decide) inside) (by decide) inside)
  by_cases before170 : (n+1)^128≤2^28420
  · have inside : InFiniteScore 28416 28420 n := ⟨(lt_of_not_ge before169).le, before170⟩
    exact Row170.holds inside (fun _ _ => FiveArchiveThrough2428.observed
      (large (i:=170) (by decide) inside) (by decide) inside)
  by_cases before171 : (n+1)^128≤2^28424
  · have inside : InFiniteScore 28420 28424 n := ⟨(lt_of_not_ge before170).le, before171⟩
    exact Row171.holds inside (fun _ _ => FiveArchiveThrough2428.observed
      (large (i:=171) (by decide) inside) (by decide) inside)
  by_cases before172 : (n+1)^128≤2^28428
  · have inside : InFiniteScore 28424 28428 n := ⟨(lt_of_not_ge before171).le, before172⟩
    exact Row172.holds inside (fun _ _ => FiveArchiveThrough2428.observed
      (large (i:=172) (by decide) inside) (by decide) inside)
  by_cases before173 : (n+1)^128≤2^28432
  · have inside : InFiniteScore 28428 28432 n := ⟨(lt_of_not_ge before172).le, before173⟩
    exact Row173.holds inside (fun _ _ => FiveArchiveThrough2428.observed
      (large (i:=173) (by decide) inside) (by decide) inside)
  by_cases before174 : (n+1)^128≤2^28436
  · have inside : InFiniteScore 28432 28436 n := ⟨(lt_of_not_ge before173).le, before174⟩
    exact Row174.holds inside (fun _ _ => FiveArchiveThrough2428.observed
      (large (i:=174) (by decide) inside) (by decide) inside)
  by_cases before175 : (n+1)^128≤2^28440
  · have inside : InFiniteScore 28436 28440 n := ⟨(lt_of_not_ge before174).le, before175⟩
    exact Row175.holds inside (fun _ _ => FiveArchiveThrough2428.observed
      (large (i:=175) (by decide) inside) (by decide) inside)
  by_cases before176 : (n+1)^128≤2^28444
  · have inside : InFiniteScore 28440 28444 n := ⟨(lt_of_not_ge before175).le, before176⟩
    exact Row176.holds inside (fun _ _ => FiveArchiveThrough2428.observed
      (large (i:=176) (by decide) inside) (by decide) inside)
  by_cases before177 : (n+1)^128≤2^28448
  · have inside : InFiniteScore 28444 28448 n := ⟨(lt_of_not_ge before176).le, before177⟩
    exact Row177.holds inside (fun _ _ => FiveArchiveThrough2428.observed
      (large (i:=177) (by decide) inside) (by decide) inside)
  by_cases before178 : (n+1)^128≤2^28452
  · have inside : InFiniteScore 28448 28452 n := ⟨(lt_of_not_ge before177).le, before178⟩
    exact Row178.holds inside (fun _ _ => FiveArchiveThrough2428.observed
      (large (i:=178) (by decide) inside) (by decide) inside)
  by_cases before179 : (n+1)^128≤2^28456
  · have inside : InFiniteScore 28452 28456 n := ⟨(lt_of_not_ge before178).le, before179⟩
    exact Row179.holds inside (fun _ _ => FiveArchiveThrough2428.observed
      (large (i:=179) (by decide) inside) (by decide) inside)
  by_cases before180 : (n+1)^128≤2^28460
  · have inside : InFiniteScore 28456 28460 n := ⟨(lt_of_not_ge before179).le, before180⟩
    exact Row180.holds inside (fun _ _ => FiveArchiveThrough2428.observed
      (large (i:=180) (by decide) inside) (by decide) inside)
  by_cases before181 : (n+1)^128≤2^28464
  · have inside : InFiniteScore 28460 28464 n := ⟨(lt_of_not_ge before180).le, before181⟩
    exact Row181.holds inside (fun _ _ => FiveArchiveThrough2428.observed
      (large (i:=181) (by decide) inside) (by decide) inside)
  by_cases before182 : (n+1)^128≤2^28468
  · have inside : InFiniteScore 28464 28468 n := ⟨(lt_of_not_ge before181).le, before182⟩
    exact Row182.holds inside (fun _ _ => FiveArchiveThrough2428.observed
      (large (i:=182) (by decide) inside) (by decide) inside)
  by_cases before183 : (n+1)^128≤2^28472
  · have inside : InFiniteScore 28468 28472 n := ⟨(lt_of_not_ge before182).le, before183⟩
    exact Row183.holds inside (fun _ _ => FiveArchiveThrough2428.observed
      (large (i:=183) (by decide) inside) (by decide) inside)
  by_cases before184 : (n+1)^128≤2^28476
  · have inside : InFiniteScore 28472 28476 n := ⟨(lt_of_not_ge before183).le, before184⟩
    exact Row184.holds inside (fun _ _ => FiveArchiveThrough2428.observed
      (large (i:=184) (by decide) inside) (by decide) inside)
  by_cases before185 : (n+1)^128≤2^28480
  · have inside : InFiniteScore 28476 28480 n := ⟨(lt_of_not_ge before184).le, before185⟩
    exact Row185.holds inside (fun _ _ => FiveArchiveThrough2428.observed
      (large (i:=185) (by decide) inside) (by decide) inside)
  by_cases before186 : (n+1)^128≤2^28484
  · have inside : InFiniteScore 28480 28484 n := ⟨(lt_of_not_ge before185).le, before186⟩
    exact Row186.holds inside (fun _ _ => FiveArchiveThrough2428.observed
      (large (i:=186) (by decide) inside) (by decide) inside)
  by_cases before187 : (n+1)^128≤2^28488
  · have inside : InFiniteScore 28484 28488 n := ⟨(lt_of_not_ge before186).le, before187⟩
    exact Row187.holds inside (fun _ _ => FiveArchiveThrough2428.observed
      (large (i:=187) (by decide) inside) (by decide) inside)
  by_cases before188 : (n+1)^128≤2^28492
  · have inside : InFiniteScore 28488 28492 n := ⟨(lt_of_not_ge before187).le, before188⟩
    exact Row188.holds inside (fun _ _ => FiveArchiveThrough2428.observed
      (large (i:=188) (by decide) inside) (by decide) inside)
  by_cases before189 : (n+1)^128≤2^28496
  · have inside : InFiniteScore 28492 28496 n := ⟨(lt_of_not_ge before188).le, before189⟩
    exact Row189.holds inside (fun _ _ => FiveArchiveThrough2428.observed
      (large (i:=189) (by decide) inside) (by decide) inside)
  by_cases before190 : (n+1)^128≤2^28500
  · have inside : InFiniteScore 28496 28500 n := ⟨(lt_of_not_ge before189).le, before190⟩
    exact Row190.holds inside (fun _ _ => FiveArchiveThrough2428.observed
      (large (i:=190) (by decide) inside) (by decide) inside)
  by_cases before191 : (n+1)^128≤2^28504
  · have inside : InFiniteScore 28500 28504 n := ⟨(lt_of_not_ge before190).le, before191⟩
    exact Row191.holds inside (fun _ _ => FiveArchiveThrough2428.observed
      (large (i:=191) (by decide) inside) (by decide) inside)
  by_cases before192 : (n+1)^128≤2^28508
  · have inside : InFiniteScore 28504 28508 n := ⟨(lt_of_not_ge before191).le, before192⟩
    exact Row192.holds inside (fun _ _ => FiveArchiveThrough2428.observed
      (large (i:=192) (by decide) inside) (by decide) inside)
  by_cases before193 : (n+1)^128≤2^28512
  · have inside : InFiniteScore 28508 28512 n := ⟨(lt_of_not_ge before192).le, before193⟩
    exact Row193.holds inside (fun _ _ => FiveArchiveThrough2428.observed
      (large (i:=193) (by decide) inside) (by decide) inside)
  by_cases before194 : (n+1)^128≤2^28516
  · have inside : InFiniteScore 28512 28516 n := ⟨(lt_of_not_ge before193).le, before194⟩
    exact Row194.holds inside (fun _ _ => FiveArchiveThrough2428.observed
      (large (i:=194) (by decide) inside) (by decide) inside)
  by_cases before195 : (n+1)^128≤2^28520
  · have inside : InFiniteScore 28516 28520 n := ⟨(lt_of_not_ge before194).le, before195⟩
    exact Row195.holds inside (fun _ _ => FiveArchiveThrough2428.observed
      (large (i:=195) (by decide) inside) (by decide) inside)
  by_cases before196 : (n+1)^128≤2^28524
  · have inside : InFiniteScore 28520 28524 n := ⟨(lt_of_not_ge before195).le, before196⟩
    exact Row196.holds inside (fun _ _ => FiveArchiveThrough2428.observed
      (large (i:=196) (by decide) inside) (by decide) inside)
  by_cases before197 : (n+1)^128≤2^28528
  · have inside : InFiniteScore 28524 28528 n := ⟨(lt_of_not_ge before196).le, before197⟩
    exact Row197.holds inside (fun _ _ => FiveArchiveThrough2428.observed
      (large (i:=197) (by decide) inside) (by decide) inside)
  by_cases before198 : (n+1)^128≤2^28532
  · have inside : InFiniteScore 28528 28532 n := ⟨(lt_of_not_ge before197).le, before198⟩
    exact Row198.holds inside (fun _ _ => FiveArchiveThrough2428.observed
      (large (i:=198) (by decide) inside) (by decide) inside)
  by_cases before199 : (n+1)^128≤2^28536
  · have inside : InFiniteScore 28532 28536 n := ⟨(lt_of_not_ge before198).le, before199⟩
    exact Row199.holds inside (fun _ _ => FiveArchiveThrough2428.observed
      (large (i:=199) (by decide) inside) (by decide) inside)
  by_cases before200 : (n+1)^128≤2^28540
  · have inside : InFiniteScore 28536 28540 n := ⟨(lt_of_not_ge before199).le, before200⟩
    exact Row200.holds inside (fun _ _ => FiveArchiveThrough2428.observed
      (large (i:=200) (by decide) inside) (by decide) inside)
  by_cases before201 : (n+1)^128≤2^28544
  · have inside : InFiniteScore 28540 28544 n := ⟨(lt_of_not_ge before200).le, before201⟩
    exact Row201.holds inside (fun _ _ => FiveArchiveThrough2428.observed
      (large (i:=201) (by decide) inside) (by decide) inside)
  by_cases before202 : (n+1)^128≤2^28548
  · have inside : InFiniteScore 28544 28548 n := ⟨(lt_of_not_ge before201).le, before202⟩
    exact Row202.holds inside (fun _ _ => FiveArchiveThrough2428.observed
      (large (i:=202) (by decide) inside) (by decide) inside)
  by_cases before203 : (n+1)^128≤2^28552
  · have inside : InFiniteScore 28548 28552 n := ⟨(lt_of_not_ge before202).le, before203⟩
    exact Row203.holds inside (fun _ _ => FiveArchiveThrough2428.observed
      (large (i:=203) (by decide) inside) (by decide) inside)
  by_cases before204 : (n+1)^128≤2^28556
  · have inside : InFiniteScore 28552 28556 n := ⟨(lt_of_not_ge before203).le, before204⟩
    exact Row204.holds inside (fun _ _ => FiveArchiveThrough2428.observed
      (large (i:=204) (by decide) inside) (by decide) inside)
  by_cases before205 : (n+1)^128≤2^28560
  · have inside : InFiniteScore 28556 28560 n := ⟨(lt_of_not_ge before204).le, before205⟩
    exact Row205.holds inside (fun _ _ => FiveArchiveThrough2428.observed
      (large (i:=205) (by decide) inside) (by decide) inside)
  by_cases before206 : (n+1)^128≤2^28564
  · have inside : InFiniteScore 28560 28564 n := ⟨(lt_of_not_ge before205).le, before206⟩
    exact Row206.holds inside (fun _ _ => FiveArchiveThrough2428.observed
      (large (i:=206) (by decide) inside) (by decide) inside)
  by_cases before207 : (n+1)^128≤2^28568
  · have inside : InFiniteScore 28564 28568 n := ⟨(lt_of_not_ge before206).le, before207⟩
    exact Row207.holds inside (fun _ _ => FiveArchiveThrough2428.observed
      (large (i:=207) (by decide) inside) (by decide) inside)
  by_cases before208 : (n+1)^128≤2^28572
  · have inside : InFiniteScore 28568 28572 n := ⟨(lt_of_not_ge before207).le, before208⟩
    exact Row208.holds inside (fun _ _ => FiveArchiveThrough2428.observed
      (large (i:=208) (by decide) inside) (by decide) inside)
  by_cases before209 : (n+1)^128≤2^28576
  · have inside : InFiniteScore 28572 28576 n := ⟨(lt_of_not_ge before208).le, before209⟩
    exact Row209.holds inside (fun _ _ => FiveArchiveThrough2428.observed
      (large (i:=209) (by decide) inside) (by decide) inside)
  by_cases before210 : (n+1)^128≤2^28580
  · have inside : InFiniteScore 28576 28580 n := ⟨(lt_of_not_ge before209).le, before210⟩
    exact Row210.holds inside (fun _ _ => FiveArchiveThrough2428.observed
      (large (i:=210) (by decide) inside) (by decide) inside)
  by_cases before211 : (n+1)^128≤2^28584
  · have inside : InFiniteScore 28580 28584 n := ⟨(lt_of_not_ge before210).le, before211⟩
    exact Row211.holds inside (fun _ _ => FiveArchiveThrough2428.observed
      (large (i:=211) (by decide) inside) (by decide) inside)
  by_cases before212 : (n+1)^128≤2^28588
  · have inside : InFiniteScore 28584 28588 n := ⟨(lt_of_not_ge before211).le, before212⟩
    exact Row212.holds inside (fun _ _ => FiveArchiveThrough2428.observed
      (large (i:=212) (by decide) inside) (by decide) inside)
  by_cases before213 : (n+1)^128≤2^28592
  · have inside : InFiniteScore 28588 28592 n := ⟨(lt_of_not_ge before212).le, before213⟩
    exact Row213.holds inside (fun _ _ => FiveArchiveThrough2428.observed
      (large (i:=213) (by decide) inside) (by decide) inside)
  by_cases before214 : (n+1)^128≤2^28596
  · have inside : InFiniteScore 28592 28596 n := ⟨(lt_of_not_ge before213).le, before214⟩
    exact Row214.holds inside (fun _ _ => FiveArchiveThrough2428.observed
      (large (i:=214) (by decide) inside) (by decide) inside)
  by_cases before215 : (n+1)^128≤2^28600
  · have inside : InFiniteScore 28596 28600 n := ⟨(lt_of_not_ge before214).le, before215⟩
    exact Row215.holds inside (fun _ _ => FiveArchiveThrough2428.observed
      (large (i:=215) (by decide) inside) (by decide) inside)
  by_cases before216 : (n+1)^128≤2^28604
  · have inside : InFiniteScore 28600 28604 n := ⟨(lt_of_not_ge before215).le, before216⟩
    exact Row216.holds inside (fun _ _ => FiveArchiveThrough2428.observed
      (large (i:=216) (by decide) inside) (by decide) inside)
  by_cases before217 : (n+1)^128≤2^28608
  · have inside : InFiniteScore 28604 28608 n := ⟨(lt_of_not_ge before216).le, before217⟩
    exact Row217.holds inside (fun _ _ => FiveArchiveThrough2428.observed
      (large (i:=217) (by decide) inside) (by decide) inside)
  by_cases before218 : (n+1)^128≤2^28612
  · have inside : InFiniteScore 28608 28612 n := ⟨(lt_of_not_ge before217).le, before218⟩
    exact Row218.holds inside (fun _ _ => FiveArchiveThrough2428.observed
      (large (i:=218) (by decide) inside) (by decide) inside)
  by_cases before219 : (n+1)^128≤2^28616
  · have inside : InFiniteScore 28612 28616 n := ⟨(lt_of_not_ge before218).le, before219⟩
    exact Row219.holds inside (fun _ _ => FiveArchiveThrough2428.observed
      (large (i:=219) (by decide) inside) (by decide) inside)
  by_cases before220 : (n+1)^128≤2^28620
  · have inside : InFiniteScore 28616 28620 n := ⟨(lt_of_not_ge before219).le, before220⟩
    exact Row220.holds inside (fun _ _ => FiveArchiveThrough2428.observed
      (large (i:=220) (by decide) inside) (by decide) inside)
  by_cases before221 : (n+1)^128≤2^28624
  · have inside : InFiniteScore 28620 28624 n := ⟨(lt_of_not_ge before220).le, before221⟩
    exact Row221.holds inside (fun _ _ => FiveArchiveThrough2428.observed
      (large (i:=221) (by decide) inside) (by decide) inside)
  by_cases before222 : (n+1)^128≤2^28628
  · have inside : InFiniteScore 28624 28628 n := ⟨(lt_of_not_ge before221).le, before222⟩
    exact Row222.holds inside (fun _ _ => FiveArchiveThrough2428.observed
      (large (i:=222) (by decide) inside) (by decide) inside)
  by_cases before223 : (n+1)^128≤2^28632
  · have inside : InFiniteScore 28628 28632 n := ⟨(lt_of_not_ge before222).le, before223⟩
    exact Row223.holds inside (fun _ _ => FiveArchiveThrough2428.observed
      (large (i:=223) (by decide) inside) (by decide) inside)
  by_cases before224 : (n+1)^128≤2^28636
  · have inside : InFiniteScore 28632 28636 n := ⟨(lt_of_not_ge before223).le, before224⟩
    exact Row224.holds inside (fun _ _ => FiveArchiveThrough2428.observed
      (large (i:=224) (by decide) inside) (by decide) inside)
  by_cases before225 : (n+1)^128≤2^28640
  · have inside : InFiniteScore 28636 28640 n := ⟨(lt_of_not_ge before224).le, before225⟩
    exact Row225.holds inside (fun _ _ => FiveArchiveThrough2428.observed
      (large (i:=225) (by decide) inside) (by decide) inside)
  by_cases before226 : (n+1)^128≤2^28644
  · have inside : InFiniteScore 28640 28644 n := ⟨(lt_of_not_ge before225).le, before226⟩
    exact Row226.holds inside (fun _ _ => FiveArchiveThrough2428.observed
      (large (i:=226) (by decide) inside) (by decide) inside)
  by_cases before227 : (n+1)^128≤2^28648
  · have inside : InFiniteScore 28644 28648 n := ⟨(lt_of_not_ge before226).le, before227⟩
    exact Row227.holds inside (fun _ _ => FiveArchiveThrough2428.observed
      (large (i:=227) (by decide) inside) (by decide) inside)
  by_cases before228 : (n+1)^128≤2^28652
  · have inside : InFiniteScore 28648 28652 n := ⟨(lt_of_not_ge before227).le, before228⟩
    exact Row228.holds inside (fun _ _ => FiveArchiveThrough2428.observed
      (large (i:=228) (by decide) inside) (by decide) inside)
  by_cases before229 : (n+1)^128≤2^28656
  · have inside : InFiniteScore 28652 28656 n := ⟨(lt_of_not_ge before228).le, before229⟩
    exact Row229.holds inside (fun _ _ => FiveArchiveThrough2428.observed
      (large (i:=229) (by decide) inside) (by decide) inside)
  by_cases before230 : (n+1)^128≤2^28660
  · have inside : InFiniteScore 28656 28660 n := ⟨(lt_of_not_ge before229).le, before230⟩
    exact Row230.holds inside (fun _ _ => FiveArchiveThrough2428.observed
      (large (i:=230) (by decide) inside) (by decide) inside)
  by_cases before231 : (n+1)^128≤2^28664
  · have inside : InFiniteScore 28660 28664 n := ⟨(lt_of_not_ge before230).le, before231⟩
    exact Row231.holds inside (fun _ _ => FiveArchiveThrough2428.observed
      (large (i:=231) (by decide) inside) (by decide) inside)
  by_cases before232 : (n+1)^128≤2^28668
  · have inside : InFiniteScore 28664 28668 n := ⟨(lt_of_not_ge before231).le, before232⟩
    exact Row232.holds inside (fun _ _ => FiveArchiveThrough2428.observed
      (large (i:=232) (by decide) inside) (by decide) inside)
  by_cases before233 : (n+1)^128≤2^28672
  · have inside : InFiniteScore 28668 28672 n := ⟨(lt_of_not_ge before232).le, before233⟩
    exact Row233.holds inside (fun _ _ => FiveArchiveThrough2428.observed
      (large (i:=233) (by decide) inside) (by decide) inside)
  by_cases before234 : (n+1)^128≤2^28676
  · have inside : InFiniteScore 28672 28676 n := ⟨(lt_of_not_ge before233).le, before234⟩
    exact Row234.holds inside (fun _ _ => FiveArchiveThrough2428.observed
      (large (i:=234) (by decide) inside) (by decide) inside)
  by_cases before235 : (n+1)^128≤2^28680
  · have inside : InFiniteScore 28676 28680 n := ⟨(lt_of_not_ge before234).le, before235⟩
    exact Row235.holds inside (fun _ _ => FiveArchiveThrough2428.observed
      (large (i:=235) (by decide) inside) (by decide) inside)
  by_cases before236 : (n+1)^128≤2^28684
  · have inside : InFiniteScore 28680 28684 n := ⟨(lt_of_not_ge before235).le, before236⟩
    exact Row236.holds inside (fun _ _ => FiveArchiveThrough2428.observed
      (large (i:=236) (by decide) inside) (by decide) inside)
  by_cases before237 : (n+1)^128≤2^28688
  · have inside : InFiniteScore 28684 28688 n := ⟨(lt_of_not_ge before236).le, before237⟩
    exact Row237.holds inside (fun _ _ => FiveArchiveThrough2428.observed
      (large (i:=237) (by decide) inside) (by decide) inside)
  by_cases before238 : (n+1)^128≤2^28692
  · have inside : InFiniteScore 28688 28692 n := ⟨(lt_of_not_ge before237).le, before238⟩
    exact Row238.holds inside (fun _ _ => FiveArchiveThrough2428.observed
      (large (i:=238) (by decide) inside) (by decide) inside)
  by_cases before239 : (n+1)^128≤2^28696
  · have inside : InFiniteScore 28692 28696 n := ⟨(lt_of_not_ge before238).le, before239⟩
    exact Row239.holds inside (fun _ _ => FiveArchiveThrough2428.observed
      (large (i:=239) (by decide) inside) (by decide) inside)
  by_cases before240 : (n+1)^128≤2^28700
  · have inside : InFiniteScore 28696 28700 n := ⟨(lt_of_not_ge before239).le, before240⟩
    exact Row240.holds inside (fun _ _ => FiveArchiveThrough2428.observed
      (large (i:=240) (by decide) inside) (by decide) inside)
  by_cases before241 : (n+1)^128≤2^28704
  · have inside : InFiniteScore 28700 28704 n := ⟨(lt_of_not_ge before240).le, before241⟩
    exact Row241.holds inside (fun _ _ => FiveArchiveThrough2428.observed
      (large (i:=241) (by decide) inside) (by decide) inside)
  by_cases before242 : (n+1)^128≤2^28708
  · have inside : InFiniteScore 28704 28708 n := ⟨(lt_of_not_ge before241).le, before242⟩
    exact Row242.holds inside (fun _ _ => FiveArchiveThrough2428.observed
      (large (i:=242) (by decide) inside) (by decide) inside)
  by_cases before243 : (n+1)^128≤2^28712
  · have inside : InFiniteScore 28708 28712 n := ⟨(lt_of_not_ge before242).le, before243⟩
    exact Row243.holds inside (fun _ _ => FiveArchiveThrough2428.observed
      (large (i:=243) (by decide) inside) (by decide) inside)
  by_cases before244 : (n+1)^128≤2^28716
  · have inside : InFiniteScore 28712 28716 n := ⟨(lt_of_not_ge before243).le, before244⟩
    exact Row244.holds inside (fun _ _ => FiveArchiveThrough2428.observed
      (large (i:=244) (by decide) inside) (by decide) inside)
  by_cases before245 : (n+1)^128≤2^28720
  · have inside : InFiniteScore 28716 28720 n := ⟨(lt_of_not_ge before244).le, before245⟩
    exact Row245.holds inside (fun _ _ => FiveArchiveThrough2428.observed
      (large (i:=245) (by decide) inside) (by decide) inside)
  by_cases before246 : (n+1)^128≤2^28724
  · have inside : InFiniteScore 28720 28724 n := ⟨(lt_of_not_ge before245).le, before246⟩
    exact Row246.holds inside (fun _ _ => FiveArchiveThrough2428.observed
      (large (i:=246) (by decide) inside) (by decide) inside)
  by_cases before247 : (n+1)^128≤2^28728
  · have inside : InFiniteScore 28724 28728 n := ⟨(lt_of_not_ge before246).le, before247⟩
    exact Row247.holds inside (fun _ _ => FiveArchiveThrough2428.observed
      (large (i:=247) (by decide) inside) (by decide) inside)
  by_cases before248 : (n+1)^128≤2^28732
  · have inside : InFiniteScore 28728 28732 n := ⟨(lt_of_not_ge before247).le, before248⟩
    exact Row248.holds inside (fun _ _ => FiveArchiveThrough2428.observed
      (large (i:=248) (by decide) inside) (by decide) inside)
  by_cases before249 : (n+1)^128≤2^28736
  · have inside : InFiniteScore 28732 28736 n := ⟨(lt_of_not_ge before248).le, before249⟩
    exact Row249.holds inside (fun _ _ => FiveArchiveThrough2428.observed
      (large (i:=249) (by decide) inside) (by decide) inside)
  by_cases before250 : (n+1)^128≤2^28740
  · have inside : InFiniteScore 28736 28740 n := ⟨(lt_of_not_ge before249).le, before250⟩
    exact Row250.holds inside (fun _ _ => FiveArchiveThrough2428.observed
      (large (i:=250) (by decide) inside) (by decide) inside)
  by_cases before251 : (n+1)^128≤2^28744
  · have inside : InFiniteScore 28740 28744 n := ⟨(lt_of_not_ge before250).le, before251⟩
    exact Row251.holds inside (fun _ _ => FiveArchiveThrough2428.observed
      (large (i:=251) (by decide) inside) (by decide) inside)
  by_cases before252 : (n+1)^128≤2^28748
  · have inside : InFiniteScore 28744 28748 n := ⟨(lt_of_not_ge before251).le, before252⟩
    exact Row252.holds inside (fun _ _ => FiveArchiveThrough2428.observed
      (large (i:=252) (by decide) inside) (by decide) inside)
  by_cases before253 : (n+1)^128≤2^28752
  · have inside : InFiniteScore 28748 28752 n := ⟨(lt_of_not_ge before252).le, before253⟩
    exact Row253.holds inside (fun _ _ => FiveArchiveThrough2428.observed
      (large (i:=253) (by decide) inside) (by decide) inside)
  by_cases before254 : (n+1)^128≤2^28756
  · have inside : InFiniteScore 28752 28756 n := ⟨(lt_of_not_ge before253).le, before254⟩
    exact Row254.holds inside (fun _ _ => FiveArchiveThrough2428.observed
      (large (i:=254) (by decide) inside) (by decide) inside)
  by_cases before255 : (n+1)^128≤2^28760
  · have inside : InFiniteScore 28756 28760 n := ⟨(lt_of_not_ge before254).le, before255⟩
    exact Row255.holds inside (fun _ _ => FiveArchiveThrough2428.observed
      (large (i:=255) (by decide) inside) (by decide) inside)
  by_cases before256 : (n+1)^128≤2^28764
  · have inside : InFiniteScore 28760 28764 n := ⟨(lt_of_not_ge before255).le, before256⟩
    exact Row256.holds inside (fun _ _ => FiveArchiveThrough2428.observed
      (large (i:=256) (by decide) inside) (by decide) inside)
  by_cases before257 : (n+1)^128≤2^28768
  · have inside : InFiniteScore 28764 28768 n := ⟨(lt_of_not_ge before256).le, before257⟩
    exact Row257.holds inside (fun _ _ => FiveArchiveThrough2428.observed
      (large (i:=257) (by decide) inside) (by decide) inside)
  by_cases before258 : (n+1)^128≤2^28772
  · have inside : InFiniteScore 28768 28772 n := ⟨(lt_of_not_ge before257).le, before258⟩
    exact Row258.holds inside (fun _ _ => FiveArchiveThrough2428.observed
      (large (i:=258) (by decide) inside) (by decide) inside)
  by_cases before259 : (n+1)^128≤2^28776
  · have inside : InFiniteScore 28772 28776 n := ⟨(lt_of_not_ge before258).le, before259⟩
    exact Row259.holds inside (fun _ _ => FiveArchiveThrough2428.observed
      (large (i:=259) (by decide) inside) (by decide) inside)
  by_cases before260 : (n+1)^128≤2^28780
  · have inside : InFiniteScore 28776 28780 n := ⟨(lt_of_not_ge before259).le, before260⟩
    exact Row260.holds inside (fun _ _ => FiveArchiveThrough2428.observed
      (large (i:=260) (by decide) inside) (by decide) inside)
  by_cases before261 : (n+1)^128≤2^28784
  · have inside : InFiniteScore 28780 28784 n := ⟨(lt_of_not_ge before260).le, before261⟩
    exact Row261.holds inside (fun _ _ => FiveArchiveThrough2428.observed
      (large (i:=261) (by decide) inside) (by decide) inside)
  by_cases before262 : (n+1)^128≤2^28788
  · have inside : InFiniteScore 28784 28788 n := ⟨(lt_of_not_ge before261).le, before262⟩
    exact Row262.holds inside (fun _ _ => FiveArchiveThrough2428.observed
      (large (i:=262) (by decide) inside) (by decide) inside)
  by_cases before263 : (n+1)^128≤2^28792
  · have inside : InFiniteScore 28788 28792 n := ⟨(lt_of_not_ge before262).le, before263⟩
    exact Row263.holds inside (fun _ _ => FiveArchiveThrough2428.observed
      (large (i:=263) (by decide) inside) (by decide) inside)
  by_cases before264 : (n+1)^128≤2^28796
  · have inside : InFiniteScore 28792 28796 n := ⟨(lt_of_not_ge before263).le, before264⟩
    exact Row264.holds inside (fun _ _ => FiveArchiveThrough2428.observed
      (large (i:=264) (by decide) inside) (by decide) inside)
  by_cases before265 : (n+1)^128≤2^28800
  · have inside : InFiniteScore 28796 28800 n := ⟨(lt_of_not_ge before264).le, before265⟩
    exact Row265.holds inside (fun _ _ => FiveArchiveThrough2428.observed
      (large (i:=265) (by decide) inside) (by decide) inside)
  by_cases before266 : (n+1)^128≤2^28804
  · have inside : InFiniteScore 28800 28804 n := ⟨(lt_of_not_ge before265).le, before266⟩
    exact Row266.holds inside (fun _ _ => FiveArchiveThrough2428.observed
      (large (i:=266) (by decide) inside) (by decide) inside)
  by_cases before267 : (n+1)^128≤2^28808
  · have inside : InFiniteScore 28804 28808 n := ⟨(lt_of_not_ge before266).le, before267⟩
    exact Row267.holds inside (fun _ _ => FiveArchiveThrough2428.observed
      (large (i:=267) (by decide) inside) (by decide) inside)
  by_cases before268 : (n+1)^128≤2^28812
  · have inside : InFiniteScore 28808 28812 n := ⟨(lt_of_not_ge before267).le, before268⟩
    exact Row268.holds inside (fun _ _ => FiveArchiveThrough2428.observed
      (large (i:=268) (by decide) inside) (by decide) inside)
  by_cases before269 : (n+1)^128≤2^28816
  · have inside : InFiniteScore 28812 28816 n := ⟨(lt_of_not_ge before268).le, before269⟩
    exact Row269.holds inside (fun _ _ => FiveArchiveThrough2428.observed
      (large (i:=269) (by decide) inside) (by decide) inside)
  by_cases before270 : (n+1)^128≤2^28820
  · have inside : InFiniteScore 28816 28820 n := ⟨(lt_of_not_ge before269).le, before270⟩
    exact Row270.holds inside (fun _ _ => FiveArchiveThrough2428.observed
      (large (i:=270) (by decide) inside) (by decide) inside)
  by_cases before271 : (n+1)^128≤2^28824
  · have inside : InFiniteScore 28820 28824 n := ⟨(lt_of_not_ge before270).le, before271⟩
    exact Row271.holds inside (fun _ _ => FiveArchiveThrough2428.observed
      (large (i:=271) (by decide) inside) (by decide) inside)
  by_cases before272 : (n+1)^128≤2^28828
  · have inside : InFiniteScore 28824 28828 n := ⟨(lt_of_not_ge before271).le, before272⟩
    exact Row272.holds inside (fun _ _ => FiveArchiveThrough2428.observed
      (large (i:=272) (by decide) inside) (by decide) inside)
  by_cases before273 : (n+1)^128≤2^28832
  · have inside : InFiniteScore 28828 28832 n := ⟨(lt_of_not_ge before272).le, before273⟩
    exact Row273.holds inside (fun _ _ => FiveArchiveThrough2428.observed
      (large (i:=273) (by decide) inside) (by decide) inside)
  by_cases before274 : (n+1)^128≤2^28836
  · have inside : InFiniteScore 28832 28836 n := ⟨(lt_of_not_ge before273).le, before274⟩
    exact Row274.holds inside (fun _ _ => FiveArchiveThrough2428.observed
      (large (i:=274) (by decide) inside) (by decide) inside)
  by_cases before275 : (n+1)^128≤2^28840
  · have inside : InFiniteScore 28836 28840 n := ⟨(lt_of_not_ge before274).le, before275⟩
    exact Row275.holds inside (fun _ _ => FiveArchiveThrough2428.observed
      (large (i:=275) (by decide) inside) (by decide) inside)
  by_cases before276 : (n+1)^128≤2^28844
  · have inside : InFiniteScore 28840 28844 n := ⟨(lt_of_not_ge before275).le, before276⟩
    exact Row276.holds inside (fun _ _ => FiveArchiveThrough2428.observed
      (large (i:=276) (by decide) inside) (by decide) inside)
  by_cases before277 : (n+1)^128≤2^28848
  · have inside : InFiniteScore 28844 28848 n := ⟨(lt_of_not_ge before276).le, before277⟩
    exact Row277.holds inside (fun _ _ => FiveArchiveThrough2428.observed
      (large (i:=277) (by decide) inside) (by decide) inside)
  by_cases before278 : (n+1)^128≤2^28852
  · have inside : InFiniteScore 28848 28852 n := ⟨(lt_of_not_ge before277).le, before278⟩
    exact Row278.holds inside (fun _ _ => FiveArchiveThrough2428.observed
      (large (i:=278) (by decide) inside) (by decide) inside)
  by_cases before279 : (n+1)^128≤2^28856
  · have inside : InFiniteScore 28852 28856 n := ⟨(lt_of_not_ge before278).le, before279⟩
    exact Row279.holds inside (fun _ _ => FiveArchiveThrough2428.observed
      (large (i:=279) (by decide) inside) (by decide) inside)
  by_cases before280 : (n+1)^128≤2^28860
  · have inside : InFiniteScore 28856 28860 n := ⟨(lt_of_not_ge before279).le, before280⟩
    exact Row280.holds inside (fun _ _ => FiveArchiveThrough2428.observed
      (large (i:=280) (by decide) inside) (by decide) inside)
  by_cases before281 : (n+1)^128≤2^28864
  · have inside : InFiniteScore 28860 28864 n := ⟨(lt_of_not_ge before280).le, before281⟩
    exact Row281.holds inside (fun _ _ => FiveArchiveThrough2428.observed
      (large (i:=281) (by decide) inside) (by decide) inside)
  by_cases before282 : (n+1)^128≤2^28868
  · have inside : InFiniteScore 28864 28868 n := ⟨(lt_of_not_ge before281).le, before282⟩
    exact Row282.holds inside (fun _ _ => FiveArchiveThrough2428.observed
      (large (i:=282) (by decide) inside) (by decide) inside)
  by_cases before283 : (n+1)^128≤2^28872
  · have inside : InFiniteScore 28868 28872 n := ⟨(lt_of_not_ge before282).le, before283⟩
    exact Row283.holds inside (fun _ _ => FiveArchiveThrough2428.observed
      (large (i:=283) (by decide) inside) (by decide) inside)
  by_cases before284 : (n+1)^128≤2^28876
  · have inside : InFiniteScore 28872 28876 n := ⟨(lt_of_not_ge before283).le, before284⟩
    exact Row284.holds inside (fun _ _ => FiveArchiveThrough2428.observed
      (large (i:=284) (by decide) inside) (by decide) inside)
  by_cases before285 : (n+1)^128≤2^28880
  · have inside : InFiniteScore 28876 28880 n := ⟨(lt_of_not_ge before284).le, before285⟩
    exact Row285.holds inside (fun _ _ => FiveArchiveThrough2428.observed
      (large (i:=285) (by decide) inside) (by decide) inside)
  by_cases before286 : (n+1)^128≤2^28884
  · have inside : InFiniteScore 28880 28884 n := ⟨(lt_of_not_ge before285).le, before286⟩
    exact Row286.holds inside (fun _ _ => FiveArchiveThrough2428.observed
      (large (i:=286) (by decide) inside) (by decide) inside)
  by_cases before287 : (n+1)^128≤2^28888
  · have inside : InFiniteScore 28884 28888 n := ⟨(lt_of_not_ge before286).le, before287⟩
    exact Row287.holds inside (fun _ _ => FiveArchiveThrough2428.observed
      (large (i:=287) (by decide) inside) (by decide) inside)
  by_cases before288 : (n+1)^128≤2^28892
  · have inside : InFiniteScore 28888 28892 n := ⟨(lt_of_not_ge before287).le, before288⟩
    exact Row288.holds inside (fun _ _ => FiveArchiveThrough2428.observed
      (large (i:=288) (by decide) inside) (by decide) inside)
  by_cases before289 : (n+1)^128≤2^28896
  · have inside : InFiniteScore 28892 28896 n := ⟨(lt_of_not_ge before288).le, before289⟩
    exact Row289.holds inside (fun _ _ => FiveArchiveThrough2428.observed
      (large (i:=289) (by decide) inside) (by decide) inside)
  by_cases before290 : (n+1)^128≤2^28900
  · have inside : InFiniteScore 28896 28900 n := ⟨(lt_of_not_ge before289).le, before290⟩
    exact Row290.holds inside (fun _ _ => FiveArchiveThrough2428.observed
      (large (i:=290) (by decide) inside) (by decide) inside)
  by_cases before291 : (n+1)^128≤2^28904
  · have inside : InFiniteScore 28900 28904 n := ⟨(lt_of_not_ge before290).le, before291⟩
    exact Row291.holds inside (fun _ _ => FiveArchiveThrough2428.observed
      (large (i:=291) (by decide) inside) (by decide) inside)
  by_cases before292 : (n+1)^128≤2^28908
  · have inside : InFiniteScore 28904 28908 n := ⟨(lt_of_not_ge before291).le, before292⟩
    exact Row292.holds inside (fun _ _ => FiveArchiveThrough2428.observed
      (large (i:=292) (by decide) inside) (by decide) inside)
  by_cases before293 : (n+1)^128≤2^28912
  · have inside : InFiniteScore 28908 28912 n := ⟨(lt_of_not_ge before292).le, before293⟩
    exact Row293.holds inside (fun _ _ => FiveArchiveThrough2428.observed
      (large (i:=293) (by decide) inside) (by decide) inside)
  by_cases before294 : (n+1)^128≤2^28916
  · have inside : InFiniteScore 28912 28916 n := ⟨(lt_of_not_ge before293).le, before294⟩
    exact Row294.holds inside (fun _ _ => FiveArchiveThrough2428.observed
      (large (i:=294) (by decide) inside) (by decide) inside)
  by_cases before295 : (n+1)^128≤2^28920
  · have inside : InFiniteScore 28916 28920 n := ⟨(lt_of_not_ge before294).le, before295⟩
    exact Row295.holds inside (fun _ _ => FiveArchiveThrough2428.observed
      (large (i:=295) (by decide) inside) (by decide) inside)
  by_cases before296 : (n+1)^128≤2^28924
  · have inside : InFiniteScore 28920 28924 n := ⟨(lt_of_not_ge before295).le, before296⟩
    exact Row296.holds inside (fun _ _ => FiveArchiveThrough2428.observed
      (large (i:=296) (by decide) inside) (by decide) inside)
  by_cases before297 : (n+1)^128≤2^28928
  · have inside : InFiniteScore 28924 28928 n := ⟨(lt_of_not_ge before296).le, before297⟩
    exact Row297.holds inside (fun _ _ => FiveArchiveThrough2428.observed
      (large (i:=297) (by decide) inside) (by decide) inside)
  by_cases before298 : (n+1)^128≤2^28932
  · have inside : InFiniteScore 28928 28932 n := ⟨(lt_of_not_ge before297).le, before298⟩
    exact Row298.holds inside (fun _ _ => FiveArchiveThrough2428.observed
      (large (i:=298) (by decide) inside) (by decide) inside)
  by_cases before299 : (n+1)^128≤2^28936
  · have inside : InFiniteScore 28932 28936 n := ⟨(lt_of_not_ge before298).le, before299⟩
    exact Row299.holds inside (fun _ _ => FiveArchiveThrough2428.observed
      (large (i:=299) (by decide) inside) (by decide) inside)
  by_cases before300 : (n+1)^128≤2^28940
  · have inside : InFiniteScore 28936 28940 n := ⟨(lt_of_not_ge before299).le, before300⟩
    exact Row300.holds inside (fun _ _ => FiveArchiveThrough2428.observed
      (large (i:=300) (by decide) inside) (by decide) inside)
  by_cases before301 : (n+1)^128≤2^28944
  · have inside : InFiniteScore 28940 28944 n := ⟨(lt_of_not_ge before300).le, before301⟩
    exact Row301.holds inside (fun _ _ => FiveArchiveThrough2428.observed
      (large (i:=301) (by decide) inside) (by decide) inside)
  by_cases before302 : (n+1)^128≤2^28948
  · have inside : InFiniteScore 28944 28948 n := ⟨(lt_of_not_ge before301).le, before302⟩
    exact Row302.holds inside (fun _ _ => FiveArchiveThrough2428.observed
      (large (i:=302) (by decide) inside) (by decide) inside)
  by_cases before303 : (n+1)^128≤2^28952
  · have inside : InFiniteScore 28948 28952 n := ⟨(lt_of_not_ge before302).le, before303⟩
    exact Row303.holds inside (fun _ _ => FiveArchiveThrough2428.observed
      (large (i:=303) (by decide) inside) (by decide) inside)
  by_cases before304 : (n+1)^128≤2^28956
  · have inside : InFiniteScore 28952 28956 n := ⟨(lt_of_not_ge before303).le, before304⟩
    exact Row304.holds inside (fun _ _ => FiveArchiveThrough2428.observed
      (large (i:=304) (by decide) inside) (by decide) inside)
  by_cases before305 : (n+1)^128≤2^28960
  · have inside : InFiniteScore 28956 28960 n := ⟨(lt_of_not_ge before304).le, before305⟩
    exact Row305.holds inside (fun _ _ => FiveArchiveThrough2428.observed
      (large (i:=305) (by decide) inside) (by decide) inside)
  by_cases before306 : (n+1)^128≤2^28964
  · have inside : InFiniteScore 28960 28964 n := ⟨(lt_of_not_ge before305).le, before306⟩
    exact Row306.holds inside (fun _ _ => FiveArchiveThrough2428.observed
      (large (i:=306) (by decide) inside) (by decide) inside)
  by_cases before307 : (n+1)^128≤2^28968
  · have inside : InFiniteScore 28964 28968 n := ⟨(lt_of_not_ge before306).le, before307⟩
    exact Row307.holds inside (fun _ _ => FiveArchiveThrough2428.observed
      (large (i:=307) (by decide) inside) (by decide) inside)
  by_cases before308 : (n+1)^128≤2^28972
  · have inside : InFiniteScore 28968 28972 n := ⟨(lt_of_not_ge before307).le, before308⟩
    exact Row308.holds inside (fun _ _ => FiveArchiveThrough2428.observed
      (large (i:=308) (by decide) inside) (by decide) inside)
  by_cases before309 : (n+1)^128≤2^28976
  · have inside : InFiniteScore 28972 28976 n := ⟨(lt_of_not_ge before308).le, before309⟩
    exact Row309.holds inside (fun _ _ => FiveArchiveThrough2428.observed
      (large (i:=309) (by decide) inside) (by decide) inside)
  by_cases before310 : (n+1)^128≤2^28980
  · have inside : InFiniteScore 28976 28980 n := ⟨(lt_of_not_ge before309).le, before310⟩
    exact Row310.holds inside (fun _ _ => FiveArchiveThrough2428.observed
      (large (i:=310) (by decide) inside) (by decide) inside)
  by_cases before311 : (n+1)^128≤2^28984
  · have inside : InFiniteScore 28980 28984 n := ⟨(lt_of_not_ge before310).le, before311⟩
    exact Row311.holds inside (fun _ _ => FiveArchiveThrough2428.observed
      (large (i:=311) (by decide) inside) (by decide) inside)
  by_cases before312 : (n+1)^128≤2^28988
  · have inside : InFiniteScore 28984 28988 n := ⟨(lt_of_not_ge before311).le, before312⟩
    exact Row312.holds inside (fun _ _ => FiveArchiveThrough2428.observed
      (large (i:=312) (by decide) inside) (by decide) inside)
  by_cases before313 : (n+1)^128≤2^28992
  · have inside : InFiniteScore 28988 28992 n := ⟨(lt_of_not_ge before312).le, before313⟩
    exact Row313.holds inside (fun _ _ => FiveArchiveThrough2428.observed
      (large (i:=313) (by decide) inside) (by decide) inside)
  by_cases before314 : (n+1)^128≤2^28996
  · have inside : InFiniteScore 28992 28996 n := ⟨(lt_of_not_ge before313).le, before314⟩
    exact Row314.holds inside (fun _ _ => FiveArchiveThrough2428.observed
      (large (i:=314) (by decide) inside) (by decide) inside)
  by_cases before315 : (n+1)^128≤2^29000
  · have inside : InFiniteScore 28996 29000 n := ⟨(lt_of_not_ge before314).le, before315⟩
    exact Row315.holds inside (fun _ _ => FiveArchiveThrough2428.observed
      (large (i:=315) (by decide) inside) (by decide) inside)
  by_cases before316 : (n+1)^128≤2^29004
  · have inside : InFiniteScore 29000 29004 n := ⟨(lt_of_not_ge before315).le, before316⟩
    exact Row316.holds inside (fun _ _ => FiveArchiveThrough2428.observed
      (large (i:=316) (by decide) inside) (by decide) inside)
  by_cases before317 : (n+1)^128≤2^29008
  · have inside : InFiniteScore 29004 29008 n := ⟨(lt_of_not_ge before316).le, before317⟩
    exact Row317.holds inside (fun _ _ => FiveArchiveThrough2428.observed
      (large (i:=317) (by decide) inside) (by decide) inside)
  by_cases before318 : (n+1)^128≤2^29012
  · have inside : InFiniteScore 29008 29012 n := ⟨(lt_of_not_ge before317).le, before318⟩
    exact Row318.holds inside (fun _ _ => FiveArchiveThrough2428.observed
      (large (i:=318) (by decide) inside) (by decide) inside)
  by_cases before319 : (n+1)^128≤2^29016
  · have inside : InFiniteScore 29012 29016 n := ⟨(lt_of_not_ge before318).le, before319⟩
    exact Row319.holds inside (fun _ _ => FiveArchiveThrough2428.observed
      (large (i:=319) (by decide) inside) (by decide) inside)
  by_cases before320 : (n+1)^128≤2^29020
  · have inside : InFiniteScore 29016 29020 n := ⟨(lt_of_not_ge before319).le, before320⟩
    exact Row320.holds inside (fun _ _ => FiveArchiveThrough2428.observed
      (large (i:=320) (by decide) inside) (by decide) inside)
  by_cases before321 : (n+1)^128≤2^29024
  · have inside : InFiniteScore 29020 29024 n := ⟨(lt_of_not_ge before320).le, before321⟩
    exact Row321.holds inside (fun _ _ => FiveArchiveThrough2428.observed
      (large (i:=321) (by decide) inside) (by decide) inside)
  by_cases before322 : (n+1)^128≤2^29028
  · have inside : InFiniteScore 29024 29028 n := ⟨(lt_of_not_ge before321).le, before322⟩
    exact Row322.holds inside (fun _ _ => FiveArchiveThrough2428.observed
      (large (i:=322) (by decide) inside) (by decide) inside)
  by_cases before323 : (n+1)^128≤2^29032
  · have inside : InFiniteScore 29028 29032 n := ⟨(lt_of_not_ge before322).le, before323⟩
    exact Row323.holds inside (fun _ _ => FiveArchiveThrough2428.observed
      (large (i:=323) (by decide) inside) (by decide) inside)
  by_cases before324 : (n+1)^128≤2^29036
  · have inside : InFiniteScore 29032 29036 n := ⟨(lt_of_not_ge before323).le, before324⟩
    exact Row324.holds inside (fun _ _ => FiveArchiveThrough2428.observed
      (large (i:=324) (by decide) inside) (by decide) inside)
  by_cases before325 : (n+1)^128≤2^29040
  · have inside : InFiniteScore 29036 29040 n := ⟨(lt_of_not_ge before324).le, before325⟩
    exact Row325.holds inside (fun _ _ => FiveArchiveThrough2428.observed
      (large (i:=325) (by decide) inside) (by decide) inside)
  by_cases before326 : (n+1)^128≤2^29044
  · have inside : InFiniteScore 29040 29044 n := ⟨(lt_of_not_ge before325).le, before326⟩
    exact Row326.holds inside (fun _ _ => FiveArchiveThrough2428.observed
      (large (i:=326) (by decide) inside) (by decide) inside)
  by_cases before327 : (n+1)^128≤2^29048
  · have inside : InFiniteScore 29044 29048 n := ⟨(lt_of_not_ge before326).le, before327⟩
    exact Row327.holds inside (fun _ _ => FiveArchiveThrough2428.observed
      (large (i:=327) (by decide) inside) (by decide) inside)
  by_cases before328 : (n+1)^128≤2^29052
  · have inside : InFiniteScore 29048 29052 n := ⟨(lt_of_not_ge before327).le, before328⟩
    exact Row328.holds inside (fun _ _ => FiveArchiveThrough2428.observed
      (large (i:=328) (by decide) inside) (by decide) inside)
  by_cases before329 : (n+1)^128≤2^29056
  · have inside : InFiniteScore 29052 29056 n := ⟨(lt_of_not_ge before328).le, before329⟩
    exact Row329.holds inside (fun _ _ => FiveArchiveThrough2428.observed
      (large (i:=329) (by decide) inside) (by decide) inside)
  by_cases before330 : (n+1)^128≤2^29060
  · have inside : InFiniteScore 29056 29060 n := ⟨(lt_of_not_ge before329).le, before330⟩
    exact Row330.holds inside (fun _ _ => FiveArchiveThrough2428.observed
      (large (i:=330) (by decide) inside) (by decide) inside)
  by_cases before331 : (n+1)^128≤2^29064
  · have inside : InFiniteScore 29060 29064 n := ⟨(lt_of_not_ge before330).le, before331⟩
    exact Row331.holds inside (fun _ _ => FiveArchiveThrough2428.observed
      (large (i:=331) (by decide) inside) (by decide) inside)
  by_cases before332 : (n+1)^128≤2^29068
  · have inside : InFiniteScore 29064 29068 n := ⟨(lt_of_not_ge before331).le, before332⟩
    exact Row332.holds inside (fun _ _ => FiveArchiveThrough2428.observed
      (large (i:=332) (by decide) inside) (by decide) inside)
  by_cases before333 : (n+1)^128≤2^29072
  · have inside : InFiniteScore 29068 29072 n := ⟨(lt_of_not_ge before332).le, before333⟩
    exact Row333.holds inside (fun _ _ => FiveArchiveThrough2428.observed
      (large (i:=333) (by decide) inside) (by decide) inside)
  by_cases before334 : (n+1)^128≤2^29076
  · have inside : InFiniteScore 29072 29076 n := ⟨(lt_of_not_ge before333).le, before334⟩
    exact Row334.holds inside (fun _ _ => FiveArchiveThrough2428.observed
      (large (i:=334) (by decide) inside) (by decide) inside)
  by_cases before335 : (n+1)^128≤2^29080
  · have inside : InFiniteScore 29076 29080 n := ⟨(lt_of_not_ge before334).le, before335⟩
    exact Row335.holds inside (fun _ _ => FiveArchiveThrough2428.observed
      (large (i:=335) (by decide) inside) (by decide) inside)
  by_cases before336 : (n+1)^128≤2^29084
  · have inside : InFiniteScore 29080 29084 n := ⟨(lt_of_not_ge before335).le, before336⟩
    exact Row336.holds inside (fun _ _ => FiveArchiveThrough2428.observed
      (large (i:=336) (by decide) inside) (by decide) inside)
  by_cases before337 : (n+1)^128≤2^29088
  · have inside : InFiniteScore 29084 29088 n := ⟨(lt_of_not_ge before336).le, before337⟩
    exact Row337.holds inside (fun _ _ => FiveArchiveThrough2428.observed
      (large (i:=337) (by decide) inside) (by decide) inside)
  by_cases before338 : (n+1)^128≤2^29092
  · have inside : InFiniteScore 29088 29092 n := ⟨(lt_of_not_ge before337).le, before338⟩
    exact Row338.holds inside (fun _ _ => FiveArchiveThrough2428.observed
      (large (i:=338) (by decide) inside) (by decide) inside)
  by_cases before339 : (n+1)^128≤2^29096
  · have inside : InFiniteScore 29092 29096 n := ⟨(lt_of_not_ge before338).le, before339⟩
    exact Row339.holds inside (fun _ _ => FiveArchiveThrough2428.observed
      (large (i:=339) (by decide) inside) (by decide) inside)
  by_cases before340 : (n+1)^128≤2^29100
  · have inside : InFiniteScore 29096 29100 n := ⟨(lt_of_not_ge before339).le, before340⟩
    exact Row340.holds inside (fun _ _ => FiveArchiveThrough2428.observed
      (large (i:=340) (by decide) inside) (by decide) inside)
  by_cases before341 : (n+1)^128≤2^29104
  · have inside : InFiniteScore 29100 29104 n := ⟨(lt_of_not_ge before340).le, before341⟩
    exact Row341.holds inside (fun _ _ => FiveArchiveThrough2428.observed
      (large (i:=341) (by decide) inside) (by decide) inside)
  by_cases before342 : (n+1)^128≤2^29108
  · have inside : InFiniteScore 29104 29108 n := ⟨(lt_of_not_ge before341).le, before342⟩
    exact Row342.holds inside (fun _ _ => FiveArchiveThrough2428.observed
      (large (i:=342) (by decide) inside) (by decide) inside)
  by_cases before343 : (n+1)^128≤2^29112
  · have inside : InFiniteScore 29108 29112 n := ⟨(lt_of_not_ge before342).le, before343⟩
    exact Row343.holds inside (fun _ _ => FiveArchiveThrough2428.observed
      (large (i:=343) (by decide) inside) (by decide) inside)
  by_cases before344 : (n+1)^128≤2^29116
  · have inside : InFiniteScore 29112 29116 n := ⟨(lt_of_not_ge before343).le, before344⟩
    exact Row344.holds inside (fun _ _ => FiveArchiveThrough2428.observed
      (large (i:=344) (by decide) inside) (by decide) inside)
  by_cases before345 : (n+1)^128≤2^29120
  · have inside : InFiniteScore 29116 29120 n := ⟨(lt_of_not_ge before344).le, before345⟩
    exact Row345.holds inside (fun _ _ => FiveArchiveThrough2428.observed
      (large (i:=345) (by decide) inside) (by decide) inside)
  by_cases before346 : (n+1)^128≤2^29124
  · have inside : InFiniteScore 29120 29124 n := ⟨(lt_of_not_ge before345).le, before346⟩
    exact Row346.holds inside (fun _ _ => FiveArchiveThrough2428.observed
      (large (i:=346) (by decide) inside) (by decide) inside)
  by_cases before347 : (n+1)^128≤2^29128
  · have inside : InFiniteScore 29124 29128 n := ⟨(lt_of_not_ge before346).le, before347⟩
    exact Row347.holds inside (fun _ _ => FiveArchiveThrough2428.observed
      (large (i:=347) (by decide) inside) (by decide) inside)
  by_cases before348 : (n+1)^128≤2^29132
  · have inside : InFiniteScore 29128 29132 n := ⟨(lt_of_not_ge before347).le, before348⟩
    exact Row348.holds inside (fun _ _ => FiveArchiveThrough2428.observed
      (large (i:=348) (by decide) inside) (by decide) inside)
  by_cases before349 : (n+1)^128≤2^29136
  · have inside : InFiniteScore 29132 29136 n := ⟨(lt_of_not_ge before348).le, before349⟩
    exact Row349.holds inside (fun _ _ => FiveArchiveThrough2428.observed
      (large (i:=349) (by decide) inside) (by decide) inside)
  by_cases before350 : (n+1)^128≤2^29140
  · have inside : InFiniteScore 29136 29140 n := ⟨(lt_of_not_ge before349).le, before350⟩
    exact Row350.holds inside (fun _ _ => FiveArchiveThrough2428.observed
      (large (i:=350) (by decide) inside) (by decide) inside)
  by_cases before351 : (n+1)^128≤2^29144
  · have inside : InFiniteScore 29140 29144 n := ⟨(lt_of_not_ge before350).le, before351⟩
    exact Row351.holds inside (fun _ _ => FiveArchiveThrough2428.observed
      (large (i:=351) (by decide) inside) (by decide) inside)
  by_cases before352 : (n+1)^128≤2^29148
  · have inside : InFiniteScore 29144 29148 n := ⟨(lt_of_not_ge before351).le, before352⟩
    exact Row352.holds inside (fun _ _ => FiveArchiveThrough2428.observed
      (large (i:=352) (by decide) inside) (by decide) inside)
  by_cases before353 : (n+1)^128≤2^29152
  · have inside : InFiniteScore 29148 29152 n := ⟨(lt_of_not_ge before352).le, before353⟩
    exact Row353.holds inside (fun _ _ => FiveArchiveThrough2428.observed
      (large (i:=353) (by decide) inside) (by decide) inside)
  by_cases before354 : (n+1)^128≤2^29156
  · have inside : InFiniteScore 29152 29156 n := ⟨(lt_of_not_ge before353).le, before354⟩
    exact Row354.holds inside (fun _ _ => FiveArchiveThrough2428.observed
      (large (i:=354) (by decide) inside) (by decide) inside)
  by_cases before355 : (n+1)^128≤2^29160
  · have inside : InFiniteScore 29156 29160 n := ⟨(lt_of_not_ge before354).le, before355⟩
    exact Row355.holds inside (fun _ _ => FiveArchiveThrough2428.observed
      (large (i:=355) (by decide) inside) (by decide) inside)
  by_cases before356 : (n+1)^128≤2^29164
  · have inside : InFiniteScore 29160 29164 n := ⟨(lt_of_not_ge before355).le, before356⟩
    exact Row356.holds inside (fun _ _ => FiveArchiveThrough2428.observed
      (large (i:=356) (by decide) inside) (by decide) inside)
  by_cases before357 : (n+1)^128≤2^29168
  · have inside : InFiniteScore 29164 29168 n := ⟨(lt_of_not_ge before356).le, before357⟩
    exact Row357.holds inside (fun _ _ => FiveArchiveThrough2428.observed
      (large (i:=357) (by decide) inside) (by decide) inside)
  by_cases before358 : (n+1)^128≤2^29172
  · have inside : InFiniteScore 29168 29172 n := ⟨(lt_of_not_ge before357).le, before358⟩
    exact Row358.holds inside (fun _ _ => FiveArchiveThrough2428.observed
      (large (i:=358) (by decide) inside) (by decide) inside)
  by_cases before359 : (n+1)^128≤2^29176
  · have inside : InFiniteScore 29172 29176 n := ⟨(lt_of_not_ge before358).le, before359⟩
    exact Row359.holds inside (fun _ _ => FiveArchiveThrough2428.observed
      (large (i:=359) (by decide) inside) (by decide) inside)
  by_cases before360 : (n+1)^128≤2^29180
  · have inside : InFiniteScore 29176 29180 n := ⟨(lt_of_not_ge before359).le, before360⟩
    exact Row360.holds inside (fun _ _ => FiveArchiveThrough2428.observed
      (large (i:=360) (by decide) inside) (by decide) inside)
  by_cases before361 : (n+1)^128≤2^29184
  · have inside : InFiniteScore 29180 29184 n := ⟨(lt_of_not_ge before360).le, before361⟩
    exact Row361.holds inside (fun _ _ => FiveArchiveThrough2428.observed
      (large (i:=361) (by decide) inside) (by decide) inside)
  by_cases before362 : (n+1)^128≤2^29188
  · have inside : InFiniteScore 29184 29188 n := ⟨(lt_of_not_ge before361).le, before362⟩
    exact Row362.holds inside (fun _ _ => FiveArchiveThrough2428.observed
      (large (i:=362) (by decide) inside) (by decide) inside)
  by_cases before363 : (n+1)^128≤2^29192
  · have inside : InFiniteScore 29188 29192 n := ⟨(lt_of_not_ge before362).le, before363⟩
    exact Row363.holds inside (fun _ _ => FiveArchiveThrough2428.observed
      (large (i:=363) (by decide) inside) (by decide) inside)
  by_cases before364 : (n+1)^128≤2^29196
  · have inside : InFiniteScore 29192 29196 n := ⟨(lt_of_not_ge before363).le, before364⟩
    exact Row364.holds inside (fun _ _ => FiveArchiveThrough2428.observed
      (large (i:=364) (by decide) inside) (by decide) inside)
  by_cases before365 : (n+1)^128≤2^29200
  · have inside : InFiniteScore 29196 29200 n := ⟨(lt_of_not_ge before364).le, before365⟩
    exact Row365.holds inside (fun _ _ => FiveArchiveThrough2428.observed
      (large (i:=365) (by decide) inside) (by decide) inside)
  by_cases before366 : (n+1)^128≤2^29204
  · have inside : InFiniteScore 29200 29204 n := ⟨(lt_of_not_ge before365).le, before366⟩
    exact Row366.holds inside (fun _ _ => FiveArchiveThrough2428.observed
      (large (i:=366) (by decide) inside) (by decide) inside)
  by_cases before367 : (n+1)^128≤2^29208
  · have inside : InFiniteScore 29204 29208 n := ⟨(lt_of_not_ge before366).le, before367⟩
    exact Row367.holds inside (fun _ _ => FiveArchiveThrough2428.observed
      (large (i:=367) (by decide) inside) (by decide) inside)
  by_cases before368 : (n+1)^128≤2^29212
  · have inside : InFiniteScore 29208 29212 n := ⟨(lt_of_not_ge before367).le, before368⟩
    exact Row368.holds inside (fun _ _ => FiveArchiveThrough2428.observed
      (large (i:=368) (by decide) inside) (by decide) inside)
  by_cases before369 : (n+1)^128≤2^29216
  · have inside : InFiniteScore 29212 29216 n := ⟨(lt_of_not_ge before368).le, before369⟩
    exact Row369.holds inside (fun _ _ => FiveArchiveThrough2428.observed
      (large (i:=369) (by decide) inside) (by decide) inside)
  by_cases before370 : (n+1)^128≤2^29220
  · have inside : InFiniteScore 29216 29220 n := ⟨(lt_of_not_ge before369).le, before370⟩
    exact Row370.holds inside (fun _ _ => FiveArchiveThrough2428.observed
      (large (i:=370) (by decide) inside) (by decide) inside)
  by_cases before371 : (n+1)^128≤2^29224
  · have inside : InFiniteScore 29220 29224 n := ⟨(lt_of_not_ge before370).le, before371⟩
    exact Row371.holds inside (fun _ _ => FiveArchiveThrough2428.observed
      (large (i:=371) (by decide) inside) (by decide) inside)
  by_cases before372 : (n+1)^128≤2^29228
  · have inside : InFiniteScore 29224 29228 n := ⟨(lt_of_not_ge before371).le, before372⟩
    exact Row372.holds inside (fun _ _ => FiveArchiveThrough2428.observed
      (large (i:=372) (by decide) inside) (by decide) inside)
  by_cases before373 : (n+1)^128≤2^29232
  · have inside : InFiniteScore 29228 29232 n := ⟨(lt_of_not_ge before372).le, before373⟩
    exact Row373.holds inside (fun _ _ => FiveArchiveThrough2428.observed
      (large (i:=373) (by decide) inside) (by decide) inside)
  by_cases before374 : (n+1)^128≤2^29236
  · have inside : InFiniteScore 29232 29236 n := ⟨(lt_of_not_ge before373).le, before374⟩
    exact Row374.holds inside (fun _ _ => FiveArchiveThrough2428.observed
      (large (i:=374) (by decide) inside) (by decide) inside)
  by_cases before375 : (n+1)^128≤2^29240
  · have inside : InFiniteScore 29236 29240 n := ⟨(lt_of_not_ge before374).le, before375⟩
    exact Row375.holds inside (fun _ _ => FiveArchiveThrough2428.observed
      (large (i:=375) (by decide) inside) (by decide) inside)
  by_cases before376 : (n+1)^128≤2^29244
  · have inside : InFiniteScore 29240 29244 n := ⟨(lt_of_not_ge before375).le, before376⟩
    exact Row376.holds inside (fun _ _ => FiveArchiveThrough2428.observed
      (large (i:=376) (by decide) inside) (by decide) inside)
  by_cases before377 : (n+1)^128≤2^29248
  · have inside : InFiniteScore 29244 29248 n := ⟨(lt_of_not_ge before376).le, before377⟩
    exact Row377.holds inside (fun _ _ => FiveArchiveThrough2428.observed
      (large (i:=377) (by decide) inside) (by decide) inside)
  by_cases before378 : (n+1)^128≤2^29252
  · have inside : InFiniteScore 29248 29252 n := ⟨(lt_of_not_ge before377).le, before378⟩
    exact Row378.holds inside (fun _ _ => FiveArchiveThrough2428.observed
      (large (i:=378) (by decide) inside) (by decide) inside)
  by_cases before379 : (n+1)^128≤2^29256
  · have inside : InFiniteScore 29252 29256 n := ⟨(lt_of_not_ge before378).le, before379⟩
    exact Row379.holds inside (fun _ _ => FiveArchiveThrough2428.observed
      (large (i:=379) (by decide) inside) (by decide) inside)
  by_cases before380 : (n+1)^128≤2^29260
  · have inside : InFiniteScore 29256 29260 n := ⟨(lt_of_not_ge before379).le, before380⟩
    exact Row380.holds inside (fun _ _ => FiveArchiveThrough2428.observed
      (large (i:=380) (by decide) inside) (by decide) inside)
  by_cases before381 : (n+1)^128≤2^29264
  · have inside : InFiniteScore 29260 29264 n := ⟨(lt_of_not_ge before380).le, before381⟩
    exact Row381.holds inside (fun _ _ => FiveArchiveThrough2428.observed
      (large (i:=381) (by decide) inside) (by decide) inside)
  by_cases before382 : (n+1)^128≤2^29268
  · have inside : InFiniteScore 29264 29268 n := ⟨(lt_of_not_ge before381).le, before382⟩
    exact Row382.holds inside (fun _ _ => FiveArchiveThrough2428.observed
      (large (i:=382) (by decide) inside) (by decide) inside)
  by_cases before383 : (n+1)^128≤2^29272
  · have inside : InFiniteScore 29268 29272 n := ⟨(lt_of_not_ge before382).le, before383⟩
    exact Row383.holds inside (fun _ _ => FiveArchiveThrough2428.observed
      (large (i:=383) (by decide) inside) (by decide) inside)
  by_cases before384 : (n+1)^128≤2^29276
  · have inside : InFiniteScore 29272 29276 n := ⟨(lt_of_not_ge before383).le, before384⟩
    exact Row384.holds inside (fun _ _ => FiveArchiveThrough2428.observed
      (large (i:=384) (by decide) inside) (by decide) inside)
  by_cases before385 : (n+1)^128≤2^29280
  · have inside : InFiniteScore 29276 29280 n := ⟨(lt_of_not_ge before384).le, before385⟩
    exact Row385.holds inside (fun _ _ => FiveArchiveThrough2428.observed
      (large (i:=385) (by decide) inside) (by decide) inside)
  by_cases before386 : (n+1)^128≤2^29284
  · have inside : InFiniteScore 29280 29284 n := ⟨(lt_of_not_ge before385).le, before386⟩
    exact Row386.holds inside (fun _ _ => FiveArchiveThrough2428.observed
      (large (i:=386) (by decide) inside) (by decide) inside)
  by_cases before387 : (n+1)^128≤2^29288
  · have inside : InFiniteScore 29284 29288 n := ⟨(lt_of_not_ge before386).le, before387⟩
    exact Row387.holds inside (fun _ _ => FiveArchiveThrough2428.observed
      (large (i:=387) (by decide) inside) (by decide) inside)
  by_cases before388 : (n+1)^128≤2^29292
  · have inside : InFiniteScore 29288 29292 n := ⟨(lt_of_not_ge before387).le, before388⟩
    exact Row388.holds inside (fun _ _ => FiveArchiveThrough2428.observed
      (large (i:=388) (by decide) inside) (by decide) inside)
  by_cases before389 : (n+1)^128≤2^29296
  · have inside : InFiniteScore 29292 29296 n := ⟨(lt_of_not_ge before388).le, before389⟩
    exact Row389.holds inside (fun _ _ => FiveArchiveThrough2428.observed
      (large (i:=389) (by decide) inside) (by decide) inside)
  by_cases before390 : (n+1)^128≤2^29300
  · have inside : InFiniteScore 29296 29300 n := ⟨(lt_of_not_ge before389).le, before390⟩
    exact Row390.holds inside (fun _ _ => FiveArchiveThrough2428.observed
      (large (i:=390) (by decide) inside) (by decide) inside)
  by_cases before391 : (n+1)^128≤2^29304
  · have inside : InFiniteScore 29300 29304 n := ⟨(lt_of_not_ge before390).le, before391⟩
    exact Row391.holds inside (fun _ _ => FiveArchiveThrough2428.observed
      (large (i:=391) (by decide) inside) (by decide) inside)
  by_cases before392 : (n+1)^128≤2^29308
  · have inside : InFiniteScore 29304 29308 n := ⟨(lt_of_not_ge before391).le, before392⟩
    exact Row392.holds inside (fun _ _ => FiveArchiveThrough2428.observed
      (large (i:=392) (by decide) inside) (by decide) inside)
  by_cases before393 : (n+1)^128≤2^29312
  · have inside : InFiniteScore 29308 29312 n := ⟨(lt_of_not_ge before392).le, before393⟩
    exact Row393.holds inside (fun _ _ => FiveArchiveThrough2428.observed
      (large (i:=393) (by decide) inside) (by decide) inside)
  by_cases before394 : (n+1)^128≤2^29316
  · have inside : InFiniteScore 29312 29316 n := ⟨(lt_of_not_ge before393).le, before394⟩
    exact Row394.holds inside (fun _ _ => FiveArchiveThrough2428.observed
      (large (i:=394) (by decide) inside) (by decide) inside)
  by_cases before395 : (n+1)^128≤2^29320
  · have inside : InFiniteScore 29316 29320 n := ⟨(lt_of_not_ge before394).le, before395⟩
    exact Row395.holds inside (fun _ _ => FiveArchiveThrough2428.observed
      (large (i:=395) (by decide) inside) (by decide) inside)
  by_cases before396 : (n+1)^128≤2^29324
  · have inside : InFiniteScore 29320 29324 n := ⟨(lt_of_not_ge before395).le, before396⟩
    exact Row396.holds inside (fun _ _ => FiveArchiveThrough2428.observed
      (large (i:=396) (by decide) inside) (by decide) inside)
  by_cases before397 : (n+1)^128≤2^29328
  · have inside : InFiniteScore 29324 29328 n := ⟨(lt_of_not_ge before396).le, before397⟩
    exact Row397.holds inside (fun _ _ => FiveArchiveThrough2428.observed
      (large (i:=397) (by decide) inside) (by decide) inside)
  by_cases before398 : (n+1)^128≤2^29332
  · have inside : InFiniteScore 29328 29332 n := ⟨(lt_of_not_ge before397).le, before398⟩
    exact Row398.holds inside (fun _ _ => FiveArchiveThrough2428.observed
      (large (i:=398) (by decide) inside) (by decide) inside)
  by_cases before399 : (n+1)^128≤2^29336
  · have inside : InFiniteScore 29332 29336 n := ⟨(lt_of_not_ge before398).le, before399⟩
    exact Row399.holds inside (fun _ _ => FiveArchiveThrough2428.observed
      (large (i:=399) (by decide) inside) (by decide) inside)
  by_cases before400 : (n+1)^128≤2^29340
  · have inside : InFiniteScore 29336 29340 n := ⟨(lt_of_not_ge before399).le, before400⟩
    exact Row400.holds inside (fun _ _ => FiveArchiveThrough2428.observed
      (large (i:=400) (by decide) inside) (by decide) inside)
  by_cases before401 : (n+1)^128≤2^29344
  · have inside : InFiniteScore 29340 29344 n := ⟨(lt_of_not_ge before400).le, before401⟩
    exact Row401.holds inside (fun _ _ => FiveArchiveThrough2428.observed
      (large (i:=401) (by decide) inside) (by decide) inside)
  by_cases before402 : (n+1)^128≤2^29348
  · have inside : InFiniteScore 29344 29348 n := ⟨(lt_of_not_ge before401).le, before402⟩
    exact Row402.holds inside (fun _ _ => FiveArchiveThrough2428.observed
      (large (i:=402) (by decide) inside) (by decide) inside)
  by_cases before403 : (n+1)^128≤2^29352
  · have inside : InFiniteScore 29348 29352 n := ⟨(lt_of_not_ge before402).le, before403⟩
    exact Row403.holds inside (fun _ _ => FiveArchiveThrough2428.observed
      (large (i:=403) (by decide) inside) (by decide) inside)
  by_cases before404 : (n+1)^128≤2^29356
  · have inside : InFiniteScore 29352 29356 n := ⟨(lt_of_not_ge before403).le, before404⟩
    exact Row404.holds inside (fun _ _ => FiveArchiveThrough2428.observed
      (large (i:=404) (by decide) inside) (by decide) inside)
  by_cases before405 : (n+1)^128≤2^29360
  · have inside : InFiniteScore 29356 29360 n := ⟨(lt_of_not_ge before404).le, before405⟩
    exact Row405.holds inside (fun _ _ => FiveArchiveThrough2428.observed
      (large (i:=405) (by decide) inside) (by decide) inside)
  by_cases before406 : (n+1)^128≤2^29364
  · have inside : InFiniteScore 29360 29364 n := ⟨(lt_of_not_ge before405).le, before406⟩
    exact Row406.holds inside (fun _ _ => FiveArchiveThrough2428.observed
      (large (i:=406) (by decide) inside) (by decide) inside)
  by_cases before407 : (n+1)^128≤2^29368
  · have inside : InFiniteScore 29364 29368 n := ⟨(lt_of_not_ge before406).le, before407⟩
    exact Row407.holds inside (fun _ _ => FiveArchiveThrough2428.observed
      (large (i:=407) (by decide) inside) (by decide) inside)
  by_cases before408 : (n+1)^128≤2^29372
  · have inside : InFiniteScore 29368 29372 n := ⟨(lt_of_not_ge before407).le, before408⟩
    exact Row408.holds inside (fun _ _ => FiveArchiveThrough2428.observed
      (large (i:=408) (by decide) inside) (by decide) inside)
  by_cases before409 : (n+1)^128≤2^29376
  · have inside : InFiniteScore 29372 29376 n := ⟨(lt_of_not_ge before408).le, before409⟩
    exact Row409.holds inside (fun _ _ => FiveArchiveThrough2428.observed
      (large (i:=409) (by decide) inside) (by decide) inside)
  by_cases before410 : (n+1)^128≤2^29380
  · have inside : InFiniteScore 29376 29380 n := ⟨(lt_of_not_ge before409).le, before410⟩
    exact Row410.holds inside (fun _ _ => FiveArchiveThrough2428.observed
      (large (i:=410) (by decide) inside) (by decide) inside)
  by_cases before411 : (n+1)^128≤2^29384
  · have inside : InFiniteScore 29380 29384 n := ⟨(lt_of_not_ge before410).le, before411⟩
    exact Row411.holds inside (fun _ _ => FiveArchiveThrough2428.observed
      (large (i:=411) (by decide) inside) (by decide) inside)
  by_cases before412 : (n+1)^128≤2^29388
  · have inside : InFiniteScore 29384 29388 n := ⟨(lt_of_not_ge before411).le, before412⟩
    exact Row412.holds inside (fun _ _ => FiveArchiveThrough2428.observed
      (large (i:=412) (by decide) inside) (by decide) inside)
  by_cases before413 : (n+1)^128≤2^29392
  · have inside : InFiniteScore 29388 29392 n := ⟨(lt_of_not_ge before412).le, before413⟩
    exact Row413.holds inside (fun _ _ => FiveArchiveThrough2428.observed
      (large (i:=413) (by decide) inside) (by decide) inside)
  by_cases before414 : (n+1)^128≤2^29396
  · have inside : InFiniteScore 29392 29396 n := ⟨(lt_of_not_ge before413).le, before414⟩
    exact Row414.holds inside (fun _ _ => FiveArchiveThrough2428.observed
      (large (i:=414) (by decide) inside) (by decide) inside)
  by_cases before415 : (n+1)^128≤2^29400
  · have inside : InFiniteScore 29396 29400 n := ⟨(lt_of_not_ge before414).le, before415⟩
    exact Row415.holds inside (fun _ _ => FiveArchiveThrough2428.observed
      (large (i:=415) (by decide) inside) (by decide) inside)
  by_cases before416 : (n+1)^128≤2^29404
  · have inside : InFiniteScore 29400 29404 n := ⟨(lt_of_not_ge before415).le, before416⟩
    exact Row416.holds inside (fun _ _ => FiveArchiveThrough2428.observed
      (large (i:=416) (by decide) inside) (by decide) inside)
  by_cases before417 : (n+1)^128≤2^29408
  · have inside : InFiniteScore 29404 29408 n := ⟨(lt_of_not_ge before416).le, before417⟩
    exact Row417.holds inside (fun _ _ => FiveArchiveThrough2428.observed
      (large (i:=417) (by decide) inside) (by decide) inside)
  by_cases before418 : (n+1)^128≤2^29412
  · have inside : InFiniteScore 29408 29412 n := ⟨(lt_of_not_ge before417).le, before418⟩
    exact Row418.holds inside (fun _ _ => FiveArchiveThrough2428.observed
      (large (i:=418) (by decide) inside) (by decide) inside)
  by_cases before419 : (n+1)^128≤2^29416
  · have inside : InFiniteScore 29412 29416 n := ⟨(lt_of_not_ge before418).le, before419⟩
    exact Row419.holds inside (fun _ _ => FiveArchiveThrough2428.observed
      (large (i:=419) (by decide) inside) (by decide) inside)
  by_cases before420 : (n+1)^128≤2^29420
  · have inside : InFiniteScore 29416 29420 n := ⟨(lt_of_not_ge before419).le, before420⟩
    exact Row420.holds inside (fun _ _ => FiveArchiveThrough2428.observed
      (large (i:=420) (by decide) inside) (by decide) inside)
  by_cases before421 : (n+1)^128≤2^29424
  · have inside : InFiniteScore 29420 29424 n := ⟨(lt_of_not_ge before420).le, before421⟩
    exact Row421.holds inside (fun _ _ => FiveArchiveThrough2428.observed
      (large (i:=421) (by decide) inside) (by decide) inside)
  by_cases before422 : (n+1)^128≤2^29428
  · have inside : InFiniteScore 29424 29428 n := ⟨(lt_of_not_ge before421).le, before422⟩
    exact Row422.holds inside (fun _ _ => FiveArchiveThrough2428.observed
      (large (i:=422) (by decide) inside) (by decide) inside)
  by_cases before423 : (n+1)^128≤2^29432
  · have inside : InFiniteScore 29428 29432 n := ⟨(lt_of_not_ge before422).le, before423⟩
    exact Row423.holds inside (fun _ _ => FiveArchiveThrough2428.observed
      (large (i:=423) (by decide) inside) (by decide) inside)
  by_cases before424 : (n+1)^128≤2^29436
  · have inside : InFiniteScore 29432 29436 n := ⟨(lt_of_not_ge before423).le, before424⟩
    exact Row424.holds inside (fun _ _ => FiveArchiveThrough2428.observed
      (large (i:=424) (by decide) inside) (by decide) inside)
  by_cases before425 : (n+1)^128≤2^29440
  · have inside : InFiniteScore 29436 29440 n := ⟨(lt_of_not_ge before424).le, before425⟩
    exact Row425.holds inside (fun _ _ => FiveArchiveThrough2428.observed
      (large (i:=425) (by decide) inside) (by decide) inside)
  by_cases before426 : (n+1)^128≤2^29444
  · have inside : InFiniteScore 29440 29444 n := ⟨(lt_of_not_ge before425).le, before426⟩
    exact Row426.holds inside (fun _ _ => FiveArchiveThrough2428.observed
      (large (i:=426) (by decide) inside) (by decide) inside)
  by_cases before427 : (n+1)^128≤2^29448
  · have inside : InFiniteScore 29444 29448 n := ⟨(lt_of_not_ge before426).le, before427⟩
    exact Row427.holds inside (fun _ _ => FiveArchiveThrough2428.observed
      (large (i:=427) (by decide) inside) (by decide) inside)
  by_cases before428 : (n+1)^128≤2^29452
  · have inside : InFiniteScore 29448 29452 n := ⟨(lt_of_not_ge before427).le, before428⟩
    exact Row428.holds inside (fun _ _ => FiveArchiveThrough2428.observed
      (large (i:=428) (by decide) inside) (by decide) inside)
  by_cases before429 : (n+1)^128≤2^29456
  · have inside : InFiniteScore 29452 29456 n := ⟨(lt_of_not_ge before428).le, before429⟩
    exact Row429.holds inside (fun _ _ => FiveArchiveThrough2428.observed
      (large (i:=429) (by decide) inside) (by decide) inside)
  by_cases before430 : (n+1)^128≤2^29460
  · have inside : InFiniteScore 29456 29460 n := ⟨(lt_of_not_ge before429).le, before430⟩
    exact Row430.holds inside (fun _ _ => FiveArchiveThrough2428.observed
      (large (i:=430) (by decide) inside) (by decide) inside)
  by_cases before431 : (n+1)^128≤2^29464
  · have inside : InFiniteScore 29460 29464 n := ⟨(lt_of_not_ge before430).le, before431⟩
    exact Row431.holds inside (fun _ _ => FiveArchiveThrough2428.observed
      (large (i:=431) (by decide) inside) (by decide) inside)
  by_cases before432 : (n+1)^128≤2^29468
  · have inside : InFiniteScore 29464 29468 n := ⟨(lt_of_not_ge before431).le, before432⟩
    exact Row432.holds inside (fun _ _ => FiveArchiveThrough2428.observed
      (large (i:=432) (by decide) inside) (by decide) inside)
  by_cases before433 : (n+1)^128≤2^29472
  · have inside : InFiniteScore 29468 29472 n := ⟨(lt_of_not_ge before432).le, before433⟩
    exact Row433.holds inside (fun _ _ => FiveArchiveThrough2428.observed
      (large (i:=433) (by decide) inside) (by decide) inside)
  by_cases before434 : (n+1)^128≤2^29476
  · have inside : InFiniteScore 29472 29476 n := ⟨(lt_of_not_ge before433).le, before434⟩
    exact Row434.holds inside (fun _ _ => FiveArchiveThrough2428.observed
      (large (i:=434) (by decide) inside) (by decide) inside)
  by_cases before435 : (n+1)^128≤2^29480
  · have inside : InFiniteScore 29476 29480 n := ⟨(lt_of_not_ge before434).le, before435⟩
    exact Row435.holds inside (fun _ _ => FiveArchiveThrough2428.observed
      (large (i:=435) (by decide) inside) (by decide) inside)
  by_cases before436 : (n+1)^128≤2^29484
  · have inside : InFiniteScore 29480 29484 n := ⟨(lt_of_not_ge before435).le, before436⟩
    exact Row436.holds inside (fun _ _ => FiveArchiveThrough2428.observed
      (large (i:=436) (by decide) inside) (by decide) inside)
  by_cases before437 : (n+1)^128≤2^29488
  · have inside : InFiniteScore 29484 29488 n := ⟨(lt_of_not_ge before436).le, before437⟩
    exact Row437.holds inside (fun _ _ => FiveArchiveThrough2428.observed
      (large (i:=437) (by decide) inside) (by decide) inside)
  by_cases before438 : (n+1)^128≤2^29492
  · have inside : InFiniteScore 29488 29492 n := ⟨(lt_of_not_ge before437).le, before438⟩
    exact Row438.holds inside (fun _ _ => FiveArchiveThrough2428.observed
      (large (i:=438) (by decide) inside) (by decide) inside)
  by_cases before439 : (n+1)^128≤2^29496
  · have inside : InFiniteScore 29492 29496 n := ⟨(lt_of_not_ge before438).le, before439⟩
    exact Row439.holds inside (fun _ _ => FiveArchiveThrough2428.observed
      (large (i:=439) (by decide) inside) (by decide) inside)
  by_cases before440 : (n+1)^128≤2^29500
  · have inside : InFiniteScore 29496 29500 n := ⟨(lt_of_not_ge before439).le, before440⟩
    exact Row440.holds inside (fun _ _ => FiveArchiveThrough2428.observed
      (large (i:=440) (by decide) inside) (by decide) inside)
  have inside : InFiniteScore 29500 29504 n := ⟨(lt_of_not_ge before440).le, band.2⟩
  exact Row441.holds inside (fun _ _ => FiveArchiveThrough2428.observed
    (large (i:=441) (by decide) inside) (by decide) inside)

#print axioms holdsAt

end FiveSharedRows146To441

/- Middle receipt SHA-256 dc90ded9863db60db2e881912a74e54b96c8fbcdd1d96913102b7113a485abea
   Head receipt SHA-256 7ce7c2803d7304fb2153c5d8c185d496825e899854a68aaba62e27223b562454 -/
