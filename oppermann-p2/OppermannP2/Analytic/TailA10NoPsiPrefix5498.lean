import NoPsiA8Replay.Batch5488_5498
import NoPsiA8Replay.Join5376
import OppermannP2.Analytic.TailA10NoPsiPrefix4512

/-! The complete integrated A10 slabs through score 5498. -/

namespace OppermannP2.TailA8Repriced.NoFinitePsi

open Real
open private TailA10Upstream.cutoff_fits TailA10Upstream.encloses from
  OppermannP2.Analytic.TailA10Upstream
open private covered_through_4512 from OppermannP2.Analytic.TailA10NoPsiPrefix4512

set_option maxRecDepth 16384
set_option maxHeartbeats 1500000
set_option exponentiation.threshold 16384

private theorem covered_through_5498 {score : ℕ} (lower : 1788 ≤ score) (upper : score ≤ 5498) :
    ∃ lo hi : ℕ, lo ≤ score ∧ score ≤ hi ∧ Certified lo hi := by
  by_cases earlier : score ≤ 4512
  · exact covered_through_4512 lower earlier
  by_cases h0 : score ≤ 4536
  · exact ⟨4513,4536,by omega,h0,Block4352.row173 joined4352⟩
  by_cases h1 : score ≤ 4560
  · exact ⟨4537,4560,by omega,h1,Block4352.row174 joined4352⟩
  by_cases h2 : score ≤ 4584
  · exact ⟨4561,4584,by omega,h2,Block4352.row175 joined4352⟩
  by_cases h3 : score ≤ 4608
  · exact ⟨4585,4608,by omega,h3,Block4352.row176 joined4352⟩
  by_cases h4 : score ≤ 4632
  · exact ⟨4609,4632,by omega,h4,Block4608.row177 joined4608⟩
  by_cases h5 : score ≤ 4656
  · exact ⟨4633,4656,by omega,h5,Block4608.row178 joined4608⟩
  by_cases h6 : score ≤ 4680
  · exact ⟨4657,4680,by omega,h6,Block4608.row179 joined4608⟩
  by_cases h7 : score ≤ 4704
  · exact ⟨4681,4704,by omega,h7,Block4608.row180 joined4608⟩
  by_cases h8 : score ≤ 4729
  · exact ⟨4705,4729,by omega,h8,Block4608.row181 joined4608⟩
  by_cases h9 : score ≤ 4754
  · exact ⟨4730,4754,by omega,h9,Block4608.row182 joined4608⟩
  by_cases h10 : score ≤ 4779
  · exact ⟨4755,4779,by omega,h10,Block4608.row183 joined4608⟩
  by_cases h11 : score ≤ 4804
  · exact ⟨4780,4804,by omega,h11,Block4608.row184 joined4608⟩
  by_cases h12 : score ≤ 4829
  · exact ⟨4805,4829,by omega,h12,Block4608.row185 joined4608⟩
  by_cases h13 : score ≤ 4854
  · exact ⟨4830,4854,by omega,h13,Block4608.row186 joined4608⟩
  by_cases h14 : score ≤ 4879
  · exact ⟨4855,4879,by omega,h14,Block4864.row187 joined4864⟩
  by_cases h15 : score ≤ 4904
  · exact ⟨4880,4904,by omega,h15,Block4864.row188 joined4864⟩
  by_cases h16 : score ≤ 4930
  · exact ⟨4905,4930,by omega,h16,Block4864.row189 joined4864⟩
  by_cases h17 : score ≤ 4956
  · exact ⟨4931,4956,by omega,h17,Block4864.row190 joined4864⟩
  by_cases h18 : score ≤ 4982
  · exact ⟨4957,4982,by omega,h18,Block4864.row191 joined4864⟩
  by_cases h19 : score ≤ 5008
  · exact ⟨4983,5008,by omega,h19,Block4864.row192 joined4864⟩
  by_cases h20 : score ≤ 5034
  · exact ⟨5009,5034,by omega,h20,Block4864.row193 joined4864⟩
  by_cases h21 : score ≤ 5060
  · exact ⟨5035,5060,by omega,h21,Block4864.row194 joined4864⟩
  by_cases h22 : score ≤ 5086
  · exact ⟨5061,5086,by omega,h22,Block4864.row195 joined4864⟩
  by_cases h23 : score ≤ 5113
  · exact ⟨5087,5113,by omega,h23,Block4864.row196 joined4864⟩
  by_cases h24 : score ≤ 5140
  · exact ⟨5114,5140,by omega,h24,Block5120.row197 joined5120⟩
  by_cases h25 : score ≤ 5167
  · exact ⟨5141,5167,by omega,h25,Block5120.row198 joined5120⟩
  by_cases h26 : score ≤ 5194
  · exact ⟨5168,5194,by omega,h26,Block5120.row199 joined5120⟩
  by_cases h27 : score ≤ 5221
  · exact ⟨5195,5221,by omega,h27,Block5120.row200 joined5120⟩
  by_cases h28 : score ≤ 5248
  · exact ⟨5222,5248,by omega,h28,Block5120.row201 joined5120⟩
  by_cases h29 : score ≤ 5275
  · exact ⟨5249,5275,by omega,h29,Block5120.row202 joined5120⟩
  by_cases h30 : score ≤ 5302
  · exact ⟨5276,5302,by omega,h30,Block5120.row203 joined5120⟩
  by_cases h31 : score ≤ 5330
  · exact ⟨5303,5330,by omega,h31,Block5120.row204 joined5120⟩
  by_cases h32 : score ≤ 5358
  · exact ⟨5331,5358,by omega,h32,Block5120.row205 joined5120⟩
  by_cases h33 : score ≤ 5386
  · exact ⟨5359,5386,by omega,h33,Block5376.row206 joined5376⟩
  by_cases h34 : score ≤ 5414
  · exact ⟨5387,5414,by omega,h34,Block5376.row207 joined5376⟩
  by_cases h35 : score ≤ 5442
  · exact ⟨5415,5442,by omega,h35,Block5376.row208 joined5376⟩
  by_cases h36 : score ≤ 5470
  · exact ⟨5443,5470,by omega,h36,Block5376.row209 joined5376⟩
  exact ⟨5471,5498,by omega,upper,Block5376.row210 joined5376⟩

theorem holdsAt_through_5498 {n : ℕ} (lower : 4952*10^537 ≤ n)
    (upper : ∀ r, TailEarlyRows.cutoffScore (log ((TailModel.ends n r).2:ℝ)) ≤ 5498) :
    HoldsAt n := by
  have theta := CompactThetaCount.theta4
  have rh := TailPrimeInputsRH.rh
  refine TailA8Repriced.through_scored_rows_of_main theta
    (fun hL lo hi => earlyMain_from_slab rh theta checked_first_slab hL lo hi)
    (cap:=5498) ?_ lower upper
  intro L height lo hi
  by_cases afterEarly : 1788 ≤ TailEarlyRows.cutoffScore L
  · obtain ⟨a,b,ascore,bscore,cert⟩ := covered_through_5498 afterEarly hi
    exact ⟨b, TailA10Upstream.cutoff_fits
      (TailA10Upstream.encloses (by linarith only [height]) ascore bscore),
      actualMain_of_certificate rh theta height ascore bscore cert⟩
  · have earlyEnd : TailEarlyRows.cutoffScore L ≤ 1787 := by omega
    exact ⟨1787, TailA10Upstream.cutoff_fits
      (TailA10Upstream.encloses (by linarith only [height]) lo earlyEnd),
      actualMain_of_certificate rh theta height lo earlyEnd checked_first_slab⟩

/-- Both half intervals throughout the checked tail prefix through `10^1668`. -/
theorem holdsAt_through_10_pow_1668 {n : ℕ}
    (lower : 4952*10^537 ≤ n) (upper : n ≤ 10^1668) : HoldsAt n := by
  apply holdsAt_through_5498 lower
  have hn : 199 ≤ n := calc
    _ ≤ 4952*(1:ℕ) := by decide
    _ ≤ 4952*10^537 := Nat.mul_le_mul_left _ (Nat.one_le_pow _ _ (by decide))
    _ ≤ _ := lower
  exact cutoff_of_integer_upper (power:=11082) hn upper (by decide +kernel) (by decide)

#print axioms holdsAt_through_10_pow_1668

end OppermannP2.TailA8Repriced.NoFinitePsi
