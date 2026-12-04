import NoPsiA8Replay.Batch4489_4512
import NoPsiA8Replay.Join4352
import OppermannP2.Analytic.TailA10NoPsiPrefix3225

/-! The complete integrated A10 slabs through score 4512. -/

namespace OppermannP2.TailA8Repriced.NoFinitePsi

open Real
open private TailA10Upstream.cutoff_fits TailA10Upstream.encloses from
  OppermannP2.Analytic.TailA10Upstream
open private covered_through_3225 from OppermannP2.Analytic.TailA10NoPsiPrefix3225

set_option maxRecDepth 16384
set_option maxHeartbeats 1500000
set_option exponentiation.threshold 16384

private theorem covered_through_4512 {score : ℕ} (lower : 1788 ≤ score) (upper : score ≤ 4512) :
    ∃ lo hi : ℕ, lo ≤ score ∧ score ≤ hi ∧ Certified lo hi := by
  by_cases earlier : score ≤ 3225
  · exact covered_through_3225 lower earlier
  by_cases h0 : score ≤ 3242
  · exact ⟨3226,3242,by omega,h0,Block3072.row109 joined3072⟩
  by_cases h1 : score ≤ 3259
  · exact ⟨3243,3259,by omega,h1,Block3072.row110 joined3072⟩
  by_cases h2 : score ≤ 3276
  · exact ⟨3260,3276,by omega,h2,Block3072.row111 joined3072⟩
  by_cases h3 : score ≤ 3293
  · exact ⟨3277,3293,by omega,h3,Block3072.row112 joined3072⟩
  by_cases h4 : score ≤ 3310
  · exact ⟨3294,3310,by omega,h4,Block3072.row113 joined3072⟩
  by_cases h5 : score ≤ 3328
  · exact ⟨3311,3328,by omega,h5,Block3072.row114 joined3072⟩
  by_cases h6 : score ≤ 3346
  · exact ⟨3329,3346,by omega,h6,Block3328.row115 joined3328⟩
  by_cases h7 : score ≤ 3364
  · exact ⟨3347,3364,by omega,h7,Block3328.row116 joined3328⟩
  by_cases h8 : score ≤ 3382
  · exact ⟨3365,3382,by omega,h8,Block3328.row117 joined3328⟩
  by_cases h9 : score ≤ 3400
  · exact ⟨3383,3400,by omega,h9,Block3328.row118 joined3328⟩
  by_cases h10 : score ≤ 3418
  · exact ⟨3401,3418,by omega,h10,Block3328.row119 joined3328⟩
  by_cases h11 : score ≤ 3436
  · exact ⟨3419,3436,by omega,h11,Block3328.row120 joined3328⟩
  by_cases h12 : score ≤ 3454
  · exact ⟨3437,3454,by omega,h12,Block3328.row121 joined3328⟩
  by_cases h13 : score ≤ 3472
  · exact ⟨3455,3472,by omega,h13,Block3328.row122 joined3328⟩
  by_cases h14 : score ≤ 3490
  · exact ⟨3473,3490,by omega,h14,Block3328.row123 joined3328⟩
  by_cases h15 : score ≤ 3508
  · exact ⟨3491,3508,by omega,h15,Block3328.row124 joined3328⟩
  by_cases h16 : score ≤ 3527
  · exact ⟨3509,3527,by omega,h16,Block3328.row125 joined3328⟩
  by_cases h17 : score ≤ 3546
  · exact ⟨3528,3546,by omega,h17,Block3328.row126 joined3328⟩
  by_cases h18 : score ≤ 3565
  · exact ⟨3547,3565,by omega,h18,Block3328.row127 joined3328⟩
  by_cases h19 : score ≤ 3584
  · exact ⟨3566,3584,by omega,h19,Block3328.row128 joined3328⟩
  by_cases h20 : score ≤ 3603
  · exact ⟨3585,3603,by omega,h20,Block3584.row129 joined3584⟩
  by_cases h21 : score ≤ 3622
  · exact ⟨3604,3622,by omega,h21,Block3584.row130 joined3584⟩
  by_cases h22 : score ≤ 3641
  · exact ⟨3623,3641,by omega,h22,Block3584.row131 joined3584⟩
  by_cases h23 : score ≤ 3660
  · exact ⟨3642,3660,by omega,h23,Block3584.row132 joined3584⟩
  by_cases h24 : score ≤ 3679
  · exact ⟨3661,3679,by omega,h24,Block3584.row133 joined3584⟩
  by_cases h25 : score ≤ 3698
  · exact ⟨3680,3698,by omega,h25,Block3584.row134 joined3584⟩
  by_cases h26 : score ≤ 3717
  · exact ⟨3699,3717,by omega,h26,Block3584.row135 joined3584⟩
  by_cases h27 : score ≤ 3737
  · exact ⟨3718,3737,by omega,h27,Block3584.row136 joined3584⟩
  by_cases h28 : score ≤ 3757
  · exact ⟨3738,3757,by omega,h28,Block3584.row137 joined3584⟩
  by_cases h29 : score ≤ 3777
  · exact ⟨3758,3777,by omega,h29,Block3584.row138 joined3584⟩
  by_cases h30 : score ≤ 3797
  · exact ⟨3778,3797,by omega,h30,Block3584.row139 joined3584⟩
  by_cases h31 : score ≤ 3817
  · exact ⟨3798,3817,by omega,h31,Block3584.row140 joined3584⟩
  by_cases h32 : score ≤ 3837
  · exact ⟨3818,3837,by omega,h32,Block3584.row141 joined3584⟩
  by_cases h33 : score ≤ 3857
  · exact ⟨3838,3857,by omega,h33,Block3840.row142 joined3840⟩
  by_cases h34 : score ≤ 3877
  · exact ⟨3858,3877,by omega,h34,Block3840.row143 joined3840⟩
  by_cases h35 : score ≤ 3897
  · exact ⟨3878,3897,by omega,h35,Block3840.row144 joined3840⟩
  by_cases h36 : score ≤ 3918
  · exact ⟨3898,3918,by omega,h36,Block3840.row145 joined3840⟩
  by_cases h37 : score ≤ 3939
  · exact ⟨3919,3939,by omega,h37,Block3840.row146 joined3840⟩
  by_cases h38 : score ≤ 3960
  · exact ⟨3940,3960,by omega,h38,Block3840.row147 joined3840⟩
  by_cases h39 : score ≤ 3981
  · exact ⟨3961,3981,by omega,h39,Block3840.row148 joined3840⟩
  by_cases h40 : score ≤ 4002
  · exact ⟨3982,4002,by omega,h40,Block3840.row149 joined3840⟩
  by_cases h41 : score ≤ 4023
  · exact ⟨4003,4023,by omega,h41,Block3840.row150 joined3840⟩
  by_cases h42 : score ≤ 4044
  · exact ⟨4024,4044,by omega,h42,Block3840.row151 joined3840⟩
  by_cases h43 : score ≤ 4065
  · exact ⟨4045,4065,by omega,h43,Block3840.row152 joined3840⟩
  by_cases h44 : score ≤ 4086
  · exact ⟨4066,4086,by omega,h44,Block3840.row153 joined3840⟩
  by_cases h45 : score ≤ 4107
  · exact ⟨4087,4107,by omega,h45,Block4096.row154 joined4096⟩
  by_cases h46 : score ≤ 4129
  · exact ⟨4108,4129,by omega,h46,Block4096.row155 joined4096⟩
  by_cases h47 : score ≤ 4151
  · exact ⟨4130,4151,by omega,h47,Block4096.row156 joined4096⟩
  by_cases h48 : score ≤ 4173
  · exact ⟨4152,4173,by omega,h48,Block4096.row157 joined4096⟩
  by_cases h49 : score ≤ 4195
  · exact ⟨4174,4195,by omega,h49,Block4096.row158 joined4096⟩
  by_cases h50 : score ≤ 4217
  · exact ⟨4196,4217,by omega,h50,Block4096.row159 joined4096⟩
  by_cases h51 : score ≤ 4239
  · exact ⟨4218,4239,by omega,h51,Block4096.row160 joined4096⟩
  by_cases h52 : score ≤ 4261
  · exact ⟨4240,4261,by omega,h52,Block4096.row161 joined4096⟩
  by_cases h53 : score ≤ 4283
  · exact ⟨4262,4283,by omega,h53,Block4096.row162 joined4096⟩
  by_cases h54 : score ≤ 4305
  · exact ⟨4284,4305,by omega,h54,Block4096.row163 joined4096⟩
  by_cases h55 : score ≤ 4328
  · exact ⟨4306,4328,by omega,h55,Block4096.row164 joined4096⟩
  by_cases h56 : score ≤ 4351
  · exact ⟨4329,4351,by omega,h56,Block4096.row165 joined4096⟩
  by_cases h57 : score ≤ 4374
  · exact ⟨4352,4374,by omega,h57,Block4352.row166 joined4352⟩
  by_cases h58 : score ≤ 4397
  · exact ⟨4375,4397,by omega,h58,Block4352.row167 joined4352⟩
  by_cases h59 : score ≤ 4420
  · exact ⟨4398,4420,by omega,h59,Block4352.row168 joined4352⟩
  by_cases h60 : score ≤ 4443
  · exact ⟨4421,4443,by omega,h60,Block4352.row169 joined4352⟩
  by_cases h61 : score ≤ 4466
  · exact ⟨4444,4466,by omega,h61,Block4352.row170 joined4352⟩
  by_cases h62 : score ≤ 4489
  · exact ⟨4467,4489,by omega,h62,Block4352.row171 joined4352⟩
  exact ⟨4490,4512,by omega,upper,Block4352.row172 joined4352⟩

theorem holdsAt_through_4512 {n : ℕ} (lower : 4952*10^537 ≤ n)
    (upper : ∀ r, TailEarlyRows.cutoffScore (log ((TailModel.ends n r).2:ℝ)) ≤ 4512) :
    HoldsAt n := by
  have theta := CompactThetaCount.theta4
  have rh := TailPrimeInputsRH.rh
  refine TailA8Repriced.through_scored_rows_of_main theta
    (fun hL lo hi => earlyMain_from_slab rh theta checked_first_slab hL lo hi)
    (cap:=4512) ?_ lower upper
  intro L height lo hi
  by_cases afterEarly : 1788 ≤ TailEarlyRows.cutoffScore L
  · obtain ⟨a,b,ascore,bscore,cert⟩ := covered_through_4512 afterEarly hi
    exact ⟨b, TailA10Upstream.cutoff_fits
      (TailA10Upstream.encloses (by linarith only [height]) ascore bscore),
      actualMain_of_certificate rh theta height ascore bscore cert⟩
  · have earlyEnd : TailEarlyRows.cutoffScore L ≤ 1787 := by omega
    exact ⟨1787, TailA10Upstream.cutoff_fits
      (TailA10Upstream.encloses (by linarith only [height]) lo earlyEnd),
      actualMain_of_certificate rh theta height lo earlyEnd checked_first_slab⟩

/-- Both half intervals throughout the checked tail prefix through `10^1369`. -/
theorem holdsAt_through_10_pow_1369 {n : ℕ}
    (lower : 4952*10^537 ≤ n) (upper : n ≤ 10^1369) : HoldsAt n := by
  apply holdsAt_through_4512 lower
  have hn : 199 ≤ n := calc
    _ ≤ 4952*(1:ℕ) := by decide
    _ ≤ 4952*10^537 := Nat.mul_le_mul_left _ (Nat.one_le_pow _ _ (by decide))
    _ ≤ _ := lower
  exact cutoff_of_integer_upper (power:=9096) hn upper (by decide +kernel) (by decide)

#print axioms holdsAt_through_10_pow_1369

end OppermannP2.TailA8Repriced.NoFinitePsi
