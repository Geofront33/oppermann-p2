import NoPsiA8Replay.Batch3208_3225
import NoPsiA8Replay.Join3072
import OppermannP2.Analytic.TailA10NoPsiPrefix2300

/-! The complete integrated A10 slabs through score 3225. -/

namespace OppermannP2.TailA8Repriced.NoFinitePsi

open Real
open private TailA10Upstream.cutoff_fits TailA10Upstream.encloses from
  OppermannP2.Analytic.TailA10Upstream
open private covered_through_2300 from OppermannP2.Analytic.TailA10NoPsiPrefix2300

set_option maxRecDepth 8192
set_option maxHeartbeats 1000000
set_option exponentiation.threshold 8192

private theorem covered_through_3225 {score : ℕ} (lower : 1788 ≤ score) (upper : score ≤ 3225) :
    ∃ lo hi : ℕ, lo ≤ score ∧ score ≤ hi ∧ Certified lo hi := by
  by_cases earlier : score ≤ 2300
  · exact covered_through_2300 lower earlier
  by_cases h0 : score ≤ 2313
  · exact ⟨2301,2313,by omega,h0,Block2304.row46 joined2304⟩
  by_cases h1 : score ≤ 2326
  · exact ⟨2314,2326,by omega,h1,Block2304.row47 joined2304⟩
  by_cases h2 : score ≤ 2339
  · exact ⟨2327,2339,by omega,h2,Block2304.row48 joined2304⟩
  by_cases h3 : score ≤ 2352
  · exact ⟨2340,2352,by omega,h3,Block2304.row49 joined2304⟩
  by_cases h4 : score ≤ 2365
  · exact ⟨2353,2365,by omega,h4,Block2304.row50 joined2304⟩
  by_cases h5 : score ≤ 2378
  · exact ⟨2366,2378,by omega,h5,Block2304.row51 joined2304⟩
  by_cases h6 : score ≤ 2391
  · exact ⟨2379,2391,by omega,h6,Block2304.row52 joined2304⟩
  by_cases h7 : score ≤ 2404
  · exact ⟨2392,2404,by omega,h7,Block2304.row53 joined2304⟩
  by_cases h8 : score ≤ 2417
  · exact ⟨2405,2417,by omega,h8,Block2304.row54 joined2304⟩
  by_cases h9 : score ≤ 2430
  · exact ⟨2418,2430,by omega,h9,Block2304.row55 joined2304⟩
  by_cases h10 : score ≤ 2443
  · exact ⟨2431,2443,by omega,h10,Block2304.row56 joined2304⟩
  by_cases h11 : score ≤ 2456
  · exact ⟨2444,2456,by omega,h11,Block2304.row57 joined2304⟩
  by_cases h12 : score ≤ 2469
  · exact ⟨2457,2469,by omega,h12,Block2304.row58 joined2304⟩
  by_cases h13 : score ≤ 2482
  · exact ⟨2470,2482,by omega,h13,Block2304.row59 joined2304⟩
  by_cases h14 : score ≤ 2495
  · exact ⟨2483,2495,by omega,h14,Block2304.row60 joined2304⟩
  by_cases h15 : score ≤ 2508
  · exact ⟨2496,2508,by omega,h15,Block2304.row61 joined2304⟩
  by_cases h16 : score ≤ 2522
  · exact ⟨2509,2522,by omega,h16,Block2304.row62 joined2304⟩
  by_cases h17 : score ≤ 2536
  · exact ⟨2523,2536,by omega,h17,Block2304.row63 joined2304⟩
  by_cases h18 : score ≤ 2550
  · exact ⟨2537,2550,by omega,h18,Block2304.row64 joined2304⟩
  by_cases h19 : score ≤ 2564
  · exact ⟨2551,2564,by omega,h19,Block2560.row65 joined2560⟩
  by_cases h20 : score ≤ 2578
  · exact ⟨2565,2578,by omega,h20,Block2560.row66 joined2560⟩
  by_cases h21 : score ≤ 2592
  · exact ⟨2579,2592,by omega,h21,Block2560.row67 joined2560⟩
  by_cases h22 : score ≤ 2606
  · exact ⟨2593,2606,by omega,h22,Block2560.row68 joined2560⟩
  by_cases h23 : score ≤ 2620
  · exact ⟨2607,2620,by omega,h23,Block2560.row69 joined2560⟩
  by_cases h24 : score ≤ 2634
  · exact ⟨2621,2634,by omega,h24,Block2560.row70 joined2560⟩
  by_cases h25 : score ≤ 2648
  · exact ⟨2635,2648,by omega,h25,Block2560.row71 joined2560⟩
  by_cases h26 : score ≤ 2662
  · exact ⟨2649,2662,by omega,h26,Block2560.row72 joined2560⟩
  by_cases h27 : score ≤ 2676
  · exact ⟨2663,2676,by omega,h27,Block2560.row73 joined2560⟩
  by_cases h28 : score ≤ 2690
  · exact ⟨2677,2690,by omega,h28,Block2560.row74 joined2560⟩
  by_cases h29 : score ≤ 2704
  · exact ⟨2691,2704,by omega,h29,Block2560.row75 joined2560⟩
  by_cases h30 : score ≤ 2719
  · exact ⟨2705,2719,by omega,h30,Block2560.row76 joined2560⟩
  by_cases h31 : score ≤ 2734
  · exact ⟨2720,2734,by omega,h31,Block2560.row77 joined2560⟩
  by_cases h32 : score ≤ 2749
  · exact ⟨2735,2749,by omega,h32,Block2560.row78 joined2560⟩
  by_cases h33 : score ≤ 2764
  · exact ⟨2750,2764,by omega,h33,Block2560.row79 joined2560⟩
  by_cases h34 : score ≤ 2779
  · exact ⟨2765,2779,by omega,h34,Block2560.row80 joined2560⟩
  by_cases h35 : score ≤ 2794
  · exact ⟨2780,2794,by omega,h35,Block2560.row81 joined2560⟩
  by_cases h36 : score ≤ 2809
  · exact ⟨2795,2809,by omega,h36,Block2560.row82 joined2560⟩
  by_cases h37 : score ≤ 2824
  · exact ⟨2810,2824,by omega,h37,Block2816.row83 joined2816⟩
  by_cases h38 : score ≤ 2839
  · exact ⟨2825,2839,by omega,h38,Block2816.row84 joined2816⟩
  by_cases h39 : score ≤ 2854
  · exact ⟨2840,2854,by omega,h39,Block2816.row85 joined2816⟩
  by_cases h40 : score ≤ 2869
  · exact ⟨2855,2869,by omega,h40,Block2816.row86 joined2816⟩
  by_cases h41 : score ≤ 2884
  · exact ⟨2870,2884,by omega,h41,Block2816.row87 joined2816⟩
  by_cases h42 : score ≤ 2899
  · exact ⟨2885,2899,by omega,h42,Block2816.row88 joined2816⟩
  by_cases h43 : score ≤ 2914
  · exact ⟨2900,2914,by omega,h43,Block2816.row89 joined2816⟩
  by_cases h44 : score ≤ 2930
  · exact ⟨2915,2930,by omega,h44,Block2816.row90 joined2816⟩
  by_cases h45 : score ≤ 2946
  · exact ⟨2931,2946,by omega,h45,Block2816.row91 joined2816⟩
  by_cases h46 : score ≤ 2962
  · exact ⟨2947,2962,by omega,h46,Block2816.row92 joined2816⟩
  by_cases h47 : score ≤ 2978
  · exact ⟨2963,2978,by omega,h47,Block2816.row93 joined2816⟩
  by_cases h48 : score ≤ 2994
  · exact ⟨2979,2994,by omega,h48,Block2816.row94 joined2816⟩
  by_cases h49 : score ≤ 3010
  · exact ⟨2995,3010,by omega,h49,Block2816.row95 joined2816⟩
  by_cases h50 : score ≤ 3026
  · exact ⟨3011,3026,by omega,h50,Block2816.row96 joined2816⟩
  by_cases h51 : score ≤ 3042
  · exact ⟨3027,3042,by omega,h51,Block2816.row97 joined2816⟩
  by_cases h52 : score ≤ 3058
  · exact ⟨3043,3058,by omega,h52,Block2816.row98 joined2816⟩
  by_cases h53 : score ≤ 3074
  · exact ⟨3059,3074,by omega,h53,Block3072.row99 joined3072⟩
  by_cases h54 : score ≤ 3090
  · exact ⟨3075,3090,by omega,h54,Block3072.row100 joined3072⟩
  by_cases h55 : score ≤ 3106
  · exact ⟨3091,3106,by omega,h55,Block3072.row101 joined3072⟩
  by_cases h56 : score ≤ 3123
  · exact ⟨3107,3123,by omega,h56,Block3072.row102 joined3072⟩
  by_cases h57 : score ≤ 3140
  · exact ⟨3124,3140,by omega,h57,Block3072.row103 joined3072⟩
  by_cases h58 : score ≤ 3157
  · exact ⟨3141,3157,by omega,h58,Block3072.row104 joined3072⟩
  by_cases h59 : score ≤ 3174
  · exact ⟨3158,3174,by omega,h59,Block3072.row105 joined3072⟩
  by_cases h60 : score ≤ 3191
  · exact ⟨3175,3191,by omega,h60,Block3072.row106 joined3072⟩
  by_cases h61 : score ≤ 3208
  · exact ⟨3192,3208,by omega,h61,Block3072.row107 joined3072⟩
  exact ⟨3209,3225,by omega,upper,Block3072.row108 joined3072⟩

theorem holdsAt_through_3225 {n : ℕ} (lower : 4952*10^537 ≤ n)
    (upper : ∀ r, TailEarlyRows.cutoffScore (log ((TailModel.ends n r).2:ℝ)) ≤ 3225) :
    HoldsAt n := by
  have theta := CompactThetaCount.theta4
  have rh := TailPrimeInputsRH.rh
  refine TailA8Repriced.through_scored_rows_of_main theta
    (fun hL lo hi => earlyMain_from_slab rh theta checked_first_slab hL lo hi)
    (cap:=3225) ?_ lower upper
  intro L height lo hi
  by_cases afterEarly : 1788 ≤ TailEarlyRows.cutoffScore L
  · obtain ⟨a,b,ascore,bscore,cert⟩ := covered_through_3225 afterEarly hi
    exact ⟨b, TailA10Upstream.cutoff_fits
      (TailA10Upstream.encloses (by linarith only [height]) ascore bscore),
      actualMain_of_certificate rh theta height ascore bscore cert⟩
  · have earlyEnd : TailEarlyRows.cutoffScore L ≤ 1787 := by omega
    exact ⟨1787, TailA10Upstream.cutoff_fits
      (TailA10Upstream.encloses (by linarith only [height]) lo earlyEnd),
      actualMain_of_certificate rh theta height lo earlyEnd checked_first_slab⟩

/-- Both half intervals throughout the checked tail prefix through `10^978`. -/
theorem holdsAt_through_10_pow_978 {n : ℕ}
    (lower : 4952*10^537 ≤ n) (upper : n ≤ 10^978) : HoldsAt n := by
  apply holdsAt_through_3225 lower
  have hn : 199 ≤ n := calc
    _ ≤ 4952*(1:ℕ) := by decide
    _ ≤ 4952*10^537 := Nat.mul_le_mul_left _ (Nat.one_le_pow _ _ (by decide))
    _ ≤ _ := lower
  exact cutoff_of_integer_upper (power:=6498) hn upper (by decide +kernel) (by decide)

#print axioms holdsAt_through_10_pow_978

end OppermannP2.TailA8Repriced.NoFinitePsi
