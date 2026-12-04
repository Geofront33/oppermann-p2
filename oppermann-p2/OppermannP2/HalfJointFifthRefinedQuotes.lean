import OppermannP2.HalfJointFifthRefinedPrices

namespace OppermannP2.HalfJoint.FifthRefined

open RefinedFamily

set_option Elab.async false
set_option maxRecDepth 50000
set_option maxHeartbeats 0

private theorem block2048_21 : feeCheck 2048 21 = true := by decide +kernel

private theorem block2069_22 : feeCheck 2069 22 = true := by decide +kernel

private theorem block2048_43 : feeCheck 2048 43 = true := 
  check_join (G:=geometry) (hi:=13640) (picked:=picked) (price:=price)
    (start:=2048) (left:=21) (right:=22) block2048_21 block2069_22

private theorem block2091_22 : feeCheck 2091 22 = true := by decide +kernel

private theorem block2113_22 : feeCheck 2113 22 = true := by decide +kernel

private theorem block2091_44 : feeCheck 2091 44 = true := 
  check_join (G:=geometry) (hi:=13640) (picked:=picked) (price:=price)
    (start:=2091) (left:=22) (right:=22) block2091_22 block2113_22

private theorem block2048_87 : feeCheck 2048 87 = true := 
  check_join (G:=geometry) (hi:=13640) (picked:=picked) (price:=price)
    (start:=2048) (left:=43) (right:=44) block2048_43 block2091_44

private theorem block2135_22 : feeCheck 2135 22 = true := by decide +kernel

private theorem block2157_22 : feeCheck 2157 22 = true := by decide +kernel

private theorem block2135_44 : feeCheck 2135 44 = true := 
  check_join (G:=geometry) (hi:=13640) (picked:=picked) (price:=price)
    (start:=2135) (left:=22) (right:=22) block2135_22 block2157_22

private theorem block2179_22 : feeCheck 2179 22 = true := by decide +kernel

private theorem block2201_22 : feeCheck 2201 22 = true := by decide +kernel

private theorem block2179_44 : feeCheck 2179 44 = true := 
  check_join (G:=geometry) (hi:=13640) (picked:=picked) (price:=price)
    (start:=2179) (left:=22) (right:=22) block2179_22 block2201_22

private theorem block2135_88 : feeCheck 2135 88 = true := 
  check_join (G:=geometry) (hi:=13640) (picked:=picked) (price:=price)
    (start:=2135) (left:=44) (right:=44) block2135_44 block2179_44

private theorem block2048_175 : feeCheck 2048 175 = true := 
  check_join (G:=geometry) (hi:=13640) (picked:=picked) (price:=price)
    (start:=2048) (left:=87) (right:=88) block2048_87 block2135_88

private theorem block2223_22 : feeCheck 2223 22 = true := by decide +kernel

private theorem block2245_22 : feeCheck 2245 22 = true := by decide +kernel

private theorem block2223_44 : feeCheck 2223 44 = true := 
  check_join (G:=geometry) (hi:=13640) (picked:=picked) (price:=price)
    (start:=2223) (left:=22) (right:=22) block2223_22 block2245_22

private theorem block2267_22 : feeCheck 2267 22 = true := by decide +kernel

private theorem block2289_22 : feeCheck 2289 22 = true := by decide +kernel

private theorem block2267_44 : feeCheck 2267 44 = true := 
  check_join (G:=geometry) (hi:=13640) (picked:=picked) (price:=price)
    (start:=2267) (left:=22) (right:=22) block2267_22 block2289_22

private theorem block2223_88 : feeCheck 2223 88 = true := 
  check_join (G:=geometry) (hi:=13640) (picked:=picked) (price:=price)
    (start:=2223) (left:=44) (right:=44) block2223_44 block2267_44

private theorem block2311_22 : feeCheck 2311 22 = true := by decide +kernel

private theorem block2333_22 : feeCheck 2333 22 = true := by decide +kernel

private theorem block2311_44 : feeCheck 2311 44 = true := 
  check_join (G:=geometry) (hi:=13640) (picked:=picked) (price:=price)
    (start:=2311) (left:=22) (right:=22) block2311_22 block2333_22

private theorem block2355_22 : feeCheck 2355 22 = true := by decide +kernel

private theorem block2377_22 : feeCheck 2377 22 = true := by decide +kernel

private theorem block2355_44 : feeCheck 2355 44 = true := 
  check_join (G:=geometry) (hi:=13640) (picked:=picked) (price:=price)
    (start:=2355) (left:=22) (right:=22) block2355_22 block2377_22

private theorem block2311_88 : feeCheck 2311 88 = true := 
  check_join (G:=geometry) (hi:=13640) (picked:=picked) (price:=price)
    (start:=2311) (left:=44) (right:=44) block2311_44 block2355_44

private theorem block2223_176 : feeCheck 2223 176 = true := 
  check_join (G:=geometry) (hi:=13640) (picked:=picked) (price:=price)
    (start:=2223) (left:=88) (right:=88) block2223_88 block2311_88

private theorem block2048_351 : feeCheck 2048 351 = true := 
  check_join (G:=geometry) (hi:=13640) (picked:=picked) (price:=price)
    (start:=2048) (left:=175) (right:=176) block2048_175 block2223_176

private theorem block2399_22 : feeCheck 2399 22 = true := by decide +kernel

private theorem block2421_22 : feeCheck 2421 22 = true := by decide +kernel

private theorem block2399_44 : feeCheck 2399 44 = true := 
  check_join (G:=geometry) (hi:=13640) (picked:=picked) (price:=price)
    (start:=2399) (left:=22) (right:=22) block2399_22 block2421_22

private theorem block2443_22 : feeCheck 2443 22 = true := by decide +kernel

private theorem block2465_22 : feeCheck 2465 22 = true := by decide +kernel

private theorem block2443_44 : feeCheck 2443 44 = true := 
  check_join (G:=geometry) (hi:=13640) (picked:=picked) (price:=price)
    (start:=2443) (left:=22) (right:=22) block2443_22 block2465_22

private theorem block2399_88 : feeCheck 2399 88 = true := 
  check_join (G:=geometry) (hi:=13640) (picked:=picked) (price:=price)
    (start:=2399) (left:=44) (right:=44) block2399_44 block2443_44

private theorem block2487_22 : feeCheck 2487 22 = true := by decide +kernel

private theorem block2509_22 : feeCheck 2509 22 = true := by decide +kernel

private theorem block2487_44 : feeCheck 2487 44 = true := 
  check_join (G:=geometry) (hi:=13640) (picked:=picked) (price:=price)
    (start:=2487) (left:=22) (right:=22) block2487_22 block2509_22

private theorem block2531_22 : feeCheck 2531 22 = true := by decide +kernel

private theorem block2553_22 : feeCheck 2553 22 = true := by decide +kernel

private theorem block2531_44 : feeCheck 2531 44 = true := 
  check_join (G:=geometry) (hi:=13640) (picked:=picked) (price:=price)
    (start:=2531) (left:=22) (right:=22) block2531_22 block2553_22

private theorem block2487_88 : feeCheck 2487 88 = true := 
  check_join (G:=geometry) (hi:=13640) (picked:=picked) (price:=price)
    (start:=2487) (left:=44) (right:=44) block2487_44 block2531_44

private theorem block2399_176 : feeCheck 2399 176 = true := 
  check_join (G:=geometry) (hi:=13640) (picked:=picked) (price:=price)
    (start:=2399) (left:=88) (right:=88) block2399_88 block2487_88

private theorem block2575_22 : feeCheck 2575 22 = true := by decide +kernel

private theorem block2597_22 : feeCheck 2597 22 = true := by decide +kernel

private theorem block2575_44 : feeCheck 2575 44 = true := 
  check_join (G:=geometry) (hi:=13640) (picked:=picked) (price:=price)
    (start:=2575) (left:=22) (right:=22) block2575_22 block2597_22

private theorem block2619_22 : feeCheck 2619 22 = true := by decide +kernel

private theorem block2641_22 : feeCheck 2641 22 = true := by decide +kernel

private theorem block2619_44 : feeCheck 2619 44 = true := 
  check_join (G:=geometry) (hi:=13640) (picked:=picked) (price:=price)
    (start:=2619) (left:=22) (right:=22) block2619_22 block2641_22

private theorem block2575_88 : feeCheck 2575 88 = true := 
  check_join (G:=geometry) (hi:=13640) (picked:=picked) (price:=price)
    (start:=2575) (left:=44) (right:=44) block2575_44 block2619_44

private theorem block2663_22 : feeCheck 2663 22 = true := by decide +kernel

private theorem block2685_22 : feeCheck 2685 22 = true := by decide +kernel

private theorem block2663_44 : feeCheck 2663 44 = true := 
  check_join (G:=geometry) (hi:=13640) (picked:=picked) (price:=price)
    (start:=2663) (left:=22) (right:=22) block2663_22 block2685_22

private theorem block2707_22 : feeCheck 2707 22 = true := by decide +kernel

private theorem block2729_22 : feeCheck 2729 22 = true := by decide +kernel

private theorem block2707_44 : feeCheck 2707 44 = true := 
  check_join (G:=geometry) (hi:=13640) (picked:=picked) (price:=price)
    (start:=2707) (left:=22) (right:=22) block2707_22 block2729_22

private theorem block2663_88 : feeCheck 2663 88 = true := 
  check_join (G:=geometry) (hi:=13640) (picked:=picked) (price:=price)
    (start:=2663) (left:=44) (right:=44) block2663_44 block2707_44

private theorem block2575_176 : feeCheck 2575 176 = true := 
  check_join (G:=geometry) (hi:=13640) (picked:=picked) (price:=price)
    (start:=2575) (left:=88) (right:=88) block2575_88 block2663_88

private theorem block2399_352 : feeCheck 2399 352 = true := 
  check_join (G:=geometry) (hi:=13640) (picked:=picked) (price:=price)
    (start:=2399) (left:=176) (right:=176) block2399_176 block2575_176

private theorem block2048_703 : feeCheck 2048 703 = true := 
  check_join (G:=geometry) (hi:=13640) (picked:=picked) (price:=price)
    (start:=2048) (left:=351) (right:=352) block2048_351 block2399_352

private theorem block2751_22 : feeCheck 2751 22 = true := by decide +kernel

private theorem block2773_22 : feeCheck 2773 22 = true := by decide +kernel

private theorem block2751_44 : feeCheck 2751 44 = true := 
  check_join (G:=geometry) (hi:=13640) (picked:=picked) (price:=price)
    (start:=2751) (left:=22) (right:=22) block2751_22 block2773_22

private theorem block2795_22 : feeCheck 2795 22 = true := by decide +kernel

private theorem block2817_22 : feeCheck 2817 22 = true := by decide +kernel

private theorem block2795_44 : feeCheck 2795 44 = true := 
  check_join (G:=geometry) (hi:=13640) (picked:=picked) (price:=price)
    (start:=2795) (left:=22) (right:=22) block2795_22 block2817_22

private theorem block2751_88 : feeCheck 2751 88 = true := 
  check_join (G:=geometry) (hi:=13640) (picked:=picked) (price:=price)
    (start:=2751) (left:=44) (right:=44) block2751_44 block2795_44

private theorem block2839_22 : feeCheck 2839 22 = true := by decide +kernel

private theorem block2861_22 : feeCheck 2861 22 = true := by decide +kernel

private theorem block2839_44 : feeCheck 2839 44 = true := 
  check_join (G:=geometry) (hi:=13640) (picked:=picked) (price:=price)
    (start:=2839) (left:=22) (right:=22) block2839_22 block2861_22

private theorem block2883_22 : feeCheck 2883 22 = true := by decide +kernel

private theorem block2905_22 : feeCheck 2905 22 = true := by decide +kernel

private theorem block2883_44 : feeCheck 2883 44 = true := 
  check_join (G:=geometry) (hi:=13640) (picked:=picked) (price:=price)
    (start:=2883) (left:=22) (right:=22) block2883_22 block2905_22

private theorem block2839_88 : feeCheck 2839 88 = true := 
  check_join (G:=geometry) (hi:=13640) (picked:=picked) (price:=price)
    (start:=2839) (left:=44) (right:=44) block2839_44 block2883_44

private theorem block2751_176 : feeCheck 2751 176 = true := 
  check_join (G:=geometry) (hi:=13640) (picked:=picked) (price:=price)
    (start:=2751) (left:=88) (right:=88) block2751_88 block2839_88

private theorem block2927_22 : feeCheck 2927 22 = true := by decide +kernel

private theorem block2949_22 : feeCheck 2949 22 = true := by decide +kernel

private theorem block2927_44 : feeCheck 2927 44 = true := 
  check_join (G:=geometry) (hi:=13640) (picked:=picked) (price:=price)
    (start:=2927) (left:=22) (right:=22) block2927_22 block2949_22

private theorem block2971_22 : feeCheck 2971 22 = true := by decide +kernel

private theorem block2993_22 : feeCheck 2993 22 = true := by decide +kernel

private theorem block2971_44 : feeCheck 2971 44 = true := 
  check_join (G:=geometry) (hi:=13640) (picked:=picked) (price:=price)
    (start:=2971) (left:=22) (right:=22) block2971_22 block2993_22

private theorem block2927_88 : feeCheck 2927 88 = true := 
  check_join (G:=geometry) (hi:=13640) (picked:=picked) (price:=price)
    (start:=2927) (left:=44) (right:=44) block2927_44 block2971_44

private theorem block3015_22 : feeCheck 3015 22 = true := by decide +kernel

private theorem block3037_22 : feeCheck 3037 22 = true := by decide +kernel

private theorem block3015_44 : feeCheck 3015 44 = true := 
  check_join (G:=geometry) (hi:=13640) (picked:=picked) (price:=price)
    (start:=3015) (left:=22) (right:=22) block3015_22 block3037_22

private theorem block3059_22 : feeCheck 3059 22 = true := by decide +kernel

private theorem block3081_22 : feeCheck 3081 22 = true := by decide +kernel

private theorem block3059_44 : feeCheck 3059 44 = true := 
  check_join (G:=geometry) (hi:=13640) (picked:=picked) (price:=price)
    (start:=3059) (left:=22) (right:=22) block3059_22 block3081_22

private theorem block3015_88 : feeCheck 3015 88 = true := 
  check_join (G:=geometry) (hi:=13640) (picked:=picked) (price:=price)
    (start:=3015) (left:=44) (right:=44) block3015_44 block3059_44

private theorem block2927_176 : feeCheck 2927 176 = true := 
  check_join (G:=geometry) (hi:=13640) (picked:=picked) (price:=price)
    (start:=2927) (left:=88) (right:=88) block2927_88 block3015_88

private theorem block2751_352 : feeCheck 2751 352 = true := 
  check_join (G:=geometry) (hi:=13640) (picked:=picked) (price:=price)
    (start:=2751) (left:=176) (right:=176) block2751_176 block2927_176

private theorem block3103_22 : feeCheck 3103 22 = true := by decide +kernel

private theorem block3125_22 : feeCheck 3125 22 = true := by decide +kernel

private theorem block3103_44 : feeCheck 3103 44 = true := 
  check_join (G:=geometry) (hi:=13640) (picked:=picked) (price:=price)
    (start:=3103) (left:=22) (right:=22) block3103_22 block3125_22

private theorem block3147_22 : feeCheck 3147 22 = true := by decide +kernel

private theorem block3169_22 : feeCheck 3169 22 = true := by decide +kernel

private theorem block3147_44 : feeCheck 3147 44 = true := 
  check_join (G:=geometry) (hi:=13640) (picked:=picked) (price:=price)
    (start:=3147) (left:=22) (right:=22) block3147_22 block3169_22

private theorem block3103_88 : feeCheck 3103 88 = true := 
  check_join (G:=geometry) (hi:=13640) (picked:=picked) (price:=price)
    (start:=3103) (left:=44) (right:=44) block3103_44 block3147_44

private theorem block3191_22 : feeCheck 3191 22 = true := by decide +kernel

private theorem block3213_22 : feeCheck 3213 22 = true := by decide +kernel

private theorem block3191_44 : feeCheck 3191 44 = true := 
  check_join (G:=geometry) (hi:=13640) (picked:=picked) (price:=price)
    (start:=3191) (left:=22) (right:=22) block3191_22 block3213_22

private theorem block3235_22 : feeCheck 3235 22 = true := by decide +kernel

private theorem block3257_22 : feeCheck 3257 22 = true := by decide +kernel

private theorem block3235_44 : feeCheck 3235 44 = true := 
  check_join (G:=geometry) (hi:=13640) (picked:=picked) (price:=price)
    (start:=3235) (left:=22) (right:=22) block3235_22 block3257_22

private theorem block3191_88 : feeCheck 3191 88 = true := 
  check_join (G:=geometry) (hi:=13640) (picked:=picked) (price:=price)
    (start:=3191) (left:=44) (right:=44) block3191_44 block3235_44

private theorem block3103_176 : feeCheck 3103 176 = true := 
  check_join (G:=geometry) (hi:=13640) (picked:=picked) (price:=price)
    (start:=3103) (left:=88) (right:=88) block3103_88 block3191_88

private theorem block3279_22 : feeCheck 3279 22 = true := by decide +kernel

private theorem block3301_22 : feeCheck 3301 22 = true := by decide +kernel

private theorem block3279_44 : feeCheck 3279 44 = true := 
  check_join (G:=geometry) (hi:=13640) (picked:=picked) (price:=price)
    (start:=3279) (left:=22) (right:=22) block3279_22 block3301_22

private theorem block3323_22 : feeCheck 3323 22 = true := by decide +kernel

private theorem block3345_22 : feeCheck 3345 22 = true := by decide +kernel

private theorem block3323_44 : feeCheck 3323 44 = true := 
  check_join (G:=geometry) (hi:=13640) (picked:=picked) (price:=price)
    (start:=3323) (left:=22) (right:=22) block3323_22 block3345_22

private theorem block3279_88 : feeCheck 3279 88 = true := 
  check_join (G:=geometry) (hi:=13640) (picked:=picked) (price:=price)
    (start:=3279) (left:=44) (right:=44) block3279_44 block3323_44

private theorem block3367_22 : feeCheck 3367 22 = true := by decide +kernel

private theorem block3389_22 : feeCheck 3389 22 = true := by decide +kernel

private theorem block3367_44 : feeCheck 3367 44 = true := 
  check_join (G:=geometry) (hi:=13640) (picked:=picked) (price:=price)
    (start:=3367) (left:=22) (right:=22) block3367_22 block3389_22

private theorem block3411_22 : feeCheck 3411 22 = true := by decide +kernel

private theorem block3433_22 : feeCheck 3433 22 = true := by decide +kernel

private theorem block3411_44 : feeCheck 3411 44 = true := 
  check_join (G:=geometry) (hi:=13640) (picked:=picked) (price:=price)
    (start:=3411) (left:=22) (right:=22) block3411_22 block3433_22

private theorem block3367_88 : feeCheck 3367 88 = true := 
  check_join (G:=geometry) (hi:=13640) (picked:=picked) (price:=price)
    (start:=3367) (left:=44) (right:=44) block3367_44 block3411_44

private theorem block3279_176 : feeCheck 3279 176 = true := 
  check_join (G:=geometry) (hi:=13640) (picked:=picked) (price:=price)
    (start:=3279) (left:=88) (right:=88) block3279_88 block3367_88

private theorem block3103_352 : feeCheck 3103 352 = true := 
  check_join (G:=geometry) (hi:=13640) (picked:=picked) (price:=price)
    (start:=3103) (left:=176) (right:=176) block3103_176 block3279_176

private theorem block2751_704 : feeCheck 2751 704 = true := 
  check_join (G:=geometry) (hi:=13640) (picked:=picked) (price:=price)
    (start:=2751) (left:=352) (right:=352) block2751_352 block3103_352

private theorem block2048_1407 : feeCheck 2048 1407 = true := 
  check_join (G:=geometry) (hi:=13640) (picked:=picked) (price:=price)
    (start:=2048) (left:=703) (right:=704) block2048_703 block2751_704

private theorem block3455_21 : feeCheck 3455 21 = true := by decide +kernel

private theorem block3476_22 : feeCheck 3476 22 = true := by decide +kernel

private theorem block3455_43 : feeCheck 3455 43 = true := 
  check_join (G:=geometry) (hi:=13640) (picked:=picked) (price:=price)
    (start:=3455) (left:=21) (right:=22) block3455_21 block3476_22

private theorem block3498_22 : feeCheck 3498 22 = true := by decide +kernel

private theorem block3520_22 : feeCheck 3520 22 = true := by decide +kernel

private theorem block3498_44 : feeCheck 3498 44 = true := 
  check_join (G:=geometry) (hi:=13640) (picked:=picked) (price:=price)
    (start:=3498) (left:=22) (right:=22) block3498_22 block3520_22

private theorem block3455_87 : feeCheck 3455 87 = true := 
  check_join (G:=geometry) (hi:=13640) (picked:=picked) (price:=price)
    (start:=3455) (left:=43) (right:=44) block3455_43 block3498_44

private theorem block3542_22 : feeCheck 3542 22 = true := by decide +kernel

private theorem block3564_22 : feeCheck 3564 22 = true := by decide +kernel

private theorem block3542_44 : feeCheck 3542 44 = true := 
  check_join (G:=geometry) (hi:=13640) (picked:=picked) (price:=price)
    (start:=3542) (left:=22) (right:=22) block3542_22 block3564_22

private theorem block3586_22 : feeCheck 3586 22 = true := by decide +kernel

private theorem block3608_22 : feeCheck 3608 22 = true := by decide +kernel

private theorem block3586_44 : feeCheck 3586 44 = true := 
  check_join (G:=geometry) (hi:=13640) (picked:=picked) (price:=price)
    (start:=3586) (left:=22) (right:=22) block3586_22 block3608_22

private theorem block3542_88 : feeCheck 3542 88 = true := 
  check_join (G:=geometry) (hi:=13640) (picked:=picked) (price:=price)
    (start:=3542) (left:=44) (right:=44) block3542_44 block3586_44

private theorem block3455_175 : feeCheck 3455 175 = true := 
  check_join (G:=geometry) (hi:=13640) (picked:=picked) (price:=price)
    (start:=3455) (left:=87) (right:=88) block3455_87 block3542_88

private theorem block3630_22 : feeCheck 3630 22 = true := by decide +kernel

private theorem block3652_22 : feeCheck 3652 22 = true := by decide +kernel

private theorem block3630_44 : feeCheck 3630 44 = true := 
  check_join (G:=geometry) (hi:=13640) (picked:=picked) (price:=price)
    (start:=3630) (left:=22) (right:=22) block3630_22 block3652_22

private theorem block3674_22 : feeCheck 3674 22 = true := by decide +kernel

private theorem block3696_22 : feeCheck 3696 22 = true := by decide +kernel

private theorem block3674_44 : feeCheck 3674 44 = true := 
  check_join (G:=geometry) (hi:=13640) (picked:=picked) (price:=price)
    (start:=3674) (left:=22) (right:=22) block3674_22 block3696_22

private theorem block3630_88 : feeCheck 3630 88 = true := 
  check_join (G:=geometry) (hi:=13640) (picked:=picked) (price:=price)
    (start:=3630) (left:=44) (right:=44) block3630_44 block3674_44

private theorem block3718_22 : feeCheck 3718 22 = true := by decide +kernel

private theorem block3740_22 : feeCheck 3740 22 = true := by decide +kernel

private theorem block3718_44 : feeCheck 3718 44 = true := 
  check_join (G:=geometry) (hi:=13640) (picked:=picked) (price:=price)
    (start:=3718) (left:=22) (right:=22) block3718_22 block3740_22

private theorem block3762_22 : feeCheck 3762 22 = true := by decide +kernel

private theorem block3784_22 : feeCheck 3784 22 = true := by decide +kernel

private theorem block3762_44 : feeCheck 3762 44 = true := 
  check_join (G:=geometry) (hi:=13640) (picked:=picked) (price:=price)
    (start:=3762) (left:=22) (right:=22) block3762_22 block3784_22

private theorem block3718_88 : feeCheck 3718 88 = true := 
  check_join (G:=geometry) (hi:=13640) (picked:=picked) (price:=price)
    (start:=3718) (left:=44) (right:=44) block3718_44 block3762_44

private theorem block3630_176 : feeCheck 3630 176 = true := 
  check_join (G:=geometry) (hi:=13640) (picked:=picked) (price:=price)
    (start:=3630) (left:=88) (right:=88) block3630_88 block3718_88

private theorem block3455_351 : feeCheck 3455 351 = true := 
  check_join (G:=geometry) (hi:=13640) (picked:=picked) (price:=price)
    (start:=3455) (left:=175) (right:=176) block3455_175 block3630_176

private theorem block3806_22 : feeCheck 3806 22 = true := by decide +kernel

private theorem block3828_22 : feeCheck 3828 22 = true := by decide +kernel

private theorem block3806_44 : feeCheck 3806 44 = true := 
  check_join (G:=geometry) (hi:=13640) (picked:=picked) (price:=price)
    (start:=3806) (left:=22) (right:=22) block3806_22 block3828_22

private theorem block3850_22 : feeCheck 3850 22 = true := by decide +kernel

private theorem block3872_22 : feeCheck 3872 22 = true := by decide +kernel

private theorem block3850_44 : feeCheck 3850 44 = true := 
  check_join (G:=geometry) (hi:=13640) (picked:=picked) (price:=price)
    (start:=3850) (left:=22) (right:=22) block3850_22 block3872_22

private theorem block3806_88 : feeCheck 3806 88 = true := 
  check_join (G:=geometry) (hi:=13640) (picked:=picked) (price:=price)
    (start:=3806) (left:=44) (right:=44) block3806_44 block3850_44

private theorem block3894_22 : feeCheck 3894 22 = true := by decide +kernel

private theorem block3916_22 : feeCheck 3916 22 = true := by decide +kernel

private theorem block3894_44 : feeCheck 3894 44 = true := 
  check_join (G:=geometry) (hi:=13640) (picked:=picked) (price:=price)
    (start:=3894) (left:=22) (right:=22) block3894_22 block3916_22

private theorem block3938_22 : feeCheck 3938 22 = true := by decide +kernel

private theorem block3960_22 : feeCheck 3960 22 = true := by decide +kernel

private theorem block3938_44 : feeCheck 3938 44 = true := 
  check_join (G:=geometry) (hi:=13640) (picked:=picked) (price:=price)
    (start:=3938) (left:=22) (right:=22) block3938_22 block3960_22

private theorem block3894_88 : feeCheck 3894 88 = true := 
  check_join (G:=geometry) (hi:=13640) (picked:=picked) (price:=price)
    (start:=3894) (left:=44) (right:=44) block3894_44 block3938_44

private theorem block3806_176 : feeCheck 3806 176 = true := 
  check_join (G:=geometry) (hi:=13640) (picked:=picked) (price:=price)
    (start:=3806) (left:=88) (right:=88) block3806_88 block3894_88

private theorem block3982_22 : feeCheck 3982 22 = true := by decide +kernel

private theorem block4004_22 : feeCheck 4004 22 = true := by decide +kernel

private theorem block3982_44 : feeCheck 3982 44 = true := 
  check_join (G:=geometry) (hi:=13640) (picked:=picked) (price:=price)
    (start:=3982) (left:=22) (right:=22) block3982_22 block4004_22

private theorem block4026_22 : feeCheck 4026 22 = true := by decide +kernel

private theorem block4048_22 : feeCheck 4048 22 = true := by decide +kernel

private theorem block4026_44 : feeCheck 4026 44 = true := 
  check_join (G:=geometry) (hi:=13640) (picked:=picked) (price:=price)
    (start:=4026) (left:=22) (right:=22) block4026_22 block4048_22

private theorem block3982_88 : feeCheck 3982 88 = true := 
  check_join (G:=geometry) (hi:=13640) (picked:=picked) (price:=price)
    (start:=3982) (left:=44) (right:=44) block3982_44 block4026_44

private theorem block4070_22 : feeCheck 4070 22 = true := by decide +kernel

private theorem block4092_22 : feeCheck 4092 22 = true := by decide +kernel

private theorem block4070_44 : feeCheck 4070 44 = true := 
  check_join (G:=geometry) (hi:=13640) (picked:=picked) (price:=price)
    (start:=4070) (left:=22) (right:=22) block4070_22 block4092_22

private theorem block4114_22 : feeCheck 4114 22 = true := by decide +kernel

private theorem block4136_22 : feeCheck 4136 22 = true := by decide +kernel

private theorem block4114_44 : feeCheck 4114 44 = true := 
  check_join (G:=geometry) (hi:=13640) (picked:=picked) (price:=price)
    (start:=4114) (left:=22) (right:=22) block4114_22 block4136_22

private theorem block4070_88 : feeCheck 4070 88 = true := 
  check_join (G:=geometry) (hi:=13640) (picked:=picked) (price:=price)
    (start:=4070) (left:=44) (right:=44) block4070_44 block4114_44

private theorem block3982_176 : feeCheck 3982 176 = true := 
  check_join (G:=geometry) (hi:=13640) (picked:=picked) (price:=price)
    (start:=3982) (left:=88) (right:=88) block3982_88 block4070_88

private theorem block3806_352 : feeCheck 3806 352 = true := 
  check_join (G:=geometry) (hi:=13640) (picked:=picked) (price:=price)
    (start:=3806) (left:=176) (right:=176) block3806_176 block3982_176

private theorem block3455_703 : feeCheck 3455 703 = true := 
  check_join (G:=geometry) (hi:=13640) (picked:=picked) (price:=price)
    (start:=3455) (left:=351) (right:=352) block3455_351 block3806_352

private theorem block4158_22 : feeCheck 4158 22 = true := by decide +kernel

private theorem block4180_22 : feeCheck 4180 22 = true := by decide +kernel

private theorem block4158_44 : feeCheck 4158 44 = true := 
  check_join (G:=geometry) (hi:=13640) (picked:=picked) (price:=price)
    (start:=4158) (left:=22) (right:=22) block4158_22 block4180_22

private theorem block4202_22 : feeCheck 4202 22 = true := by decide +kernel

private theorem block4224_22 : feeCheck 4224 22 = true := by decide +kernel

private theorem block4202_44 : feeCheck 4202 44 = true := 
  check_join (G:=geometry) (hi:=13640) (picked:=picked) (price:=price)
    (start:=4202) (left:=22) (right:=22) block4202_22 block4224_22

private theorem block4158_88 : feeCheck 4158 88 = true := 
  check_join (G:=geometry) (hi:=13640) (picked:=picked) (price:=price)
    (start:=4158) (left:=44) (right:=44) block4158_44 block4202_44

private theorem block4246_22 : feeCheck 4246 22 = true := by decide +kernel

private theorem block4268_22 : feeCheck 4268 22 = true := by decide +kernel

private theorem block4246_44 : feeCheck 4246 44 = true := 
  check_join (G:=geometry) (hi:=13640) (picked:=picked) (price:=price)
    (start:=4246) (left:=22) (right:=22) block4246_22 block4268_22

private theorem block4290_22 : feeCheck 4290 22 = true := by decide +kernel

private theorem block4312_22 : feeCheck 4312 22 = true := by decide +kernel

private theorem block4290_44 : feeCheck 4290 44 = true := 
  check_join (G:=geometry) (hi:=13640) (picked:=picked) (price:=price)
    (start:=4290) (left:=22) (right:=22) block4290_22 block4312_22

private theorem block4246_88 : feeCheck 4246 88 = true := 
  check_join (G:=geometry) (hi:=13640) (picked:=picked) (price:=price)
    (start:=4246) (left:=44) (right:=44) block4246_44 block4290_44

private theorem block4158_176 : feeCheck 4158 176 = true := 
  check_join (G:=geometry) (hi:=13640) (picked:=picked) (price:=price)
    (start:=4158) (left:=88) (right:=88) block4158_88 block4246_88

private theorem block4334_22 : feeCheck 4334 22 = true := by decide +kernel

private theorem block4356_22 : feeCheck 4356 22 = true := by decide +kernel

private theorem block4334_44 : feeCheck 4334 44 = true := 
  check_join (G:=geometry) (hi:=13640) (picked:=picked) (price:=price)
    (start:=4334) (left:=22) (right:=22) block4334_22 block4356_22

private theorem block4378_22 : feeCheck 4378 22 = true := by decide +kernel

private theorem block4400_22 : feeCheck 4400 22 = true := by decide +kernel

private theorem block4378_44 : feeCheck 4378 44 = true := 
  check_join (G:=geometry) (hi:=13640) (picked:=picked) (price:=price)
    (start:=4378) (left:=22) (right:=22) block4378_22 block4400_22

private theorem block4334_88 : feeCheck 4334 88 = true := 
  check_join (G:=geometry) (hi:=13640) (picked:=picked) (price:=price)
    (start:=4334) (left:=44) (right:=44) block4334_44 block4378_44

private theorem block4422_22 : feeCheck 4422 22 = true := by decide +kernel

private theorem block4444_22 : feeCheck 4444 22 = true := by decide +kernel

private theorem block4422_44 : feeCheck 4422 44 = true := 
  check_join (G:=geometry) (hi:=13640) (picked:=picked) (price:=price)
    (start:=4422) (left:=22) (right:=22) block4422_22 block4444_22

private theorem block4466_22 : feeCheck 4466 22 = true := by decide +kernel

private theorem block4488_22 : feeCheck 4488 22 = true := by decide +kernel

private theorem block4466_44 : feeCheck 4466 44 = true := 
  check_join (G:=geometry) (hi:=13640) (picked:=picked) (price:=price)
    (start:=4466) (left:=22) (right:=22) block4466_22 block4488_22

private theorem block4422_88 : feeCheck 4422 88 = true := 
  check_join (G:=geometry) (hi:=13640) (picked:=picked) (price:=price)
    (start:=4422) (left:=44) (right:=44) block4422_44 block4466_44

private theorem block4334_176 : feeCheck 4334 176 = true := 
  check_join (G:=geometry) (hi:=13640) (picked:=picked) (price:=price)
    (start:=4334) (left:=88) (right:=88) block4334_88 block4422_88

private theorem block4158_352 : feeCheck 4158 352 = true := 
  check_join (G:=geometry) (hi:=13640) (picked:=picked) (price:=price)
    (start:=4158) (left:=176) (right:=176) block4158_176 block4334_176

private theorem block4510_22 : feeCheck 4510 22 = true := by decide +kernel

private theorem block4532_22 : feeCheck 4532 22 = true := by decide +kernel

private theorem block4510_44 : feeCheck 4510 44 = true := 
  check_join (G:=geometry) (hi:=13640) (picked:=picked) (price:=price)
    (start:=4510) (left:=22) (right:=22) block4510_22 block4532_22

private theorem block4554_22 : feeCheck 4554 22 = true := by decide +kernel

private theorem block4576_22 : feeCheck 4576 22 = true := by decide +kernel

private theorem block4554_44 : feeCheck 4554 44 = true := 
  check_join (G:=geometry) (hi:=13640) (picked:=picked) (price:=price)
    (start:=4554) (left:=22) (right:=22) block4554_22 block4576_22

private theorem block4510_88 : feeCheck 4510 88 = true := 
  check_join (G:=geometry) (hi:=13640) (picked:=picked) (price:=price)
    (start:=4510) (left:=44) (right:=44) block4510_44 block4554_44

private theorem block4598_22 : feeCheck 4598 22 = true := by decide +kernel

private theorem block4620_22 : feeCheck 4620 22 = true := by decide +kernel

private theorem block4598_44 : feeCheck 4598 44 = true := 
  check_join (G:=geometry) (hi:=13640) (picked:=picked) (price:=price)
    (start:=4598) (left:=22) (right:=22) block4598_22 block4620_22

private theorem block4642_22 : feeCheck 4642 22 = true := by decide +kernel

private theorem block4664_22 : feeCheck 4664 22 = true := by decide +kernel

private theorem block4642_44 : feeCheck 4642 44 = true := 
  check_join (G:=geometry) (hi:=13640) (picked:=picked) (price:=price)
    (start:=4642) (left:=22) (right:=22) block4642_22 block4664_22

private theorem block4598_88 : feeCheck 4598 88 = true := 
  check_join (G:=geometry) (hi:=13640) (picked:=picked) (price:=price)
    (start:=4598) (left:=44) (right:=44) block4598_44 block4642_44

private theorem block4510_176 : feeCheck 4510 176 = true := 
  check_join (G:=geometry) (hi:=13640) (picked:=picked) (price:=price)
    (start:=4510) (left:=88) (right:=88) block4510_88 block4598_88

private theorem block4686_22 : feeCheck 4686 22 = true := by decide +kernel

private theorem block4708_22 : feeCheck 4708 22 = true := by decide +kernel

private theorem block4686_44 : feeCheck 4686 44 = true := 
  check_join (G:=geometry) (hi:=13640) (picked:=picked) (price:=price)
    (start:=4686) (left:=22) (right:=22) block4686_22 block4708_22

private theorem block4730_22 : feeCheck 4730 22 = true := by decide +kernel

private theorem block4752_22 : feeCheck 4752 22 = true := by decide +kernel

private theorem block4730_44 : feeCheck 4730 44 = true := 
  check_join (G:=geometry) (hi:=13640) (picked:=picked) (price:=price)
    (start:=4730) (left:=22) (right:=22) block4730_22 block4752_22

private theorem block4686_88 : feeCheck 4686 88 = true := 
  check_join (G:=geometry) (hi:=13640) (picked:=picked) (price:=price)
    (start:=4686) (left:=44) (right:=44) block4686_44 block4730_44

private theorem block4774_22 : feeCheck 4774 22 = true := by decide +kernel

private theorem block4796_22 : feeCheck 4796 22 = true := by decide +kernel

private theorem block4774_44 : feeCheck 4774 44 = true := 
  check_join (G:=geometry) (hi:=13640) (picked:=picked) (price:=price)
    (start:=4774) (left:=22) (right:=22) block4774_22 block4796_22

private theorem block4818_22 : feeCheck 4818 22 = true := by decide +kernel

private theorem block4840_22 : feeCheck 4840 22 = true := by decide +kernel

private theorem block4818_44 : feeCheck 4818 44 = true := 
  check_join (G:=geometry) (hi:=13640) (picked:=picked) (price:=price)
    (start:=4818) (left:=22) (right:=22) block4818_22 block4840_22

private theorem block4774_88 : feeCheck 4774 88 = true := 
  check_join (G:=geometry) (hi:=13640) (picked:=picked) (price:=price)
    (start:=4774) (left:=44) (right:=44) block4774_44 block4818_44

private theorem block4686_176 : feeCheck 4686 176 = true := 
  check_join (G:=geometry) (hi:=13640) (picked:=picked) (price:=price)
    (start:=4686) (left:=88) (right:=88) block4686_88 block4774_88

private theorem block4510_352 : feeCheck 4510 352 = true := 
  check_join (G:=geometry) (hi:=13640) (picked:=picked) (price:=price)
    (start:=4510) (left:=176) (right:=176) block4510_176 block4686_176

private theorem block4158_704 : feeCheck 4158 704 = true := 
  check_join (G:=geometry) (hi:=13640) (picked:=picked) (price:=price)
    (start:=4158) (left:=352) (right:=352) block4158_352 block4510_352

private theorem block3455_1407 : feeCheck 3455 1407 = true := 
  check_join (G:=geometry) (hi:=13640) (picked:=picked) (price:=price)
    (start:=3455) (left:=703) (right:=704) block3455_703 block4158_704

private theorem block2048_2814 : feeCheck 2048 2814 = true := 
  check_join (G:=geometry) (hi:=13640) (picked:=picked) (price:=price)
    (start:=2048) (left:=1407) (right:=1407) block2048_1407 block3455_1407

private theorem block4862_21 : feeCheck 4862 21 = true := by decide +kernel

private theorem block4883_22 : feeCheck 4883 22 = true := by decide +kernel

private theorem block4862_43 : feeCheck 4862 43 = true := 
  check_join (G:=geometry) (hi:=13640) (picked:=picked) (price:=price)
    (start:=4862) (left:=21) (right:=22) block4862_21 block4883_22

private theorem block4905_22 : feeCheck 4905 22 = true := by decide +kernel

private theorem block4927_22 : feeCheck 4927 22 = true := by decide +kernel

private theorem block4905_44 : feeCheck 4905 44 = true := 
  check_join (G:=geometry) (hi:=13640) (picked:=picked) (price:=price)
    (start:=4905) (left:=22) (right:=22) block4905_22 block4927_22

private theorem block4862_87 : feeCheck 4862 87 = true := 
  check_join (G:=geometry) (hi:=13640) (picked:=picked) (price:=price)
    (start:=4862) (left:=43) (right:=44) block4862_43 block4905_44

private theorem block4949_22 : feeCheck 4949 22 = true := by decide +kernel

private theorem block4971_22 : feeCheck 4971 22 = true := by decide +kernel

private theorem block4949_44 : feeCheck 4949 44 = true := 
  check_join (G:=geometry) (hi:=13640) (picked:=picked) (price:=price)
    (start:=4949) (left:=22) (right:=22) block4949_22 block4971_22

private theorem block4993_22 : feeCheck 4993 22 = true := by decide +kernel

private theorem block5015_22 : feeCheck 5015 22 = true := by decide +kernel

private theorem block4993_44 : feeCheck 4993 44 = true := 
  check_join (G:=geometry) (hi:=13640) (picked:=picked) (price:=price)
    (start:=4993) (left:=22) (right:=22) block4993_22 block5015_22

private theorem block4949_88 : feeCheck 4949 88 = true := 
  check_join (G:=geometry) (hi:=13640) (picked:=picked) (price:=price)
    (start:=4949) (left:=44) (right:=44) block4949_44 block4993_44

private theorem block4862_175 : feeCheck 4862 175 = true := 
  check_join (G:=geometry) (hi:=13640) (picked:=picked) (price:=price)
    (start:=4862) (left:=87) (right:=88) block4862_87 block4949_88

private theorem block5037_22 : feeCheck 5037 22 = true := by decide +kernel

private theorem block5059_22 : feeCheck 5059 22 = true := by decide +kernel

private theorem block5037_44 : feeCheck 5037 44 = true := 
  check_join (G:=geometry) (hi:=13640) (picked:=picked) (price:=price)
    (start:=5037) (left:=22) (right:=22) block5037_22 block5059_22

private theorem block5081_22 : feeCheck 5081 22 = true := by decide +kernel

private theorem block5103_22 : feeCheck 5103 22 = true := by decide +kernel

private theorem block5081_44 : feeCheck 5081 44 = true := 
  check_join (G:=geometry) (hi:=13640) (picked:=picked) (price:=price)
    (start:=5081) (left:=22) (right:=22) block5081_22 block5103_22

private theorem block5037_88 : feeCheck 5037 88 = true := 
  check_join (G:=geometry) (hi:=13640) (picked:=picked) (price:=price)
    (start:=5037) (left:=44) (right:=44) block5037_44 block5081_44

private theorem block5125_22 : feeCheck 5125 22 = true := by decide +kernel

private theorem block5147_22 : feeCheck 5147 22 = true := by decide +kernel

private theorem block5125_44 : feeCheck 5125 44 = true := 
  check_join (G:=geometry) (hi:=13640) (picked:=picked) (price:=price)
    (start:=5125) (left:=22) (right:=22) block5125_22 block5147_22

private theorem block5169_22 : feeCheck 5169 22 = true := by decide +kernel

private theorem block5191_22 : feeCheck 5191 22 = true := by decide +kernel

private theorem block5169_44 : feeCheck 5169 44 = true := 
  check_join (G:=geometry) (hi:=13640) (picked:=picked) (price:=price)
    (start:=5169) (left:=22) (right:=22) block5169_22 block5191_22

private theorem block5125_88 : feeCheck 5125 88 = true := 
  check_join (G:=geometry) (hi:=13640) (picked:=picked) (price:=price)
    (start:=5125) (left:=44) (right:=44) block5125_44 block5169_44

private theorem block5037_176 : feeCheck 5037 176 = true := 
  check_join (G:=geometry) (hi:=13640) (picked:=picked) (price:=price)
    (start:=5037) (left:=88) (right:=88) block5037_88 block5125_88

private theorem block4862_351 : feeCheck 4862 351 = true := 
  check_join (G:=geometry) (hi:=13640) (picked:=picked) (price:=price)
    (start:=4862) (left:=175) (right:=176) block4862_175 block5037_176

private theorem block5213_22 : feeCheck 5213 22 = true := by decide +kernel

private theorem block5235_22 : feeCheck 5235 22 = true := by decide +kernel

private theorem block5213_44 : feeCheck 5213 44 = true := 
  check_join (G:=geometry) (hi:=13640) (picked:=picked) (price:=price)
    (start:=5213) (left:=22) (right:=22) block5213_22 block5235_22

private theorem block5257_22 : feeCheck 5257 22 = true := by decide +kernel

private theorem block5279_22 : feeCheck 5279 22 = true := by decide +kernel

private theorem block5257_44 : feeCheck 5257 44 = true := 
  check_join (G:=geometry) (hi:=13640) (picked:=picked) (price:=price)
    (start:=5257) (left:=22) (right:=22) block5257_22 block5279_22

private theorem block5213_88 : feeCheck 5213 88 = true := 
  check_join (G:=geometry) (hi:=13640) (picked:=picked) (price:=price)
    (start:=5213) (left:=44) (right:=44) block5213_44 block5257_44

private theorem block5301_22 : feeCheck 5301 22 = true := by decide +kernel

private theorem block5323_22 : feeCheck 5323 22 = true := by decide +kernel

private theorem block5301_44 : feeCheck 5301 44 = true := 
  check_join (G:=geometry) (hi:=13640) (picked:=picked) (price:=price)
    (start:=5301) (left:=22) (right:=22) block5301_22 block5323_22

private theorem block5345_22 : feeCheck 5345 22 = true := by decide +kernel

private theorem block5367_22 : feeCheck 5367 22 = true := by decide +kernel

private theorem block5345_44 : feeCheck 5345 44 = true := 
  check_join (G:=geometry) (hi:=13640) (picked:=picked) (price:=price)
    (start:=5345) (left:=22) (right:=22) block5345_22 block5367_22

private theorem block5301_88 : feeCheck 5301 88 = true := 
  check_join (G:=geometry) (hi:=13640) (picked:=picked) (price:=price)
    (start:=5301) (left:=44) (right:=44) block5301_44 block5345_44

private theorem block5213_176 : feeCheck 5213 176 = true := 
  check_join (G:=geometry) (hi:=13640) (picked:=picked) (price:=price)
    (start:=5213) (left:=88) (right:=88) block5213_88 block5301_88

private theorem block5389_22 : feeCheck 5389 22 = true := by decide +kernel

private theorem block5411_22 : feeCheck 5411 22 = true := by decide +kernel

private theorem block5389_44 : feeCheck 5389 44 = true := 
  check_join (G:=geometry) (hi:=13640) (picked:=picked) (price:=price)
    (start:=5389) (left:=22) (right:=22) block5389_22 block5411_22

private theorem block5433_22 : feeCheck 5433 22 = true := by decide +kernel

private theorem block5455_22 : feeCheck 5455 22 = true := by decide +kernel

private theorem block5433_44 : feeCheck 5433 44 = true := 
  check_join (G:=geometry) (hi:=13640) (picked:=picked) (price:=price)
    (start:=5433) (left:=22) (right:=22) block5433_22 block5455_22

private theorem block5389_88 : feeCheck 5389 88 = true := 
  check_join (G:=geometry) (hi:=13640) (picked:=picked) (price:=price)
    (start:=5389) (left:=44) (right:=44) block5389_44 block5433_44

private theorem block5477_22 : feeCheck 5477 22 = true := by decide +kernel

private theorem block5499_22 : feeCheck 5499 22 = true := by decide +kernel

private theorem block5477_44 : feeCheck 5477 44 = true := 
  check_join (G:=geometry) (hi:=13640) (picked:=picked) (price:=price)
    (start:=5477) (left:=22) (right:=22) block5477_22 block5499_22

private theorem block5521_22 : feeCheck 5521 22 = true := by decide +kernel

private theorem block5543_22 : feeCheck 5543 22 = true := by decide +kernel

private theorem block5521_44 : feeCheck 5521 44 = true := 
  check_join (G:=geometry) (hi:=13640) (picked:=picked) (price:=price)
    (start:=5521) (left:=22) (right:=22) block5521_22 block5543_22

private theorem block5477_88 : feeCheck 5477 88 = true := 
  check_join (G:=geometry) (hi:=13640) (picked:=picked) (price:=price)
    (start:=5477) (left:=44) (right:=44) block5477_44 block5521_44

private theorem block5389_176 : feeCheck 5389 176 = true := 
  check_join (G:=geometry) (hi:=13640) (picked:=picked) (price:=price)
    (start:=5389) (left:=88) (right:=88) block5389_88 block5477_88

private theorem block5213_352 : feeCheck 5213 352 = true := 
  check_join (G:=geometry) (hi:=13640) (picked:=picked) (price:=price)
    (start:=5213) (left:=176) (right:=176) block5213_176 block5389_176

private theorem block4862_703 : feeCheck 4862 703 = true := 
  check_join (G:=geometry) (hi:=13640) (picked:=picked) (price:=price)
    (start:=4862) (left:=351) (right:=352) block4862_351 block5213_352

private theorem block5565_22 : feeCheck 5565 22 = true := by decide +kernel

private theorem block5587_22 : feeCheck 5587 22 = true := by decide +kernel

private theorem block5565_44 : feeCheck 5565 44 = true := 
  check_join (G:=geometry) (hi:=13640) (picked:=picked) (price:=price)
    (start:=5565) (left:=22) (right:=22) block5565_22 block5587_22

private theorem block5609_22 : feeCheck 5609 22 = true := by decide +kernel

private theorem block5631_22 : feeCheck 5631 22 = true := by decide +kernel

private theorem block5609_44 : feeCheck 5609 44 = true := 
  check_join (G:=geometry) (hi:=13640) (picked:=picked) (price:=price)
    (start:=5609) (left:=22) (right:=22) block5609_22 block5631_22

private theorem block5565_88 : feeCheck 5565 88 = true := 
  check_join (G:=geometry) (hi:=13640) (picked:=picked) (price:=price)
    (start:=5565) (left:=44) (right:=44) block5565_44 block5609_44

private theorem block5653_22 : feeCheck 5653 22 = true := by decide +kernel

private theorem block5675_22 : feeCheck 5675 22 = true := by decide +kernel

private theorem block5653_44 : feeCheck 5653 44 = true := 
  check_join (G:=geometry) (hi:=13640) (picked:=picked) (price:=price)
    (start:=5653) (left:=22) (right:=22) block5653_22 block5675_22

private theorem block5697_22 : feeCheck 5697 22 = true := by decide +kernel

private theorem block5719_22 : feeCheck 5719 22 = true := by decide +kernel

private theorem block5697_44 : feeCheck 5697 44 = true := 
  check_join (G:=geometry) (hi:=13640) (picked:=picked) (price:=price)
    (start:=5697) (left:=22) (right:=22) block5697_22 block5719_22

private theorem block5653_88 : feeCheck 5653 88 = true := 
  check_join (G:=geometry) (hi:=13640) (picked:=picked) (price:=price)
    (start:=5653) (left:=44) (right:=44) block5653_44 block5697_44

private theorem block5565_176 : feeCheck 5565 176 = true := 
  check_join (G:=geometry) (hi:=13640) (picked:=picked) (price:=price)
    (start:=5565) (left:=88) (right:=88) block5565_88 block5653_88

private theorem block5741_22 : feeCheck 5741 22 = true := by decide +kernel

private theorem block5763_22 : feeCheck 5763 22 = true := by decide +kernel

private theorem block5741_44 : feeCheck 5741 44 = true := 
  check_join (G:=geometry) (hi:=13640) (picked:=picked) (price:=price)
    (start:=5741) (left:=22) (right:=22) block5741_22 block5763_22

private theorem block5785_22 : feeCheck 5785 22 = true := by decide +kernel

private theorem block5807_22 : feeCheck 5807 22 = true := by decide +kernel

private theorem block5785_44 : feeCheck 5785 44 = true := 
  check_join (G:=geometry) (hi:=13640) (picked:=picked) (price:=price)
    (start:=5785) (left:=22) (right:=22) block5785_22 block5807_22

private theorem block5741_88 : feeCheck 5741 88 = true := 
  check_join (G:=geometry) (hi:=13640) (picked:=picked) (price:=price)
    (start:=5741) (left:=44) (right:=44) block5741_44 block5785_44

private theorem block5829_22 : feeCheck 5829 22 = true := by decide +kernel

private theorem block5851_22 : feeCheck 5851 22 = true := by decide +kernel

private theorem block5829_44 : feeCheck 5829 44 = true := 
  check_join (G:=geometry) (hi:=13640) (picked:=picked) (price:=price)
    (start:=5829) (left:=22) (right:=22) block5829_22 block5851_22

private theorem block5873_22 : feeCheck 5873 22 = true := by decide +kernel

private theorem block5895_22 : feeCheck 5895 22 = true := by decide +kernel

private theorem block5873_44 : feeCheck 5873 44 = true := 
  check_join (G:=geometry) (hi:=13640) (picked:=picked) (price:=price)
    (start:=5873) (left:=22) (right:=22) block5873_22 block5895_22

private theorem block5829_88 : feeCheck 5829 88 = true := 
  check_join (G:=geometry) (hi:=13640) (picked:=picked) (price:=price)
    (start:=5829) (left:=44) (right:=44) block5829_44 block5873_44

private theorem block5741_176 : feeCheck 5741 176 = true := 
  check_join (G:=geometry) (hi:=13640) (picked:=picked) (price:=price)
    (start:=5741) (left:=88) (right:=88) block5741_88 block5829_88

private theorem block5565_352 : feeCheck 5565 352 = true := 
  check_join (G:=geometry) (hi:=13640) (picked:=picked) (price:=price)
    (start:=5565) (left:=176) (right:=176) block5565_176 block5741_176

private theorem block5917_22 : feeCheck 5917 22 = true := by decide +kernel

private theorem block5939_22 : feeCheck 5939 22 = true := by decide +kernel

private theorem block5917_44 : feeCheck 5917 44 = true := 
  check_join (G:=geometry) (hi:=13640) (picked:=picked) (price:=price)
    (start:=5917) (left:=22) (right:=22) block5917_22 block5939_22

private theorem block5961_22 : feeCheck 5961 22 = true := by decide +kernel

private theorem block5983_22 : feeCheck 5983 22 = true := by decide +kernel

private theorem block5961_44 : feeCheck 5961 44 = true := 
  check_join (G:=geometry) (hi:=13640) (picked:=picked) (price:=price)
    (start:=5961) (left:=22) (right:=22) block5961_22 block5983_22

private theorem block5917_88 : feeCheck 5917 88 = true := 
  check_join (G:=geometry) (hi:=13640) (picked:=picked) (price:=price)
    (start:=5917) (left:=44) (right:=44) block5917_44 block5961_44

private theorem block6005_22 : feeCheck 6005 22 = true := by decide +kernel

private theorem block6027_22 : feeCheck 6027 22 = true := by decide +kernel

private theorem block6005_44 : feeCheck 6005 44 = true := 
  check_join (G:=geometry) (hi:=13640) (picked:=picked) (price:=price)
    (start:=6005) (left:=22) (right:=22) block6005_22 block6027_22

private theorem block6049_22 : feeCheck 6049 22 = true := by decide +kernel

private theorem block6071_22 : feeCheck 6071 22 = true := by decide +kernel

private theorem block6049_44 : feeCheck 6049 44 = true := 
  check_join (G:=geometry) (hi:=13640) (picked:=picked) (price:=price)
    (start:=6049) (left:=22) (right:=22) block6049_22 block6071_22

private theorem block6005_88 : feeCheck 6005 88 = true := 
  check_join (G:=geometry) (hi:=13640) (picked:=picked) (price:=price)
    (start:=6005) (left:=44) (right:=44) block6005_44 block6049_44

private theorem block5917_176 : feeCheck 5917 176 = true := 
  check_join (G:=geometry) (hi:=13640) (picked:=picked) (price:=price)
    (start:=5917) (left:=88) (right:=88) block5917_88 block6005_88

private theorem block6093_22 : feeCheck 6093 22 = true := by decide +kernel

private theorem block6115_22 : feeCheck 6115 22 = true := by decide +kernel

private theorem block6093_44 : feeCheck 6093 44 = true := 
  check_join (G:=geometry) (hi:=13640) (picked:=picked) (price:=price)
    (start:=6093) (left:=22) (right:=22) block6093_22 block6115_22

private theorem block6137_22 : feeCheck 6137 22 = true := by decide +kernel

private theorem block6159_22 : feeCheck 6159 22 = true := by decide +kernel

private theorem block6137_44 : feeCheck 6137 44 = true := 
  check_join (G:=geometry) (hi:=13640) (picked:=picked) (price:=price)
    (start:=6137) (left:=22) (right:=22) block6137_22 block6159_22

private theorem block6093_88 : feeCheck 6093 88 = true := 
  check_join (G:=geometry) (hi:=13640) (picked:=picked) (price:=price)
    (start:=6093) (left:=44) (right:=44) block6093_44 block6137_44

private theorem block6181_22 : feeCheck 6181 22 = true := by decide +kernel

private theorem block6203_22 : feeCheck 6203 22 = true := by decide +kernel

private theorem block6181_44 : feeCheck 6181 44 = true := 
  check_join (G:=geometry) (hi:=13640) (picked:=picked) (price:=price)
    (start:=6181) (left:=22) (right:=22) block6181_22 block6203_22

private theorem block6225_22 : feeCheck 6225 22 = true := by decide +kernel

private theorem block6247_22 : feeCheck 6247 22 = true := by decide +kernel

private theorem block6225_44 : feeCheck 6225 44 = true := 
  check_join (G:=geometry) (hi:=13640) (picked:=picked) (price:=price)
    (start:=6225) (left:=22) (right:=22) block6225_22 block6247_22

private theorem block6181_88 : feeCheck 6181 88 = true := 
  check_join (G:=geometry) (hi:=13640) (picked:=picked) (price:=price)
    (start:=6181) (left:=44) (right:=44) block6181_44 block6225_44

private theorem block6093_176 : feeCheck 6093 176 = true := 
  check_join (G:=geometry) (hi:=13640) (picked:=picked) (price:=price)
    (start:=6093) (left:=88) (right:=88) block6093_88 block6181_88

private theorem block5917_352 : feeCheck 5917 352 = true := 
  check_join (G:=geometry) (hi:=13640) (picked:=picked) (price:=price)
    (start:=5917) (left:=176) (right:=176) block5917_176 block6093_176

private theorem block5565_704 : feeCheck 5565 704 = true := 
  check_join (G:=geometry) (hi:=13640) (picked:=picked) (price:=price)
    (start:=5565) (left:=352) (right:=352) block5565_352 block5917_352

private theorem block4862_1407 : feeCheck 4862 1407 = true := 
  check_join (G:=geometry) (hi:=13640) (picked:=picked) (price:=price)
    (start:=4862) (left:=703) (right:=704) block4862_703 block5565_704

private theorem block6269_21 : feeCheck 6269 21 = true := by decide +kernel

private theorem block6290_22 : feeCheck 6290 22 = true := by decide +kernel

private theorem block6269_43 : feeCheck 6269 43 = true := 
  check_join (G:=geometry) (hi:=13640) (picked:=picked) (price:=price)
    (start:=6269) (left:=21) (right:=22) block6269_21 block6290_22

private theorem block6312_22 : feeCheck 6312 22 = true := by decide +kernel

private theorem block6334_22 : feeCheck 6334 22 = true := by decide +kernel

private theorem block6312_44 : feeCheck 6312 44 = true := 
  check_join (G:=geometry) (hi:=13640) (picked:=picked) (price:=price)
    (start:=6312) (left:=22) (right:=22) block6312_22 block6334_22

private theorem block6269_87 : feeCheck 6269 87 = true := 
  check_join (G:=geometry) (hi:=13640) (picked:=picked) (price:=price)
    (start:=6269) (left:=43) (right:=44) block6269_43 block6312_44

private theorem block6356_22 : feeCheck 6356 22 = true := by decide +kernel

private theorem block6378_22 : feeCheck 6378 22 = true := by decide +kernel

private theorem block6356_44 : feeCheck 6356 44 = true := 
  check_join (G:=geometry) (hi:=13640) (picked:=picked) (price:=price)
    (start:=6356) (left:=22) (right:=22) block6356_22 block6378_22

private theorem block6400_22 : feeCheck 6400 22 = true := by decide +kernel

private theorem block6422_22 : feeCheck 6422 22 = true := by decide +kernel

private theorem block6400_44 : feeCheck 6400 44 = true := 
  check_join (G:=geometry) (hi:=13640) (picked:=picked) (price:=price)
    (start:=6400) (left:=22) (right:=22) block6400_22 block6422_22

private theorem block6356_88 : feeCheck 6356 88 = true := 
  check_join (G:=geometry) (hi:=13640) (picked:=picked) (price:=price)
    (start:=6356) (left:=44) (right:=44) block6356_44 block6400_44

private theorem block6269_175 : feeCheck 6269 175 = true := 
  check_join (G:=geometry) (hi:=13640) (picked:=picked) (price:=price)
    (start:=6269) (left:=87) (right:=88) block6269_87 block6356_88

private theorem block6444_22 : feeCheck 6444 22 = true := by decide +kernel

private theorem block6466_22 : feeCheck 6466 22 = true := by decide +kernel

private theorem block6444_44 : feeCheck 6444 44 = true := 
  check_join (G:=geometry) (hi:=13640) (picked:=picked) (price:=price)
    (start:=6444) (left:=22) (right:=22) block6444_22 block6466_22

private theorem block6488_22 : feeCheck 6488 22 = true := by decide +kernel

private theorem block6510_22 : feeCheck 6510 22 = true := by decide +kernel

private theorem block6488_44 : feeCheck 6488 44 = true := 
  check_join (G:=geometry) (hi:=13640) (picked:=picked) (price:=price)
    (start:=6488) (left:=22) (right:=22) block6488_22 block6510_22

private theorem block6444_88 : feeCheck 6444 88 = true := 
  check_join (G:=geometry) (hi:=13640) (picked:=picked) (price:=price)
    (start:=6444) (left:=44) (right:=44) block6444_44 block6488_44

private theorem block6532_22 : feeCheck 6532 22 = true := by decide +kernel

private theorem block6554_22 : feeCheck 6554 22 = true := by decide +kernel

private theorem block6532_44 : feeCheck 6532 44 = true := 
  check_join (G:=geometry) (hi:=13640) (picked:=picked) (price:=price)
    (start:=6532) (left:=22) (right:=22) block6532_22 block6554_22

private theorem block6576_22 : feeCheck 6576 22 = true := by decide +kernel

private theorem block6598_22 : feeCheck 6598 22 = true := by decide +kernel

private theorem block6576_44 : feeCheck 6576 44 = true := 
  check_join (G:=geometry) (hi:=13640) (picked:=picked) (price:=price)
    (start:=6576) (left:=22) (right:=22) block6576_22 block6598_22

private theorem block6532_88 : feeCheck 6532 88 = true := 
  check_join (G:=geometry) (hi:=13640) (picked:=picked) (price:=price)
    (start:=6532) (left:=44) (right:=44) block6532_44 block6576_44

private theorem block6444_176 : feeCheck 6444 176 = true := 
  check_join (G:=geometry) (hi:=13640) (picked:=picked) (price:=price)
    (start:=6444) (left:=88) (right:=88) block6444_88 block6532_88

private theorem block6269_351 : feeCheck 6269 351 = true := 
  check_join (G:=geometry) (hi:=13640) (picked:=picked) (price:=price)
    (start:=6269) (left:=175) (right:=176) block6269_175 block6444_176

private theorem block6620_22 : feeCheck 6620 22 = true := by decide +kernel

private theorem block6642_22 : feeCheck 6642 22 = true := by decide +kernel

private theorem block6620_44 : feeCheck 6620 44 = true := 
  check_join (G:=geometry) (hi:=13640) (picked:=picked) (price:=price)
    (start:=6620) (left:=22) (right:=22) block6620_22 block6642_22

private theorem block6664_22 : feeCheck 6664 22 = true := by decide +kernel

private theorem block6686_22 : feeCheck 6686 22 = true := by decide +kernel

private theorem block6664_44 : feeCheck 6664 44 = true := 
  check_join (G:=geometry) (hi:=13640) (picked:=picked) (price:=price)
    (start:=6664) (left:=22) (right:=22) block6664_22 block6686_22

private theorem block6620_88 : feeCheck 6620 88 = true := 
  check_join (G:=geometry) (hi:=13640) (picked:=picked) (price:=price)
    (start:=6620) (left:=44) (right:=44) block6620_44 block6664_44

private theorem block6708_22 : feeCheck 6708 22 = true := by decide +kernel

private theorem block6730_22 : feeCheck 6730 22 = true := by decide +kernel

private theorem block6708_44 : feeCheck 6708 44 = true := 
  check_join (G:=geometry) (hi:=13640) (picked:=picked) (price:=price)
    (start:=6708) (left:=22) (right:=22) block6708_22 block6730_22

private theorem block6752_22 : feeCheck 6752 22 = true := by decide +kernel

private theorem block6774_22 : feeCheck 6774 22 = true := by decide +kernel

private theorem block6752_44 : feeCheck 6752 44 = true := 
  check_join (G:=geometry) (hi:=13640) (picked:=picked) (price:=price)
    (start:=6752) (left:=22) (right:=22) block6752_22 block6774_22

private theorem block6708_88 : feeCheck 6708 88 = true := 
  check_join (G:=geometry) (hi:=13640) (picked:=picked) (price:=price)
    (start:=6708) (left:=44) (right:=44) block6708_44 block6752_44

private theorem block6620_176 : feeCheck 6620 176 = true := 
  check_join (G:=geometry) (hi:=13640) (picked:=picked) (price:=price)
    (start:=6620) (left:=88) (right:=88) block6620_88 block6708_88

private theorem block6796_22 : feeCheck 6796 22 = true := by decide +kernel

private theorem block6818_22 : feeCheck 6818 22 = true := by decide +kernel

private theorem block6796_44 : feeCheck 6796 44 = true := 
  check_join (G:=geometry) (hi:=13640) (picked:=picked) (price:=price)
    (start:=6796) (left:=22) (right:=22) block6796_22 block6818_22

private theorem block6840_22 : feeCheck 6840 22 = true := by decide +kernel

private theorem block6862_22 : feeCheck 6862 22 = true := by decide +kernel

private theorem block6840_44 : feeCheck 6840 44 = true := 
  check_join (G:=geometry) (hi:=13640) (picked:=picked) (price:=price)
    (start:=6840) (left:=22) (right:=22) block6840_22 block6862_22

private theorem block6796_88 : feeCheck 6796 88 = true := 
  check_join (G:=geometry) (hi:=13640) (picked:=picked) (price:=price)
    (start:=6796) (left:=44) (right:=44) block6796_44 block6840_44

private theorem block6884_22 : feeCheck 6884 22 = true := by decide +kernel

private theorem block6906_22 : feeCheck 6906 22 = true := by decide +kernel

private theorem block6884_44 : feeCheck 6884 44 = true := 
  check_join (G:=geometry) (hi:=13640) (picked:=picked) (price:=price)
    (start:=6884) (left:=22) (right:=22) block6884_22 block6906_22

private theorem block6928_22 : feeCheck 6928 22 = true := by decide +kernel

private theorem block6950_22 : feeCheck 6950 22 = true := by decide +kernel

private theorem block6928_44 : feeCheck 6928 44 = true := 
  check_join (G:=geometry) (hi:=13640) (picked:=picked) (price:=price)
    (start:=6928) (left:=22) (right:=22) block6928_22 block6950_22

private theorem block6884_88 : feeCheck 6884 88 = true := 
  check_join (G:=geometry) (hi:=13640) (picked:=picked) (price:=price)
    (start:=6884) (left:=44) (right:=44) block6884_44 block6928_44

private theorem block6796_176 : feeCheck 6796 176 = true := 
  check_join (G:=geometry) (hi:=13640) (picked:=picked) (price:=price)
    (start:=6796) (left:=88) (right:=88) block6796_88 block6884_88

private theorem block6620_352 : feeCheck 6620 352 = true := 
  check_join (G:=geometry) (hi:=13640) (picked:=picked) (price:=price)
    (start:=6620) (left:=176) (right:=176) block6620_176 block6796_176

private theorem block6269_703 : feeCheck 6269 703 = true := 
  check_join (G:=geometry) (hi:=13640) (picked:=picked) (price:=price)
    (start:=6269) (left:=351) (right:=352) block6269_351 block6620_352

private theorem block6972_22 : feeCheck 6972 22 = true := by decide +kernel

private theorem block6994_22 : feeCheck 6994 22 = true := by decide +kernel

private theorem block6972_44 : feeCheck 6972 44 = true := 
  check_join (G:=geometry) (hi:=13640) (picked:=picked) (price:=price)
    (start:=6972) (left:=22) (right:=22) block6972_22 block6994_22

private theorem block7016_22 : feeCheck 7016 22 = true := by decide +kernel

private theorem block7038_22 : feeCheck 7038 22 = true := by decide +kernel

private theorem block7016_44 : feeCheck 7016 44 = true := 
  check_join (G:=geometry) (hi:=13640) (picked:=picked) (price:=price)
    (start:=7016) (left:=22) (right:=22) block7016_22 block7038_22

private theorem block6972_88 : feeCheck 6972 88 = true := 
  check_join (G:=geometry) (hi:=13640) (picked:=picked) (price:=price)
    (start:=6972) (left:=44) (right:=44) block6972_44 block7016_44

private theorem block7060_22 : feeCheck 7060 22 = true := by decide +kernel

private theorem block7082_22 : feeCheck 7082 22 = true := by decide +kernel

private theorem block7060_44 : feeCheck 7060 44 = true := 
  check_join (G:=geometry) (hi:=13640) (picked:=picked) (price:=price)
    (start:=7060) (left:=22) (right:=22) block7060_22 block7082_22

private theorem block7104_22 : feeCheck 7104 22 = true := by decide +kernel

private theorem block7126_22 : feeCheck 7126 22 = true := by decide +kernel

private theorem block7104_44 : feeCheck 7104 44 = true := 
  check_join (G:=geometry) (hi:=13640) (picked:=picked) (price:=price)
    (start:=7104) (left:=22) (right:=22) block7104_22 block7126_22

private theorem block7060_88 : feeCheck 7060 88 = true := 
  check_join (G:=geometry) (hi:=13640) (picked:=picked) (price:=price)
    (start:=7060) (left:=44) (right:=44) block7060_44 block7104_44

private theorem block6972_176 : feeCheck 6972 176 = true := 
  check_join (G:=geometry) (hi:=13640) (picked:=picked) (price:=price)
    (start:=6972) (left:=88) (right:=88) block6972_88 block7060_88

private theorem block7148_22 : feeCheck 7148 22 = true := by decide +kernel

private theorem block7170_22 : feeCheck 7170 22 = true := by decide +kernel

private theorem block7148_44 : feeCheck 7148 44 = true := 
  check_join (G:=geometry) (hi:=13640) (picked:=picked) (price:=price)
    (start:=7148) (left:=22) (right:=22) block7148_22 block7170_22

private theorem block7192_22 : feeCheck 7192 22 = true := by decide +kernel

private theorem block7214_22 : feeCheck 7214 22 = true := by decide +kernel

private theorem block7192_44 : feeCheck 7192 44 = true := 
  check_join (G:=geometry) (hi:=13640) (picked:=picked) (price:=price)
    (start:=7192) (left:=22) (right:=22) block7192_22 block7214_22

private theorem block7148_88 : feeCheck 7148 88 = true := 
  check_join (G:=geometry) (hi:=13640) (picked:=picked) (price:=price)
    (start:=7148) (left:=44) (right:=44) block7148_44 block7192_44

private theorem block7236_22 : feeCheck 7236 22 = true := by decide +kernel

private theorem block7258_22 : feeCheck 7258 22 = true := by decide +kernel

private theorem block7236_44 : feeCheck 7236 44 = true := 
  check_join (G:=geometry) (hi:=13640) (picked:=picked) (price:=price)
    (start:=7236) (left:=22) (right:=22) block7236_22 block7258_22

private theorem block7280_22 : feeCheck 7280 22 = true := by decide +kernel

private theorem block7302_22 : feeCheck 7302 22 = true := by decide +kernel

private theorem block7280_44 : feeCheck 7280 44 = true := 
  check_join (G:=geometry) (hi:=13640) (picked:=picked) (price:=price)
    (start:=7280) (left:=22) (right:=22) block7280_22 block7302_22

private theorem block7236_88 : feeCheck 7236 88 = true := 
  check_join (G:=geometry) (hi:=13640) (picked:=picked) (price:=price)
    (start:=7236) (left:=44) (right:=44) block7236_44 block7280_44

private theorem block7148_176 : feeCheck 7148 176 = true := 
  check_join (G:=geometry) (hi:=13640) (picked:=picked) (price:=price)
    (start:=7148) (left:=88) (right:=88) block7148_88 block7236_88

private theorem block6972_352 : feeCheck 6972 352 = true := 
  check_join (G:=geometry) (hi:=13640) (picked:=picked) (price:=price)
    (start:=6972) (left:=176) (right:=176) block6972_176 block7148_176

private theorem block7324_22 : feeCheck 7324 22 = true := by decide +kernel

private theorem block7346_22 : feeCheck 7346 22 = true := by decide +kernel

private theorem block7324_44 : feeCheck 7324 44 = true := 
  check_join (G:=geometry) (hi:=13640) (picked:=picked) (price:=price)
    (start:=7324) (left:=22) (right:=22) block7324_22 block7346_22

private theorem block7368_22 : feeCheck 7368 22 = true := by decide +kernel

private theorem block7390_22 : feeCheck 7390 22 = true := by decide +kernel

private theorem block7368_44 : feeCheck 7368 44 = true := 
  check_join (G:=geometry) (hi:=13640) (picked:=picked) (price:=price)
    (start:=7368) (left:=22) (right:=22) block7368_22 block7390_22

private theorem block7324_88 : feeCheck 7324 88 = true := 
  check_join (G:=geometry) (hi:=13640) (picked:=picked) (price:=price)
    (start:=7324) (left:=44) (right:=44) block7324_44 block7368_44

private theorem block7412_22 : feeCheck 7412 22 = true := by decide +kernel

private theorem block7434_22 : feeCheck 7434 22 = true := by decide +kernel

private theorem block7412_44 : feeCheck 7412 44 = true := 
  check_join (G:=geometry) (hi:=13640) (picked:=picked) (price:=price)
    (start:=7412) (left:=22) (right:=22) block7412_22 block7434_22

private theorem block7456_22 : feeCheck 7456 22 = true := by decide +kernel

private theorem block7478_22 : feeCheck 7478 22 = true := by decide +kernel

private theorem block7456_44 : feeCheck 7456 44 = true := 
  check_join (G:=geometry) (hi:=13640) (picked:=picked) (price:=price)
    (start:=7456) (left:=22) (right:=22) block7456_22 block7478_22

private theorem block7412_88 : feeCheck 7412 88 = true := 
  check_join (G:=geometry) (hi:=13640) (picked:=picked) (price:=price)
    (start:=7412) (left:=44) (right:=44) block7412_44 block7456_44

private theorem block7324_176 : feeCheck 7324 176 = true := 
  check_join (G:=geometry) (hi:=13640) (picked:=picked) (price:=price)
    (start:=7324) (left:=88) (right:=88) block7324_88 block7412_88

private theorem block7500_22 : feeCheck 7500 22 = true := by decide +kernel

private theorem block7522_22 : feeCheck 7522 22 = true := by decide +kernel

private theorem block7500_44 : feeCheck 7500 44 = true := 
  check_join (G:=geometry) (hi:=13640) (picked:=picked) (price:=price)
    (start:=7500) (left:=22) (right:=22) block7500_22 block7522_22

private theorem block7544_22 : feeCheck 7544 22 = true := by decide +kernel

private theorem block7566_22 : feeCheck 7566 22 = true := by decide +kernel

private theorem block7544_44 : feeCheck 7544 44 = true := 
  check_join (G:=geometry) (hi:=13640) (picked:=picked) (price:=price)
    (start:=7544) (left:=22) (right:=22) block7544_22 block7566_22

private theorem block7500_88 : feeCheck 7500 88 = true := 
  check_join (G:=geometry) (hi:=13640) (picked:=picked) (price:=price)
    (start:=7500) (left:=44) (right:=44) block7500_44 block7544_44

private theorem block7588_22 : feeCheck 7588 22 = true := by decide +kernel

private theorem block7610_22 : feeCheck 7610 22 = true := by decide +kernel

private theorem block7588_44 : feeCheck 7588 44 = true := 
  check_join (G:=geometry) (hi:=13640) (picked:=picked) (price:=price)
    (start:=7588) (left:=22) (right:=22) block7588_22 block7610_22

private theorem block7632_22 : feeCheck 7632 22 = true := by decide +kernel

private theorem block7654_22 : feeCheck 7654 22 = true := by decide +kernel

private theorem block7632_44 : feeCheck 7632 44 = true := 
  check_join (G:=geometry) (hi:=13640) (picked:=picked) (price:=price)
    (start:=7632) (left:=22) (right:=22) block7632_22 block7654_22

private theorem block7588_88 : feeCheck 7588 88 = true := 
  check_join (G:=geometry) (hi:=13640) (picked:=picked) (price:=price)
    (start:=7588) (left:=44) (right:=44) block7588_44 block7632_44

private theorem block7500_176 : feeCheck 7500 176 = true := 
  check_join (G:=geometry) (hi:=13640) (picked:=picked) (price:=price)
    (start:=7500) (left:=88) (right:=88) block7500_88 block7588_88

private theorem block7324_352 : feeCheck 7324 352 = true := 
  check_join (G:=geometry) (hi:=13640) (picked:=picked) (price:=price)
    (start:=7324) (left:=176) (right:=176) block7324_176 block7500_176

private theorem block6972_704 : feeCheck 6972 704 = true := 
  check_join (G:=geometry) (hi:=13640) (picked:=picked) (price:=price)
    (start:=6972) (left:=352) (right:=352) block6972_352 block7324_352

private theorem block6269_1407 : feeCheck 6269 1407 = true := 
  check_join (G:=geometry) (hi:=13640) (picked:=picked) (price:=price)
    (start:=6269) (left:=703) (right:=704) block6269_703 block6972_704

private theorem block4862_2814 : feeCheck 4862 2814 = true := 
  check_join (G:=geometry) (hi:=13640) (picked:=picked) (price:=price)
    (start:=4862) (left:=1407) (right:=1407) block4862_1407 block6269_1407

private theorem block2048_5628 : feeCheck 2048 5628 = true := 
  check_join (G:=geometry) (hi:=13640) (picked:=picked) (price:=price)
    (start:=2048) (left:=2814) (right:=2814) block2048_2814 block4862_2814

private theorem block7676_21 : feeCheck 7676 21 = true := by decide +kernel

private theorem block7697_22 : feeCheck 7697 22 = true := by decide +kernel

private theorem block7676_43 : feeCheck 7676 43 = true := 
  check_join (G:=geometry) (hi:=13640) (picked:=picked) (price:=price)
    (start:=7676) (left:=21) (right:=22) block7676_21 block7697_22

private theorem block7719_22 : feeCheck 7719 22 = true := by decide +kernel

private theorem block7741_22 : feeCheck 7741 22 = true := by decide +kernel

private theorem block7719_44 : feeCheck 7719 44 = true := 
  check_join (G:=geometry) (hi:=13640) (picked:=picked) (price:=price)
    (start:=7719) (left:=22) (right:=22) block7719_22 block7741_22

private theorem block7676_87 : feeCheck 7676 87 = true := 
  check_join (G:=geometry) (hi:=13640) (picked:=picked) (price:=price)
    (start:=7676) (left:=43) (right:=44) block7676_43 block7719_44

private theorem block7763_22 : feeCheck 7763 22 = true := by decide +kernel

private theorem block7785_22 : feeCheck 7785 22 = true := by decide +kernel

private theorem block7763_44 : feeCheck 7763 44 = true := 
  check_join (G:=geometry) (hi:=13640) (picked:=picked) (price:=price)
    (start:=7763) (left:=22) (right:=22) block7763_22 block7785_22

private theorem block7807_22 : feeCheck 7807 22 = true := by decide +kernel

private theorem block7829_22 : feeCheck 7829 22 = true := by decide +kernel

private theorem block7807_44 : feeCheck 7807 44 = true := 
  check_join (G:=geometry) (hi:=13640) (picked:=picked) (price:=price)
    (start:=7807) (left:=22) (right:=22) block7807_22 block7829_22

private theorem block7763_88 : feeCheck 7763 88 = true := 
  check_join (G:=geometry) (hi:=13640) (picked:=picked) (price:=price)
    (start:=7763) (left:=44) (right:=44) block7763_44 block7807_44

private theorem block7676_175 : feeCheck 7676 175 = true := 
  check_join (G:=geometry) (hi:=13640) (picked:=picked) (price:=price)
    (start:=7676) (left:=87) (right:=88) block7676_87 block7763_88

private theorem block7851_22 : feeCheck 7851 22 = true := by decide +kernel

private theorem block7873_22 : feeCheck 7873 22 = true := by decide +kernel

private theorem block7851_44 : feeCheck 7851 44 = true := 
  check_join (G:=geometry) (hi:=13640) (picked:=picked) (price:=price)
    (start:=7851) (left:=22) (right:=22) block7851_22 block7873_22

private theorem block7895_22 : feeCheck 7895 22 = true := by decide +kernel

private theorem block7917_22 : feeCheck 7917 22 = true := by decide +kernel

private theorem block7895_44 : feeCheck 7895 44 = true := 
  check_join (G:=geometry) (hi:=13640) (picked:=picked) (price:=price)
    (start:=7895) (left:=22) (right:=22) block7895_22 block7917_22

private theorem block7851_88 : feeCheck 7851 88 = true := 
  check_join (G:=geometry) (hi:=13640) (picked:=picked) (price:=price)
    (start:=7851) (left:=44) (right:=44) block7851_44 block7895_44

private theorem block7939_22 : feeCheck 7939 22 = true := by decide +kernel

private theorem block7961_22 : feeCheck 7961 22 = true := by decide +kernel

private theorem block7939_44 : feeCheck 7939 44 = true := 
  check_join (G:=geometry) (hi:=13640) (picked:=picked) (price:=price)
    (start:=7939) (left:=22) (right:=22) block7939_22 block7961_22

private theorem block7983_22 : feeCheck 7983 22 = true := by decide +kernel

private theorem block8005_22 : feeCheck 8005 22 = true := by decide +kernel

private theorem block7983_44 : feeCheck 7983 44 = true := 
  check_join (G:=geometry) (hi:=13640) (picked:=picked) (price:=price)
    (start:=7983) (left:=22) (right:=22) block7983_22 block8005_22

private theorem block7939_88 : feeCheck 7939 88 = true := 
  check_join (G:=geometry) (hi:=13640) (picked:=picked) (price:=price)
    (start:=7939) (left:=44) (right:=44) block7939_44 block7983_44

private theorem block7851_176 : feeCheck 7851 176 = true := 
  check_join (G:=geometry) (hi:=13640) (picked:=picked) (price:=price)
    (start:=7851) (left:=88) (right:=88) block7851_88 block7939_88

private theorem block7676_351 : feeCheck 7676 351 = true := 
  check_join (G:=geometry) (hi:=13640) (picked:=picked) (price:=price)
    (start:=7676) (left:=175) (right:=176) block7676_175 block7851_176

private theorem block8027_22 : feeCheck 8027 22 = true := by decide +kernel

private theorem block8049_22 : feeCheck 8049 22 = true := by decide +kernel

private theorem block8027_44 : feeCheck 8027 44 = true := 
  check_join (G:=geometry) (hi:=13640) (picked:=picked) (price:=price)
    (start:=8027) (left:=22) (right:=22) block8027_22 block8049_22

private theorem block8071_22 : feeCheck 8071 22 = true := by decide +kernel

private theorem block8093_22 : feeCheck 8093 22 = true := by decide +kernel

private theorem block8071_44 : feeCheck 8071 44 = true := 
  check_join (G:=geometry) (hi:=13640) (picked:=picked) (price:=price)
    (start:=8071) (left:=22) (right:=22) block8071_22 block8093_22

private theorem block8027_88 : feeCheck 8027 88 = true := 
  check_join (G:=geometry) (hi:=13640) (picked:=picked) (price:=price)
    (start:=8027) (left:=44) (right:=44) block8027_44 block8071_44

private theorem block8115_22 : feeCheck 8115 22 = true := by decide +kernel

private theorem block8137_22 : feeCheck 8137 22 = true := by decide +kernel

private theorem block8115_44 : feeCheck 8115 44 = true := 
  check_join (G:=geometry) (hi:=13640) (picked:=picked) (price:=price)
    (start:=8115) (left:=22) (right:=22) block8115_22 block8137_22

private theorem block8159_22 : feeCheck 8159 22 = true := by decide +kernel

private theorem block8181_22 : feeCheck 8181 22 = true := by decide +kernel

private theorem block8159_44 : feeCheck 8159 44 = true := 
  check_join (G:=geometry) (hi:=13640) (picked:=picked) (price:=price)
    (start:=8159) (left:=22) (right:=22) block8159_22 block8181_22

private theorem block8115_88 : feeCheck 8115 88 = true := 
  check_join (G:=geometry) (hi:=13640) (picked:=picked) (price:=price)
    (start:=8115) (left:=44) (right:=44) block8115_44 block8159_44

private theorem block8027_176 : feeCheck 8027 176 = true := 
  check_join (G:=geometry) (hi:=13640) (picked:=picked) (price:=price)
    (start:=8027) (left:=88) (right:=88) block8027_88 block8115_88

private theorem block8203_22 : feeCheck 8203 22 = true := by decide +kernel

private theorem block8225_22 : feeCheck 8225 22 = true := by decide +kernel

private theorem block8203_44 : feeCheck 8203 44 = true := 
  check_join (G:=geometry) (hi:=13640) (picked:=picked) (price:=price)
    (start:=8203) (left:=22) (right:=22) block8203_22 block8225_22

private theorem block8247_22 : feeCheck 8247 22 = true := by decide +kernel

private theorem block8269_22 : feeCheck 8269 22 = true := by decide +kernel

private theorem block8247_44 : feeCheck 8247 44 = true := 
  check_join (G:=geometry) (hi:=13640) (picked:=picked) (price:=price)
    (start:=8247) (left:=22) (right:=22) block8247_22 block8269_22

private theorem block8203_88 : feeCheck 8203 88 = true := 
  check_join (G:=geometry) (hi:=13640) (picked:=picked) (price:=price)
    (start:=8203) (left:=44) (right:=44) block8203_44 block8247_44

private theorem block8291_22 : feeCheck 8291 22 = true := by decide +kernel

private theorem block8313_22 : feeCheck 8313 22 = true := by decide +kernel

private theorem block8291_44 : feeCheck 8291 44 = true := 
  check_join (G:=geometry) (hi:=13640) (picked:=picked) (price:=price)
    (start:=8291) (left:=22) (right:=22) block8291_22 block8313_22

private theorem block8335_22 : feeCheck 8335 22 = true := by decide +kernel

private theorem block8357_22 : feeCheck 8357 22 = true := by decide +kernel

private theorem block8335_44 : feeCheck 8335 44 = true := 
  check_join (G:=geometry) (hi:=13640) (picked:=picked) (price:=price)
    (start:=8335) (left:=22) (right:=22) block8335_22 block8357_22

private theorem block8291_88 : feeCheck 8291 88 = true := 
  check_join (G:=geometry) (hi:=13640) (picked:=picked) (price:=price)
    (start:=8291) (left:=44) (right:=44) block8291_44 block8335_44

private theorem block8203_176 : feeCheck 8203 176 = true := 
  check_join (G:=geometry) (hi:=13640) (picked:=picked) (price:=price)
    (start:=8203) (left:=88) (right:=88) block8203_88 block8291_88

private theorem block8027_352 : feeCheck 8027 352 = true := 
  check_join (G:=geometry) (hi:=13640) (picked:=picked) (price:=price)
    (start:=8027) (left:=176) (right:=176) block8027_176 block8203_176

private theorem block7676_703 : feeCheck 7676 703 = true := 
  check_join (G:=geometry) (hi:=13640) (picked:=picked) (price:=price)
    (start:=7676) (left:=351) (right:=352) block7676_351 block8027_352

private theorem block8379_22 : feeCheck 8379 22 = true := by decide +kernel

private theorem block8401_22 : feeCheck 8401 22 = true := by decide +kernel

private theorem block8379_44 : feeCheck 8379 44 = true := 
  check_join (G:=geometry) (hi:=13640) (picked:=picked) (price:=price)
    (start:=8379) (left:=22) (right:=22) block8379_22 block8401_22

private theorem block8423_22 : feeCheck 8423 22 = true := by decide +kernel

private theorem block8445_22 : feeCheck 8445 22 = true := by decide +kernel

private theorem block8423_44 : feeCheck 8423 44 = true := 
  check_join (G:=geometry) (hi:=13640) (picked:=picked) (price:=price)
    (start:=8423) (left:=22) (right:=22) block8423_22 block8445_22

private theorem block8379_88 : feeCheck 8379 88 = true := 
  check_join (G:=geometry) (hi:=13640) (picked:=picked) (price:=price)
    (start:=8379) (left:=44) (right:=44) block8379_44 block8423_44

private theorem block8467_22 : feeCheck 8467 22 = true := by decide +kernel

private theorem block8489_22 : feeCheck 8489 22 = true := by decide +kernel

private theorem block8467_44 : feeCheck 8467 44 = true := 
  check_join (G:=geometry) (hi:=13640) (picked:=picked) (price:=price)
    (start:=8467) (left:=22) (right:=22) block8467_22 block8489_22

private theorem block8511_22 : feeCheck 8511 22 = true := by decide +kernel

private theorem block8533_22 : feeCheck 8533 22 = true := by decide +kernel

private theorem block8511_44 : feeCheck 8511 44 = true := 
  check_join (G:=geometry) (hi:=13640) (picked:=picked) (price:=price)
    (start:=8511) (left:=22) (right:=22) block8511_22 block8533_22

private theorem block8467_88 : feeCheck 8467 88 = true := 
  check_join (G:=geometry) (hi:=13640) (picked:=picked) (price:=price)
    (start:=8467) (left:=44) (right:=44) block8467_44 block8511_44

private theorem block8379_176 : feeCheck 8379 176 = true := 
  check_join (G:=geometry) (hi:=13640) (picked:=picked) (price:=price)
    (start:=8379) (left:=88) (right:=88) block8379_88 block8467_88

private theorem block8555_22 : feeCheck 8555 22 = true := by decide +kernel

private theorem block8577_22 : feeCheck 8577 22 = true := by decide +kernel

private theorem block8555_44 : feeCheck 8555 44 = true := 
  check_join (G:=geometry) (hi:=13640) (picked:=picked) (price:=price)
    (start:=8555) (left:=22) (right:=22) block8555_22 block8577_22

private theorem block8599_22 : feeCheck 8599 22 = true := by decide +kernel

private theorem block8621_22 : feeCheck 8621 22 = true := by decide +kernel

private theorem block8599_44 : feeCheck 8599 44 = true := 
  check_join (G:=geometry) (hi:=13640) (picked:=picked) (price:=price)
    (start:=8599) (left:=22) (right:=22) block8599_22 block8621_22

private theorem block8555_88 : feeCheck 8555 88 = true := 
  check_join (G:=geometry) (hi:=13640) (picked:=picked) (price:=price)
    (start:=8555) (left:=44) (right:=44) block8555_44 block8599_44

private theorem block8643_22 : feeCheck 8643 22 = true := by decide +kernel

private theorem block8665_22 : feeCheck 8665 22 = true := by decide +kernel

private theorem block8643_44 : feeCheck 8643 44 = true := 
  check_join (G:=geometry) (hi:=13640) (picked:=picked) (price:=price)
    (start:=8643) (left:=22) (right:=22) block8643_22 block8665_22

private theorem block8687_22 : feeCheck 8687 22 = true := by decide +kernel

private theorem block8709_22 : feeCheck 8709 22 = true := by decide +kernel

private theorem block8687_44 : feeCheck 8687 44 = true := 
  check_join (G:=geometry) (hi:=13640) (picked:=picked) (price:=price)
    (start:=8687) (left:=22) (right:=22) block8687_22 block8709_22

private theorem block8643_88 : feeCheck 8643 88 = true := 
  check_join (G:=geometry) (hi:=13640) (picked:=picked) (price:=price)
    (start:=8643) (left:=44) (right:=44) block8643_44 block8687_44

private theorem block8555_176 : feeCheck 8555 176 = true := 
  check_join (G:=geometry) (hi:=13640) (picked:=picked) (price:=price)
    (start:=8555) (left:=88) (right:=88) block8555_88 block8643_88

private theorem block8379_352 : feeCheck 8379 352 = true := 
  check_join (G:=geometry) (hi:=13640) (picked:=picked) (price:=price)
    (start:=8379) (left:=176) (right:=176) block8379_176 block8555_176

private theorem block8731_22 : feeCheck 8731 22 = true := by decide +kernel

private theorem block8753_22 : feeCheck 8753 22 = true := by decide +kernel

private theorem block8731_44 : feeCheck 8731 44 = true := 
  check_join (G:=geometry) (hi:=13640) (picked:=picked) (price:=price)
    (start:=8731) (left:=22) (right:=22) block8731_22 block8753_22

private theorem block8775_22 : feeCheck 8775 22 = true := by decide +kernel

private theorem block8797_22 : feeCheck 8797 22 = true := by decide +kernel

private theorem block8775_44 : feeCheck 8775 44 = true := 
  check_join (G:=geometry) (hi:=13640) (picked:=picked) (price:=price)
    (start:=8775) (left:=22) (right:=22) block8775_22 block8797_22

private theorem block8731_88 : feeCheck 8731 88 = true := 
  check_join (G:=geometry) (hi:=13640) (picked:=picked) (price:=price)
    (start:=8731) (left:=44) (right:=44) block8731_44 block8775_44

private theorem block8819_22 : feeCheck 8819 22 = true := by decide +kernel

private theorem block8841_22 : feeCheck 8841 22 = true := by decide +kernel

private theorem block8819_44 : feeCheck 8819 44 = true := 
  check_join (G:=geometry) (hi:=13640) (picked:=picked) (price:=price)
    (start:=8819) (left:=22) (right:=22) block8819_22 block8841_22

private theorem block8863_22 : feeCheck 8863 22 = true := by decide +kernel

private theorem block8885_22 : feeCheck 8885 22 = true := by decide +kernel

private theorem block8863_44 : feeCheck 8863 44 = true := 
  check_join (G:=geometry) (hi:=13640) (picked:=picked) (price:=price)
    (start:=8863) (left:=22) (right:=22) block8863_22 block8885_22

private theorem block8819_88 : feeCheck 8819 88 = true := 
  check_join (G:=geometry) (hi:=13640) (picked:=picked) (price:=price)
    (start:=8819) (left:=44) (right:=44) block8819_44 block8863_44

private theorem block8731_176 : feeCheck 8731 176 = true := 
  check_join (G:=geometry) (hi:=13640) (picked:=picked) (price:=price)
    (start:=8731) (left:=88) (right:=88) block8731_88 block8819_88

private theorem block8907_22 : feeCheck 8907 22 = true := by decide +kernel

private theorem block8929_22 : feeCheck 8929 22 = true := by decide +kernel

private theorem block8907_44 : feeCheck 8907 44 = true := 
  check_join (G:=geometry) (hi:=13640) (picked:=picked) (price:=price)
    (start:=8907) (left:=22) (right:=22) block8907_22 block8929_22

private theorem block8951_22 : feeCheck 8951 22 = true := by decide +kernel

private theorem block8973_22 : feeCheck 8973 22 = true := by decide +kernel

private theorem block8951_44 : feeCheck 8951 44 = true := 
  check_join (G:=geometry) (hi:=13640) (picked:=picked) (price:=price)
    (start:=8951) (left:=22) (right:=22) block8951_22 block8973_22

private theorem block8907_88 : feeCheck 8907 88 = true := 
  check_join (G:=geometry) (hi:=13640) (picked:=picked) (price:=price)
    (start:=8907) (left:=44) (right:=44) block8907_44 block8951_44

private theorem block8995_22 : feeCheck 8995 22 = true := by decide +kernel

private theorem block9017_22 : feeCheck 9017 22 = true := by decide +kernel

private theorem block8995_44 : feeCheck 8995 44 = true := 
  check_join (G:=geometry) (hi:=13640) (picked:=picked) (price:=price)
    (start:=8995) (left:=22) (right:=22) block8995_22 block9017_22

private theorem block9039_22 : feeCheck 9039 22 = true := by decide +kernel

private theorem block9061_22 : feeCheck 9061 22 = true := by decide +kernel

private theorem block9039_44 : feeCheck 9039 44 = true := 
  check_join (G:=geometry) (hi:=13640) (picked:=picked) (price:=price)
    (start:=9039) (left:=22) (right:=22) block9039_22 block9061_22

private theorem block8995_88 : feeCheck 8995 88 = true := 
  check_join (G:=geometry) (hi:=13640) (picked:=picked) (price:=price)
    (start:=8995) (left:=44) (right:=44) block8995_44 block9039_44

private theorem block8907_176 : feeCheck 8907 176 = true := 
  check_join (G:=geometry) (hi:=13640) (picked:=picked) (price:=price)
    (start:=8907) (left:=88) (right:=88) block8907_88 block8995_88

private theorem block8731_352 : feeCheck 8731 352 = true := 
  check_join (G:=geometry) (hi:=13640) (picked:=picked) (price:=price)
    (start:=8731) (left:=176) (right:=176) block8731_176 block8907_176

private theorem block8379_704 : feeCheck 8379 704 = true := 
  check_join (G:=geometry) (hi:=13640) (picked:=picked) (price:=price)
    (start:=8379) (left:=352) (right:=352) block8379_352 block8731_352

private theorem block7676_1407 : feeCheck 7676 1407 = true := 
  check_join (G:=geometry) (hi:=13640) (picked:=picked) (price:=price)
    (start:=7676) (left:=703) (right:=704) block7676_703 block8379_704

private theorem block9083_21 : feeCheck 9083 21 = true := by decide +kernel

private theorem block9104_22 : feeCheck 9104 22 = true := by decide +kernel

private theorem block9083_43 : feeCheck 9083 43 = true := 
  check_join (G:=geometry) (hi:=13640) (picked:=picked) (price:=price)
    (start:=9083) (left:=21) (right:=22) block9083_21 block9104_22

private theorem block9126_22 : feeCheck 9126 22 = true := by decide +kernel

private theorem block9148_22 : feeCheck 9148 22 = true := by decide +kernel

private theorem block9126_44 : feeCheck 9126 44 = true := 
  check_join (G:=geometry) (hi:=13640) (picked:=picked) (price:=price)
    (start:=9126) (left:=22) (right:=22) block9126_22 block9148_22

private theorem block9083_87 : feeCheck 9083 87 = true := 
  check_join (G:=geometry) (hi:=13640) (picked:=picked) (price:=price)
    (start:=9083) (left:=43) (right:=44) block9083_43 block9126_44

private theorem block9170_22 : feeCheck 9170 22 = true := by decide +kernel

private theorem block9192_22 : feeCheck 9192 22 = true := by decide +kernel

private theorem block9170_44 : feeCheck 9170 44 = true := 
  check_join (G:=geometry) (hi:=13640) (picked:=picked) (price:=price)
    (start:=9170) (left:=22) (right:=22) block9170_22 block9192_22

private theorem block9214_22 : feeCheck 9214 22 = true := by decide +kernel

private theorem block9236_22 : feeCheck 9236 22 = true := by decide +kernel

private theorem block9214_44 : feeCheck 9214 44 = true := 
  check_join (G:=geometry) (hi:=13640) (picked:=picked) (price:=price)
    (start:=9214) (left:=22) (right:=22) block9214_22 block9236_22

private theorem block9170_88 : feeCheck 9170 88 = true := 
  check_join (G:=geometry) (hi:=13640) (picked:=picked) (price:=price)
    (start:=9170) (left:=44) (right:=44) block9170_44 block9214_44

private theorem block9083_175 : feeCheck 9083 175 = true := 
  check_join (G:=geometry) (hi:=13640) (picked:=picked) (price:=price)
    (start:=9083) (left:=87) (right:=88) block9083_87 block9170_88

private theorem block9258_22 : feeCheck 9258 22 = true := by decide +kernel

private theorem block9280_22 : feeCheck 9280 22 = true := by decide +kernel

private theorem block9258_44 : feeCheck 9258 44 = true := 
  check_join (G:=geometry) (hi:=13640) (picked:=picked) (price:=price)
    (start:=9258) (left:=22) (right:=22) block9258_22 block9280_22

private theorem block9302_22 : feeCheck 9302 22 = true := by decide +kernel

private theorem block9324_22 : feeCheck 9324 22 = true := by decide +kernel

private theorem block9302_44 : feeCheck 9302 44 = true := 
  check_join (G:=geometry) (hi:=13640) (picked:=picked) (price:=price)
    (start:=9302) (left:=22) (right:=22) block9302_22 block9324_22

private theorem block9258_88 : feeCheck 9258 88 = true := 
  check_join (G:=geometry) (hi:=13640) (picked:=picked) (price:=price)
    (start:=9258) (left:=44) (right:=44) block9258_44 block9302_44

private theorem block9346_22 : feeCheck 9346 22 = true := by decide +kernel

private theorem block9368_22 : feeCheck 9368 22 = true := by decide +kernel

private theorem block9346_44 : feeCheck 9346 44 = true := 
  check_join (G:=geometry) (hi:=13640) (picked:=picked) (price:=price)
    (start:=9346) (left:=22) (right:=22) block9346_22 block9368_22

private theorem block9390_22 : feeCheck 9390 22 = true := by decide +kernel

private theorem block9412_22 : feeCheck 9412 22 = true := by decide +kernel

private theorem block9390_44 : feeCheck 9390 44 = true := 
  check_join (G:=geometry) (hi:=13640) (picked:=picked) (price:=price)
    (start:=9390) (left:=22) (right:=22) block9390_22 block9412_22

private theorem block9346_88 : feeCheck 9346 88 = true := 
  check_join (G:=geometry) (hi:=13640) (picked:=picked) (price:=price)
    (start:=9346) (left:=44) (right:=44) block9346_44 block9390_44

private theorem block9258_176 : feeCheck 9258 176 = true := 
  check_join (G:=geometry) (hi:=13640) (picked:=picked) (price:=price)
    (start:=9258) (left:=88) (right:=88) block9258_88 block9346_88

private theorem block9083_351 : feeCheck 9083 351 = true := 
  check_join (G:=geometry) (hi:=13640) (picked:=picked) (price:=price)
    (start:=9083) (left:=175) (right:=176) block9083_175 block9258_176

private theorem block9434_22 : feeCheck 9434 22 = true := by decide +kernel

private theorem block9456_22 : feeCheck 9456 22 = true := by decide +kernel

private theorem block9434_44 : feeCheck 9434 44 = true := 
  check_join (G:=geometry) (hi:=13640) (picked:=picked) (price:=price)
    (start:=9434) (left:=22) (right:=22) block9434_22 block9456_22

private theorem block9478_22 : feeCheck 9478 22 = true := by decide +kernel

private theorem block9500_22 : feeCheck 9500 22 = true := by decide +kernel

private theorem block9478_44 : feeCheck 9478 44 = true := 
  check_join (G:=geometry) (hi:=13640) (picked:=picked) (price:=price)
    (start:=9478) (left:=22) (right:=22) block9478_22 block9500_22

private theorem block9434_88 : feeCheck 9434 88 = true := 
  check_join (G:=geometry) (hi:=13640) (picked:=picked) (price:=price)
    (start:=9434) (left:=44) (right:=44) block9434_44 block9478_44

private theorem block9522_22 : feeCheck 9522 22 = true := by decide +kernel

private theorem block9544_22 : feeCheck 9544 22 = true := by decide +kernel

private theorem block9522_44 : feeCheck 9522 44 = true := 
  check_join (G:=geometry) (hi:=13640) (picked:=picked) (price:=price)
    (start:=9522) (left:=22) (right:=22) block9522_22 block9544_22

private theorem block9566_22 : feeCheck 9566 22 = true := by decide +kernel

private theorem block9588_22 : feeCheck 9588 22 = true := by decide +kernel

private theorem block9566_44 : feeCheck 9566 44 = true := 
  check_join (G:=geometry) (hi:=13640) (picked:=picked) (price:=price)
    (start:=9566) (left:=22) (right:=22) block9566_22 block9588_22

private theorem block9522_88 : feeCheck 9522 88 = true := 
  check_join (G:=geometry) (hi:=13640) (picked:=picked) (price:=price)
    (start:=9522) (left:=44) (right:=44) block9522_44 block9566_44

private theorem block9434_176 : feeCheck 9434 176 = true := 
  check_join (G:=geometry) (hi:=13640) (picked:=picked) (price:=price)
    (start:=9434) (left:=88) (right:=88) block9434_88 block9522_88

private theorem block9610_22 : feeCheck 9610 22 = true := by decide +kernel

private theorem block9632_22 : feeCheck 9632 22 = true := by decide +kernel

private theorem block9610_44 : feeCheck 9610 44 = true := 
  check_join (G:=geometry) (hi:=13640) (picked:=picked) (price:=price)
    (start:=9610) (left:=22) (right:=22) block9610_22 block9632_22

private theorem block9654_22 : feeCheck 9654 22 = true := by decide +kernel

private theorem block9676_22 : feeCheck 9676 22 = true := by decide +kernel

private theorem block9654_44 : feeCheck 9654 44 = true := 
  check_join (G:=geometry) (hi:=13640) (picked:=picked) (price:=price)
    (start:=9654) (left:=22) (right:=22) block9654_22 block9676_22

private theorem block9610_88 : feeCheck 9610 88 = true := 
  check_join (G:=geometry) (hi:=13640) (picked:=picked) (price:=price)
    (start:=9610) (left:=44) (right:=44) block9610_44 block9654_44

private theorem block9698_22 : feeCheck 9698 22 = true := by decide +kernel

private theorem block9720_22 : feeCheck 9720 22 = true := by decide +kernel

private theorem block9698_44 : feeCheck 9698 44 = true := 
  check_join (G:=geometry) (hi:=13640) (picked:=picked) (price:=price)
    (start:=9698) (left:=22) (right:=22) block9698_22 block9720_22

private theorem block9742_22 : feeCheck 9742 22 = true := by decide +kernel

private theorem block9764_22 : feeCheck 9764 22 = true := by decide +kernel

private theorem block9742_44 : feeCheck 9742 44 = true := 
  check_join (G:=geometry) (hi:=13640) (picked:=picked) (price:=price)
    (start:=9742) (left:=22) (right:=22) block9742_22 block9764_22

private theorem block9698_88 : feeCheck 9698 88 = true := 
  check_join (G:=geometry) (hi:=13640) (picked:=picked) (price:=price)
    (start:=9698) (left:=44) (right:=44) block9698_44 block9742_44

private theorem block9610_176 : feeCheck 9610 176 = true := 
  check_join (G:=geometry) (hi:=13640) (picked:=picked) (price:=price)
    (start:=9610) (left:=88) (right:=88) block9610_88 block9698_88

private theorem block9434_352 : feeCheck 9434 352 = true := 
  check_join (G:=geometry) (hi:=13640) (picked:=picked) (price:=price)
    (start:=9434) (left:=176) (right:=176) block9434_176 block9610_176

private theorem block9083_703 : feeCheck 9083 703 = true := 
  check_join (G:=geometry) (hi:=13640) (picked:=picked) (price:=price)
    (start:=9083) (left:=351) (right:=352) block9083_351 block9434_352

private theorem block9786_22 : feeCheck 9786 22 = true := by decide +kernel

private theorem block9808_22 : feeCheck 9808 22 = true := by decide +kernel

private theorem block9786_44 : feeCheck 9786 44 = true := 
  check_join (G:=geometry) (hi:=13640) (picked:=picked) (price:=price)
    (start:=9786) (left:=22) (right:=22) block9786_22 block9808_22

private theorem block9830_22 : feeCheck 9830 22 = true := by decide +kernel

private theorem block9852_22 : feeCheck 9852 22 = true := by decide +kernel

private theorem block9830_44 : feeCheck 9830 44 = true := 
  check_join (G:=geometry) (hi:=13640) (picked:=picked) (price:=price)
    (start:=9830) (left:=22) (right:=22) block9830_22 block9852_22

private theorem block9786_88 : feeCheck 9786 88 = true := 
  check_join (G:=geometry) (hi:=13640) (picked:=picked) (price:=price)
    (start:=9786) (left:=44) (right:=44) block9786_44 block9830_44

private theorem block9874_22 : feeCheck 9874 22 = true := by decide +kernel

private theorem block9896_22 : feeCheck 9896 22 = true := by decide +kernel

private theorem block9874_44 : feeCheck 9874 44 = true := 
  check_join (G:=geometry) (hi:=13640) (picked:=picked) (price:=price)
    (start:=9874) (left:=22) (right:=22) block9874_22 block9896_22

private theorem block9918_22 : feeCheck 9918 22 = true := by decide +kernel

private theorem block9940_22 : feeCheck 9940 22 = true := by decide +kernel

private theorem block9918_44 : feeCheck 9918 44 = true := 
  check_join (G:=geometry) (hi:=13640) (picked:=picked) (price:=price)
    (start:=9918) (left:=22) (right:=22) block9918_22 block9940_22

private theorem block9874_88 : feeCheck 9874 88 = true := 
  check_join (G:=geometry) (hi:=13640) (picked:=picked) (price:=price)
    (start:=9874) (left:=44) (right:=44) block9874_44 block9918_44

private theorem block9786_176 : feeCheck 9786 176 = true := 
  check_join (G:=geometry) (hi:=13640) (picked:=picked) (price:=price)
    (start:=9786) (left:=88) (right:=88) block9786_88 block9874_88

private theorem block9962_22 : feeCheck 9962 22 = true := by decide +kernel

private theorem block9984_22 : feeCheck 9984 22 = true := by decide +kernel

private theorem block9962_44 : feeCheck 9962 44 = true := 
  check_join (G:=geometry) (hi:=13640) (picked:=picked) (price:=price)
    (start:=9962) (left:=22) (right:=22) block9962_22 block9984_22

private theorem block10006_22 : feeCheck 10006 22 = true := by decide +kernel

private theorem block10028_22 : feeCheck 10028 22 = true := by decide +kernel

private theorem block10006_44 : feeCheck 10006 44 = true := 
  check_join (G:=geometry) (hi:=13640) (picked:=picked) (price:=price)
    (start:=10006) (left:=22) (right:=22) block10006_22 block10028_22

private theorem block9962_88 : feeCheck 9962 88 = true := 
  check_join (G:=geometry) (hi:=13640) (picked:=picked) (price:=price)
    (start:=9962) (left:=44) (right:=44) block9962_44 block10006_44

private theorem block10050_22 : feeCheck 10050 22 = true := by decide +kernel

private theorem block10072_22 : feeCheck 10072 22 = true := by decide +kernel

private theorem block10050_44 : feeCheck 10050 44 = true := 
  check_join (G:=geometry) (hi:=13640) (picked:=picked) (price:=price)
    (start:=10050) (left:=22) (right:=22) block10050_22 block10072_22

private theorem block10094_22 : feeCheck 10094 22 = true := by decide +kernel

private theorem block10116_22 : feeCheck 10116 22 = true := by decide +kernel

private theorem block10094_44 : feeCheck 10094 44 = true := 
  check_join (G:=geometry) (hi:=13640) (picked:=picked) (price:=price)
    (start:=10094) (left:=22) (right:=22) block10094_22 block10116_22

private theorem block10050_88 : feeCheck 10050 88 = true := 
  check_join (G:=geometry) (hi:=13640) (picked:=picked) (price:=price)
    (start:=10050) (left:=44) (right:=44) block10050_44 block10094_44

private theorem block9962_176 : feeCheck 9962 176 = true := 
  check_join (G:=geometry) (hi:=13640) (picked:=picked) (price:=price)
    (start:=9962) (left:=88) (right:=88) block9962_88 block10050_88

private theorem block9786_352 : feeCheck 9786 352 = true := 
  check_join (G:=geometry) (hi:=13640) (picked:=picked) (price:=price)
    (start:=9786) (left:=176) (right:=176) block9786_176 block9962_176

private theorem block10138_22 : feeCheck 10138 22 = true := by decide +kernel

private theorem block10160_22 : feeCheck 10160 22 = true := by decide +kernel

private theorem block10138_44 : feeCheck 10138 44 = true := 
  check_join (G:=geometry) (hi:=13640) (picked:=picked) (price:=price)
    (start:=10138) (left:=22) (right:=22) block10138_22 block10160_22

private theorem block10182_22 : feeCheck 10182 22 = true := by decide +kernel

private theorem block10204_22 : feeCheck 10204 22 = true := by decide +kernel

private theorem block10182_44 : feeCheck 10182 44 = true := 
  check_join (G:=geometry) (hi:=13640) (picked:=picked) (price:=price)
    (start:=10182) (left:=22) (right:=22) block10182_22 block10204_22

private theorem block10138_88 : feeCheck 10138 88 = true := 
  check_join (G:=geometry) (hi:=13640) (picked:=picked) (price:=price)
    (start:=10138) (left:=44) (right:=44) block10138_44 block10182_44

private theorem block10226_22 : feeCheck 10226 22 = true := by decide +kernel

private theorem block10248_22 : feeCheck 10248 22 = true := by decide +kernel

private theorem block10226_44 : feeCheck 10226 44 = true := 
  check_join (G:=geometry) (hi:=13640) (picked:=picked) (price:=price)
    (start:=10226) (left:=22) (right:=22) block10226_22 block10248_22

private theorem block10270_22 : feeCheck 10270 22 = true := by decide +kernel

private theorem block10292_22 : feeCheck 10292 22 = true := by decide +kernel

private theorem block10270_44 : feeCheck 10270 44 = true := 
  check_join (G:=geometry) (hi:=13640) (picked:=picked) (price:=price)
    (start:=10270) (left:=22) (right:=22) block10270_22 block10292_22

private theorem block10226_88 : feeCheck 10226 88 = true := 
  check_join (G:=geometry) (hi:=13640) (picked:=picked) (price:=price)
    (start:=10226) (left:=44) (right:=44) block10226_44 block10270_44

private theorem block10138_176 : feeCheck 10138 176 = true := 
  check_join (G:=geometry) (hi:=13640) (picked:=picked) (price:=price)
    (start:=10138) (left:=88) (right:=88) block10138_88 block10226_88

private theorem block10314_22 : feeCheck 10314 22 = true := by decide +kernel

private theorem block10336_22 : feeCheck 10336 22 = true := by decide +kernel

private theorem block10314_44 : feeCheck 10314 44 = true := 
  check_join (G:=geometry) (hi:=13640) (picked:=picked) (price:=price)
    (start:=10314) (left:=22) (right:=22) block10314_22 block10336_22

private theorem block10358_22 : feeCheck 10358 22 = true := by decide +kernel

private theorem block10380_22 : feeCheck 10380 22 = true := by decide +kernel

private theorem block10358_44 : feeCheck 10358 44 = true := 
  check_join (G:=geometry) (hi:=13640) (picked:=picked) (price:=price)
    (start:=10358) (left:=22) (right:=22) block10358_22 block10380_22

private theorem block10314_88 : feeCheck 10314 88 = true := 
  check_join (G:=geometry) (hi:=13640) (picked:=picked) (price:=price)
    (start:=10314) (left:=44) (right:=44) block10314_44 block10358_44

private theorem block10402_22 : feeCheck 10402 22 = true := by decide +kernel

private theorem block10424_22 : feeCheck 10424 22 = true := by decide +kernel

private theorem block10402_44 : feeCheck 10402 44 = true := 
  check_join (G:=geometry) (hi:=13640) (picked:=picked) (price:=price)
    (start:=10402) (left:=22) (right:=22) block10402_22 block10424_22

private theorem block10446_22 : feeCheck 10446 22 = true := by decide +kernel

private theorem block10468_22 : feeCheck 10468 22 = true := by decide +kernel

private theorem block10446_44 : feeCheck 10446 44 = true := 
  check_join (G:=geometry) (hi:=13640) (picked:=picked) (price:=price)
    (start:=10446) (left:=22) (right:=22) block10446_22 block10468_22

private theorem block10402_88 : feeCheck 10402 88 = true := 
  check_join (G:=geometry) (hi:=13640) (picked:=picked) (price:=price)
    (start:=10402) (left:=44) (right:=44) block10402_44 block10446_44

private theorem block10314_176 : feeCheck 10314 176 = true := 
  check_join (G:=geometry) (hi:=13640) (picked:=picked) (price:=price)
    (start:=10314) (left:=88) (right:=88) block10314_88 block10402_88

private theorem block10138_352 : feeCheck 10138 352 = true := 
  check_join (G:=geometry) (hi:=13640) (picked:=picked) (price:=price)
    (start:=10138) (left:=176) (right:=176) block10138_176 block10314_176

private theorem block9786_704 : feeCheck 9786 704 = true := 
  check_join (G:=geometry) (hi:=13640) (picked:=picked) (price:=price)
    (start:=9786) (left:=352) (right:=352) block9786_352 block10138_352

private theorem block9083_1407 : feeCheck 9083 1407 = true := 
  check_join (G:=geometry) (hi:=13640) (picked:=picked) (price:=price)
    (start:=9083) (left:=703) (right:=704) block9083_703 block9786_704

private theorem block7676_2814 : feeCheck 7676 2814 = true := 
  check_join (G:=geometry) (hi:=13640) (picked:=picked) (price:=price)
    (start:=7676) (left:=1407) (right:=1407) block7676_1407 block9083_1407

private theorem block10490_21 : feeCheck 10490 21 = true := by decide +kernel

private theorem block10511_22 : feeCheck 10511 22 = true := by decide +kernel

private theorem block10490_43 : feeCheck 10490 43 = true := 
  check_join (G:=geometry) (hi:=13640) (picked:=picked) (price:=price)
    (start:=10490) (left:=21) (right:=22) block10490_21 block10511_22

private theorem block10533_22 : feeCheck 10533 22 = true := by decide +kernel

private theorem block10555_22 : feeCheck 10555 22 = true := by decide +kernel

private theorem block10533_44 : feeCheck 10533 44 = true := 
  check_join (G:=geometry) (hi:=13640) (picked:=picked) (price:=price)
    (start:=10533) (left:=22) (right:=22) block10533_22 block10555_22

private theorem block10490_87 : feeCheck 10490 87 = true := 
  check_join (G:=geometry) (hi:=13640) (picked:=picked) (price:=price)
    (start:=10490) (left:=43) (right:=44) block10490_43 block10533_44

private theorem block10577_22 : feeCheck 10577 22 = true := by decide +kernel

private theorem block10599_22 : feeCheck 10599 22 = true := by decide +kernel

private theorem block10577_44 : feeCheck 10577 44 = true := 
  check_join (G:=geometry) (hi:=13640) (picked:=picked) (price:=price)
    (start:=10577) (left:=22) (right:=22) block10577_22 block10599_22

private theorem block10621_22 : feeCheck 10621 22 = true := by decide +kernel

private theorem block10643_22 : feeCheck 10643 22 = true := by decide +kernel

private theorem block10621_44 : feeCheck 10621 44 = true := 
  check_join (G:=geometry) (hi:=13640) (picked:=picked) (price:=price)
    (start:=10621) (left:=22) (right:=22) block10621_22 block10643_22

private theorem block10577_88 : feeCheck 10577 88 = true := 
  check_join (G:=geometry) (hi:=13640) (picked:=picked) (price:=price)
    (start:=10577) (left:=44) (right:=44) block10577_44 block10621_44

private theorem block10490_175 : feeCheck 10490 175 = true := 
  check_join (G:=geometry) (hi:=13640) (picked:=picked) (price:=price)
    (start:=10490) (left:=87) (right:=88) block10490_87 block10577_88

private theorem block10665_22 : feeCheck 10665 22 = true := by decide +kernel

private theorem block10687_22 : feeCheck 10687 22 = true := by decide +kernel

private theorem block10665_44 : feeCheck 10665 44 = true := 
  check_join (G:=geometry) (hi:=13640) (picked:=picked) (price:=price)
    (start:=10665) (left:=22) (right:=22) block10665_22 block10687_22

private theorem block10709_22 : feeCheck 10709 22 = true := by decide +kernel

private theorem block10731_22 : feeCheck 10731 22 = true := by decide +kernel

private theorem block10709_44 : feeCheck 10709 44 = true := 
  check_join (G:=geometry) (hi:=13640) (picked:=picked) (price:=price)
    (start:=10709) (left:=22) (right:=22) block10709_22 block10731_22

private theorem block10665_88 : feeCheck 10665 88 = true := 
  check_join (G:=geometry) (hi:=13640) (picked:=picked) (price:=price)
    (start:=10665) (left:=44) (right:=44) block10665_44 block10709_44

private theorem block10753_22 : feeCheck 10753 22 = true := by decide +kernel

private theorem block10775_22 : feeCheck 10775 22 = true := by decide +kernel

private theorem block10753_44 : feeCheck 10753 44 = true := 
  check_join (G:=geometry) (hi:=13640) (picked:=picked) (price:=price)
    (start:=10753) (left:=22) (right:=22) block10753_22 block10775_22

private theorem block10797_22 : feeCheck 10797 22 = true := by decide +kernel

private theorem block10819_22 : feeCheck 10819 22 = true := by decide +kernel

private theorem block10797_44 : feeCheck 10797 44 = true := 
  check_join (G:=geometry) (hi:=13640) (picked:=picked) (price:=price)
    (start:=10797) (left:=22) (right:=22) block10797_22 block10819_22

private theorem block10753_88 : feeCheck 10753 88 = true := 
  check_join (G:=geometry) (hi:=13640) (picked:=picked) (price:=price)
    (start:=10753) (left:=44) (right:=44) block10753_44 block10797_44

private theorem block10665_176 : feeCheck 10665 176 = true := 
  check_join (G:=geometry) (hi:=13640) (picked:=picked) (price:=price)
    (start:=10665) (left:=88) (right:=88) block10665_88 block10753_88

private theorem block10490_351 : feeCheck 10490 351 = true := 
  check_join (G:=geometry) (hi:=13640) (picked:=picked) (price:=price)
    (start:=10490) (left:=175) (right:=176) block10490_175 block10665_176

private theorem block10841_22 : feeCheck 10841 22 = true := by decide +kernel

private theorem block10863_22 : feeCheck 10863 22 = true := by decide +kernel

private theorem block10841_44 : feeCheck 10841 44 = true := 
  check_join (G:=geometry) (hi:=13640) (picked:=picked) (price:=price)
    (start:=10841) (left:=22) (right:=22) block10841_22 block10863_22

private theorem block10885_22 : feeCheck 10885 22 = true := by decide +kernel

private theorem block10907_22 : feeCheck 10907 22 = true := by decide +kernel

private theorem block10885_44 : feeCheck 10885 44 = true := 
  check_join (G:=geometry) (hi:=13640) (picked:=picked) (price:=price)
    (start:=10885) (left:=22) (right:=22) block10885_22 block10907_22

private theorem block10841_88 : feeCheck 10841 88 = true := 
  check_join (G:=geometry) (hi:=13640) (picked:=picked) (price:=price)
    (start:=10841) (left:=44) (right:=44) block10841_44 block10885_44

private theorem block10929_22 : feeCheck 10929 22 = true := by decide +kernel

private theorem block10951_22 : feeCheck 10951 22 = true := by decide +kernel

private theorem block10929_44 : feeCheck 10929 44 = true := 
  check_join (G:=geometry) (hi:=13640) (picked:=picked) (price:=price)
    (start:=10929) (left:=22) (right:=22) block10929_22 block10951_22

private theorem block10973_22 : feeCheck 10973 22 = true := by decide +kernel

private theorem block10995_22 : feeCheck 10995 22 = true := by decide +kernel

private theorem block10973_44 : feeCheck 10973 44 = true := 
  check_join (G:=geometry) (hi:=13640) (picked:=picked) (price:=price)
    (start:=10973) (left:=22) (right:=22) block10973_22 block10995_22

private theorem block10929_88 : feeCheck 10929 88 = true := 
  check_join (G:=geometry) (hi:=13640) (picked:=picked) (price:=price)
    (start:=10929) (left:=44) (right:=44) block10929_44 block10973_44

private theorem block10841_176 : feeCheck 10841 176 = true := 
  check_join (G:=geometry) (hi:=13640) (picked:=picked) (price:=price)
    (start:=10841) (left:=88) (right:=88) block10841_88 block10929_88

private theorem block11017_22 : feeCheck 11017 22 = true := by decide +kernel

private theorem block11039_22 : feeCheck 11039 22 = true := by decide +kernel

private theorem block11017_44 : feeCheck 11017 44 = true := 
  check_join (G:=geometry) (hi:=13640) (picked:=picked) (price:=price)
    (start:=11017) (left:=22) (right:=22) block11017_22 block11039_22

private theorem block11061_22 : feeCheck 11061 22 = true := by decide +kernel

private theorem block11083_22 : feeCheck 11083 22 = true := by decide +kernel

private theorem block11061_44 : feeCheck 11061 44 = true := 
  check_join (G:=geometry) (hi:=13640) (picked:=picked) (price:=price)
    (start:=11061) (left:=22) (right:=22) block11061_22 block11083_22

private theorem block11017_88 : feeCheck 11017 88 = true := 
  check_join (G:=geometry) (hi:=13640) (picked:=picked) (price:=price)
    (start:=11017) (left:=44) (right:=44) block11017_44 block11061_44

private theorem block11105_22 : feeCheck 11105 22 = true := by decide +kernel

private theorem block11127_22 : feeCheck 11127 22 = true := by decide +kernel

private theorem block11105_44 : feeCheck 11105 44 = true := 
  check_join (G:=geometry) (hi:=13640) (picked:=picked) (price:=price)
    (start:=11105) (left:=22) (right:=22) block11105_22 block11127_22

private theorem block11149_22 : feeCheck 11149 22 = true := by decide +kernel

private theorem block11171_22 : feeCheck 11171 22 = true := by decide +kernel

private theorem block11149_44 : feeCheck 11149 44 = true := 
  check_join (G:=geometry) (hi:=13640) (picked:=picked) (price:=price)
    (start:=11149) (left:=22) (right:=22) block11149_22 block11171_22

private theorem block11105_88 : feeCheck 11105 88 = true := 
  check_join (G:=geometry) (hi:=13640) (picked:=picked) (price:=price)
    (start:=11105) (left:=44) (right:=44) block11105_44 block11149_44

private theorem block11017_176 : feeCheck 11017 176 = true := 
  check_join (G:=geometry) (hi:=13640) (picked:=picked) (price:=price)
    (start:=11017) (left:=88) (right:=88) block11017_88 block11105_88

private theorem block10841_352 : feeCheck 10841 352 = true := 
  check_join (G:=geometry) (hi:=13640) (picked:=picked) (price:=price)
    (start:=10841) (left:=176) (right:=176) block10841_176 block11017_176

private theorem block10490_703 : feeCheck 10490 703 = true := 
  check_join (G:=geometry) (hi:=13640) (picked:=picked) (price:=price)
    (start:=10490) (left:=351) (right:=352) block10490_351 block10841_352

private theorem block11193_22 : feeCheck 11193 22 = true := by decide +kernel

private theorem block11215_22 : feeCheck 11215 22 = true := by decide +kernel

private theorem block11193_44 : feeCheck 11193 44 = true := 
  check_join (G:=geometry) (hi:=13640) (picked:=picked) (price:=price)
    (start:=11193) (left:=22) (right:=22) block11193_22 block11215_22

private theorem block11237_22 : feeCheck 11237 22 = true := by decide +kernel

private theorem block11259_22 : feeCheck 11259 22 = true := by decide +kernel

private theorem block11237_44 : feeCheck 11237 44 = true := 
  check_join (G:=geometry) (hi:=13640) (picked:=picked) (price:=price)
    (start:=11237) (left:=22) (right:=22) block11237_22 block11259_22

private theorem block11193_88 : feeCheck 11193 88 = true := 
  check_join (G:=geometry) (hi:=13640) (picked:=picked) (price:=price)
    (start:=11193) (left:=44) (right:=44) block11193_44 block11237_44

private theorem block11281_22 : feeCheck 11281 22 = true := by decide +kernel

private theorem block11303_22 : feeCheck 11303 22 = true := by decide +kernel

private theorem block11281_44 : feeCheck 11281 44 = true := 
  check_join (G:=geometry) (hi:=13640) (picked:=picked) (price:=price)
    (start:=11281) (left:=22) (right:=22) block11281_22 block11303_22

private theorem block11325_22 : feeCheck 11325 22 = true := by decide +kernel

private theorem block11347_22 : feeCheck 11347 22 = true := by decide +kernel

private theorem block11325_44 : feeCheck 11325 44 = true := 
  check_join (G:=geometry) (hi:=13640) (picked:=picked) (price:=price)
    (start:=11325) (left:=22) (right:=22) block11325_22 block11347_22

private theorem block11281_88 : feeCheck 11281 88 = true := 
  check_join (G:=geometry) (hi:=13640) (picked:=picked) (price:=price)
    (start:=11281) (left:=44) (right:=44) block11281_44 block11325_44

private theorem block11193_176 : feeCheck 11193 176 = true := 
  check_join (G:=geometry) (hi:=13640) (picked:=picked) (price:=price)
    (start:=11193) (left:=88) (right:=88) block11193_88 block11281_88

private theorem block11369_22 : feeCheck 11369 22 = true := by decide +kernel

private theorem block11391_22 : feeCheck 11391 22 = true := by decide +kernel

private theorem block11369_44 : feeCheck 11369 44 = true := 
  check_join (G:=geometry) (hi:=13640) (picked:=picked) (price:=price)
    (start:=11369) (left:=22) (right:=22) block11369_22 block11391_22

private theorem block11413_22 : feeCheck 11413 22 = true := by decide +kernel

private theorem block11435_22 : feeCheck 11435 22 = true := by decide +kernel

private theorem block11413_44 : feeCheck 11413 44 = true := 
  check_join (G:=geometry) (hi:=13640) (picked:=picked) (price:=price)
    (start:=11413) (left:=22) (right:=22) block11413_22 block11435_22

private theorem block11369_88 : feeCheck 11369 88 = true := 
  check_join (G:=geometry) (hi:=13640) (picked:=picked) (price:=price)
    (start:=11369) (left:=44) (right:=44) block11369_44 block11413_44

private theorem block11457_22 : feeCheck 11457 22 = true := by decide +kernel

private theorem block11479_22 : feeCheck 11479 22 = true := by decide +kernel

private theorem block11457_44 : feeCheck 11457 44 = true := 
  check_join (G:=geometry) (hi:=13640) (picked:=picked) (price:=price)
    (start:=11457) (left:=22) (right:=22) block11457_22 block11479_22

private theorem block11501_22 : feeCheck 11501 22 = true := by decide +kernel

private theorem block11523_22 : feeCheck 11523 22 = true := by decide +kernel

private theorem block11501_44 : feeCheck 11501 44 = true := 
  check_join (G:=geometry) (hi:=13640) (picked:=picked) (price:=price)
    (start:=11501) (left:=22) (right:=22) block11501_22 block11523_22

private theorem block11457_88 : feeCheck 11457 88 = true := 
  check_join (G:=geometry) (hi:=13640) (picked:=picked) (price:=price)
    (start:=11457) (left:=44) (right:=44) block11457_44 block11501_44

private theorem block11369_176 : feeCheck 11369 176 = true := 
  check_join (G:=geometry) (hi:=13640) (picked:=picked) (price:=price)
    (start:=11369) (left:=88) (right:=88) block11369_88 block11457_88

private theorem block11193_352 : feeCheck 11193 352 = true := 
  check_join (G:=geometry) (hi:=13640) (picked:=picked) (price:=price)
    (start:=11193) (left:=176) (right:=176) block11193_176 block11369_176

private theorem block11545_22 : feeCheck 11545 22 = true := by decide +kernel

private theorem block11567_22 : feeCheck 11567 22 = true := by decide +kernel

private theorem block11545_44 : feeCheck 11545 44 = true := 
  check_join (G:=geometry) (hi:=13640) (picked:=picked) (price:=price)
    (start:=11545) (left:=22) (right:=22) block11545_22 block11567_22

private theorem block11589_22 : feeCheck 11589 22 = true := by decide +kernel

private theorem block11611_22 : feeCheck 11611 22 = true := by decide +kernel

private theorem block11589_44 : feeCheck 11589 44 = true := 
  check_join (G:=geometry) (hi:=13640) (picked:=picked) (price:=price)
    (start:=11589) (left:=22) (right:=22) block11589_22 block11611_22

private theorem block11545_88 : feeCheck 11545 88 = true := 
  check_join (G:=geometry) (hi:=13640) (picked:=picked) (price:=price)
    (start:=11545) (left:=44) (right:=44) block11545_44 block11589_44

private theorem block11633_22 : feeCheck 11633 22 = true := by decide +kernel

private theorem block11655_22 : feeCheck 11655 22 = true := by decide +kernel

private theorem block11633_44 : feeCheck 11633 44 = true := 
  check_join (G:=geometry) (hi:=13640) (picked:=picked) (price:=price)
    (start:=11633) (left:=22) (right:=22) block11633_22 block11655_22

private theorem block11677_22 : feeCheck 11677 22 = true := by decide +kernel

private theorem block11699_22 : feeCheck 11699 22 = true := by decide +kernel

private theorem block11677_44 : feeCheck 11677 44 = true := 
  check_join (G:=geometry) (hi:=13640) (picked:=picked) (price:=price)
    (start:=11677) (left:=22) (right:=22) block11677_22 block11699_22

private theorem block11633_88 : feeCheck 11633 88 = true := 
  check_join (G:=geometry) (hi:=13640) (picked:=picked) (price:=price)
    (start:=11633) (left:=44) (right:=44) block11633_44 block11677_44

private theorem block11545_176 : feeCheck 11545 176 = true := 
  check_join (G:=geometry) (hi:=13640) (picked:=picked) (price:=price)
    (start:=11545) (left:=88) (right:=88) block11545_88 block11633_88

private theorem block11721_22 : feeCheck 11721 22 = true := by decide +kernel

private theorem block11743_22 : feeCheck 11743 22 = true := by decide +kernel

private theorem block11721_44 : feeCheck 11721 44 = true := 
  check_join (G:=geometry) (hi:=13640) (picked:=picked) (price:=price)
    (start:=11721) (left:=22) (right:=22) block11721_22 block11743_22

private theorem block11765_22 : feeCheck 11765 22 = true := by decide +kernel

private theorem block11787_22 : feeCheck 11787 22 = true := by decide +kernel

private theorem block11765_44 : feeCheck 11765 44 = true := 
  check_join (G:=geometry) (hi:=13640) (picked:=picked) (price:=price)
    (start:=11765) (left:=22) (right:=22) block11765_22 block11787_22

private theorem block11721_88 : feeCheck 11721 88 = true := 
  check_join (G:=geometry) (hi:=13640) (picked:=picked) (price:=price)
    (start:=11721) (left:=44) (right:=44) block11721_44 block11765_44

private theorem block11809_22 : feeCheck 11809 22 = true := by decide +kernel

private theorem block11831_22 : feeCheck 11831 22 = true := by decide +kernel

private theorem block11809_44 : feeCheck 11809 44 = true := 
  check_join (G:=geometry) (hi:=13640) (picked:=picked) (price:=price)
    (start:=11809) (left:=22) (right:=22) block11809_22 block11831_22

private theorem block11853_22 : feeCheck 11853 22 = true := by decide +kernel

private theorem block11875_22 : feeCheck 11875 22 = true := by decide +kernel

private theorem block11853_44 : feeCheck 11853 44 = true := 
  check_join (G:=geometry) (hi:=13640) (picked:=picked) (price:=price)
    (start:=11853) (left:=22) (right:=22) block11853_22 block11875_22

private theorem block11809_88 : feeCheck 11809 88 = true := 
  check_join (G:=geometry) (hi:=13640) (picked:=picked) (price:=price)
    (start:=11809) (left:=44) (right:=44) block11809_44 block11853_44

private theorem block11721_176 : feeCheck 11721 176 = true := 
  check_join (G:=geometry) (hi:=13640) (picked:=picked) (price:=price)
    (start:=11721) (left:=88) (right:=88) block11721_88 block11809_88

private theorem block11545_352 : feeCheck 11545 352 = true := 
  check_join (G:=geometry) (hi:=13640) (picked:=picked) (price:=price)
    (start:=11545) (left:=176) (right:=176) block11545_176 block11721_176

private theorem block11193_704 : feeCheck 11193 704 = true := 
  check_join (G:=geometry) (hi:=13640) (picked:=picked) (price:=price)
    (start:=11193) (left:=352) (right:=352) block11193_352 block11545_352

private theorem block10490_1407 : feeCheck 10490 1407 = true := 
  check_join (G:=geometry) (hi:=13640) (picked:=picked) (price:=price)
    (start:=10490) (left:=703) (right:=704) block10490_703 block11193_704

private theorem block11897_21 : feeCheck 11897 21 = true := by decide +kernel

private theorem block11918_22 : feeCheck 11918 22 = true := by decide +kernel

private theorem block11897_43 : feeCheck 11897 43 = true := 
  check_join (G:=geometry) (hi:=13640) (picked:=picked) (price:=price)
    (start:=11897) (left:=21) (right:=22) block11897_21 block11918_22

private theorem block11940_22 : feeCheck 11940 22 = true := by decide +kernel

private theorem block11962_22 : feeCheck 11962 22 = true := by decide +kernel

private theorem block11940_44 : feeCheck 11940 44 = true := 
  check_join (G:=geometry) (hi:=13640) (picked:=picked) (price:=price)
    (start:=11940) (left:=22) (right:=22) block11940_22 block11962_22

private theorem block11897_87 : feeCheck 11897 87 = true := 
  check_join (G:=geometry) (hi:=13640) (picked:=picked) (price:=price)
    (start:=11897) (left:=43) (right:=44) block11897_43 block11940_44

private theorem block11984_22 : feeCheck 11984 22 = true := by decide +kernel

private theorem block12006_22 : feeCheck 12006 22 = true := by decide +kernel

private theorem block11984_44 : feeCheck 11984 44 = true := 
  check_join (G:=geometry) (hi:=13640) (picked:=picked) (price:=price)
    (start:=11984) (left:=22) (right:=22) block11984_22 block12006_22

private theorem block12028_22 : feeCheck 12028 22 = true := by decide +kernel

private theorem block12050_22 : feeCheck 12050 22 = true := by decide +kernel

private theorem block12028_44 : feeCheck 12028 44 = true := 
  check_join (G:=geometry) (hi:=13640) (picked:=picked) (price:=price)
    (start:=12028) (left:=22) (right:=22) block12028_22 block12050_22

private theorem block11984_88 : feeCheck 11984 88 = true := 
  check_join (G:=geometry) (hi:=13640) (picked:=picked) (price:=price)
    (start:=11984) (left:=44) (right:=44) block11984_44 block12028_44

private theorem block11897_175 : feeCheck 11897 175 = true := 
  check_join (G:=geometry) (hi:=13640) (picked:=picked) (price:=price)
    (start:=11897) (left:=87) (right:=88) block11897_87 block11984_88

private theorem block12072_22 : feeCheck 12072 22 = true := by decide +kernel

private theorem block12094_22 : feeCheck 12094 22 = true := by decide +kernel

private theorem block12072_44 : feeCheck 12072 44 = true := 
  check_join (G:=geometry) (hi:=13640) (picked:=picked) (price:=price)
    (start:=12072) (left:=22) (right:=22) block12072_22 block12094_22

private theorem block12116_22 : feeCheck 12116 22 = true := by decide +kernel

private theorem block12138_22 : feeCheck 12138 22 = true := by decide +kernel

private theorem block12116_44 : feeCheck 12116 44 = true := 
  check_join (G:=geometry) (hi:=13640) (picked:=picked) (price:=price)
    (start:=12116) (left:=22) (right:=22) block12116_22 block12138_22

private theorem block12072_88 : feeCheck 12072 88 = true := 
  check_join (G:=geometry) (hi:=13640) (picked:=picked) (price:=price)
    (start:=12072) (left:=44) (right:=44) block12072_44 block12116_44

private theorem block12160_22 : feeCheck 12160 22 = true := by decide +kernel

private theorem block12182_22 : feeCheck 12182 22 = true := by decide +kernel

private theorem block12160_44 : feeCheck 12160 44 = true := 
  check_join (G:=geometry) (hi:=13640) (picked:=picked) (price:=price)
    (start:=12160) (left:=22) (right:=22) block12160_22 block12182_22

private theorem block12204_22 : feeCheck 12204 22 = true := by decide +kernel

private theorem block12226_22 : feeCheck 12226 22 = true := by decide +kernel

private theorem block12204_44 : feeCheck 12204 44 = true := 
  check_join (G:=geometry) (hi:=13640) (picked:=picked) (price:=price)
    (start:=12204) (left:=22) (right:=22) block12204_22 block12226_22

private theorem block12160_88 : feeCheck 12160 88 = true := 
  check_join (G:=geometry) (hi:=13640) (picked:=picked) (price:=price)
    (start:=12160) (left:=44) (right:=44) block12160_44 block12204_44

private theorem block12072_176 : feeCheck 12072 176 = true := 
  check_join (G:=geometry) (hi:=13640) (picked:=picked) (price:=price)
    (start:=12072) (left:=88) (right:=88) block12072_88 block12160_88

private theorem block11897_351 : feeCheck 11897 351 = true := 
  check_join (G:=geometry) (hi:=13640) (picked:=picked) (price:=price)
    (start:=11897) (left:=175) (right:=176) block11897_175 block12072_176

private theorem block12248_22 : feeCheck 12248 22 = true := by decide +kernel

private theorem block12270_22 : feeCheck 12270 22 = true := by decide +kernel

private theorem block12248_44 : feeCheck 12248 44 = true := 
  check_join (G:=geometry) (hi:=13640) (picked:=picked) (price:=price)
    (start:=12248) (left:=22) (right:=22) block12248_22 block12270_22

private theorem block12292_22 : feeCheck 12292 22 = true := by decide +kernel

private theorem block12314_22 : feeCheck 12314 22 = true := by decide +kernel

private theorem block12292_44 : feeCheck 12292 44 = true := 
  check_join (G:=geometry) (hi:=13640) (picked:=picked) (price:=price)
    (start:=12292) (left:=22) (right:=22) block12292_22 block12314_22

private theorem block12248_88 : feeCheck 12248 88 = true := 
  check_join (G:=geometry) (hi:=13640) (picked:=picked) (price:=price)
    (start:=12248) (left:=44) (right:=44) block12248_44 block12292_44

private theorem block12336_22 : feeCheck 12336 22 = true := by decide +kernel

private theorem block12358_22 : feeCheck 12358 22 = true := by decide +kernel

private theorem block12336_44 : feeCheck 12336 44 = true := 
  check_join (G:=geometry) (hi:=13640) (picked:=picked) (price:=price)
    (start:=12336) (left:=22) (right:=22) block12336_22 block12358_22

private theorem block12380_22 : feeCheck 12380 22 = true := by decide +kernel

private theorem block12402_22 : feeCheck 12402 22 = true := by decide +kernel

private theorem block12380_44 : feeCheck 12380 44 = true := 
  check_join (G:=geometry) (hi:=13640) (picked:=picked) (price:=price)
    (start:=12380) (left:=22) (right:=22) block12380_22 block12402_22

private theorem block12336_88 : feeCheck 12336 88 = true := 
  check_join (G:=geometry) (hi:=13640) (picked:=picked) (price:=price)
    (start:=12336) (left:=44) (right:=44) block12336_44 block12380_44

private theorem block12248_176 : feeCheck 12248 176 = true := 
  check_join (G:=geometry) (hi:=13640) (picked:=picked) (price:=price)
    (start:=12248) (left:=88) (right:=88) block12248_88 block12336_88

private theorem block12424_22 : feeCheck 12424 22 = true := by decide +kernel

private theorem block12446_22 : feeCheck 12446 22 = true := by decide +kernel

private theorem block12424_44 : feeCheck 12424 44 = true := 
  check_join (G:=geometry) (hi:=13640) (picked:=picked) (price:=price)
    (start:=12424) (left:=22) (right:=22) block12424_22 block12446_22

private theorem block12468_22 : feeCheck 12468 22 = true := by decide +kernel

private theorem block12490_22 : feeCheck 12490 22 = true := by decide +kernel

private theorem block12468_44 : feeCheck 12468 44 = true := 
  check_join (G:=geometry) (hi:=13640) (picked:=picked) (price:=price)
    (start:=12468) (left:=22) (right:=22) block12468_22 block12490_22

private theorem block12424_88 : feeCheck 12424 88 = true := 
  check_join (G:=geometry) (hi:=13640) (picked:=picked) (price:=price)
    (start:=12424) (left:=44) (right:=44) block12424_44 block12468_44

private theorem block12512_22 : feeCheck 12512 22 = true := by decide +kernel

private theorem block12534_22 : feeCheck 12534 22 = true := by decide +kernel

private theorem block12512_44 : feeCheck 12512 44 = true := 
  check_join (G:=geometry) (hi:=13640) (picked:=picked) (price:=price)
    (start:=12512) (left:=22) (right:=22) block12512_22 block12534_22

private theorem block12556_22 : feeCheck 12556 22 = true := by decide +kernel

private theorem block12578_22 : feeCheck 12578 22 = true := by decide +kernel

private theorem block12556_44 : feeCheck 12556 44 = true := 
  check_join (G:=geometry) (hi:=13640) (picked:=picked) (price:=price)
    (start:=12556) (left:=22) (right:=22) block12556_22 block12578_22

private theorem block12512_88 : feeCheck 12512 88 = true := 
  check_join (G:=geometry) (hi:=13640) (picked:=picked) (price:=price)
    (start:=12512) (left:=44) (right:=44) block12512_44 block12556_44

private theorem block12424_176 : feeCheck 12424 176 = true := 
  check_join (G:=geometry) (hi:=13640) (picked:=picked) (price:=price)
    (start:=12424) (left:=88) (right:=88) block12424_88 block12512_88

private theorem block12248_352 : feeCheck 12248 352 = true := 
  check_join (G:=geometry) (hi:=13640) (picked:=picked) (price:=price)
    (start:=12248) (left:=176) (right:=176) block12248_176 block12424_176

private theorem block11897_703 : feeCheck 11897 703 = true := 
  check_join (G:=geometry) (hi:=13640) (picked:=picked) (price:=price)
    (start:=11897) (left:=351) (right:=352) block11897_351 block12248_352

private theorem block12600_22 : feeCheck 12600 22 = true := by decide +kernel

private theorem block12622_22 : feeCheck 12622 22 = true := by decide +kernel

private theorem block12600_44 : feeCheck 12600 44 = true := 
  check_join (G:=geometry) (hi:=13640) (picked:=picked) (price:=price)
    (start:=12600) (left:=22) (right:=22) block12600_22 block12622_22

private theorem block12644_22 : feeCheck 12644 22 = true := by decide +kernel

private theorem block12666_22 : feeCheck 12666 22 = true := by decide +kernel

private theorem block12644_44 : feeCheck 12644 44 = true := 
  check_join (G:=geometry) (hi:=13640) (picked:=picked) (price:=price)
    (start:=12644) (left:=22) (right:=22) block12644_22 block12666_22

private theorem block12600_88 : feeCheck 12600 88 = true := 
  check_join (G:=geometry) (hi:=13640) (picked:=picked) (price:=price)
    (start:=12600) (left:=44) (right:=44) block12600_44 block12644_44

private theorem block12688_22 : feeCheck 12688 22 = true := by decide +kernel

private theorem block12710_22 : feeCheck 12710 22 = true := by decide +kernel

private theorem block12688_44 : feeCheck 12688 44 = true := 
  check_join (G:=geometry) (hi:=13640) (picked:=picked) (price:=price)
    (start:=12688) (left:=22) (right:=22) block12688_22 block12710_22

private theorem block12732_22 : feeCheck 12732 22 = true := by decide +kernel

private theorem block12754_22 : feeCheck 12754 22 = true := by decide +kernel

private theorem block12732_44 : feeCheck 12732 44 = true := 
  check_join (G:=geometry) (hi:=13640) (picked:=picked) (price:=price)
    (start:=12732) (left:=22) (right:=22) block12732_22 block12754_22

private theorem block12688_88 : feeCheck 12688 88 = true := 
  check_join (G:=geometry) (hi:=13640) (picked:=picked) (price:=price)
    (start:=12688) (left:=44) (right:=44) block12688_44 block12732_44

private theorem block12600_176 : feeCheck 12600 176 = true := 
  check_join (G:=geometry) (hi:=13640) (picked:=picked) (price:=price)
    (start:=12600) (left:=88) (right:=88) block12600_88 block12688_88

private theorem block12776_22 : feeCheck 12776 22 = true := by decide +kernel

private theorem block12798_22 : feeCheck 12798 22 = true := by decide +kernel

private theorem block12776_44 : feeCheck 12776 44 = true := 
  check_join (G:=geometry) (hi:=13640) (picked:=picked) (price:=price)
    (start:=12776) (left:=22) (right:=22) block12776_22 block12798_22

private theorem block12820_22 : feeCheck 12820 22 = true := by decide +kernel

private theorem block12842_22 : feeCheck 12842 22 = true := by decide +kernel

private theorem block12820_44 : feeCheck 12820 44 = true := 
  check_join (G:=geometry) (hi:=13640) (picked:=picked) (price:=price)
    (start:=12820) (left:=22) (right:=22) block12820_22 block12842_22

private theorem block12776_88 : feeCheck 12776 88 = true := 
  check_join (G:=geometry) (hi:=13640) (picked:=picked) (price:=price)
    (start:=12776) (left:=44) (right:=44) block12776_44 block12820_44

private theorem block12864_22 : feeCheck 12864 22 = true := by decide +kernel

private theorem block12886_22 : feeCheck 12886 22 = true := by decide +kernel

private theorem block12864_44 : feeCheck 12864 44 = true := 
  check_join (G:=geometry) (hi:=13640) (picked:=picked) (price:=price)
    (start:=12864) (left:=22) (right:=22) block12864_22 block12886_22

private theorem block12908_22 : feeCheck 12908 22 = true := by decide +kernel

private theorem block12930_22 : feeCheck 12930 22 = true := by decide +kernel

private theorem block12908_44 : feeCheck 12908 44 = true := 
  check_join (G:=geometry) (hi:=13640) (picked:=picked) (price:=price)
    (start:=12908) (left:=22) (right:=22) block12908_22 block12930_22

private theorem block12864_88 : feeCheck 12864 88 = true := 
  check_join (G:=geometry) (hi:=13640) (picked:=picked) (price:=price)
    (start:=12864) (left:=44) (right:=44) block12864_44 block12908_44

private theorem block12776_176 : feeCheck 12776 176 = true := 
  check_join (G:=geometry) (hi:=13640) (picked:=picked) (price:=price)
    (start:=12776) (left:=88) (right:=88) block12776_88 block12864_88

private theorem block12600_352 : feeCheck 12600 352 = true := 
  check_join (G:=geometry) (hi:=13640) (picked:=picked) (price:=price)
    (start:=12600) (left:=176) (right:=176) block12600_176 block12776_176

private theorem block12952_22 : feeCheck 12952 22 = true := by decide +kernel

private theorem block12974_22 : feeCheck 12974 22 = true := by decide +kernel

private theorem block12952_44 : feeCheck 12952 44 = true := 
  check_join (G:=geometry) (hi:=13640) (picked:=picked) (price:=price)
    (start:=12952) (left:=22) (right:=22) block12952_22 block12974_22

private theorem block12996_22 : feeCheck 12996 22 = true := by decide +kernel

private theorem block13018_22 : feeCheck 13018 22 = true := by decide +kernel

private theorem block12996_44 : feeCheck 12996 44 = true := 
  check_join (G:=geometry) (hi:=13640) (picked:=picked) (price:=price)
    (start:=12996) (left:=22) (right:=22) block12996_22 block13018_22

private theorem block12952_88 : feeCheck 12952 88 = true := 
  check_join (G:=geometry) (hi:=13640) (picked:=picked) (price:=price)
    (start:=12952) (left:=44) (right:=44) block12952_44 block12996_44

private theorem block13040_22 : feeCheck 13040 22 = true := by decide +kernel

private theorem block13062_22 : feeCheck 13062 22 = true := by decide +kernel

private theorem block13040_44 : feeCheck 13040 44 = true := 
  check_join (G:=geometry) (hi:=13640) (picked:=picked) (price:=price)
    (start:=13040) (left:=22) (right:=22) block13040_22 block13062_22

private theorem block13084_22 : feeCheck 13084 22 = true := by decide +kernel

private theorem block13106_22 : feeCheck 13106 22 = true := by decide +kernel

private theorem block13084_44 : feeCheck 13084 44 = true := 
  check_join (G:=geometry) (hi:=13640) (picked:=picked) (price:=price)
    (start:=13084) (left:=22) (right:=22) block13084_22 block13106_22

private theorem block13040_88 : feeCheck 13040 88 = true := 
  check_join (G:=geometry) (hi:=13640) (picked:=picked) (price:=price)
    (start:=13040) (left:=44) (right:=44) block13040_44 block13084_44

private theorem block12952_176 : feeCheck 12952 176 = true := 
  check_join (G:=geometry) (hi:=13640) (picked:=picked) (price:=price)
    (start:=12952) (left:=88) (right:=88) block12952_88 block13040_88

private theorem block13128_22 : feeCheck 13128 22 = true := by decide +kernel

private theorem block13150_22 : feeCheck 13150 22 = true := by decide +kernel

private theorem block13128_44 : feeCheck 13128 44 = true := 
  check_join (G:=geometry) (hi:=13640) (picked:=picked) (price:=price)
    (start:=13128) (left:=22) (right:=22) block13128_22 block13150_22

private theorem block13172_22 : feeCheck 13172 22 = true := by decide +kernel

private theorem block13194_22 : feeCheck 13194 22 = true := by decide +kernel

private theorem block13172_44 : feeCheck 13172 44 = true := 
  check_join (G:=geometry) (hi:=13640) (picked:=picked) (price:=price)
    (start:=13172) (left:=22) (right:=22) block13172_22 block13194_22

private theorem block13128_88 : feeCheck 13128 88 = true := 
  check_join (G:=geometry) (hi:=13640) (picked:=picked) (price:=price)
    (start:=13128) (left:=44) (right:=44) block13128_44 block13172_44

private theorem block13216_22 : feeCheck 13216 22 = true := by decide +kernel

private theorem block13238_22 : feeCheck 13238 22 = true := by decide +kernel

private theorem block13216_44 : feeCheck 13216 44 = true := 
  check_join (G:=geometry) (hi:=13640) (picked:=picked) (price:=price)
    (start:=13216) (left:=22) (right:=22) block13216_22 block13238_22

private theorem block13260_22 : feeCheck 13260 22 = true := by decide +kernel

private theorem block13282_22 : feeCheck 13282 22 = true := by decide +kernel

private theorem block13260_44 : feeCheck 13260 44 = true := 
  check_join (G:=geometry) (hi:=13640) (picked:=picked) (price:=price)
    (start:=13260) (left:=22) (right:=22) block13260_22 block13282_22

private theorem block13216_88 : feeCheck 13216 88 = true := 
  check_join (G:=geometry) (hi:=13640) (picked:=picked) (price:=price)
    (start:=13216) (left:=44) (right:=44) block13216_44 block13260_44

private theorem block13128_176 : feeCheck 13128 176 = true := 
  check_join (G:=geometry) (hi:=13640) (picked:=picked) (price:=price)
    (start:=13128) (left:=88) (right:=88) block13128_88 block13216_88

private theorem block12952_352 : feeCheck 12952 352 = true := 
  check_join (G:=geometry) (hi:=13640) (picked:=picked) (price:=price)
    (start:=12952) (left:=176) (right:=176) block12952_176 block13128_176

private theorem block12600_704 : feeCheck 12600 704 = true := 
  check_join (G:=geometry) (hi:=13640) (picked:=picked) (price:=price)
    (start:=12600) (left:=352) (right:=352) block12600_352 block12952_352

private theorem block11897_1407 : feeCheck 11897 1407 = true := 
  check_join (G:=geometry) (hi:=13640) (picked:=picked) (price:=price)
    (start:=11897) (left:=703) (right:=704) block11897_703 block12600_704

private theorem block10490_2814 : feeCheck 10490 2814 = true := 
  check_join (G:=geometry) (hi:=13640) (picked:=picked) (price:=price)
    (start:=10490) (left:=1407) (right:=1407) block10490_1407 block11897_1407

private theorem block7676_5628 : feeCheck 7676 5628 = true := 
  check_join (G:=geometry) (hi:=13640) (picked:=picked) (price:=price)
    (start:=7676) (left:=2814) (right:=2814) block7676_2814 block10490_2814

private theorem block2048_11256 : feeCheck 2048 11256 = true := 
  check_join (G:=geometry) (hi:=13640) (picked:=picked) (price:=price)
    (start:=2048) (left:=5628) (right:=5628) block2048_5628 block7676_5628

theorem checked : feeCheck 2048 11256 = true := block2048_11256

end OppermannP2.HalfJoint.FifthRefined
