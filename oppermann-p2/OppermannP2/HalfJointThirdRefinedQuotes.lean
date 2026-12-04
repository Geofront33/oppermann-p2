import OppermannP2.HalfJointThirdRefinedPrices

namespace OppermannP2.HalfJoint.ThirdRefined

open RefinedFamily

set_option Elab.async false
set_option maxRecDepth 50000
set_option maxHeartbeats 0

private theorem block2048_21 : feeCheck 2048 21 = true := by decide +kernel

private theorem block2069_21 : feeCheck 2069 21 = true := by decide +kernel

private theorem block2048_42 : feeCheck 2048 42 = true := 
  check_join (G:=geometry) (hi:=13384) (picked:=picked) (price:=price)
    (start:=2048) (left:=21) (right:=21) block2048_21 block2069_21

private theorem block2090_21 : feeCheck 2090 21 = true := by decide +kernel

private theorem block2111_22 : feeCheck 2111 22 = true := by decide +kernel

private theorem block2090_43 : feeCheck 2090 43 = true := 
  check_join (G:=geometry) (hi:=13384) (picked:=picked) (price:=price)
    (start:=2090) (left:=21) (right:=22) block2090_21 block2111_22

private theorem block2048_85 : feeCheck 2048 85 = true := 
  check_join (G:=geometry) (hi:=13384) (picked:=picked) (price:=price)
    (start:=2048) (left:=42) (right:=43) block2048_42 block2090_43

private theorem block2133_21 : feeCheck 2133 21 = true := by decide +kernel

private theorem block2154_22 : feeCheck 2154 22 = true := by decide +kernel

private theorem block2133_43 : feeCheck 2133 43 = true := 
  check_join (G:=geometry) (hi:=13384) (picked:=picked) (price:=price)
    (start:=2133) (left:=21) (right:=22) block2133_21 block2154_22

private theorem block2176_21 : feeCheck 2176 21 = true := by decide +kernel

private theorem block2197_22 : feeCheck 2197 22 = true := by decide +kernel

private theorem block2176_43 : feeCheck 2176 43 = true := 
  check_join (G:=geometry) (hi:=13384) (picked:=picked) (price:=price)
    (start:=2176) (left:=21) (right:=22) block2176_21 block2197_22

private theorem block2133_86 : feeCheck 2133 86 = true := 
  check_join (G:=geometry) (hi:=13384) (picked:=picked) (price:=price)
    (start:=2133) (left:=43) (right:=43) block2133_43 block2176_43

private theorem block2048_171 : feeCheck 2048 171 = true := 
  check_join (G:=geometry) (hi:=13384) (picked:=picked) (price:=price)
    (start:=2048) (left:=85) (right:=86) block2048_85 block2133_86

private theorem block2219_21 : feeCheck 2219 21 = true := by decide +kernel

private theorem block2240_22 : feeCheck 2240 22 = true := by decide +kernel

private theorem block2219_43 : feeCheck 2219 43 = true := 
  check_join (G:=geometry) (hi:=13384) (picked:=picked) (price:=price)
    (start:=2219) (left:=21) (right:=22) block2219_21 block2240_22

private theorem block2262_21 : feeCheck 2262 21 = true := by decide +kernel

private theorem block2283_22 : feeCheck 2283 22 = true := by decide +kernel

private theorem block2262_43 : feeCheck 2262 43 = true := 
  check_join (G:=geometry) (hi:=13384) (picked:=picked) (price:=price)
    (start:=2262) (left:=21) (right:=22) block2262_21 block2283_22

private theorem block2219_86 : feeCheck 2219 86 = true := 
  check_join (G:=geometry) (hi:=13384) (picked:=picked) (price:=price)
    (start:=2219) (left:=43) (right:=43) block2219_43 block2262_43

private theorem block2305_21 : feeCheck 2305 21 = true := by decide +kernel

private theorem block2326_22 : feeCheck 2326 22 = true := by decide +kernel

private theorem block2305_43 : feeCheck 2305 43 = true := 
  check_join (G:=geometry) (hi:=13384) (picked:=picked) (price:=price)
    (start:=2305) (left:=21) (right:=22) block2305_21 block2326_22

private theorem block2348_21 : feeCheck 2348 21 = true := by decide +kernel

private theorem block2369_22 : feeCheck 2369 22 = true := by decide +kernel

private theorem block2348_43 : feeCheck 2348 43 = true := 
  check_join (G:=geometry) (hi:=13384) (picked:=picked) (price:=price)
    (start:=2348) (left:=21) (right:=22) block2348_21 block2369_22

private theorem block2305_86 : feeCheck 2305 86 = true := 
  check_join (G:=geometry) (hi:=13384) (picked:=picked) (price:=price)
    (start:=2305) (left:=43) (right:=43) block2305_43 block2348_43

private theorem block2219_172 : feeCheck 2219 172 = true := 
  check_join (G:=geometry) (hi:=13384) (picked:=picked) (price:=price)
    (start:=2219) (left:=86) (right:=86) block2219_86 block2305_86

private theorem block2048_343 : feeCheck 2048 343 = true := 
  check_join (G:=geometry) (hi:=13384) (picked:=picked) (price:=price)
    (start:=2048) (left:=171) (right:=172) block2048_171 block2219_172

private theorem block2391_21 : feeCheck 2391 21 = true := by decide +kernel

private theorem block2412_22 : feeCheck 2412 22 = true := by decide +kernel

private theorem block2391_43 : feeCheck 2391 43 = true := 
  check_join (G:=geometry) (hi:=13384) (picked:=picked) (price:=price)
    (start:=2391) (left:=21) (right:=22) block2391_21 block2412_22

private theorem block2434_21 : feeCheck 2434 21 = true := by decide +kernel

private theorem block2455_22 : feeCheck 2455 22 = true := by decide +kernel

private theorem block2434_43 : feeCheck 2434 43 = true := 
  check_join (G:=geometry) (hi:=13384) (picked:=picked) (price:=price)
    (start:=2434) (left:=21) (right:=22) block2434_21 block2455_22

private theorem block2391_86 : feeCheck 2391 86 = true := 
  check_join (G:=geometry) (hi:=13384) (picked:=picked) (price:=price)
    (start:=2391) (left:=43) (right:=43) block2391_43 block2434_43

private theorem block2477_21 : feeCheck 2477 21 = true := by decide +kernel

private theorem block2498_22 : feeCheck 2498 22 = true := by decide +kernel

private theorem block2477_43 : feeCheck 2477 43 = true := 
  check_join (G:=geometry) (hi:=13384) (picked:=picked) (price:=price)
    (start:=2477) (left:=21) (right:=22) block2477_21 block2498_22

private theorem block2520_21 : feeCheck 2520 21 = true := by decide +kernel

private theorem block2541_22 : feeCheck 2541 22 = true := by decide +kernel

private theorem block2520_43 : feeCheck 2520 43 = true := 
  check_join (G:=geometry) (hi:=13384) (picked:=picked) (price:=price)
    (start:=2520) (left:=21) (right:=22) block2520_21 block2541_22

private theorem block2477_86 : feeCheck 2477 86 = true := 
  check_join (G:=geometry) (hi:=13384) (picked:=picked) (price:=price)
    (start:=2477) (left:=43) (right:=43) block2477_43 block2520_43

private theorem block2391_172 : feeCheck 2391 172 = true := 
  check_join (G:=geometry) (hi:=13384) (picked:=picked) (price:=price)
    (start:=2391) (left:=86) (right:=86) block2391_86 block2477_86

private theorem block2563_21 : feeCheck 2563 21 = true := by decide +kernel

private theorem block2584_22 : feeCheck 2584 22 = true := by decide +kernel

private theorem block2563_43 : feeCheck 2563 43 = true := 
  check_join (G:=geometry) (hi:=13384) (picked:=picked) (price:=price)
    (start:=2563) (left:=21) (right:=22) block2563_21 block2584_22

private theorem block2606_21 : feeCheck 2606 21 = true := by decide +kernel

private theorem block2627_22 : feeCheck 2627 22 = true := by decide +kernel

private theorem block2606_43 : feeCheck 2606 43 = true := 
  check_join (G:=geometry) (hi:=13384) (picked:=picked) (price:=price)
    (start:=2606) (left:=21) (right:=22) block2606_21 block2627_22

private theorem block2563_86 : feeCheck 2563 86 = true := 
  check_join (G:=geometry) (hi:=13384) (picked:=picked) (price:=price)
    (start:=2563) (left:=43) (right:=43) block2563_43 block2606_43

private theorem block2649_21 : feeCheck 2649 21 = true := by decide +kernel

private theorem block2670_22 : feeCheck 2670 22 = true := by decide +kernel

private theorem block2649_43 : feeCheck 2649 43 = true := 
  check_join (G:=geometry) (hi:=13384) (picked:=picked) (price:=price)
    (start:=2649) (left:=21) (right:=22) block2649_21 block2670_22

private theorem block2692_21 : feeCheck 2692 21 = true := by decide +kernel

private theorem block2713_22 : feeCheck 2713 22 = true := by decide +kernel

private theorem block2692_43 : feeCheck 2692 43 = true := 
  check_join (G:=geometry) (hi:=13384) (picked:=picked) (price:=price)
    (start:=2692) (left:=21) (right:=22) block2692_21 block2713_22

private theorem block2649_86 : feeCheck 2649 86 = true := 
  check_join (G:=geometry) (hi:=13384) (picked:=picked) (price:=price)
    (start:=2649) (left:=43) (right:=43) block2649_43 block2692_43

private theorem block2563_172 : feeCheck 2563 172 = true := 
  check_join (G:=geometry) (hi:=13384) (picked:=picked) (price:=price)
    (start:=2563) (left:=86) (right:=86) block2563_86 block2649_86

private theorem block2391_344 : feeCheck 2391 344 = true := 
  check_join (G:=geometry) (hi:=13384) (picked:=picked) (price:=price)
    (start:=2391) (left:=172) (right:=172) block2391_172 block2563_172

private theorem block2048_687 : feeCheck 2048 687 = true := 
  check_join (G:=geometry) (hi:=13384) (picked:=picked) (price:=price)
    (start:=2048) (left:=343) (right:=344) block2048_343 block2391_344

private theorem block2735_21 : feeCheck 2735 21 = true := by decide +kernel

private theorem block2756_22 : feeCheck 2756 22 = true := by decide +kernel

private theorem block2735_43 : feeCheck 2735 43 = true := 
  check_join (G:=geometry) (hi:=13384) (picked:=picked) (price:=price)
    (start:=2735) (left:=21) (right:=22) block2735_21 block2756_22

private theorem block2778_21 : feeCheck 2778 21 = true := by decide +kernel

private theorem block2799_22 : feeCheck 2799 22 = true := by decide +kernel

private theorem block2778_43 : feeCheck 2778 43 = true := 
  check_join (G:=geometry) (hi:=13384) (picked:=picked) (price:=price)
    (start:=2778) (left:=21) (right:=22) block2778_21 block2799_22

private theorem block2735_86 : feeCheck 2735 86 = true := 
  check_join (G:=geometry) (hi:=13384) (picked:=picked) (price:=price)
    (start:=2735) (left:=43) (right:=43) block2735_43 block2778_43

private theorem block2821_21 : feeCheck 2821 21 = true := by decide +kernel

private theorem block2842_22 : feeCheck 2842 22 = true := by decide +kernel

private theorem block2821_43 : feeCheck 2821 43 = true := 
  check_join (G:=geometry) (hi:=13384) (picked:=picked) (price:=price)
    (start:=2821) (left:=21) (right:=22) block2821_21 block2842_22

private theorem block2864_21 : feeCheck 2864 21 = true := by decide +kernel

private theorem block2885_22 : feeCheck 2885 22 = true := by decide +kernel

private theorem block2864_43 : feeCheck 2864 43 = true := 
  check_join (G:=geometry) (hi:=13384) (picked:=picked) (price:=price)
    (start:=2864) (left:=21) (right:=22) block2864_21 block2885_22

private theorem block2821_86 : feeCheck 2821 86 = true := 
  check_join (G:=geometry) (hi:=13384) (picked:=picked) (price:=price)
    (start:=2821) (left:=43) (right:=43) block2821_43 block2864_43

private theorem block2735_172 : feeCheck 2735 172 = true := 
  check_join (G:=geometry) (hi:=13384) (picked:=picked) (price:=price)
    (start:=2735) (left:=86) (right:=86) block2735_86 block2821_86

private theorem block2907_21 : feeCheck 2907 21 = true := by decide +kernel

private theorem block2928_22 : feeCheck 2928 22 = true := by decide +kernel

private theorem block2907_43 : feeCheck 2907 43 = true := 
  check_join (G:=geometry) (hi:=13384) (picked:=picked) (price:=price)
    (start:=2907) (left:=21) (right:=22) block2907_21 block2928_22

private theorem block2950_21 : feeCheck 2950 21 = true := by decide +kernel

private theorem block2971_22 : feeCheck 2971 22 = true := by decide +kernel

private theorem block2950_43 : feeCheck 2950 43 = true := 
  check_join (G:=geometry) (hi:=13384) (picked:=picked) (price:=price)
    (start:=2950) (left:=21) (right:=22) block2950_21 block2971_22

private theorem block2907_86 : feeCheck 2907 86 = true := 
  check_join (G:=geometry) (hi:=13384) (picked:=picked) (price:=price)
    (start:=2907) (left:=43) (right:=43) block2907_43 block2950_43

private theorem block2993_21 : feeCheck 2993 21 = true := by decide +kernel

private theorem block3014_22 : feeCheck 3014 22 = true := by decide +kernel

private theorem block2993_43 : feeCheck 2993 43 = true := 
  check_join (G:=geometry) (hi:=13384) (picked:=picked) (price:=price)
    (start:=2993) (left:=21) (right:=22) block2993_21 block3014_22

private theorem block3036_21 : feeCheck 3036 21 = true := by decide +kernel

private theorem block3057_22 : feeCheck 3057 22 = true := by decide +kernel

private theorem block3036_43 : feeCheck 3036 43 = true := 
  check_join (G:=geometry) (hi:=13384) (picked:=picked) (price:=price)
    (start:=3036) (left:=21) (right:=22) block3036_21 block3057_22

private theorem block2993_86 : feeCheck 2993 86 = true := 
  check_join (G:=geometry) (hi:=13384) (picked:=picked) (price:=price)
    (start:=2993) (left:=43) (right:=43) block2993_43 block3036_43

private theorem block2907_172 : feeCheck 2907 172 = true := 
  check_join (G:=geometry) (hi:=13384) (picked:=picked) (price:=price)
    (start:=2907) (left:=86) (right:=86) block2907_86 block2993_86

private theorem block2735_344 : feeCheck 2735 344 = true := 
  check_join (G:=geometry) (hi:=13384) (picked:=picked) (price:=price)
    (start:=2735) (left:=172) (right:=172) block2735_172 block2907_172

private theorem block3079_21 : feeCheck 3079 21 = true := by decide +kernel

private theorem block3100_22 : feeCheck 3100 22 = true := by decide +kernel

private theorem block3079_43 : feeCheck 3079 43 = true := 
  check_join (G:=geometry) (hi:=13384) (picked:=picked) (price:=price)
    (start:=3079) (left:=21) (right:=22) block3079_21 block3100_22

private theorem block3122_21 : feeCheck 3122 21 = true := by decide +kernel

private theorem block3143_22 : feeCheck 3143 22 = true := by decide +kernel

private theorem block3122_43 : feeCheck 3122 43 = true := 
  check_join (G:=geometry) (hi:=13384) (picked:=picked) (price:=price)
    (start:=3122) (left:=21) (right:=22) block3122_21 block3143_22

private theorem block3079_86 : feeCheck 3079 86 = true := 
  check_join (G:=geometry) (hi:=13384) (picked:=picked) (price:=price)
    (start:=3079) (left:=43) (right:=43) block3079_43 block3122_43

private theorem block3165_21 : feeCheck 3165 21 = true := by decide +kernel

private theorem block3186_22 : feeCheck 3186 22 = true := by decide +kernel

private theorem block3165_43 : feeCheck 3165 43 = true := 
  check_join (G:=geometry) (hi:=13384) (picked:=picked) (price:=price)
    (start:=3165) (left:=21) (right:=22) block3165_21 block3186_22

private theorem block3208_21 : feeCheck 3208 21 = true := by decide +kernel

private theorem block3229_22 : feeCheck 3229 22 = true := by decide +kernel

private theorem block3208_43 : feeCheck 3208 43 = true := 
  check_join (G:=geometry) (hi:=13384) (picked:=picked) (price:=price)
    (start:=3208) (left:=21) (right:=22) block3208_21 block3229_22

private theorem block3165_86 : feeCheck 3165 86 = true := 
  check_join (G:=geometry) (hi:=13384) (picked:=picked) (price:=price)
    (start:=3165) (left:=43) (right:=43) block3165_43 block3208_43

private theorem block3079_172 : feeCheck 3079 172 = true := 
  check_join (G:=geometry) (hi:=13384) (picked:=picked) (price:=price)
    (start:=3079) (left:=86) (right:=86) block3079_86 block3165_86

private theorem block3251_21 : feeCheck 3251 21 = true := by decide +kernel

private theorem block3272_22 : feeCheck 3272 22 = true := by decide +kernel

private theorem block3251_43 : feeCheck 3251 43 = true := 
  check_join (G:=geometry) (hi:=13384) (picked:=picked) (price:=price)
    (start:=3251) (left:=21) (right:=22) block3251_21 block3272_22

private theorem block3294_21 : feeCheck 3294 21 = true := by decide +kernel

private theorem block3315_22 : feeCheck 3315 22 = true := by decide +kernel

private theorem block3294_43 : feeCheck 3294 43 = true := 
  check_join (G:=geometry) (hi:=13384) (picked:=picked) (price:=price)
    (start:=3294) (left:=21) (right:=22) block3294_21 block3315_22

private theorem block3251_86 : feeCheck 3251 86 = true := 
  check_join (G:=geometry) (hi:=13384) (picked:=picked) (price:=price)
    (start:=3251) (left:=43) (right:=43) block3251_43 block3294_43

private theorem block3337_21 : feeCheck 3337 21 = true := by decide +kernel

private theorem block3358_22 : feeCheck 3358 22 = true := by decide +kernel

private theorem block3337_43 : feeCheck 3337 43 = true := 
  check_join (G:=geometry) (hi:=13384) (picked:=picked) (price:=price)
    (start:=3337) (left:=21) (right:=22) block3337_21 block3358_22

private theorem block3380_21 : feeCheck 3380 21 = true := by decide +kernel

private theorem block3401_22 : feeCheck 3401 22 = true := by decide +kernel

private theorem block3380_43 : feeCheck 3380 43 = true := 
  check_join (G:=geometry) (hi:=13384) (picked:=picked) (price:=price)
    (start:=3380) (left:=21) (right:=22) block3380_21 block3401_22

private theorem block3337_86 : feeCheck 3337 86 = true := 
  check_join (G:=geometry) (hi:=13384) (picked:=picked) (price:=price)
    (start:=3337) (left:=43) (right:=43) block3337_43 block3380_43

private theorem block3251_172 : feeCheck 3251 172 = true := 
  check_join (G:=geometry) (hi:=13384) (picked:=picked) (price:=price)
    (start:=3251) (left:=86) (right:=86) block3251_86 block3337_86

private theorem block3079_344 : feeCheck 3079 344 = true := 
  check_join (G:=geometry) (hi:=13384) (picked:=picked) (price:=price)
    (start:=3079) (left:=172) (right:=172) block3079_172 block3251_172

private theorem block2735_688 : feeCheck 2735 688 = true := 
  check_join (G:=geometry) (hi:=13384) (picked:=picked) (price:=price)
    (start:=2735) (left:=344) (right:=344) block2735_344 block3079_344

private theorem block2048_1375 : feeCheck 2048 1375 = true := 
  check_join (G:=geometry) (hi:=13384) (picked:=picked) (price:=price)
    (start:=2048) (left:=687) (right:=688) block2048_687 block2735_688

private theorem block3423_21 : feeCheck 3423 21 = true := by decide +kernel

private theorem block3444_21 : feeCheck 3444 21 = true := by decide +kernel

private theorem block3423_42 : feeCheck 3423 42 = true := 
  check_join (G:=geometry) (hi:=13384) (picked:=picked) (price:=price)
    (start:=3423) (left:=21) (right:=21) block3423_21 block3444_21

private theorem block3465_21 : feeCheck 3465 21 = true := by decide +kernel

private theorem block3486_22 : feeCheck 3486 22 = true := by decide +kernel

private theorem block3465_43 : feeCheck 3465 43 = true := 
  check_join (G:=geometry) (hi:=13384) (picked:=picked) (price:=price)
    (start:=3465) (left:=21) (right:=22) block3465_21 block3486_22

private theorem block3423_85 : feeCheck 3423 85 = true := 
  check_join (G:=geometry) (hi:=13384) (picked:=picked) (price:=price)
    (start:=3423) (left:=42) (right:=43) block3423_42 block3465_43

private theorem block3508_21 : feeCheck 3508 21 = true := by decide +kernel

private theorem block3529_22 : feeCheck 3529 22 = true := by decide +kernel

private theorem block3508_43 : feeCheck 3508 43 = true := 
  check_join (G:=geometry) (hi:=13384) (picked:=picked) (price:=price)
    (start:=3508) (left:=21) (right:=22) block3508_21 block3529_22

private theorem block3551_21 : feeCheck 3551 21 = true := by decide +kernel

private theorem block3572_22 : feeCheck 3572 22 = true := by decide +kernel

private theorem block3551_43 : feeCheck 3551 43 = true := 
  check_join (G:=geometry) (hi:=13384) (picked:=picked) (price:=price)
    (start:=3551) (left:=21) (right:=22) block3551_21 block3572_22

private theorem block3508_86 : feeCheck 3508 86 = true := 
  check_join (G:=geometry) (hi:=13384) (picked:=picked) (price:=price)
    (start:=3508) (left:=43) (right:=43) block3508_43 block3551_43

private theorem block3423_171 : feeCheck 3423 171 = true := 
  check_join (G:=geometry) (hi:=13384) (picked:=picked) (price:=price)
    (start:=3423) (left:=85) (right:=86) block3423_85 block3508_86

private theorem block3594_21 : feeCheck 3594 21 = true := by decide +kernel

private theorem block3615_22 : feeCheck 3615 22 = true := by decide +kernel

private theorem block3594_43 : feeCheck 3594 43 = true := 
  check_join (G:=geometry) (hi:=13384) (picked:=picked) (price:=price)
    (start:=3594) (left:=21) (right:=22) block3594_21 block3615_22

private theorem block3637_21 : feeCheck 3637 21 = true := by decide +kernel

private theorem block3658_22 : feeCheck 3658 22 = true := by decide +kernel

private theorem block3637_43 : feeCheck 3637 43 = true := 
  check_join (G:=geometry) (hi:=13384) (picked:=picked) (price:=price)
    (start:=3637) (left:=21) (right:=22) block3637_21 block3658_22

private theorem block3594_86 : feeCheck 3594 86 = true := 
  check_join (G:=geometry) (hi:=13384) (picked:=picked) (price:=price)
    (start:=3594) (left:=43) (right:=43) block3594_43 block3637_43

private theorem block3680_21 : feeCheck 3680 21 = true := by decide +kernel

private theorem block3701_22 : feeCheck 3701 22 = true := by decide +kernel

private theorem block3680_43 : feeCheck 3680 43 = true := 
  check_join (G:=geometry) (hi:=13384) (picked:=picked) (price:=price)
    (start:=3680) (left:=21) (right:=22) block3680_21 block3701_22

private theorem block3723_21 : feeCheck 3723 21 = true := by decide +kernel

private theorem block3744_22 : feeCheck 3744 22 = true := by decide +kernel

private theorem block3723_43 : feeCheck 3723 43 = true := 
  check_join (G:=geometry) (hi:=13384) (picked:=picked) (price:=price)
    (start:=3723) (left:=21) (right:=22) block3723_21 block3744_22

private theorem block3680_86 : feeCheck 3680 86 = true := 
  check_join (G:=geometry) (hi:=13384) (picked:=picked) (price:=price)
    (start:=3680) (left:=43) (right:=43) block3680_43 block3723_43

private theorem block3594_172 : feeCheck 3594 172 = true := 
  check_join (G:=geometry) (hi:=13384) (picked:=picked) (price:=price)
    (start:=3594) (left:=86) (right:=86) block3594_86 block3680_86

private theorem block3423_343 : feeCheck 3423 343 = true := 
  check_join (G:=geometry) (hi:=13384) (picked:=picked) (price:=price)
    (start:=3423) (left:=171) (right:=172) block3423_171 block3594_172

private theorem block3766_21 : feeCheck 3766 21 = true := by decide +kernel

private theorem block3787_22 : feeCheck 3787 22 = true := by decide +kernel

private theorem block3766_43 : feeCheck 3766 43 = true := 
  check_join (G:=geometry) (hi:=13384) (picked:=picked) (price:=price)
    (start:=3766) (left:=21) (right:=22) block3766_21 block3787_22

private theorem block3809_21 : feeCheck 3809 21 = true := by decide +kernel

private theorem block3830_22 : feeCheck 3830 22 = true := by decide +kernel

private theorem block3809_43 : feeCheck 3809 43 = true := 
  check_join (G:=geometry) (hi:=13384) (picked:=picked) (price:=price)
    (start:=3809) (left:=21) (right:=22) block3809_21 block3830_22

private theorem block3766_86 : feeCheck 3766 86 = true := 
  check_join (G:=geometry) (hi:=13384) (picked:=picked) (price:=price)
    (start:=3766) (left:=43) (right:=43) block3766_43 block3809_43

private theorem block3852_21 : feeCheck 3852 21 = true := by decide +kernel

private theorem block3873_22 : feeCheck 3873 22 = true := by decide +kernel

private theorem block3852_43 : feeCheck 3852 43 = true := 
  check_join (G:=geometry) (hi:=13384) (picked:=picked) (price:=price)
    (start:=3852) (left:=21) (right:=22) block3852_21 block3873_22

private theorem block3895_21 : feeCheck 3895 21 = true := by decide +kernel

private theorem block3916_22 : feeCheck 3916 22 = true := by decide +kernel

private theorem block3895_43 : feeCheck 3895 43 = true := 
  check_join (G:=geometry) (hi:=13384) (picked:=picked) (price:=price)
    (start:=3895) (left:=21) (right:=22) block3895_21 block3916_22

private theorem block3852_86 : feeCheck 3852 86 = true := 
  check_join (G:=geometry) (hi:=13384) (picked:=picked) (price:=price)
    (start:=3852) (left:=43) (right:=43) block3852_43 block3895_43

private theorem block3766_172 : feeCheck 3766 172 = true := 
  check_join (G:=geometry) (hi:=13384) (picked:=picked) (price:=price)
    (start:=3766) (left:=86) (right:=86) block3766_86 block3852_86

private theorem block3938_21 : feeCheck 3938 21 = true := by decide +kernel

private theorem block3959_22 : feeCheck 3959 22 = true := by decide +kernel

private theorem block3938_43 : feeCheck 3938 43 = true := 
  check_join (G:=geometry) (hi:=13384) (picked:=picked) (price:=price)
    (start:=3938) (left:=21) (right:=22) block3938_21 block3959_22

private theorem block3981_21 : feeCheck 3981 21 = true := by decide +kernel

private theorem block4002_22 : feeCheck 4002 22 = true := by decide +kernel

private theorem block3981_43 : feeCheck 3981 43 = true := 
  check_join (G:=geometry) (hi:=13384) (picked:=picked) (price:=price)
    (start:=3981) (left:=21) (right:=22) block3981_21 block4002_22

private theorem block3938_86 : feeCheck 3938 86 = true := 
  check_join (G:=geometry) (hi:=13384) (picked:=picked) (price:=price)
    (start:=3938) (left:=43) (right:=43) block3938_43 block3981_43

private theorem block4024_21 : feeCheck 4024 21 = true := by decide +kernel

private theorem block4045_22 : feeCheck 4045 22 = true := by decide +kernel

private theorem block4024_43 : feeCheck 4024 43 = true := 
  check_join (G:=geometry) (hi:=13384) (picked:=picked) (price:=price)
    (start:=4024) (left:=21) (right:=22) block4024_21 block4045_22

private theorem block4067_21 : feeCheck 4067 21 = true := by decide +kernel

private theorem block4088_22 : feeCheck 4088 22 = true := by decide +kernel

private theorem block4067_43 : feeCheck 4067 43 = true := 
  check_join (G:=geometry) (hi:=13384) (picked:=picked) (price:=price)
    (start:=4067) (left:=21) (right:=22) block4067_21 block4088_22

private theorem block4024_86 : feeCheck 4024 86 = true := 
  check_join (G:=geometry) (hi:=13384) (picked:=picked) (price:=price)
    (start:=4024) (left:=43) (right:=43) block4024_43 block4067_43

private theorem block3938_172 : feeCheck 3938 172 = true := 
  check_join (G:=geometry) (hi:=13384) (picked:=picked) (price:=price)
    (start:=3938) (left:=86) (right:=86) block3938_86 block4024_86

private theorem block3766_344 : feeCheck 3766 344 = true := 
  check_join (G:=geometry) (hi:=13384) (picked:=picked) (price:=price)
    (start:=3766) (left:=172) (right:=172) block3766_172 block3938_172

private theorem block3423_687 : feeCheck 3423 687 = true := 
  check_join (G:=geometry) (hi:=13384) (picked:=picked) (price:=price)
    (start:=3423) (left:=343) (right:=344) block3423_343 block3766_344

private theorem block4110_21 : feeCheck 4110 21 = true := by decide +kernel

private theorem block4131_22 : feeCheck 4131 22 = true := by decide +kernel

private theorem block4110_43 : feeCheck 4110 43 = true := 
  check_join (G:=geometry) (hi:=13384) (picked:=picked) (price:=price)
    (start:=4110) (left:=21) (right:=22) block4110_21 block4131_22

private theorem block4153_21 : feeCheck 4153 21 = true := by decide +kernel

private theorem block4174_22 : feeCheck 4174 22 = true := by decide +kernel

private theorem block4153_43 : feeCheck 4153 43 = true := 
  check_join (G:=geometry) (hi:=13384) (picked:=picked) (price:=price)
    (start:=4153) (left:=21) (right:=22) block4153_21 block4174_22

private theorem block4110_86 : feeCheck 4110 86 = true := 
  check_join (G:=geometry) (hi:=13384) (picked:=picked) (price:=price)
    (start:=4110) (left:=43) (right:=43) block4110_43 block4153_43

private theorem block4196_21 : feeCheck 4196 21 = true := by decide +kernel

private theorem block4217_22 : feeCheck 4217 22 = true := by decide +kernel

private theorem block4196_43 : feeCheck 4196 43 = true := 
  check_join (G:=geometry) (hi:=13384) (picked:=picked) (price:=price)
    (start:=4196) (left:=21) (right:=22) block4196_21 block4217_22

private theorem block4239_21 : feeCheck 4239 21 = true := by decide +kernel

private theorem block4260_22 : feeCheck 4260 22 = true := by decide +kernel

private theorem block4239_43 : feeCheck 4239 43 = true := 
  check_join (G:=geometry) (hi:=13384) (picked:=picked) (price:=price)
    (start:=4239) (left:=21) (right:=22) block4239_21 block4260_22

private theorem block4196_86 : feeCheck 4196 86 = true := 
  check_join (G:=geometry) (hi:=13384) (picked:=picked) (price:=price)
    (start:=4196) (left:=43) (right:=43) block4196_43 block4239_43

private theorem block4110_172 : feeCheck 4110 172 = true := 
  check_join (G:=geometry) (hi:=13384) (picked:=picked) (price:=price)
    (start:=4110) (left:=86) (right:=86) block4110_86 block4196_86

private theorem block4282_21 : feeCheck 4282 21 = true := by decide +kernel

private theorem block4303_22 : feeCheck 4303 22 = true := by decide +kernel

private theorem block4282_43 : feeCheck 4282 43 = true := 
  check_join (G:=geometry) (hi:=13384) (picked:=picked) (price:=price)
    (start:=4282) (left:=21) (right:=22) block4282_21 block4303_22

private theorem block4325_21 : feeCheck 4325 21 = true := by decide +kernel

private theorem block4346_22 : feeCheck 4346 22 = true := by decide +kernel

private theorem block4325_43 : feeCheck 4325 43 = true := 
  check_join (G:=geometry) (hi:=13384) (picked:=picked) (price:=price)
    (start:=4325) (left:=21) (right:=22) block4325_21 block4346_22

private theorem block4282_86 : feeCheck 4282 86 = true := 
  check_join (G:=geometry) (hi:=13384) (picked:=picked) (price:=price)
    (start:=4282) (left:=43) (right:=43) block4282_43 block4325_43

private theorem block4368_21 : feeCheck 4368 21 = true := by decide +kernel

private theorem block4389_22 : feeCheck 4389 22 = true := by decide +kernel

private theorem block4368_43 : feeCheck 4368 43 = true := 
  check_join (G:=geometry) (hi:=13384) (picked:=picked) (price:=price)
    (start:=4368) (left:=21) (right:=22) block4368_21 block4389_22

private theorem block4411_21 : feeCheck 4411 21 = true := by decide +kernel

private theorem block4432_22 : feeCheck 4432 22 = true := by decide +kernel

private theorem block4411_43 : feeCheck 4411 43 = true := 
  check_join (G:=geometry) (hi:=13384) (picked:=picked) (price:=price)
    (start:=4411) (left:=21) (right:=22) block4411_21 block4432_22

private theorem block4368_86 : feeCheck 4368 86 = true := 
  check_join (G:=geometry) (hi:=13384) (picked:=picked) (price:=price)
    (start:=4368) (left:=43) (right:=43) block4368_43 block4411_43

private theorem block4282_172 : feeCheck 4282 172 = true := 
  check_join (G:=geometry) (hi:=13384) (picked:=picked) (price:=price)
    (start:=4282) (left:=86) (right:=86) block4282_86 block4368_86

private theorem block4110_344 : feeCheck 4110 344 = true := 
  check_join (G:=geometry) (hi:=13384) (picked:=picked) (price:=price)
    (start:=4110) (left:=172) (right:=172) block4110_172 block4282_172

private theorem block4454_21 : feeCheck 4454 21 = true := by decide +kernel

private theorem block4475_22 : feeCheck 4475 22 = true := by decide +kernel

private theorem block4454_43 : feeCheck 4454 43 = true := 
  check_join (G:=geometry) (hi:=13384) (picked:=picked) (price:=price)
    (start:=4454) (left:=21) (right:=22) block4454_21 block4475_22

private theorem block4497_21 : feeCheck 4497 21 = true := by decide +kernel

private theorem block4518_22 : feeCheck 4518 22 = true := by decide +kernel

private theorem block4497_43 : feeCheck 4497 43 = true := 
  check_join (G:=geometry) (hi:=13384) (picked:=picked) (price:=price)
    (start:=4497) (left:=21) (right:=22) block4497_21 block4518_22

private theorem block4454_86 : feeCheck 4454 86 = true := 
  check_join (G:=geometry) (hi:=13384) (picked:=picked) (price:=price)
    (start:=4454) (left:=43) (right:=43) block4454_43 block4497_43

private theorem block4540_21 : feeCheck 4540 21 = true := by decide +kernel

private theorem block4561_22 : feeCheck 4561 22 = true := by decide +kernel

private theorem block4540_43 : feeCheck 4540 43 = true := 
  check_join (G:=geometry) (hi:=13384) (picked:=picked) (price:=price)
    (start:=4540) (left:=21) (right:=22) block4540_21 block4561_22

private theorem block4583_21 : feeCheck 4583 21 = true := by decide +kernel

private theorem block4604_22 : feeCheck 4604 22 = true := by decide +kernel

private theorem block4583_43 : feeCheck 4583 43 = true := 
  check_join (G:=geometry) (hi:=13384) (picked:=picked) (price:=price)
    (start:=4583) (left:=21) (right:=22) block4583_21 block4604_22

private theorem block4540_86 : feeCheck 4540 86 = true := 
  check_join (G:=geometry) (hi:=13384) (picked:=picked) (price:=price)
    (start:=4540) (left:=43) (right:=43) block4540_43 block4583_43

private theorem block4454_172 : feeCheck 4454 172 = true := 
  check_join (G:=geometry) (hi:=13384) (picked:=picked) (price:=price)
    (start:=4454) (left:=86) (right:=86) block4454_86 block4540_86

private theorem block4626_21 : feeCheck 4626 21 = true := by decide +kernel

private theorem block4647_22 : feeCheck 4647 22 = true := by decide +kernel

private theorem block4626_43 : feeCheck 4626 43 = true := 
  check_join (G:=geometry) (hi:=13384) (picked:=picked) (price:=price)
    (start:=4626) (left:=21) (right:=22) block4626_21 block4647_22

private theorem block4669_21 : feeCheck 4669 21 = true := by decide +kernel

private theorem block4690_22 : feeCheck 4690 22 = true := by decide +kernel

private theorem block4669_43 : feeCheck 4669 43 = true := 
  check_join (G:=geometry) (hi:=13384) (picked:=picked) (price:=price)
    (start:=4669) (left:=21) (right:=22) block4669_21 block4690_22

private theorem block4626_86 : feeCheck 4626 86 = true := 
  check_join (G:=geometry) (hi:=13384) (picked:=picked) (price:=price)
    (start:=4626) (left:=43) (right:=43) block4626_43 block4669_43

private theorem block4712_21 : feeCheck 4712 21 = true := by decide +kernel

private theorem block4733_22 : feeCheck 4733 22 = true := by decide +kernel

private theorem block4712_43 : feeCheck 4712 43 = true := 
  check_join (G:=geometry) (hi:=13384) (picked:=picked) (price:=price)
    (start:=4712) (left:=21) (right:=22) block4712_21 block4733_22

private theorem block4755_21 : feeCheck 4755 21 = true := by decide +kernel

private theorem block4776_22 : feeCheck 4776 22 = true := by decide +kernel

private theorem block4755_43 : feeCheck 4755 43 = true := 
  check_join (G:=geometry) (hi:=13384) (picked:=picked) (price:=price)
    (start:=4755) (left:=21) (right:=22) block4755_21 block4776_22

private theorem block4712_86 : feeCheck 4712 86 = true := 
  check_join (G:=geometry) (hi:=13384) (picked:=picked) (price:=price)
    (start:=4712) (left:=43) (right:=43) block4712_43 block4755_43

private theorem block4626_172 : feeCheck 4626 172 = true := 
  check_join (G:=geometry) (hi:=13384) (picked:=picked) (price:=price)
    (start:=4626) (left:=86) (right:=86) block4626_86 block4712_86

private theorem block4454_344 : feeCheck 4454 344 = true := 
  check_join (G:=geometry) (hi:=13384) (picked:=picked) (price:=price)
    (start:=4454) (left:=172) (right:=172) block4454_172 block4626_172

private theorem block4110_688 : feeCheck 4110 688 = true := 
  check_join (G:=geometry) (hi:=13384) (picked:=picked) (price:=price)
    (start:=4110) (left:=344) (right:=344) block4110_344 block4454_344

private theorem block3423_1375 : feeCheck 3423 1375 = true := 
  check_join (G:=geometry) (hi:=13384) (picked:=picked) (price:=price)
    (start:=3423) (left:=687) (right:=688) block3423_687 block4110_688

private theorem block2048_2750 : feeCheck 2048 2750 = true := 
  check_join (G:=geometry) (hi:=13384) (picked:=picked) (price:=price)
    (start:=2048) (left:=1375) (right:=1375) block2048_1375 block3423_1375

private theorem block4798_21 : feeCheck 4798 21 = true := by decide +kernel

private theorem block4819_21 : feeCheck 4819 21 = true := by decide +kernel

private theorem block4798_42 : feeCheck 4798 42 = true := 
  check_join (G:=geometry) (hi:=13384) (picked:=picked) (price:=price)
    (start:=4798) (left:=21) (right:=21) block4798_21 block4819_21

private theorem block4840_21 : feeCheck 4840 21 = true := by decide +kernel

private theorem block4861_22 : feeCheck 4861 22 = true := by decide +kernel

private theorem block4840_43 : feeCheck 4840 43 = true := 
  check_join (G:=geometry) (hi:=13384) (picked:=picked) (price:=price)
    (start:=4840) (left:=21) (right:=22) block4840_21 block4861_22

private theorem block4798_85 : feeCheck 4798 85 = true := 
  check_join (G:=geometry) (hi:=13384) (picked:=picked) (price:=price)
    (start:=4798) (left:=42) (right:=43) block4798_42 block4840_43

private theorem block4883_21 : feeCheck 4883 21 = true := by decide +kernel

private theorem block4904_22 : feeCheck 4904 22 = true := by decide +kernel

private theorem block4883_43 : feeCheck 4883 43 = true := 
  check_join (G:=geometry) (hi:=13384) (picked:=picked) (price:=price)
    (start:=4883) (left:=21) (right:=22) block4883_21 block4904_22

private theorem block4926_21 : feeCheck 4926 21 = true := by decide +kernel

private theorem block4947_22 : feeCheck 4947 22 = true := by decide +kernel

private theorem block4926_43 : feeCheck 4926 43 = true := 
  check_join (G:=geometry) (hi:=13384) (picked:=picked) (price:=price)
    (start:=4926) (left:=21) (right:=22) block4926_21 block4947_22

private theorem block4883_86 : feeCheck 4883 86 = true := 
  check_join (G:=geometry) (hi:=13384) (picked:=picked) (price:=price)
    (start:=4883) (left:=43) (right:=43) block4883_43 block4926_43

private theorem block4798_171 : feeCheck 4798 171 = true := 
  check_join (G:=geometry) (hi:=13384) (picked:=picked) (price:=price)
    (start:=4798) (left:=85) (right:=86) block4798_85 block4883_86

private theorem block4969_21 : feeCheck 4969 21 = true := by decide +kernel

private theorem block4990_22 : feeCheck 4990 22 = true := by decide +kernel

private theorem block4969_43 : feeCheck 4969 43 = true := 
  check_join (G:=geometry) (hi:=13384) (picked:=picked) (price:=price)
    (start:=4969) (left:=21) (right:=22) block4969_21 block4990_22

private theorem block5012_21 : feeCheck 5012 21 = true := by decide +kernel

private theorem block5033_22 : feeCheck 5033 22 = true := by decide +kernel

private theorem block5012_43 : feeCheck 5012 43 = true := 
  check_join (G:=geometry) (hi:=13384) (picked:=picked) (price:=price)
    (start:=5012) (left:=21) (right:=22) block5012_21 block5033_22

private theorem block4969_86 : feeCheck 4969 86 = true := 
  check_join (G:=geometry) (hi:=13384) (picked:=picked) (price:=price)
    (start:=4969) (left:=43) (right:=43) block4969_43 block5012_43

private theorem block5055_21 : feeCheck 5055 21 = true := by decide +kernel

private theorem block5076_22 : feeCheck 5076 22 = true := by decide +kernel

private theorem block5055_43 : feeCheck 5055 43 = true := 
  check_join (G:=geometry) (hi:=13384) (picked:=picked) (price:=price)
    (start:=5055) (left:=21) (right:=22) block5055_21 block5076_22

private theorem block5098_21 : feeCheck 5098 21 = true := by decide +kernel

private theorem block5119_22 : feeCheck 5119 22 = true := by decide +kernel

private theorem block5098_43 : feeCheck 5098 43 = true := 
  check_join (G:=geometry) (hi:=13384) (picked:=picked) (price:=price)
    (start:=5098) (left:=21) (right:=22) block5098_21 block5119_22

private theorem block5055_86 : feeCheck 5055 86 = true := 
  check_join (G:=geometry) (hi:=13384) (picked:=picked) (price:=price)
    (start:=5055) (left:=43) (right:=43) block5055_43 block5098_43

private theorem block4969_172 : feeCheck 4969 172 = true := 
  check_join (G:=geometry) (hi:=13384) (picked:=picked) (price:=price)
    (start:=4969) (left:=86) (right:=86) block4969_86 block5055_86

private theorem block4798_343 : feeCheck 4798 343 = true := 
  check_join (G:=geometry) (hi:=13384) (picked:=picked) (price:=price)
    (start:=4798) (left:=171) (right:=172) block4798_171 block4969_172

private theorem block5141_21 : feeCheck 5141 21 = true := by decide +kernel

private theorem block5162_22 : feeCheck 5162 22 = true := by decide +kernel

private theorem block5141_43 : feeCheck 5141 43 = true := 
  check_join (G:=geometry) (hi:=13384) (picked:=picked) (price:=price)
    (start:=5141) (left:=21) (right:=22) block5141_21 block5162_22

private theorem block5184_21 : feeCheck 5184 21 = true := by decide +kernel

private theorem block5205_22 : feeCheck 5205 22 = true := by decide +kernel

private theorem block5184_43 : feeCheck 5184 43 = true := 
  check_join (G:=geometry) (hi:=13384) (picked:=picked) (price:=price)
    (start:=5184) (left:=21) (right:=22) block5184_21 block5205_22

private theorem block5141_86 : feeCheck 5141 86 = true := 
  check_join (G:=geometry) (hi:=13384) (picked:=picked) (price:=price)
    (start:=5141) (left:=43) (right:=43) block5141_43 block5184_43

private theorem block5227_21 : feeCheck 5227 21 = true := by decide +kernel

private theorem block5248_22 : feeCheck 5248 22 = true := by decide +kernel

private theorem block5227_43 : feeCheck 5227 43 = true := 
  check_join (G:=geometry) (hi:=13384) (picked:=picked) (price:=price)
    (start:=5227) (left:=21) (right:=22) block5227_21 block5248_22

private theorem block5270_21 : feeCheck 5270 21 = true := by decide +kernel

private theorem block5291_22 : feeCheck 5291 22 = true := by decide +kernel

private theorem block5270_43 : feeCheck 5270 43 = true := 
  check_join (G:=geometry) (hi:=13384) (picked:=picked) (price:=price)
    (start:=5270) (left:=21) (right:=22) block5270_21 block5291_22

private theorem block5227_86 : feeCheck 5227 86 = true := 
  check_join (G:=geometry) (hi:=13384) (picked:=picked) (price:=price)
    (start:=5227) (left:=43) (right:=43) block5227_43 block5270_43

private theorem block5141_172 : feeCheck 5141 172 = true := 
  check_join (G:=geometry) (hi:=13384) (picked:=picked) (price:=price)
    (start:=5141) (left:=86) (right:=86) block5141_86 block5227_86

private theorem block5313_21 : feeCheck 5313 21 = true := by decide +kernel

private theorem block5334_22 : feeCheck 5334 22 = true := by decide +kernel

private theorem block5313_43 : feeCheck 5313 43 = true := 
  check_join (G:=geometry) (hi:=13384) (picked:=picked) (price:=price)
    (start:=5313) (left:=21) (right:=22) block5313_21 block5334_22

private theorem block5356_21 : feeCheck 5356 21 = true := by decide +kernel

private theorem block5377_22 : feeCheck 5377 22 = true := by decide +kernel

private theorem block5356_43 : feeCheck 5356 43 = true := 
  check_join (G:=geometry) (hi:=13384) (picked:=picked) (price:=price)
    (start:=5356) (left:=21) (right:=22) block5356_21 block5377_22

private theorem block5313_86 : feeCheck 5313 86 = true := 
  check_join (G:=geometry) (hi:=13384) (picked:=picked) (price:=price)
    (start:=5313) (left:=43) (right:=43) block5313_43 block5356_43

private theorem block5399_21 : feeCheck 5399 21 = true := by decide +kernel

private theorem block5420_22 : feeCheck 5420 22 = true := by decide +kernel

private theorem block5399_43 : feeCheck 5399 43 = true := 
  check_join (G:=geometry) (hi:=13384) (picked:=picked) (price:=price)
    (start:=5399) (left:=21) (right:=22) block5399_21 block5420_22

private theorem block5442_21 : feeCheck 5442 21 = true := by decide +kernel

private theorem block5463_22 : feeCheck 5463 22 = true := by decide +kernel

private theorem block5442_43 : feeCheck 5442 43 = true := 
  check_join (G:=geometry) (hi:=13384) (picked:=picked) (price:=price)
    (start:=5442) (left:=21) (right:=22) block5442_21 block5463_22

private theorem block5399_86 : feeCheck 5399 86 = true := 
  check_join (G:=geometry) (hi:=13384) (picked:=picked) (price:=price)
    (start:=5399) (left:=43) (right:=43) block5399_43 block5442_43

private theorem block5313_172 : feeCheck 5313 172 = true := 
  check_join (G:=geometry) (hi:=13384) (picked:=picked) (price:=price)
    (start:=5313) (left:=86) (right:=86) block5313_86 block5399_86

private theorem block5141_344 : feeCheck 5141 344 = true := 
  check_join (G:=geometry) (hi:=13384) (picked:=picked) (price:=price)
    (start:=5141) (left:=172) (right:=172) block5141_172 block5313_172

private theorem block4798_687 : feeCheck 4798 687 = true := 
  check_join (G:=geometry) (hi:=13384) (picked:=picked) (price:=price)
    (start:=4798) (left:=343) (right:=344) block4798_343 block5141_344

private theorem block5485_21 : feeCheck 5485 21 = true := by decide +kernel

private theorem block5506_22 : feeCheck 5506 22 = true := by decide +kernel

private theorem block5485_43 : feeCheck 5485 43 = true := 
  check_join (G:=geometry) (hi:=13384) (picked:=picked) (price:=price)
    (start:=5485) (left:=21) (right:=22) block5485_21 block5506_22

private theorem block5528_21 : feeCheck 5528 21 = true := by decide +kernel

private theorem block5549_22 : feeCheck 5549 22 = true := by decide +kernel

private theorem block5528_43 : feeCheck 5528 43 = true := 
  check_join (G:=geometry) (hi:=13384) (picked:=picked) (price:=price)
    (start:=5528) (left:=21) (right:=22) block5528_21 block5549_22

private theorem block5485_86 : feeCheck 5485 86 = true := 
  check_join (G:=geometry) (hi:=13384) (picked:=picked) (price:=price)
    (start:=5485) (left:=43) (right:=43) block5485_43 block5528_43

private theorem block5571_21 : feeCheck 5571 21 = true := by decide +kernel

private theorem block5592_22 : feeCheck 5592 22 = true := by decide +kernel

private theorem block5571_43 : feeCheck 5571 43 = true := 
  check_join (G:=geometry) (hi:=13384) (picked:=picked) (price:=price)
    (start:=5571) (left:=21) (right:=22) block5571_21 block5592_22

private theorem block5614_21 : feeCheck 5614 21 = true := by decide +kernel

private theorem block5635_22 : feeCheck 5635 22 = true := by decide +kernel

private theorem block5614_43 : feeCheck 5614 43 = true := 
  check_join (G:=geometry) (hi:=13384) (picked:=picked) (price:=price)
    (start:=5614) (left:=21) (right:=22) block5614_21 block5635_22

private theorem block5571_86 : feeCheck 5571 86 = true := 
  check_join (G:=geometry) (hi:=13384) (picked:=picked) (price:=price)
    (start:=5571) (left:=43) (right:=43) block5571_43 block5614_43

private theorem block5485_172 : feeCheck 5485 172 = true := 
  check_join (G:=geometry) (hi:=13384) (picked:=picked) (price:=price)
    (start:=5485) (left:=86) (right:=86) block5485_86 block5571_86

private theorem block5657_21 : feeCheck 5657 21 = true := by decide +kernel

private theorem block5678_22 : feeCheck 5678 22 = true := by decide +kernel

private theorem block5657_43 : feeCheck 5657 43 = true := 
  check_join (G:=geometry) (hi:=13384) (picked:=picked) (price:=price)
    (start:=5657) (left:=21) (right:=22) block5657_21 block5678_22

private theorem block5700_21 : feeCheck 5700 21 = true := by decide +kernel

private theorem block5721_22 : feeCheck 5721 22 = true := by decide +kernel

private theorem block5700_43 : feeCheck 5700 43 = true := 
  check_join (G:=geometry) (hi:=13384) (picked:=picked) (price:=price)
    (start:=5700) (left:=21) (right:=22) block5700_21 block5721_22

private theorem block5657_86 : feeCheck 5657 86 = true := 
  check_join (G:=geometry) (hi:=13384) (picked:=picked) (price:=price)
    (start:=5657) (left:=43) (right:=43) block5657_43 block5700_43

private theorem block5743_21 : feeCheck 5743 21 = true := by decide +kernel

private theorem block5764_22 : feeCheck 5764 22 = true := by decide +kernel

private theorem block5743_43 : feeCheck 5743 43 = true := 
  check_join (G:=geometry) (hi:=13384) (picked:=picked) (price:=price)
    (start:=5743) (left:=21) (right:=22) block5743_21 block5764_22

private theorem block5786_21 : feeCheck 5786 21 = true := by decide +kernel

private theorem block5807_22 : feeCheck 5807 22 = true := by decide +kernel

private theorem block5786_43 : feeCheck 5786 43 = true := 
  check_join (G:=geometry) (hi:=13384) (picked:=picked) (price:=price)
    (start:=5786) (left:=21) (right:=22) block5786_21 block5807_22

private theorem block5743_86 : feeCheck 5743 86 = true := 
  check_join (G:=geometry) (hi:=13384) (picked:=picked) (price:=price)
    (start:=5743) (left:=43) (right:=43) block5743_43 block5786_43

private theorem block5657_172 : feeCheck 5657 172 = true := 
  check_join (G:=geometry) (hi:=13384) (picked:=picked) (price:=price)
    (start:=5657) (left:=86) (right:=86) block5657_86 block5743_86

private theorem block5485_344 : feeCheck 5485 344 = true := 
  check_join (G:=geometry) (hi:=13384) (picked:=picked) (price:=price)
    (start:=5485) (left:=172) (right:=172) block5485_172 block5657_172

private theorem block5829_21 : feeCheck 5829 21 = true := by decide +kernel

private theorem block5850_22 : feeCheck 5850 22 = true := by decide +kernel

private theorem block5829_43 : feeCheck 5829 43 = true := 
  check_join (G:=geometry) (hi:=13384) (picked:=picked) (price:=price)
    (start:=5829) (left:=21) (right:=22) block5829_21 block5850_22

private theorem block5872_21 : feeCheck 5872 21 = true := by decide +kernel

private theorem block5893_22 : feeCheck 5893 22 = true := by decide +kernel

private theorem block5872_43 : feeCheck 5872 43 = true := 
  check_join (G:=geometry) (hi:=13384) (picked:=picked) (price:=price)
    (start:=5872) (left:=21) (right:=22) block5872_21 block5893_22

private theorem block5829_86 : feeCheck 5829 86 = true := 
  check_join (G:=geometry) (hi:=13384) (picked:=picked) (price:=price)
    (start:=5829) (left:=43) (right:=43) block5829_43 block5872_43

private theorem block5915_21 : feeCheck 5915 21 = true := by decide +kernel

private theorem block5936_22 : feeCheck 5936 22 = true := by decide +kernel

private theorem block5915_43 : feeCheck 5915 43 = true := 
  check_join (G:=geometry) (hi:=13384) (picked:=picked) (price:=price)
    (start:=5915) (left:=21) (right:=22) block5915_21 block5936_22

private theorem block5958_21 : feeCheck 5958 21 = true := by decide +kernel

private theorem block5979_22 : feeCheck 5979 22 = true := by decide +kernel

private theorem block5958_43 : feeCheck 5958 43 = true := 
  check_join (G:=geometry) (hi:=13384) (picked:=picked) (price:=price)
    (start:=5958) (left:=21) (right:=22) block5958_21 block5979_22

private theorem block5915_86 : feeCheck 5915 86 = true := 
  check_join (G:=geometry) (hi:=13384) (picked:=picked) (price:=price)
    (start:=5915) (left:=43) (right:=43) block5915_43 block5958_43

private theorem block5829_172 : feeCheck 5829 172 = true := 
  check_join (G:=geometry) (hi:=13384) (picked:=picked) (price:=price)
    (start:=5829) (left:=86) (right:=86) block5829_86 block5915_86

private theorem block6001_21 : feeCheck 6001 21 = true := by decide +kernel

private theorem block6022_22 : feeCheck 6022 22 = true := by decide +kernel

private theorem block6001_43 : feeCheck 6001 43 = true := 
  check_join (G:=geometry) (hi:=13384) (picked:=picked) (price:=price)
    (start:=6001) (left:=21) (right:=22) block6001_21 block6022_22

private theorem block6044_21 : feeCheck 6044 21 = true := by decide +kernel

private theorem block6065_22 : feeCheck 6065 22 = true := by decide +kernel

private theorem block6044_43 : feeCheck 6044 43 = true := 
  check_join (G:=geometry) (hi:=13384) (picked:=picked) (price:=price)
    (start:=6044) (left:=21) (right:=22) block6044_21 block6065_22

private theorem block6001_86 : feeCheck 6001 86 = true := 
  check_join (G:=geometry) (hi:=13384) (picked:=picked) (price:=price)
    (start:=6001) (left:=43) (right:=43) block6001_43 block6044_43

private theorem block6087_21 : feeCheck 6087 21 = true := by decide +kernel

private theorem block6108_22 : feeCheck 6108 22 = true := by decide +kernel

private theorem block6087_43 : feeCheck 6087 43 = true := 
  check_join (G:=geometry) (hi:=13384) (picked:=picked) (price:=price)
    (start:=6087) (left:=21) (right:=22) block6087_21 block6108_22

private theorem block6130_21 : feeCheck 6130 21 = true := by decide +kernel

private theorem block6151_22 : feeCheck 6151 22 = true := by decide +kernel

private theorem block6130_43 : feeCheck 6130 43 = true := 
  check_join (G:=geometry) (hi:=13384) (picked:=picked) (price:=price)
    (start:=6130) (left:=21) (right:=22) block6130_21 block6151_22

private theorem block6087_86 : feeCheck 6087 86 = true := 
  check_join (G:=geometry) (hi:=13384) (picked:=picked) (price:=price)
    (start:=6087) (left:=43) (right:=43) block6087_43 block6130_43

private theorem block6001_172 : feeCheck 6001 172 = true := 
  check_join (G:=geometry) (hi:=13384) (picked:=picked) (price:=price)
    (start:=6001) (left:=86) (right:=86) block6001_86 block6087_86

private theorem block5829_344 : feeCheck 5829 344 = true := 
  check_join (G:=geometry) (hi:=13384) (picked:=picked) (price:=price)
    (start:=5829) (left:=172) (right:=172) block5829_172 block6001_172

private theorem block5485_688 : feeCheck 5485 688 = true := 
  check_join (G:=geometry) (hi:=13384) (picked:=picked) (price:=price)
    (start:=5485) (left:=344) (right:=344) block5485_344 block5829_344

private theorem block4798_1375 : feeCheck 4798 1375 = true := 
  check_join (G:=geometry) (hi:=13384) (picked:=picked) (price:=price)
    (start:=4798) (left:=687) (right:=688) block4798_687 block5485_688

private theorem block6173_21 : feeCheck 6173 21 = true := by decide +kernel

private theorem block6194_21 : feeCheck 6194 21 = true := by decide +kernel

private theorem block6173_42 : feeCheck 6173 42 = true := 
  check_join (G:=geometry) (hi:=13384) (picked:=picked) (price:=price)
    (start:=6173) (left:=21) (right:=21) block6173_21 block6194_21

private theorem block6215_21 : feeCheck 6215 21 = true := by decide +kernel

private theorem block6236_22 : feeCheck 6236 22 = true := by decide +kernel

private theorem block6215_43 : feeCheck 6215 43 = true := 
  check_join (G:=geometry) (hi:=13384) (picked:=picked) (price:=price)
    (start:=6215) (left:=21) (right:=22) block6215_21 block6236_22

private theorem block6173_85 : feeCheck 6173 85 = true := 
  check_join (G:=geometry) (hi:=13384) (picked:=picked) (price:=price)
    (start:=6173) (left:=42) (right:=43) block6173_42 block6215_43

private theorem block6258_21 : feeCheck 6258 21 = true := by decide +kernel

private theorem block6279_22 : feeCheck 6279 22 = true := by decide +kernel

private theorem block6258_43 : feeCheck 6258 43 = true := 
  check_join (G:=geometry) (hi:=13384) (picked:=picked) (price:=price)
    (start:=6258) (left:=21) (right:=22) block6258_21 block6279_22

private theorem block6301_21 : feeCheck 6301 21 = true := by decide +kernel

private theorem block6322_22 : feeCheck 6322 22 = true := by decide +kernel

private theorem block6301_43 : feeCheck 6301 43 = true := 
  check_join (G:=geometry) (hi:=13384) (picked:=picked) (price:=price)
    (start:=6301) (left:=21) (right:=22) block6301_21 block6322_22

private theorem block6258_86 : feeCheck 6258 86 = true := 
  check_join (G:=geometry) (hi:=13384) (picked:=picked) (price:=price)
    (start:=6258) (left:=43) (right:=43) block6258_43 block6301_43

private theorem block6173_171 : feeCheck 6173 171 = true := 
  check_join (G:=geometry) (hi:=13384) (picked:=picked) (price:=price)
    (start:=6173) (left:=85) (right:=86) block6173_85 block6258_86

private theorem block6344_21 : feeCheck 6344 21 = true := by decide +kernel

private theorem block6365_22 : feeCheck 6365 22 = true := by decide +kernel

private theorem block6344_43 : feeCheck 6344 43 = true := 
  check_join (G:=geometry) (hi:=13384) (picked:=picked) (price:=price)
    (start:=6344) (left:=21) (right:=22) block6344_21 block6365_22

private theorem block6387_21 : feeCheck 6387 21 = true := by decide +kernel

private theorem block6408_22 : feeCheck 6408 22 = true := by decide +kernel

private theorem block6387_43 : feeCheck 6387 43 = true := 
  check_join (G:=geometry) (hi:=13384) (picked:=picked) (price:=price)
    (start:=6387) (left:=21) (right:=22) block6387_21 block6408_22

private theorem block6344_86 : feeCheck 6344 86 = true := 
  check_join (G:=geometry) (hi:=13384) (picked:=picked) (price:=price)
    (start:=6344) (left:=43) (right:=43) block6344_43 block6387_43

private theorem block6430_21 : feeCheck 6430 21 = true := by decide +kernel

private theorem block6451_22 : feeCheck 6451 22 = true := by decide +kernel

private theorem block6430_43 : feeCheck 6430 43 = true := 
  check_join (G:=geometry) (hi:=13384) (picked:=picked) (price:=price)
    (start:=6430) (left:=21) (right:=22) block6430_21 block6451_22

private theorem block6473_21 : feeCheck 6473 21 = true := by decide +kernel

private theorem block6494_22 : feeCheck 6494 22 = true := by decide +kernel

private theorem block6473_43 : feeCheck 6473 43 = true := 
  check_join (G:=geometry) (hi:=13384) (picked:=picked) (price:=price)
    (start:=6473) (left:=21) (right:=22) block6473_21 block6494_22

private theorem block6430_86 : feeCheck 6430 86 = true := 
  check_join (G:=geometry) (hi:=13384) (picked:=picked) (price:=price)
    (start:=6430) (left:=43) (right:=43) block6430_43 block6473_43

private theorem block6344_172 : feeCheck 6344 172 = true := 
  check_join (G:=geometry) (hi:=13384) (picked:=picked) (price:=price)
    (start:=6344) (left:=86) (right:=86) block6344_86 block6430_86

private theorem block6173_343 : feeCheck 6173 343 = true := 
  check_join (G:=geometry) (hi:=13384) (picked:=picked) (price:=price)
    (start:=6173) (left:=171) (right:=172) block6173_171 block6344_172

private theorem block6516_21 : feeCheck 6516 21 = true := by decide +kernel

private theorem block6537_22 : feeCheck 6537 22 = true := by decide +kernel

private theorem block6516_43 : feeCheck 6516 43 = true := 
  check_join (G:=geometry) (hi:=13384) (picked:=picked) (price:=price)
    (start:=6516) (left:=21) (right:=22) block6516_21 block6537_22

private theorem block6559_21 : feeCheck 6559 21 = true := by decide +kernel

private theorem block6580_22 : feeCheck 6580 22 = true := by decide +kernel

private theorem block6559_43 : feeCheck 6559 43 = true := 
  check_join (G:=geometry) (hi:=13384) (picked:=picked) (price:=price)
    (start:=6559) (left:=21) (right:=22) block6559_21 block6580_22

private theorem block6516_86 : feeCheck 6516 86 = true := 
  check_join (G:=geometry) (hi:=13384) (picked:=picked) (price:=price)
    (start:=6516) (left:=43) (right:=43) block6516_43 block6559_43

private theorem block6602_21 : feeCheck 6602 21 = true := by decide +kernel

private theorem block6623_22 : feeCheck 6623 22 = true := by decide +kernel

private theorem block6602_43 : feeCheck 6602 43 = true := 
  check_join (G:=geometry) (hi:=13384) (picked:=picked) (price:=price)
    (start:=6602) (left:=21) (right:=22) block6602_21 block6623_22

private theorem block6645_21 : feeCheck 6645 21 = true := by decide +kernel

private theorem block6666_22 : feeCheck 6666 22 = true := by decide +kernel

private theorem block6645_43 : feeCheck 6645 43 = true := 
  check_join (G:=geometry) (hi:=13384) (picked:=picked) (price:=price)
    (start:=6645) (left:=21) (right:=22) block6645_21 block6666_22

private theorem block6602_86 : feeCheck 6602 86 = true := 
  check_join (G:=geometry) (hi:=13384) (picked:=picked) (price:=price)
    (start:=6602) (left:=43) (right:=43) block6602_43 block6645_43

private theorem block6516_172 : feeCheck 6516 172 = true := 
  check_join (G:=geometry) (hi:=13384) (picked:=picked) (price:=price)
    (start:=6516) (left:=86) (right:=86) block6516_86 block6602_86

private theorem block6688_21 : feeCheck 6688 21 = true := by decide +kernel

private theorem block6709_22 : feeCheck 6709 22 = true := by decide +kernel

private theorem block6688_43 : feeCheck 6688 43 = true := 
  check_join (G:=geometry) (hi:=13384) (picked:=picked) (price:=price)
    (start:=6688) (left:=21) (right:=22) block6688_21 block6709_22

private theorem block6731_21 : feeCheck 6731 21 = true := by decide +kernel

private theorem block6752_22 : feeCheck 6752 22 = true := by decide +kernel

private theorem block6731_43 : feeCheck 6731 43 = true := 
  check_join (G:=geometry) (hi:=13384) (picked:=picked) (price:=price)
    (start:=6731) (left:=21) (right:=22) block6731_21 block6752_22

private theorem block6688_86 : feeCheck 6688 86 = true := 
  check_join (G:=geometry) (hi:=13384) (picked:=picked) (price:=price)
    (start:=6688) (left:=43) (right:=43) block6688_43 block6731_43

private theorem block6774_21 : feeCheck 6774 21 = true := by decide +kernel

private theorem block6795_22 : feeCheck 6795 22 = true := by decide +kernel

private theorem block6774_43 : feeCheck 6774 43 = true := 
  check_join (G:=geometry) (hi:=13384) (picked:=picked) (price:=price)
    (start:=6774) (left:=21) (right:=22) block6774_21 block6795_22

private theorem block6817_21 : feeCheck 6817 21 = true := by decide +kernel

private theorem block6838_22 : feeCheck 6838 22 = true := by decide +kernel

private theorem block6817_43 : feeCheck 6817 43 = true := 
  check_join (G:=geometry) (hi:=13384) (picked:=picked) (price:=price)
    (start:=6817) (left:=21) (right:=22) block6817_21 block6838_22

private theorem block6774_86 : feeCheck 6774 86 = true := 
  check_join (G:=geometry) (hi:=13384) (picked:=picked) (price:=price)
    (start:=6774) (left:=43) (right:=43) block6774_43 block6817_43

private theorem block6688_172 : feeCheck 6688 172 = true := 
  check_join (G:=geometry) (hi:=13384) (picked:=picked) (price:=price)
    (start:=6688) (left:=86) (right:=86) block6688_86 block6774_86

private theorem block6516_344 : feeCheck 6516 344 = true := 
  check_join (G:=geometry) (hi:=13384) (picked:=picked) (price:=price)
    (start:=6516) (left:=172) (right:=172) block6516_172 block6688_172

private theorem block6173_687 : feeCheck 6173 687 = true := 
  check_join (G:=geometry) (hi:=13384) (picked:=picked) (price:=price)
    (start:=6173) (left:=343) (right:=344) block6173_343 block6516_344

private theorem block6860_21 : feeCheck 6860 21 = true := by decide +kernel

private theorem block6881_22 : feeCheck 6881 22 = true := by decide +kernel

private theorem block6860_43 : feeCheck 6860 43 = true := 
  check_join (G:=geometry) (hi:=13384) (picked:=picked) (price:=price)
    (start:=6860) (left:=21) (right:=22) block6860_21 block6881_22

private theorem block6903_21 : feeCheck 6903 21 = true := by decide +kernel

private theorem block6924_22 : feeCheck 6924 22 = true := by decide +kernel

private theorem block6903_43 : feeCheck 6903 43 = true := 
  check_join (G:=geometry) (hi:=13384) (picked:=picked) (price:=price)
    (start:=6903) (left:=21) (right:=22) block6903_21 block6924_22

private theorem block6860_86 : feeCheck 6860 86 = true := 
  check_join (G:=geometry) (hi:=13384) (picked:=picked) (price:=price)
    (start:=6860) (left:=43) (right:=43) block6860_43 block6903_43

private theorem block6946_21 : feeCheck 6946 21 = true := by decide +kernel

private theorem block6967_22 : feeCheck 6967 22 = true := by decide +kernel

private theorem block6946_43 : feeCheck 6946 43 = true := 
  check_join (G:=geometry) (hi:=13384) (picked:=picked) (price:=price)
    (start:=6946) (left:=21) (right:=22) block6946_21 block6967_22

private theorem block6989_21 : feeCheck 6989 21 = true := by decide +kernel

private theorem block7010_22 : feeCheck 7010 22 = true := by decide +kernel

private theorem block6989_43 : feeCheck 6989 43 = true := 
  check_join (G:=geometry) (hi:=13384) (picked:=picked) (price:=price)
    (start:=6989) (left:=21) (right:=22) block6989_21 block7010_22

private theorem block6946_86 : feeCheck 6946 86 = true := 
  check_join (G:=geometry) (hi:=13384) (picked:=picked) (price:=price)
    (start:=6946) (left:=43) (right:=43) block6946_43 block6989_43

private theorem block6860_172 : feeCheck 6860 172 = true := 
  check_join (G:=geometry) (hi:=13384) (picked:=picked) (price:=price)
    (start:=6860) (left:=86) (right:=86) block6860_86 block6946_86

private theorem block7032_21 : feeCheck 7032 21 = true := by decide +kernel

private theorem block7053_22 : feeCheck 7053 22 = true := by decide +kernel

private theorem block7032_43 : feeCheck 7032 43 = true := 
  check_join (G:=geometry) (hi:=13384) (picked:=picked) (price:=price)
    (start:=7032) (left:=21) (right:=22) block7032_21 block7053_22

private theorem block7075_21 : feeCheck 7075 21 = true := by decide +kernel

private theorem block7096_22 : feeCheck 7096 22 = true := by decide +kernel

private theorem block7075_43 : feeCheck 7075 43 = true := 
  check_join (G:=geometry) (hi:=13384) (picked:=picked) (price:=price)
    (start:=7075) (left:=21) (right:=22) block7075_21 block7096_22

private theorem block7032_86 : feeCheck 7032 86 = true := 
  check_join (G:=geometry) (hi:=13384) (picked:=picked) (price:=price)
    (start:=7032) (left:=43) (right:=43) block7032_43 block7075_43

private theorem block7118_21 : feeCheck 7118 21 = true := by decide +kernel

private theorem block7139_22 : feeCheck 7139 22 = true := by decide +kernel

private theorem block7118_43 : feeCheck 7118 43 = true := 
  check_join (G:=geometry) (hi:=13384) (picked:=picked) (price:=price)
    (start:=7118) (left:=21) (right:=22) block7118_21 block7139_22

private theorem block7161_21 : feeCheck 7161 21 = true := by decide +kernel

private theorem block7182_22 : feeCheck 7182 22 = true := by decide +kernel

private theorem block7161_43 : feeCheck 7161 43 = true := 
  check_join (G:=geometry) (hi:=13384) (picked:=picked) (price:=price)
    (start:=7161) (left:=21) (right:=22) block7161_21 block7182_22

private theorem block7118_86 : feeCheck 7118 86 = true := 
  check_join (G:=geometry) (hi:=13384) (picked:=picked) (price:=price)
    (start:=7118) (left:=43) (right:=43) block7118_43 block7161_43

private theorem block7032_172 : feeCheck 7032 172 = true := 
  check_join (G:=geometry) (hi:=13384) (picked:=picked) (price:=price)
    (start:=7032) (left:=86) (right:=86) block7032_86 block7118_86

private theorem block6860_344 : feeCheck 6860 344 = true := 
  check_join (G:=geometry) (hi:=13384) (picked:=picked) (price:=price)
    (start:=6860) (left:=172) (right:=172) block6860_172 block7032_172

private theorem block7204_21 : feeCheck 7204 21 = true := by decide +kernel

private theorem block7225_22 : feeCheck 7225 22 = true := by decide +kernel

private theorem block7204_43 : feeCheck 7204 43 = true := 
  check_join (G:=geometry) (hi:=13384) (picked:=picked) (price:=price)
    (start:=7204) (left:=21) (right:=22) block7204_21 block7225_22

private theorem block7247_21 : feeCheck 7247 21 = true := by decide +kernel

private theorem block7268_22 : feeCheck 7268 22 = true := by decide +kernel

private theorem block7247_43 : feeCheck 7247 43 = true := 
  check_join (G:=geometry) (hi:=13384) (picked:=picked) (price:=price)
    (start:=7247) (left:=21) (right:=22) block7247_21 block7268_22

private theorem block7204_86 : feeCheck 7204 86 = true := 
  check_join (G:=geometry) (hi:=13384) (picked:=picked) (price:=price)
    (start:=7204) (left:=43) (right:=43) block7204_43 block7247_43

private theorem block7290_21 : feeCheck 7290 21 = true := by decide +kernel

private theorem block7311_22 : feeCheck 7311 22 = true := by decide +kernel

private theorem block7290_43 : feeCheck 7290 43 = true := 
  check_join (G:=geometry) (hi:=13384) (picked:=picked) (price:=price)
    (start:=7290) (left:=21) (right:=22) block7290_21 block7311_22

private theorem block7333_21 : feeCheck 7333 21 = true := by decide +kernel

private theorem block7354_22 : feeCheck 7354 22 = true := by decide +kernel

private theorem block7333_43 : feeCheck 7333 43 = true := 
  check_join (G:=geometry) (hi:=13384) (picked:=picked) (price:=price)
    (start:=7333) (left:=21) (right:=22) block7333_21 block7354_22

private theorem block7290_86 : feeCheck 7290 86 = true := 
  check_join (G:=geometry) (hi:=13384) (picked:=picked) (price:=price)
    (start:=7290) (left:=43) (right:=43) block7290_43 block7333_43

private theorem block7204_172 : feeCheck 7204 172 = true := 
  check_join (G:=geometry) (hi:=13384) (picked:=picked) (price:=price)
    (start:=7204) (left:=86) (right:=86) block7204_86 block7290_86

private theorem block7376_21 : feeCheck 7376 21 = true := by decide +kernel

private theorem block7397_22 : feeCheck 7397 22 = true := by decide +kernel

private theorem block7376_43 : feeCheck 7376 43 = true := 
  check_join (G:=geometry) (hi:=13384) (picked:=picked) (price:=price)
    (start:=7376) (left:=21) (right:=22) block7376_21 block7397_22

private theorem block7419_21 : feeCheck 7419 21 = true := by decide +kernel

private theorem block7440_22 : feeCheck 7440 22 = true := by decide +kernel

private theorem block7419_43 : feeCheck 7419 43 = true := 
  check_join (G:=geometry) (hi:=13384) (picked:=picked) (price:=price)
    (start:=7419) (left:=21) (right:=22) block7419_21 block7440_22

private theorem block7376_86 : feeCheck 7376 86 = true := 
  check_join (G:=geometry) (hi:=13384) (picked:=picked) (price:=price)
    (start:=7376) (left:=43) (right:=43) block7376_43 block7419_43

private theorem block7462_21 : feeCheck 7462 21 = true := by decide +kernel

private theorem block7483_22 : feeCheck 7483 22 = true := by decide +kernel

private theorem block7462_43 : feeCheck 7462 43 = true := 
  check_join (G:=geometry) (hi:=13384) (picked:=picked) (price:=price)
    (start:=7462) (left:=21) (right:=22) block7462_21 block7483_22

private theorem block7505_21 : feeCheck 7505 21 = true := by decide +kernel

private theorem block7526_22 : feeCheck 7526 22 = true := by decide +kernel

private theorem block7505_43 : feeCheck 7505 43 = true := 
  check_join (G:=geometry) (hi:=13384) (picked:=picked) (price:=price)
    (start:=7505) (left:=21) (right:=22) block7505_21 block7526_22

private theorem block7462_86 : feeCheck 7462 86 = true := 
  check_join (G:=geometry) (hi:=13384) (picked:=picked) (price:=price)
    (start:=7462) (left:=43) (right:=43) block7462_43 block7505_43

private theorem block7376_172 : feeCheck 7376 172 = true := 
  check_join (G:=geometry) (hi:=13384) (picked:=picked) (price:=price)
    (start:=7376) (left:=86) (right:=86) block7376_86 block7462_86

private theorem block7204_344 : feeCheck 7204 344 = true := 
  check_join (G:=geometry) (hi:=13384) (picked:=picked) (price:=price)
    (start:=7204) (left:=172) (right:=172) block7204_172 block7376_172

private theorem block6860_688 : feeCheck 6860 688 = true := 
  check_join (G:=geometry) (hi:=13384) (picked:=picked) (price:=price)
    (start:=6860) (left:=344) (right:=344) block6860_344 block7204_344

private theorem block6173_1375 : feeCheck 6173 1375 = true := 
  check_join (G:=geometry) (hi:=13384) (picked:=picked) (price:=price)
    (start:=6173) (left:=687) (right:=688) block6173_687 block6860_688

private theorem block4798_2750 : feeCheck 4798 2750 = true := 
  check_join (G:=geometry) (hi:=13384) (picked:=picked) (price:=price)
    (start:=4798) (left:=1375) (right:=1375) block4798_1375 block6173_1375

private theorem block2048_5500 : feeCheck 2048 5500 = true := 
  check_join (G:=geometry) (hi:=13384) (picked:=picked) (price:=price)
    (start:=2048) (left:=2750) (right:=2750) block2048_2750 block4798_2750

private theorem block7548_21 : feeCheck 7548 21 = true := by decide +kernel

private theorem block7569_21 : feeCheck 7569 21 = true := by decide +kernel

private theorem block7548_42 : feeCheck 7548 42 = true := 
  check_join (G:=geometry) (hi:=13384) (picked:=picked) (price:=price)
    (start:=7548) (left:=21) (right:=21) block7548_21 block7569_21

private theorem block7590_21 : feeCheck 7590 21 = true := by decide +kernel

private theorem block7611_22 : feeCheck 7611 22 = true := by decide +kernel

private theorem block7590_43 : feeCheck 7590 43 = true := 
  check_join (G:=geometry) (hi:=13384) (picked:=picked) (price:=price)
    (start:=7590) (left:=21) (right:=22) block7590_21 block7611_22

private theorem block7548_85 : feeCheck 7548 85 = true := 
  check_join (G:=geometry) (hi:=13384) (picked:=picked) (price:=price)
    (start:=7548) (left:=42) (right:=43) block7548_42 block7590_43

private theorem block7633_21 : feeCheck 7633 21 = true := by decide +kernel

private theorem block7654_22 : feeCheck 7654 22 = true := by decide +kernel

private theorem block7633_43 : feeCheck 7633 43 = true := 
  check_join (G:=geometry) (hi:=13384) (picked:=picked) (price:=price)
    (start:=7633) (left:=21) (right:=22) block7633_21 block7654_22

private theorem block7676_21 : feeCheck 7676 21 = true := by decide +kernel

private theorem block7697_22 : feeCheck 7697 22 = true := by decide +kernel

private theorem block7676_43 : feeCheck 7676 43 = true := 
  check_join (G:=geometry) (hi:=13384) (picked:=picked) (price:=price)
    (start:=7676) (left:=21) (right:=22) block7676_21 block7697_22

private theorem block7633_86 : feeCheck 7633 86 = true := 
  check_join (G:=geometry) (hi:=13384) (picked:=picked) (price:=price)
    (start:=7633) (left:=43) (right:=43) block7633_43 block7676_43

private theorem block7548_171 : feeCheck 7548 171 = true := 
  check_join (G:=geometry) (hi:=13384) (picked:=picked) (price:=price)
    (start:=7548) (left:=85) (right:=86) block7548_85 block7633_86

private theorem block7719_21 : feeCheck 7719 21 = true := by decide +kernel

private theorem block7740_22 : feeCheck 7740 22 = true := by decide +kernel

private theorem block7719_43 : feeCheck 7719 43 = true := 
  check_join (G:=geometry) (hi:=13384) (picked:=picked) (price:=price)
    (start:=7719) (left:=21) (right:=22) block7719_21 block7740_22

private theorem block7762_21 : feeCheck 7762 21 = true := by decide +kernel

private theorem block7783_22 : feeCheck 7783 22 = true := by decide +kernel

private theorem block7762_43 : feeCheck 7762 43 = true := 
  check_join (G:=geometry) (hi:=13384) (picked:=picked) (price:=price)
    (start:=7762) (left:=21) (right:=22) block7762_21 block7783_22

private theorem block7719_86 : feeCheck 7719 86 = true := 
  check_join (G:=geometry) (hi:=13384) (picked:=picked) (price:=price)
    (start:=7719) (left:=43) (right:=43) block7719_43 block7762_43

private theorem block7805_21 : feeCheck 7805 21 = true := by decide +kernel

private theorem block7826_22 : feeCheck 7826 22 = true := by decide +kernel

private theorem block7805_43 : feeCheck 7805 43 = true := 
  check_join (G:=geometry) (hi:=13384) (picked:=picked) (price:=price)
    (start:=7805) (left:=21) (right:=22) block7805_21 block7826_22

private theorem block7848_21 : feeCheck 7848 21 = true := by decide +kernel

private theorem block7869_22 : feeCheck 7869 22 = true := by decide +kernel

private theorem block7848_43 : feeCheck 7848 43 = true := 
  check_join (G:=geometry) (hi:=13384) (picked:=picked) (price:=price)
    (start:=7848) (left:=21) (right:=22) block7848_21 block7869_22

private theorem block7805_86 : feeCheck 7805 86 = true := 
  check_join (G:=geometry) (hi:=13384) (picked:=picked) (price:=price)
    (start:=7805) (left:=43) (right:=43) block7805_43 block7848_43

private theorem block7719_172 : feeCheck 7719 172 = true := 
  check_join (G:=geometry) (hi:=13384) (picked:=picked) (price:=price)
    (start:=7719) (left:=86) (right:=86) block7719_86 block7805_86

private theorem block7548_343 : feeCheck 7548 343 = true := 
  check_join (G:=geometry) (hi:=13384) (picked:=picked) (price:=price)
    (start:=7548) (left:=171) (right:=172) block7548_171 block7719_172

private theorem block7891_21 : feeCheck 7891 21 = true := by decide +kernel

private theorem block7912_22 : feeCheck 7912 22 = true := by decide +kernel

private theorem block7891_43 : feeCheck 7891 43 = true := 
  check_join (G:=geometry) (hi:=13384) (picked:=picked) (price:=price)
    (start:=7891) (left:=21) (right:=22) block7891_21 block7912_22

private theorem block7934_21 : feeCheck 7934 21 = true := by decide +kernel

private theorem block7955_22 : feeCheck 7955 22 = true := by decide +kernel

private theorem block7934_43 : feeCheck 7934 43 = true := 
  check_join (G:=geometry) (hi:=13384) (picked:=picked) (price:=price)
    (start:=7934) (left:=21) (right:=22) block7934_21 block7955_22

private theorem block7891_86 : feeCheck 7891 86 = true := 
  check_join (G:=geometry) (hi:=13384) (picked:=picked) (price:=price)
    (start:=7891) (left:=43) (right:=43) block7891_43 block7934_43

private theorem block7977_21 : feeCheck 7977 21 = true := by decide +kernel

private theorem block7998_22 : feeCheck 7998 22 = true := by decide +kernel

private theorem block7977_43 : feeCheck 7977 43 = true := 
  check_join (G:=geometry) (hi:=13384) (picked:=picked) (price:=price)
    (start:=7977) (left:=21) (right:=22) block7977_21 block7998_22

private theorem block8020_21 : feeCheck 8020 21 = true := by decide +kernel

private theorem block8041_22 : feeCheck 8041 22 = true := by decide +kernel

private theorem block8020_43 : feeCheck 8020 43 = true := 
  check_join (G:=geometry) (hi:=13384) (picked:=picked) (price:=price)
    (start:=8020) (left:=21) (right:=22) block8020_21 block8041_22

private theorem block7977_86 : feeCheck 7977 86 = true := 
  check_join (G:=geometry) (hi:=13384) (picked:=picked) (price:=price)
    (start:=7977) (left:=43) (right:=43) block7977_43 block8020_43

private theorem block7891_172 : feeCheck 7891 172 = true := 
  check_join (G:=geometry) (hi:=13384) (picked:=picked) (price:=price)
    (start:=7891) (left:=86) (right:=86) block7891_86 block7977_86

private theorem block8063_21 : feeCheck 8063 21 = true := by decide +kernel

private theorem block8084_22 : feeCheck 8084 22 = true := by decide +kernel

private theorem block8063_43 : feeCheck 8063 43 = true := 
  check_join (G:=geometry) (hi:=13384) (picked:=picked) (price:=price)
    (start:=8063) (left:=21) (right:=22) block8063_21 block8084_22

private theorem block8106_21 : feeCheck 8106 21 = true := by decide +kernel

private theorem block8127_22 : feeCheck 8127 22 = true := by decide +kernel

private theorem block8106_43 : feeCheck 8106 43 = true := 
  check_join (G:=geometry) (hi:=13384) (picked:=picked) (price:=price)
    (start:=8106) (left:=21) (right:=22) block8106_21 block8127_22

private theorem block8063_86 : feeCheck 8063 86 = true := 
  check_join (G:=geometry) (hi:=13384) (picked:=picked) (price:=price)
    (start:=8063) (left:=43) (right:=43) block8063_43 block8106_43

private theorem block8149_21 : feeCheck 8149 21 = true := by decide +kernel

private theorem block8170_22 : feeCheck 8170 22 = true := by decide +kernel

private theorem block8149_43 : feeCheck 8149 43 = true := 
  check_join (G:=geometry) (hi:=13384) (picked:=picked) (price:=price)
    (start:=8149) (left:=21) (right:=22) block8149_21 block8170_22

private theorem block8192_21 : feeCheck 8192 21 = true := by decide +kernel

private theorem block8213_22 : feeCheck 8213 22 = true := by decide +kernel

private theorem block8192_43 : feeCheck 8192 43 = true := 
  check_join (G:=geometry) (hi:=13384) (picked:=picked) (price:=price)
    (start:=8192) (left:=21) (right:=22) block8192_21 block8213_22

private theorem block8149_86 : feeCheck 8149 86 = true := 
  check_join (G:=geometry) (hi:=13384) (picked:=picked) (price:=price)
    (start:=8149) (left:=43) (right:=43) block8149_43 block8192_43

private theorem block8063_172 : feeCheck 8063 172 = true := 
  check_join (G:=geometry) (hi:=13384) (picked:=picked) (price:=price)
    (start:=8063) (left:=86) (right:=86) block8063_86 block8149_86

private theorem block7891_344 : feeCheck 7891 344 = true := 
  check_join (G:=geometry) (hi:=13384) (picked:=picked) (price:=price)
    (start:=7891) (left:=172) (right:=172) block7891_172 block8063_172

private theorem block7548_687 : feeCheck 7548 687 = true := 
  check_join (G:=geometry) (hi:=13384) (picked:=picked) (price:=price)
    (start:=7548) (left:=343) (right:=344) block7548_343 block7891_344

private theorem block8235_21 : feeCheck 8235 21 = true := by decide +kernel

private theorem block8256_22 : feeCheck 8256 22 = true := by decide +kernel

private theorem block8235_43 : feeCheck 8235 43 = true := 
  check_join (G:=geometry) (hi:=13384) (picked:=picked) (price:=price)
    (start:=8235) (left:=21) (right:=22) block8235_21 block8256_22

private theorem block8278_21 : feeCheck 8278 21 = true := by decide +kernel

private theorem block8299_22 : feeCheck 8299 22 = true := by decide +kernel

private theorem block8278_43 : feeCheck 8278 43 = true := 
  check_join (G:=geometry) (hi:=13384) (picked:=picked) (price:=price)
    (start:=8278) (left:=21) (right:=22) block8278_21 block8299_22

private theorem block8235_86 : feeCheck 8235 86 = true := 
  check_join (G:=geometry) (hi:=13384) (picked:=picked) (price:=price)
    (start:=8235) (left:=43) (right:=43) block8235_43 block8278_43

private theorem block8321_21 : feeCheck 8321 21 = true := by decide +kernel

private theorem block8342_22 : feeCheck 8342 22 = true := by decide +kernel

private theorem block8321_43 : feeCheck 8321 43 = true := 
  check_join (G:=geometry) (hi:=13384) (picked:=picked) (price:=price)
    (start:=8321) (left:=21) (right:=22) block8321_21 block8342_22

private theorem block8364_21 : feeCheck 8364 21 = true := by decide +kernel

private theorem block8385_22 : feeCheck 8385 22 = true := by decide +kernel

private theorem block8364_43 : feeCheck 8364 43 = true := 
  check_join (G:=geometry) (hi:=13384) (picked:=picked) (price:=price)
    (start:=8364) (left:=21) (right:=22) block8364_21 block8385_22

private theorem block8321_86 : feeCheck 8321 86 = true := 
  check_join (G:=geometry) (hi:=13384) (picked:=picked) (price:=price)
    (start:=8321) (left:=43) (right:=43) block8321_43 block8364_43

private theorem block8235_172 : feeCheck 8235 172 = true := 
  check_join (G:=geometry) (hi:=13384) (picked:=picked) (price:=price)
    (start:=8235) (left:=86) (right:=86) block8235_86 block8321_86

private theorem block8407_21 : feeCheck 8407 21 = true := by decide +kernel

private theorem block8428_22 : feeCheck 8428 22 = true := by decide +kernel

private theorem block8407_43 : feeCheck 8407 43 = true := 
  check_join (G:=geometry) (hi:=13384) (picked:=picked) (price:=price)
    (start:=8407) (left:=21) (right:=22) block8407_21 block8428_22

private theorem block8450_21 : feeCheck 8450 21 = true := by decide +kernel

private theorem block8471_22 : feeCheck 8471 22 = true := by decide +kernel

private theorem block8450_43 : feeCheck 8450 43 = true := 
  check_join (G:=geometry) (hi:=13384) (picked:=picked) (price:=price)
    (start:=8450) (left:=21) (right:=22) block8450_21 block8471_22

private theorem block8407_86 : feeCheck 8407 86 = true := 
  check_join (G:=geometry) (hi:=13384) (picked:=picked) (price:=price)
    (start:=8407) (left:=43) (right:=43) block8407_43 block8450_43

private theorem block8493_21 : feeCheck 8493 21 = true := by decide +kernel

private theorem block8514_22 : feeCheck 8514 22 = true := by decide +kernel

private theorem block8493_43 : feeCheck 8493 43 = true := 
  check_join (G:=geometry) (hi:=13384) (picked:=picked) (price:=price)
    (start:=8493) (left:=21) (right:=22) block8493_21 block8514_22

private theorem block8536_21 : feeCheck 8536 21 = true := by decide +kernel

private theorem block8557_22 : feeCheck 8557 22 = true := by decide +kernel

private theorem block8536_43 : feeCheck 8536 43 = true := 
  check_join (G:=geometry) (hi:=13384) (picked:=picked) (price:=price)
    (start:=8536) (left:=21) (right:=22) block8536_21 block8557_22

private theorem block8493_86 : feeCheck 8493 86 = true := 
  check_join (G:=geometry) (hi:=13384) (picked:=picked) (price:=price)
    (start:=8493) (left:=43) (right:=43) block8493_43 block8536_43

private theorem block8407_172 : feeCheck 8407 172 = true := 
  check_join (G:=geometry) (hi:=13384) (picked:=picked) (price:=price)
    (start:=8407) (left:=86) (right:=86) block8407_86 block8493_86

private theorem block8235_344 : feeCheck 8235 344 = true := 
  check_join (G:=geometry) (hi:=13384) (picked:=picked) (price:=price)
    (start:=8235) (left:=172) (right:=172) block8235_172 block8407_172

private theorem block8579_21 : feeCheck 8579 21 = true := by decide +kernel

private theorem block8600_22 : feeCheck 8600 22 = true := by decide +kernel

private theorem block8579_43 : feeCheck 8579 43 = true := 
  check_join (G:=geometry) (hi:=13384) (picked:=picked) (price:=price)
    (start:=8579) (left:=21) (right:=22) block8579_21 block8600_22

private theorem block8622_21 : feeCheck 8622 21 = true := by decide +kernel

private theorem block8643_22 : feeCheck 8643 22 = true := by decide +kernel

private theorem block8622_43 : feeCheck 8622 43 = true := 
  check_join (G:=geometry) (hi:=13384) (picked:=picked) (price:=price)
    (start:=8622) (left:=21) (right:=22) block8622_21 block8643_22

private theorem block8579_86 : feeCheck 8579 86 = true := 
  check_join (G:=geometry) (hi:=13384) (picked:=picked) (price:=price)
    (start:=8579) (left:=43) (right:=43) block8579_43 block8622_43

private theorem block8665_21 : feeCheck 8665 21 = true := by decide +kernel

private theorem block8686_22 : feeCheck 8686 22 = true := by decide +kernel

private theorem block8665_43 : feeCheck 8665 43 = true := 
  check_join (G:=geometry) (hi:=13384) (picked:=picked) (price:=price)
    (start:=8665) (left:=21) (right:=22) block8665_21 block8686_22

private theorem block8708_21 : feeCheck 8708 21 = true := by decide +kernel

private theorem block8729_22 : feeCheck 8729 22 = true := by decide +kernel

private theorem block8708_43 : feeCheck 8708 43 = true := 
  check_join (G:=geometry) (hi:=13384) (picked:=picked) (price:=price)
    (start:=8708) (left:=21) (right:=22) block8708_21 block8729_22

private theorem block8665_86 : feeCheck 8665 86 = true := 
  check_join (G:=geometry) (hi:=13384) (picked:=picked) (price:=price)
    (start:=8665) (left:=43) (right:=43) block8665_43 block8708_43

private theorem block8579_172 : feeCheck 8579 172 = true := 
  check_join (G:=geometry) (hi:=13384) (picked:=picked) (price:=price)
    (start:=8579) (left:=86) (right:=86) block8579_86 block8665_86

private theorem block8751_21 : feeCheck 8751 21 = true := by decide +kernel

private theorem block8772_22 : feeCheck 8772 22 = true := by decide +kernel

private theorem block8751_43 : feeCheck 8751 43 = true := 
  check_join (G:=geometry) (hi:=13384) (picked:=picked) (price:=price)
    (start:=8751) (left:=21) (right:=22) block8751_21 block8772_22

private theorem block8794_21 : feeCheck 8794 21 = true := by decide +kernel

private theorem block8815_22 : feeCheck 8815 22 = true := by decide +kernel

private theorem block8794_43 : feeCheck 8794 43 = true := 
  check_join (G:=geometry) (hi:=13384) (picked:=picked) (price:=price)
    (start:=8794) (left:=21) (right:=22) block8794_21 block8815_22

private theorem block8751_86 : feeCheck 8751 86 = true := 
  check_join (G:=geometry) (hi:=13384) (picked:=picked) (price:=price)
    (start:=8751) (left:=43) (right:=43) block8751_43 block8794_43

private theorem block8837_21 : feeCheck 8837 21 = true := by decide +kernel

private theorem block8858_22 : feeCheck 8858 22 = true := by decide +kernel

private theorem block8837_43 : feeCheck 8837 43 = true := 
  check_join (G:=geometry) (hi:=13384) (picked:=picked) (price:=price)
    (start:=8837) (left:=21) (right:=22) block8837_21 block8858_22

private theorem block8880_21 : feeCheck 8880 21 = true := by decide +kernel

private theorem block8901_22 : feeCheck 8901 22 = true := by decide +kernel

private theorem block8880_43 : feeCheck 8880 43 = true := 
  check_join (G:=geometry) (hi:=13384) (picked:=picked) (price:=price)
    (start:=8880) (left:=21) (right:=22) block8880_21 block8901_22

private theorem block8837_86 : feeCheck 8837 86 = true := 
  check_join (G:=geometry) (hi:=13384) (picked:=picked) (price:=price)
    (start:=8837) (left:=43) (right:=43) block8837_43 block8880_43

private theorem block8751_172 : feeCheck 8751 172 = true := 
  check_join (G:=geometry) (hi:=13384) (picked:=picked) (price:=price)
    (start:=8751) (left:=86) (right:=86) block8751_86 block8837_86

private theorem block8579_344 : feeCheck 8579 344 = true := 
  check_join (G:=geometry) (hi:=13384) (picked:=picked) (price:=price)
    (start:=8579) (left:=172) (right:=172) block8579_172 block8751_172

private theorem block8235_688 : feeCheck 8235 688 = true := 
  check_join (G:=geometry) (hi:=13384) (picked:=picked) (price:=price)
    (start:=8235) (left:=344) (right:=344) block8235_344 block8579_344

private theorem block7548_1375 : feeCheck 7548 1375 = true := 
  check_join (G:=geometry) (hi:=13384) (picked:=picked) (price:=price)
    (start:=7548) (left:=687) (right:=688) block7548_687 block8235_688

private theorem block8923_21 : feeCheck 8923 21 = true := by decide +kernel

private theorem block8944_21 : feeCheck 8944 21 = true := by decide +kernel

private theorem block8923_42 : feeCheck 8923 42 = true := 
  check_join (G:=geometry) (hi:=13384) (picked:=picked) (price:=price)
    (start:=8923) (left:=21) (right:=21) block8923_21 block8944_21

private theorem block8965_21 : feeCheck 8965 21 = true := by decide +kernel

private theorem block8986_22 : feeCheck 8986 22 = true := by decide +kernel

private theorem block8965_43 : feeCheck 8965 43 = true := 
  check_join (G:=geometry) (hi:=13384) (picked:=picked) (price:=price)
    (start:=8965) (left:=21) (right:=22) block8965_21 block8986_22

private theorem block8923_85 : feeCheck 8923 85 = true := 
  check_join (G:=geometry) (hi:=13384) (picked:=picked) (price:=price)
    (start:=8923) (left:=42) (right:=43) block8923_42 block8965_43

private theorem block9008_21 : feeCheck 9008 21 = true := by decide +kernel

private theorem block9029_22 : feeCheck 9029 22 = true := by decide +kernel

private theorem block9008_43 : feeCheck 9008 43 = true := 
  check_join (G:=geometry) (hi:=13384) (picked:=picked) (price:=price)
    (start:=9008) (left:=21) (right:=22) block9008_21 block9029_22

private theorem block9051_21 : feeCheck 9051 21 = true := by decide +kernel

private theorem block9072_22 : feeCheck 9072 22 = true := by decide +kernel

private theorem block9051_43 : feeCheck 9051 43 = true := 
  check_join (G:=geometry) (hi:=13384) (picked:=picked) (price:=price)
    (start:=9051) (left:=21) (right:=22) block9051_21 block9072_22

private theorem block9008_86 : feeCheck 9008 86 = true := 
  check_join (G:=geometry) (hi:=13384) (picked:=picked) (price:=price)
    (start:=9008) (left:=43) (right:=43) block9008_43 block9051_43

private theorem block8923_171 : feeCheck 8923 171 = true := 
  check_join (G:=geometry) (hi:=13384) (picked:=picked) (price:=price)
    (start:=8923) (left:=85) (right:=86) block8923_85 block9008_86

private theorem block9094_21 : feeCheck 9094 21 = true := by decide +kernel

private theorem block9115_22 : feeCheck 9115 22 = true := by decide +kernel

private theorem block9094_43 : feeCheck 9094 43 = true := 
  check_join (G:=geometry) (hi:=13384) (picked:=picked) (price:=price)
    (start:=9094) (left:=21) (right:=22) block9094_21 block9115_22

private theorem block9137_21 : feeCheck 9137 21 = true := by decide +kernel

private theorem block9158_22 : feeCheck 9158 22 = true := by decide +kernel

private theorem block9137_43 : feeCheck 9137 43 = true := 
  check_join (G:=geometry) (hi:=13384) (picked:=picked) (price:=price)
    (start:=9137) (left:=21) (right:=22) block9137_21 block9158_22

private theorem block9094_86 : feeCheck 9094 86 = true := 
  check_join (G:=geometry) (hi:=13384) (picked:=picked) (price:=price)
    (start:=9094) (left:=43) (right:=43) block9094_43 block9137_43

private theorem block9180_21 : feeCheck 9180 21 = true := by decide +kernel

private theorem block9201_22 : feeCheck 9201 22 = true := by decide +kernel

private theorem block9180_43 : feeCheck 9180 43 = true := 
  check_join (G:=geometry) (hi:=13384) (picked:=picked) (price:=price)
    (start:=9180) (left:=21) (right:=22) block9180_21 block9201_22

private theorem block9223_21 : feeCheck 9223 21 = true := by decide +kernel

private theorem block9244_22 : feeCheck 9244 22 = true := by decide +kernel

private theorem block9223_43 : feeCheck 9223 43 = true := 
  check_join (G:=geometry) (hi:=13384) (picked:=picked) (price:=price)
    (start:=9223) (left:=21) (right:=22) block9223_21 block9244_22

private theorem block9180_86 : feeCheck 9180 86 = true := 
  check_join (G:=geometry) (hi:=13384) (picked:=picked) (price:=price)
    (start:=9180) (left:=43) (right:=43) block9180_43 block9223_43

private theorem block9094_172 : feeCheck 9094 172 = true := 
  check_join (G:=geometry) (hi:=13384) (picked:=picked) (price:=price)
    (start:=9094) (left:=86) (right:=86) block9094_86 block9180_86

private theorem block8923_343 : feeCheck 8923 343 = true := 
  check_join (G:=geometry) (hi:=13384) (picked:=picked) (price:=price)
    (start:=8923) (left:=171) (right:=172) block8923_171 block9094_172

private theorem block9266_21 : feeCheck 9266 21 = true := by decide +kernel

private theorem block9287_22 : feeCheck 9287 22 = true := by decide +kernel

private theorem block9266_43 : feeCheck 9266 43 = true := 
  check_join (G:=geometry) (hi:=13384) (picked:=picked) (price:=price)
    (start:=9266) (left:=21) (right:=22) block9266_21 block9287_22

private theorem block9309_21 : feeCheck 9309 21 = true := by decide +kernel

private theorem block9330_22 : feeCheck 9330 22 = true := by decide +kernel

private theorem block9309_43 : feeCheck 9309 43 = true := 
  check_join (G:=geometry) (hi:=13384) (picked:=picked) (price:=price)
    (start:=9309) (left:=21) (right:=22) block9309_21 block9330_22

private theorem block9266_86 : feeCheck 9266 86 = true := 
  check_join (G:=geometry) (hi:=13384) (picked:=picked) (price:=price)
    (start:=9266) (left:=43) (right:=43) block9266_43 block9309_43

private theorem block9352_21 : feeCheck 9352 21 = true := by decide +kernel

private theorem block9373_22 : feeCheck 9373 22 = true := by decide +kernel

private theorem block9352_43 : feeCheck 9352 43 = true := 
  check_join (G:=geometry) (hi:=13384) (picked:=picked) (price:=price)
    (start:=9352) (left:=21) (right:=22) block9352_21 block9373_22

private theorem block9395_21 : feeCheck 9395 21 = true := by decide +kernel

private theorem block9416_22 : feeCheck 9416 22 = true := by decide +kernel

private theorem block9395_43 : feeCheck 9395 43 = true := 
  check_join (G:=geometry) (hi:=13384) (picked:=picked) (price:=price)
    (start:=9395) (left:=21) (right:=22) block9395_21 block9416_22

private theorem block9352_86 : feeCheck 9352 86 = true := 
  check_join (G:=geometry) (hi:=13384) (picked:=picked) (price:=price)
    (start:=9352) (left:=43) (right:=43) block9352_43 block9395_43

private theorem block9266_172 : feeCheck 9266 172 = true := 
  check_join (G:=geometry) (hi:=13384) (picked:=picked) (price:=price)
    (start:=9266) (left:=86) (right:=86) block9266_86 block9352_86

private theorem block9438_21 : feeCheck 9438 21 = true := by decide +kernel

private theorem block9459_22 : feeCheck 9459 22 = true := by decide +kernel

private theorem block9438_43 : feeCheck 9438 43 = true := 
  check_join (G:=geometry) (hi:=13384) (picked:=picked) (price:=price)
    (start:=9438) (left:=21) (right:=22) block9438_21 block9459_22

private theorem block9481_21 : feeCheck 9481 21 = true := by decide +kernel

private theorem block9502_22 : feeCheck 9502 22 = true := by decide +kernel

private theorem block9481_43 : feeCheck 9481 43 = true := 
  check_join (G:=geometry) (hi:=13384) (picked:=picked) (price:=price)
    (start:=9481) (left:=21) (right:=22) block9481_21 block9502_22

private theorem block9438_86 : feeCheck 9438 86 = true := 
  check_join (G:=geometry) (hi:=13384) (picked:=picked) (price:=price)
    (start:=9438) (left:=43) (right:=43) block9438_43 block9481_43

private theorem block9524_21 : feeCheck 9524 21 = true := by decide +kernel

private theorem block9545_22 : feeCheck 9545 22 = true := by decide +kernel

private theorem block9524_43 : feeCheck 9524 43 = true := 
  check_join (G:=geometry) (hi:=13384) (picked:=picked) (price:=price)
    (start:=9524) (left:=21) (right:=22) block9524_21 block9545_22

private theorem block9567_21 : feeCheck 9567 21 = true := by decide +kernel

private theorem block9588_22 : feeCheck 9588 22 = true := by decide +kernel

private theorem block9567_43 : feeCheck 9567 43 = true := 
  check_join (G:=geometry) (hi:=13384) (picked:=picked) (price:=price)
    (start:=9567) (left:=21) (right:=22) block9567_21 block9588_22

private theorem block9524_86 : feeCheck 9524 86 = true := 
  check_join (G:=geometry) (hi:=13384) (picked:=picked) (price:=price)
    (start:=9524) (left:=43) (right:=43) block9524_43 block9567_43

private theorem block9438_172 : feeCheck 9438 172 = true := 
  check_join (G:=geometry) (hi:=13384) (picked:=picked) (price:=price)
    (start:=9438) (left:=86) (right:=86) block9438_86 block9524_86

private theorem block9266_344 : feeCheck 9266 344 = true := 
  check_join (G:=geometry) (hi:=13384) (picked:=picked) (price:=price)
    (start:=9266) (left:=172) (right:=172) block9266_172 block9438_172

private theorem block8923_687 : feeCheck 8923 687 = true := 
  check_join (G:=geometry) (hi:=13384) (picked:=picked) (price:=price)
    (start:=8923) (left:=343) (right:=344) block8923_343 block9266_344

private theorem block9610_21 : feeCheck 9610 21 = true := by decide +kernel

private theorem block9631_22 : feeCheck 9631 22 = true := by decide +kernel

private theorem block9610_43 : feeCheck 9610 43 = true := 
  check_join (G:=geometry) (hi:=13384) (picked:=picked) (price:=price)
    (start:=9610) (left:=21) (right:=22) block9610_21 block9631_22

private theorem block9653_21 : feeCheck 9653 21 = true := by decide +kernel

private theorem block9674_22 : feeCheck 9674 22 = true := by decide +kernel

private theorem block9653_43 : feeCheck 9653 43 = true := 
  check_join (G:=geometry) (hi:=13384) (picked:=picked) (price:=price)
    (start:=9653) (left:=21) (right:=22) block9653_21 block9674_22

private theorem block9610_86 : feeCheck 9610 86 = true := 
  check_join (G:=geometry) (hi:=13384) (picked:=picked) (price:=price)
    (start:=9610) (left:=43) (right:=43) block9610_43 block9653_43

private theorem block9696_21 : feeCheck 9696 21 = true := by decide +kernel

private theorem block9717_22 : feeCheck 9717 22 = true := by decide +kernel

private theorem block9696_43 : feeCheck 9696 43 = true := 
  check_join (G:=geometry) (hi:=13384) (picked:=picked) (price:=price)
    (start:=9696) (left:=21) (right:=22) block9696_21 block9717_22

private theorem block9739_21 : feeCheck 9739 21 = true := by decide +kernel

private theorem block9760_22 : feeCheck 9760 22 = true := by decide +kernel

private theorem block9739_43 : feeCheck 9739 43 = true := 
  check_join (G:=geometry) (hi:=13384) (picked:=picked) (price:=price)
    (start:=9739) (left:=21) (right:=22) block9739_21 block9760_22

private theorem block9696_86 : feeCheck 9696 86 = true := 
  check_join (G:=geometry) (hi:=13384) (picked:=picked) (price:=price)
    (start:=9696) (left:=43) (right:=43) block9696_43 block9739_43

private theorem block9610_172 : feeCheck 9610 172 = true := 
  check_join (G:=geometry) (hi:=13384) (picked:=picked) (price:=price)
    (start:=9610) (left:=86) (right:=86) block9610_86 block9696_86

private theorem block9782_21 : feeCheck 9782 21 = true := by decide +kernel

private theorem block9803_22 : feeCheck 9803 22 = true := by decide +kernel

private theorem block9782_43 : feeCheck 9782 43 = true := 
  check_join (G:=geometry) (hi:=13384) (picked:=picked) (price:=price)
    (start:=9782) (left:=21) (right:=22) block9782_21 block9803_22

private theorem block9825_21 : feeCheck 9825 21 = true := by decide +kernel

private theorem block9846_22 : feeCheck 9846 22 = true := by decide +kernel

private theorem block9825_43 : feeCheck 9825 43 = true := 
  check_join (G:=geometry) (hi:=13384) (picked:=picked) (price:=price)
    (start:=9825) (left:=21) (right:=22) block9825_21 block9846_22

private theorem block9782_86 : feeCheck 9782 86 = true := 
  check_join (G:=geometry) (hi:=13384) (picked:=picked) (price:=price)
    (start:=9782) (left:=43) (right:=43) block9782_43 block9825_43

private theorem block9868_21 : feeCheck 9868 21 = true := by decide +kernel

private theorem block9889_22 : feeCheck 9889 22 = true := by decide +kernel

private theorem block9868_43 : feeCheck 9868 43 = true := 
  check_join (G:=geometry) (hi:=13384) (picked:=picked) (price:=price)
    (start:=9868) (left:=21) (right:=22) block9868_21 block9889_22

private theorem block9911_21 : feeCheck 9911 21 = true := by decide +kernel

private theorem block9932_22 : feeCheck 9932 22 = true := by decide +kernel

private theorem block9911_43 : feeCheck 9911 43 = true := 
  check_join (G:=geometry) (hi:=13384) (picked:=picked) (price:=price)
    (start:=9911) (left:=21) (right:=22) block9911_21 block9932_22

private theorem block9868_86 : feeCheck 9868 86 = true := 
  check_join (G:=geometry) (hi:=13384) (picked:=picked) (price:=price)
    (start:=9868) (left:=43) (right:=43) block9868_43 block9911_43

private theorem block9782_172 : feeCheck 9782 172 = true := 
  check_join (G:=geometry) (hi:=13384) (picked:=picked) (price:=price)
    (start:=9782) (left:=86) (right:=86) block9782_86 block9868_86

private theorem block9610_344 : feeCheck 9610 344 = true := 
  check_join (G:=geometry) (hi:=13384) (picked:=picked) (price:=price)
    (start:=9610) (left:=172) (right:=172) block9610_172 block9782_172

private theorem block9954_21 : feeCheck 9954 21 = true := by decide +kernel

private theorem block9975_22 : feeCheck 9975 22 = true := by decide +kernel

private theorem block9954_43 : feeCheck 9954 43 = true := 
  check_join (G:=geometry) (hi:=13384) (picked:=picked) (price:=price)
    (start:=9954) (left:=21) (right:=22) block9954_21 block9975_22

private theorem block9997_21 : feeCheck 9997 21 = true := by decide +kernel

private theorem block10018_22 : feeCheck 10018 22 = true := by decide +kernel

private theorem block9997_43 : feeCheck 9997 43 = true := 
  check_join (G:=geometry) (hi:=13384) (picked:=picked) (price:=price)
    (start:=9997) (left:=21) (right:=22) block9997_21 block10018_22

private theorem block9954_86 : feeCheck 9954 86 = true := 
  check_join (G:=geometry) (hi:=13384) (picked:=picked) (price:=price)
    (start:=9954) (left:=43) (right:=43) block9954_43 block9997_43

private theorem block10040_21 : feeCheck 10040 21 = true := by decide +kernel

private theorem block10061_22 : feeCheck 10061 22 = true := by decide +kernel

private theorem block10040_43 : feeCheck 10040 43 = true := 
  check_join (G:=geometry) (hi:=13384) (picked:=picked) (price:=price)
    (start:=10040) (left:=21) (right:=22) block10040_21 block10061_22

private theorem block10083_21 : feeCheck 10083 21 = true := by decide +kernel

private theorem block10104_22 : feeCheck 10104 22 = true := by decide +kernel

private theorem block10083_43 : feeCheck 10083 43 = true := 
  check_join (G:=geometry) (hi:=13384) (picked:=picked) (price:=price)
    (start:=10083) (left:=21) (right:=22) block10083_21 block10104_22

private theorem block10040_86 : feeCheck 10040 86 = true := 
  check_join (G:=geometry) (hi:=13384) (picked:=picked) (price:=price)
    (start:=10040) (left:=43) (right:=43) block10040_43 block10083_43

private theorem block9954_172 : feeCheck 9954 172 = true := 
  check_join (G:=geometry) (hi:=13384) (picked:=picked) (price:=price)
    (start:=9954) (left:=86) (right:=86) block9954_86 block10040_86

private theorem block10126_21 : feeCheck 10126 21 = true := by decide +kernel

private theorem block10147_22 : feeCheck 10147 22 = true := by decide +kernel

private theorem block10126_43 : feeCheck 10126 43 = true := 
  check_join (G:=geometry) (hi:=13384) (picked:=picked) (price:=price)
    (start:=10126) (left:=21) (right:=22) block10126_21 block10147_22

private theorem block10169_21 : feeCheck 10169 21 = true := by decide +kernel

private theorem block10190_22 : feeCheck 10190 22 = true := by decide +kernel

private theorem block10169_43 : feeCheck 10169 43 = true := 
  check_join (G:=geometry) (hi:=13384) (picked:=picked) (price:=price)
    (start:=10169) (left:=21) (right:=22) block10169_21 block10190_22

private theorem block10126_86 : feeCheck 10126 86 = true := 
  check_join (G:=geometry) (hi:=13384) (picked:=picked) (price:=price)
    (start:=10126) (left:=43) (right:=43) block10126_43 block10169_43

private theorem block10212_21 : feeCheck 10212 21 = true := by decide +kernel

private theorem block10233_22 : feeCheck 10233 22 = true := by decide +kernel

private theorem block10212_43 : feeCheck 10212 43 = true := 
  check_join (G:=geometry) (hi:=13384) (picked:=picked) (price:=price)
    (start:=10212) (left:=21) (right:=22) block10212_21 block10233_22

private theorem block10255_21 : feeCheck 10255 21 = true := by decide +kernel

private theorem block10276_22 : feeCheck 10276 22 = true := by decide +kernel

private theorem block10255_43 : feeCheck 10255 43 = true := 
  check_join (G:=geometry) (hi:=13384) (picked:=picked) (price:=price)
    (start:=10255) (left:=21) (right:=22) block10255_21 block10276_22

private theorem block10212_86 : feeCheck 10212 86 = true := 
  check_join (G:=geometry) (hi:=13384) (picked:=picked) (price:=price)
    (start:=10212) (left:=43) (right:=43) block10212_43 block10255_43

private theorem block10126_172 : feeCheck 10126 172 = true := 
  check_join (G:=geometry) (hi:=13384) (picked:=picked) (price:=price)
    (start:=10126) (left:=86) (right:=86) block10126_86 block10212_86

private theorem block9954_344 : feeCheck 9954 344 = true := 
  check_join (G:=geometry) (hi:=13384) (picked:=picked) (price:=price)
    (start:=9954) (left:=172) (right:=172) block9954_172 block10126_172

private theorem block9610_688 : feeCheck 9610 688 = true := 
  check_join (G:=geometry) (hi:=13384) (picked:=picked) (price:=price)
    (start:=9610) (left:=344) (right:=344) block9610_344 block9954_344

private theorem block8923_1375 : feeCheck 8923 1375 = true := 
  check_join (G:=geometry) (hi:=13384) (picked:=picked) (price:=price)
    (start:=8923) (left:=687) (right:=688) block8923_687 block9610_688

private theorem block7548_2750 : feeCheck 7548 2750 = true := 
  check_join (G:=geometry) (hi:=13384) (picked:=picked) (price:=price)
    (start:=7548) (left:=1375) (right:=1375) block7548_1375 block8923_1375

private theorem block10298_21 : feeCheck 10298 21 = true := by decide +kernel

private theorem block10319_21 : feeCheck 10319 21 = true := by decide +kernel

private theorem block10298_42 : feeCheck 10298 42 = true := 
  check_join (G:=geometry) (hi:=13384) (picked:=picked) (price:=price)
    (start:=10298) (left:=21) (right:=21) block10298_21 block10319_21

private theorem block10340_21 : feeCheck 10340 21 = true := by decide +kernel

private theorem block10361_22 : feeCheck 10361 22 = true := by decide +kernel

private theorem block10340_43 : feeCheck 10340 43 = true := 
  check_join (G:=geometry) (hi:=13384) (picked:=picked) (price:=price)
    (start:=10340) (left:=21) (right:=22) block10340_21 block10361_22

private theorem block10298_85 : feeCheck 10298 85 = true := 
  check_join (G:=geometry) (hi:=13384) (picked:=picked) (price:=price)
    (start:=10298) (left:=42) (right:=43) block10298_42 block10340_43

private theorem block10383_21 : feeCheck 10383 21 = true := by decide +kernel

private theorem block10404_22 : feeCheck 10404 22 = true := by decide +kernel

private theorem block10383_43 : feeCheck 10383 43 = true := 
  check_join (G:=geometry) (hi:=13384) (picked:=picked) (price:=price)
    (start:=10383) (left:=21) (right:=22) block10383_21 block10404_22

private theorem block10426_21 : feeCheck 10426 21 = true := by decide +kernel

private theorem block10447_22 : feeCheck 10447 22 = true := by decide +kernel

private theorem block10426_43 : feeCheck 10426 43 = true := 
  check_join (G:=geometry) (hi:=13384) (picked:=picked) (price:=price)
    (start:=10426) (left:=21) (right:=22) block10426_21 block10447_22

private theorem block10383_86 : feeCheck 10383 86 = true := 
  check_join (G:=geometry) (hi:=13384) (picked:=picked) (price:=price)
    (start:=10383) (left:=43) (right:=43) block10383_43 block10426_43

private theorem block10298_171 : feeCheck 10298 171 = true := 
  check_join (G:=geometry) (hi:=13384) (picked:=picked) (price:=price)
    (start:=10298) (left:=85) (right:=86) block10298_85 block10383_86

private theorem block10469_21 : feeCheck 10469 21 = true := by decide +kernel

private theorem block10490_22 : feeCheck 10490 22 = true := by decide +kernel

private theorem block10469_43 : feeCheck 10469 43 = true := 
  check_join (G:=geometry) (hi:=13384) (picked:=picked) (price:=price)
    (start:=10469) (left:=21) (right:=22) block10469_21 block10490_22

private theorem block10512_21 : feeCheck 10512 21 = true := by decide +kernel

private theorem block10533_22 : feeCheck 10533 22 = true := by decide +kernel

private theorem block10512_43 : feeCheck 10512 43 = true := 
  check_join (G:=geometry) (hi:=13384) (picked:=picked) (price:=price)
    (start:=10512) (left:=21) (right:=22) block10512_21 block10533_22

private theorem block10469_86 : feeCheck 10469 86 = true := 
  check_join (G:=geometry) (hi:=13384) (picked:=picked) (price:=price)
    (start:=10469) (left:=43) (right:=43) block10469_43 block10512_43

private theorem block10555_21 : feeCheck 10555 21 = true := by decide +kernel

private theorem block10576_22 : feeCheck 10576 22 = true := by decide +kernel

private theorem block10555_43 : feeCheck 10555 43 = true := 
  check_join (G:=geometry) (hi:=13384) (picked:=picked) (price:=price)
    (start:=10555) (left:=21) (right:=22) block10555_21 block10576_22

private theorem block10598_21 : feeCheck 10598 21 = true := by decide +kernel

private theorem block10619_22 : feeCheck 10619 22 = true := by decide +kernel

private theorem block10598_43 : feeCheck 10598 43 = true := 
  check_join (G:=geometry) (hi:=13384) (picked:=picked) (price:=price)
    (start:=10598) (left:=21) (right:=22) block10598_21 block10619_22

private theorem block10555_86 : feeCheck 10555 86 = true := 
  check_join (G:=geometry) (hi:=13384) (picked:=picked) (price:=price)
    (start:=10555) (left:=43) (right:=43) block10555_43 block10598_43

private theorem block10469_172 : feeCheck 10469 172 = true := 
  check_join (G:=geometry) (hi:=13384) (picked:=picked) (price:=price)
    (start:=10469) (left:=86) (right:=86) block10469_86 block10555_86

private theorem block10298_343 : feeCheck 10298 343 = true := 
  check_join (G:=geometry) (hi:=13384) (picked:=picked) (price:=price)
    (start:=10298) (left:=171) (right:=172) block10298_171 block10469_172

private theorem block10641_21 : feeCheck 10641 21 = true := by decide +kernel

private theorem block10662_22 : feeCheck 10662 22 = true := by decide +kernel

private theorem block10641_43 : feeCheck 10641 43 = true := 
  check_join (G:=geometry) (hi:=13384) (picked:=picked) (price:=price)
    (start:=10641) (left:=21) (right:=22) block10641_21 block10662_22

private theorem block10684_21 : feeCheck 10684 21 = true := by decide +kernel

private theorem block10705_22 : feeCheck 10705 22 = true := by decide +kernel

private theorem block10684_43 : feeCheck 10684 43 = true := 
  check_join (G:=geometry) (hi:=13384) (picked:=picked) (price:=price)
    (start:=10684) (left:=21) (right:=22) block10684_21 block10705_22

private theorem block10641_86 : feeCheck 10641 86 = true := 
  check_join (G:=geometry) (hi:=13384) (picked:=picked) (price:=price)
    (start:=10641) (left:=43) (right:=43) block10641_43 block10684_43

private theorem block10727_21 : feeCheck 10727 21 = true := by decide +kernel

private theorem block10748_22 : feeCheck 10748 22 = true := by decide +kernel

private theorem block10727_43 : feeCheck 10727 43 = true := 
  check_join (G:=geometry) (hi:=13384) (picked:=picked) (price:=price)
    (start:=10727) (left:=21) (right:=22) block10727_21 block10748_22

private theorem block10770_21 : feeCheck 10770 21 = true := by decide +kernel

private theorem block10791_22 : feeCheck 10791 22 = true := by decide +kernel

private theorem block10770_43 : feeCheck 10770 43 = true := 
  check_join (G:=geometry) (hi:=13384) (picked:=picked) (price:=price)
    (start:=10770) (left:=21) (right:=22) block10770_21 block10791_22

private theorem block10727_86 : feeCheck 10727 86 = true := 
  check_join (G:=geometry) (hi:=13384) (picked:=picked) (price:=price)
    (start:=10727) (left:=43) (right:=43) block10727_43 block10770_43

private theorem block10641_172 : feeCheck 10641 172 = true := 
  check_join (G:=geometry) (hi:=13384) (picked:=picked) (price:=price)
    (start:=10641) (left:=86) (right:=86) block10641_86 block10727_86

private theorem block10813_21 : feeCheck 10813 21 = true := by decide +kernel

private theorem block10834_22 : feeCheck 10834 22 = true := by decide +kernel

private theorem block10813_43 : feeCheck 10813 43 = true := 
  check_join (G:=geometry) (hi:=13384) (picked:=picked) (price:=price)
    (start:=10813) (left:=21) (right:=22) block10813_21 block10834_22

private theorem block10856_21 : feeCheck 10856 21 = true := by decide +kernel

private theorem block10877_22 : feeCheck 10877 22 = true := by decide +kernel

private theorem block10856_43 : feeCheck 10856 43 = true := 
  check_join (G:=geometry) (hi:=13384) (picked:=picked) (price:=price)
    (start:=10856) (left:=21) (right:=22) block10856_21 block10877_22

private theorem block10813_86 : feeCheck 10813 86 = true := 
  check_join (G:=geometry) (hi:=13384) (picked:=picked) (price:=price)
    (start:=10813) (left:=43) (right:=43) block10813_43 block10856_43

private theorem block10899_21 : feeCheck 10899 21 = true := by decide +kernel

private theorem block10920_22 : feeCheck 10920 22 = true := by decide +kernel

private theorem block10899_43 : feeCheck 10899 43 = true := 
  check_join (G:=geometry) (hi:=13384) (picked:=picked) (price:=price)
    (start:=10899) (left:=21) (right:=22) block10899_21 block10920_22

private theorem block10942_21 : feeCheck 10942 21 = true := by decide +kernel

private theorem block10963_22 : feeCheck 10963 22 = true := by decide +kernel

private theorem block10942_43 : feeCheck 10942 43 = true := 
  check_join (G:=geometry) (hi:=13384) (picked:=picked) (price:=price)
    (start:=10942) (left:=21) (right:=22) block10942_21 block10963_22

private theorem block10899_86 : feeCheck 10899 86 = true := 
  check_join (G:=geometry) (hi:=13384) (picked:=picked) (price:=price)
    (start:=10899) (left:=43) (right:=43) block10899_43 block10942_43

private theorem block10813_172 : feeCheck 10813 172 = true := 
  check_join (G:=geometry) (hi:=13384) (picked:=picked) (price:=price)
    (start:=10813) (left:=86) (right:=86) block10813_86 block10899_86

private theorem block10641_344 : feeCheck 10641 344 = true := 
  check_join (G:=geometry) (hi:=13384) (picked:=picked) (price:=price)
    (start:=10641) (left:=172) (right:=172) block10641_172 block10813_172

private theorem block10298_687 : feeCheck 10298 687 = true := 
  check_join (G:=geometry) (hi:=13384) (picked:=picked) (price:=price)
    (start:=10298) (left:=343) (right:=344) block10298_343 block10641_344

private theorem block10985_21 : feeCheck 10985 21 = true := by decide +kernel

private theorem block11006_22 : feeCheck 11006 22 = true := by decide +kernel

private theorem block10985_43 : feeCheck 10985 43 = true := 
  check_join (G:=geometry) (hi:=13384) (picked:=picked) (price:=price)
    (start:=10985) (left:=21) (right:=22) block10985_21 block11006_22

private theorem block11028_21 : feeCheck 11028 21 = true := by decide +kernel

private theorem block11049_22 : feeCheck 11049 22 = true := by decide +kernel

private theorem block11028_43 : feeCheck 11028 43 = true := 
  check_join (G:=geometry) (hi:=13384) (picked:=picked) (price:=price)
    (start:=11028) (left:=21) (right:=22) block11028_21 block11049_22

private theorem block10985_86 : feeCheck 10985 86 = true := 
  check_join (G:=geometry) (hi:=13384) (picked:=picked) (price:=price)
    (start:=10985) (left:=43) (right:=43) block10985_43 block11028_43

private theorem block11071_21 : feeCheck 11071 21 = true := by decide +kernel

private theorem block11092_22 : feeCheck 11092 22 = true := by decide +kernel

private theorem block11071_43 : feeCheck 11071 43 = true := 
  check_join (G:=geometry) (hi:=13384) (picked:=picked) (price:=price)
    (start:=11071) (left:=21) (right:=22) block11071_21 block11092_22

private theorem block11114_21 : feeCheck 11114 21 = true := by decide +kernel

private theorem block11135_22 : feeCheck 11135 22 = true := by decide +kernel

private theorem block11114_43 : feeCheck 11114 43 = true := 
  check_join (G:=geometry) (hi:=13384) (picked:=picked) (price:=price)
    (start:=11114) (left:=21) (right:=22) block11114_21 block11135_22

private theorem block11071_86 : feeCheck 11071 86 = true := 
  check_join (G:=geometry) (hi:=13384) (picked:=picked) (price:=price)
    (start:=11071) (left:=43) (right:=43) block11071_43 block11114_43

private theorem block10985_172 : feeCheck 10985 172 = true := 
  check_join (G:=geometry) (hi:=13384) (picked:=picked) (price:=price)
    (start:=10985) (left:=86) (right:=86) block10985_86 block11071_86

private theorem block11157_21 : feeCheck 11157 21 = true := by decide +kernel

private theorem block11178_22 : feeCheck 11178 22 = true := by decide +kernel

private theorem block11157_43 : feeCheck 11157 43 = true := 
  check_join (G:=geometry) (hi:=13384) (picked:=picked) (price:=price)
    (start:=11157) (left:=21) (right:=22) block11157_21 block11178_22

private theorem block11200_21 : feeCheck 11200 21 = true := by decide +kernel

private theorem block11221_22 : feeCheck 11221 22 = true := by decide +kernel

private theorem block11200_43 : feeCheck 11200 43 = true := 
  check_join (G:=geometry) (hi:=13384) (picked:=picked) (price:=price)
    (start:=11200) (left:=21) (right:=22) block11200_21 block11221_22

private theorem block11157_86 : feeCheck 11157 86 = true := 
  check_join (G:=geometry) (hi:=13384) (picked:=picked) (price:=price)
    (start:=11157) (left:=43) (right:=43) block11157_43 block11200_43

private theorem block11243_21 : feeCheck 11243 21 = true := by decide +kernel

private theorem block11264_22 : feeCheck 11264 22 = true := by decide +kernel

private theorem block11243_43 : feeCheck 11243 43 = true := 
  check_join (G:=geometry) (hi:=13384) (picked:=picked) (price:=price)
    (start:=11243) (left:=21) (right:=22) block11243_21 block11264_22

private theorem block11286_21 : feeCheck 11286 21 = true := by decide +kernel

private theorem block11307_22 : feeCheck 11307 22 = true := by decide +kernel

private theorem block11286_43 : feeCheck 11286 43 = true := 
  check_join (G:=geometry) (hi:=13384) (picked:=picked) (price:=price)
    (start:=11286) (left:=21) (right:=22) block11286_21 block11307_22

private theorem block11243_86 : feeCheck 11243 86 = true := 
  check_join (G:=geometry) (hi:=13384) (picked:=picked) (price:=price)
    (start:=11243) (left:=43) (right:=43) block11243_43 block11286_43

private theorem block11157_172 : feeCheck 11157 172 = true := 
  check_join (G:=geometry) (hi:=13384) (picked:=picked) (price:=price)
    (start:=11157) (left:=86) (right:=86) block11157_86 block11243_86

private theorem block10985_344 : feeCheck 10985 344 = true := 
  check_join (G:=geometry) (hi:=13384) (picked:=picked) (price:=price)
    (start:=10985) (left:=172) (right:=172) block10985_172 block11157_172

private theorem block11329_21 : feeCheck 11329 21 = true := by decide +kernel

private theorem block11350_22 : feeCheck 11350 22 = true := by decide +kernel

private theorem block11329_43 : feeCheck 11329 43 = true := 
  check_join (G:=geometry) (hi:=13384) (picked:=picked) (price:=price)
    (start:=11329) (left:=21) (right:=22) block11329_21 block11350_22

private theorem block11372_21 : feeCheck 11372 21 = true := by decide +kernel

private theorem block11393_22 : feeCheck 11393 22 = true := by decide +kernel

private theorem block11372_43 : feeCheck 11372 43 = true := 
  check_join (G:=geometry) (hi:=13384) (picked:=picked) (price:=price)
    (start:=11372) (left:=21) (right:=22) block11372_21 block11393_22

private theorem block11329_86 : feeCheck 11329 86 = true := 
  check_join (G:=geometry) (hi:=13384) (picked:=picked) (price:=price)
    (start:=11329) (left:=43) (right:=43) block11329_43 block11372_43

private theorem block11415_21 : feeCheck 11415 21 = true := by decide +kernel

private theorem block11436_22 : feeCheck 11436 22 = true := by decide +kernel

private theorem block11415_43 : feeCheck 11415 43 = true := 
  check_join (G:=geometry) (hi:=13384) (picked:=picked) (price:=price)
    (start:=11415) (left:=21) (right:=22) block11415_21 block11436_22

private theorem block11458_21 : feeCheck 11458 21 = true := by decide +kernel

private theorem block11479_22 : feeCheck 11479 22 = true := by decide +kernel

private theorem block11458_43 : feeCheck 11458 43 = true := 
  check_join (G:=geometry) (hi:=13384) (picked:=picked) (price:=price)
    (start:=11458) (left:=21) (right:=22) block11458_21 block11479_22

private theorem block11415_86 : feeCheck 11415 86 = true := 
  check_join (G:=geometry) (hi:=13384) (picked:=picked) (price:=price)
    (start:=11415) (left:=43) (right:=43) block11415_43 block11458_43

private theorem block11329_172 : feeCheck 11329 172 = true := 
  check_join (G:=geometry) (hi:=13384) (picked:=picked) (price:=price)
    (start:=11329) (left:=86) (right:=86) block11329_86 block11415_86

private theorem block11501_21 : feeCheck 11501 21 = true := by decide +kernel

private theorem block11522_22 : feeCheck 11522 22 = true := by decide +kernel

private theorem block11501_43 : feeCheck 11501 43 = true := 
  check_join (G:=geometry) (hi:=13384) (picked:=picked) (price:=price)
    (start:=11501) (left:=21) (right:=22) block11501_21 block11522_22

private theorem block11544_21 : feeCheck 11544 21 = true := by decide +kernel

private theorem block11565_22 : feeCheck 11565 22 = true := by decide +kernel

private theorem block11544_43 : feeCheck 11544 43 = true := 
  check_join (G:=geometry) (hi:=13384) (picked:=picked) (price:=price)
    (start:=11544) (left:=21) (right:=22) block11544_21 block11565_22

private theorem block11501_86 : feeCheck 11501 86 = true := 
  check_join (G:=geometry) (hi:=13384) (picked:=picked) (price:=price)
    (start:=11501) (left:=43) (right:=43) block11501_43 block11544_43

private theorem block11587_21 : feeCheck 11587 21 = true := by decide +kernel

private theorem block11608_22 : feeCheck 11608 22 = true := by decide +kernel

private theorem block11587_43 : feeCheck 11587 43 = true := 
  check_join (G:=geometry) (hi:=13384) (picked:=picked) (price:=price)
    (start:=11587) (left:=21) (right:=22) block11587_21 block11608_22

private theorem block11630_21 : feeCheck 11630 21 = true := by decide +kernel

private theorem block11651_22 : feeCheck 11651 22 = true := by decide +kernel

private theorem block11630_43 : feeCheck 11630 43 = true := 
  check_join (G:=geometry) (hi:=13384) (picked:=picked) (price:=price)
    (start:=11630) (left:=21) (right:=22) block11630_21 block11651_22

private theorem block11587_86 : feeCheck 11587 86 = true := 
  check_join (G:=geometry) (hi:=13384) (picked:=picked) (price:=price)
    (start:=11587) (left:=43) (right:=43) block11587_43 block11630_43

private theorem block11501_172 : feeCheck 11501 172 = true := 
  check_join (G:=geometry) (hi:=13384) (picked:=picked) (price:=price)
    (start:=11501) (left:=86) (right:=86) block11501_86 block11587_86

private theorem block11329_344 : feeCheck 11329 344 = true := 
  check_join (G:=geometry) (hi:=13384) (picked:=picked) (price:=price)
    (start:=11329) (left:=172) (right:=172) block11329_172 block11501_172

private theorem block10985_688 : feeCheck 10985 688 = true := 
  check_join (G:=geometry) (hi:=13384) (picked:=picked) (price:=price)
    (start:=10985) (left:=344) (right:=344) block10985_344 block11329_344

private theorem block10298_1375 : feeCheck 10298 1375 = true := 
  check_join (G:=geometry) (hi:=13384) (picked:=picked) (price:=price)
    (start:=10298) (left:=687) (right:=688) block10298_687 block10985_688

private theorem block11673_21 : feeCheck 11673 21 = true := by decide +kernel

private theorem block11694_21 : feeCheck 11694 21 = true := by decide +kernel

private theorem block11673_42 : feeCheck 11673 42 = true := 
  check_join (G:=geometry) (hi:=13384) (picked:=picked) (price:=price)
    (start:=11673) (left:=21) (right:=21) block11673_21 block11694_21

private theorem block11715_21 : feeCheck 11715 21 = true := by decide +kernel

private theorem block11736_22 : feeCheck 11736 22 = true := by decide +kernel

private theorem block11715_43 : feeCheck 11715 43 = true := 
  check_join (G:=geometry) (hi:=13384) (picked:=picked) (price:=price)
    (start:=11715) (left:=21) (right:=22) block11715_21 block11736_22

private theorem block11673_85 : feeCheck 11673 85 = true := 
  check_join (G:=geometry) (hi:=13384) (picked:=picked) (price:=price)
    (start:=11673) (left:=42) (right:=43) block11673_42 block11715_43

private theorem block11758_21 : feeCheck 11758 21 = true := by decide +kernel

private theorem block11779_22 : feeCheck 11779 22 = true := by decide +kernel

private theorem block11758_43 : feeCheck 11758 43 = true := 
  check_join (G:=geometry) (hi:=13384) (picked:=picked) (price:=price)
    (start:=11758) (left:=21) (right:=22) block11758_21 block11779_22

private theorem block11801_21 : feeCheck 11801 21 = true := by decide +kernel

private theorem block11822_22 : feeCheck 11822 22 = true := by decide +kernel

private theorem block11801_43 : feeCheck 11801 43 = true := 
  check_join (G:=geometry) (hi:=13384) (picked:=picked) (price:=price)
    (start:=11801) (left:=21) (right:=22) block11801_21 block11822_22

private theorem block11758_86 : feeCheck 11758 86 = true := 
  check_join (G:=geometry) (hi:=13384) (picked:=picked) (price:=price)
    (start:=11758) (left:=43) (right:=43) block11758_43 block11801_43

private theorem block11673_171 : feeCheck 11673 171 = true := 
  check_join (G:=geometry) (hi:=13384) (picked:=picked) (price:=price)
    (start:=11673) (left:=85) (right:=86) block11673_85 block11758_86

private theorem block11844_21 : feeCheck 11844 21 = true := by decide +kernel

private theorem block11865_22 : feeCheck 11865 22 = true := by decide +kernel

private theorem block11844_43 : feeCheck 11844 43 = true := 
  check_join (G:=geometry) (hi:=13384) (picked:=picked) (price:=price)
    (start:=11844) (left:=21) (right:=22) block11844_21 block11865_22

private theorem block11887_21 : feeCheck 11887 21 = true := by decide +kernel

private theorem block11908_22 : feeCheck 11908 22 = true := by decide +kernel

private theorem block11887_43 : feeCheck 11887 43 = true := 
  check_join (G:=geometry) (hi:=13384) (picked:=picked) (price:=price)
    (start:=11887) (left:=21) (right:=22) block11887_21 block11908_22

private theorem block11844_86 : feeCheck 11844 86 = true := 
  check_join (G:=geometry) (hi:=13384) (picked:=picked) (price:=price)
    (start:=11844) (left:=43) (right:=43) block11844_43 block11887_43

private theorem block11930_21 : feeCheck 11930 21 = true := by decide +kernel

private theorem block11951_22 : feeCheck 11951 22 = true := by decide +kernel

private theorem block11930_43 : feeCheck 11930 43 = true := 
  check_join (G:=geometry) (hi:=13384) (picked:=picked) (price:=price)
    (start:=11930) (left:=21) (right:=22) block11930_21 block11951_22

private theorem block11973_21 : feeCheck 11973 21 = true := by decide +kernel

private theorem block11994_22 : feeCheck 11994 22 = true := by decide +kernel

private theorem block11973_43 : feeCheck 11973 43 = true := 
  check_join (G:=geometry) (hi:=13384) (picked:=picked) (price:=price)
    (start:=11973) (left:=21) (right:=22) block11973_21 block11994_22

private theorem block11930_86 : feeCheck 11930 86 = true := 
  check_join (G:=geometry) (hi:=13384) (picked:=picked) (price:=price)
    (start:=11930) (left:=43) (right:=43) block11930_43 block11973_43

private theorem block11844_172 : feeCheck 11844 172 = true := 
  check_join (G:=geometry) (hi:=13384) (picked:=picked) (price:=price)
    (start:=11844) (left:=86) (right:=86) block11844_86 block11930_86

private theorem block11673_343 : feeCheck 11673 343 = true := 
  check_join (G:=geometry) (hi:=13384) (picked:=picked) (price:=price)
    (start:=11673) (left:=171) (right:=172) block11673_171 block11844_172

private theorem block12016_21 : feeCheck 12016 21 = true := by decide +kernel

private theorem block12037_22 : feeCheck 12037 22 = true := by decide +kernel

private theorem block12016_43 : feeCheck 12016 43 = true := 
  check_join (G:=geometry) (hi:=13384) (picked:=picked) (price:=price)
    (start:=12016) (left:=21) (right:=22) block12016_21 block12037_22

private theorem block12059_21 : feeCheck 12059 21 = true := by decide +kernel

private theorem block12080_22 : feeCheck 12080 22 = true := by decide +kernel

private theorem block12059_43 : feeCheck 12059 43 = true := 
  check_join (G:=geometry) (hi:=13384) (picked:=picked) (price:=price)
    (start:=12059) (left:=21) (right:=22) block12059_21 block12080_22

private theorem block12016_86 : feeCheck 12016 86 = true := 
  check_join (G:=geometry) (hi:=13384) (picked:=picked) (price:=price)
    (start:=12016) (left:=43) (right:=43) block12016_43 block12059_43

private theorem block12102_21 : feeCheck 12102 21 = true := by decide +kernel

private theorem block12123_22 : feeCheck 12123 22 = true := by decide +kernel

private theorem block12102_43 : feeCheck 12102 43 = true := 
  check_join (G:=geometry) (hi:=13384) (picked:=picked) (price:=price)
    (start:=12102) (left:=21) (right:=22) block12102_21 block12123_22

private theorem block12145_21 : feeCheck 12145 21 = true := by decide +kernel

private theorem block12166_22 : feeCheck 12166 22 = true := by decide +kernel

private theorem block12145_43 : feeCheck 12145 43 = true := 
  check_join (G:=geometry) (hi:=13384) (picked:=picked) (price:=price)
    (start:=12145) (left:=21) (right:=22) block12145_21 block12166_22

private theorem block12102_86 : feeCheck 12102 86 = true := 
  check_join (G:=geometry) (hi:=13384) (picked:=picked) (price:=price)
    (start:=12102) (left:=43) (right:=43) block12102_43 block12145_43

private theorem block12016_172 : feeCheck 12016 172 = true := 
  check_join (G:=geometry) (hi:=13384) (picked:=picked) (price:=price)
    (start:=12016) (left:=86) (right:=86) block12016_86 block12102_86

private theorem block12188_21 : feeCheck 12188 21 = true := by decide +kernel

private theorem block12209_22 : feeCheck 12209 22 = true := by decide +kernel

private theorem block12188_43 : feeCheck 12188 43 = true := 
  check_join (G:=geometry) (hi:=13384) (picked:=picked) (price:=price)
    (start:=12188) (left:=21) (right:=22) block12188_21 block12209_22

private theorem block12231_21 : feeCheck 12231 21 = true := by decide +kernel

private theorem block12252_22 : feeCheck 12252 22 = true := by decide +kernel

private theorem block12231_43 : feeCheck 12231 43 = true := 
  check_join (G:=geometry) (hi:=13384) (picked:=picked) (price:=price)
    (start:=12231) (left:=21) (right:=22) block12231_21 block12252_22

private theorem block12188_86 : feeCheck 12188 86 = true := 
  check_join (G:=geometry) (hi:=13384) (picked:=picked) (price:=price)
    (start:=12188) (left:=43) (right:=43) block12188_43 block12231_43

private theorem block12274_21 : feeCheck 12274 21 = true := by decide +kernel

private theorem block12295_22 : feeCheck 12295 22 = true := by decide +kernel

private theorem block12274_43 : feeCheck 12274 43 = true := 
  check_join (G:=geometry) (hi:=13384) (picked:=picked) (price:=price)
    (start:=12274) (left:=21) (right:=22) block12274_21 block12295_22

private theorem block12317_21 : feeCheck 12317 21 = true := by decide +kernel

private theorem block12338_22 : feeCheck 12338 22 = true := by decide +kernel

private theorem block12317_43 : feeCheck 12317 43 = true := 
  check_join (G:=geometry) (hi:=13384) (picked:=picked) (price:=price)
    (start:=12317) (left:=21) (right:=22) block12317_21 block12338_22

private theorem block12274_86 : feeCheck 12274 86 = true := 
  check_join (G:=geometry) (hi:=13384) (picked:=picked) (price:=price)
    (start:=12274) (left:=43) (right:=43) block12274_43 block12317_43

private theorem block12188_172 : feeCheck 12188 172 = true := 
  check_join (G:=geometry) (hi:=13384) (picked:=picked) (price:=price)
    (start:=12188) (left:=86) (right:=86) block12188_86 block12274_86

private theorem block12016_344 : feeCheck 12016 344 = true := 
  check_join (G:=geometry) (hi:=13384) (picked:=picked) (price:=price)
    (start:=12016) (left:=172) (right:=172) block12016_172 block12188_172

private theorem block11673_687 : feeCheck 11673 687 = true := 
  check_join (G:=geometry) (hi:=13384) (picked:=picked) (price:=price)
    (start:=11673) (left:=343) (right:=344) block11673_343 block12016_344

private theorem block12360_21 : feeCheck 12360 21 = true := by decide +kernel

private theorem block12381_22 : feeCheck 12381 22 = true := by decide +kernel

private theorem block12360_43 : feeCheck 12360 43 = true := 
  check_join (G:=geometry) (hi:=13384) (picked:=picked) (price:=price)
    (start:=12360) (left:=21) (right:=22) block12360_21 block12381_22

private theorem block12403_21 : feeCheck 12403 21 = true := by decide +kernel

private theorem block12424_22 : feeCheck 12424 22 = true := by decide +kernel

private theorem block12403_43 : feeCheck 12403 43 = true := 
  check_join (G:=geometry) (hi:=13384) (picked:=picked) (price:=price)
    (start:=12403) (left:=21) (right:=22) block12403_21 block12424_22

private theorem block12360_86 : feeCheck 12360 86 = true := 
  check_join (G:=geometry) (hi:=13384) (picked:=picked) (price:=price)
    (start:=12360) (left:=43) (right:=43) block12360_43 block12403_43

private theorem block12446_21 : feeCheck 12446 21 = true := by decide +kernel

private theorem block12467_22 : feeCheck 12467 22 = true := by decide +kernel

private theorem block12446_43 : feeCheck 12446 43 = true := 
  check_join (G:=geometry) (hi:=13384) (picked:=picked) (price:=price)
    (start:=12446) (left:=21) (right:=22) block12446_21 block12467_22

private theorem block12489_21 : feeCheck 12489 21 = true := by decide +kernel

private theorem block12510_22 : feeCheck 12510 22 = true := by decide +kernel

private theorem block12489_43 : feeCheck 12489 43 = true := 
  check_join (G:=geometry) (hi:=13384) (picked:=picked) (price:=price)
    (start:=12489) (left:=21) (right:=22) block12489_21 block12510_22

private theorem block12446_86 : feeCheck 12446 86 = true := 
  check_join (G:=geometry) (hi:=13384) (picked:=picked) (price:=price)
    (start:=12446) (left:=43) (right:=43) block12446_43 block12489_43

private theorem block12360_172 : feeCheck 12360 172 = true := 
  check_join (G:=geometry) (hi:=13384) (picked:=picked) (price:=price)
    (start:=12360) (left:=86) (right:=86) block12360_86 block12446_86

private theorem block12532_21 : feeCheck 12532 21 = true := by decide +kernel

private theorem block12553_22 : feeCheck 12553 22 = true := by decide +kernel

private theorem block12532_43 : feeCheck 12532 43 = true := 
  check_join (G:=geometry) (hi:=13384) (picked:=picked) (price:=price)
    (start:=12532) (left:=21) (right:=22) block12532_21 block12553_22

private theorem block12575_21 : feeCheck 12575 21 = true := by decide +kernel

private theorem block12596_22 : feeCheck 12596 22 = true := by decide +kernel

private theorem block12575_43 : feeCheck 12575 43 = true := 
  check_join (G:=geometry) (hi:=13384) (picked:=picked) (price:=price)
    (start:=12575) (left:=21) (right:=22) block12575_21 block12596_22

private theorem block12532_86 : feeCheck 12532 86 = true := 
  check_join (G:=geometry) (hi:=13384) (picked:=picked) (price:=price)
    (start:=12532) (left:=43) (right:=43) block12532_43 block12575_43

private theorem block12618_21 : feeCheck 12618 21 = true := by decide +kernel

private theorem block12639_22 : feeCheck 12639 22 = true := by decide +kernel

private theorem block12618_43 : feeCheck 12618 43 = true := 
  check_join (G:=geometry) (hi:=13384) (picked:=picked) (price:=price)
    (start:=12618) (left:=21) (right:=22) block12618_21 block12639_22

private theorem block12661_21 : feeCheck 12661 21 = true := by decide +kernel

private theorem block12682_22 : feeCheck 12682 22 = true := by decide +kernel

private theorem block12661_43 : feeCheck 12661 43 = true := 
  check_join (G:=geometry) (hi:=13384) (picked:=picked) (price:=price)
    (start:=12661) (left:=21) (right:=22) block12661_21 block12682_22

private theorem block12618_86 : feeCheck 12618 86 = true := 
  check_join (G:=geometry) (hi:=13384) (picked:=picked) (price:=price)
    (start:=12618) (left:=43) (right:=43) block12618_43 block12661_43

private theorem block12532_172 : feeCheck 12532 172 = true := 
  check_join (G:=geometry) (hi:=13384) (picked:=picked) (price:=price)
    (start:=12532) (left:=86) (right:=86) block12532_86 block12618_86

private theorem block12360_344 : feeCheck 12360 344 = true := 
  check_join (G:=geometry) (hi:=13384) (picked:=picked) (price:=price)
    (start:=12360) (left:=172) (right:=172) block12360_172 block12532_172

private theorem block12704_21 : feeCheck 12704 21 = true := by decide +kernel

private theorem block12725_22 : feeCheck 12725 22 = true := by decide +kernel

private theorem block12704_43 : feeCheck 12704 43 = true := 
  check_join (G:=geometry) (hi:=13384) (picked:=picked) (price:=price)
    (start:=12704) (left:=21) (right:=22) block12704_21 block12725_22

private theorem block12747_21 : feeCheck 12747 21 = true := by decide +kernel

private theorem block12768_22 : feeCheck 12768 22 = true := by decide +kernel

private theorem block12747_43 : feeCheck 12747 43 = true := 
  check_join (G:=geometry) (hi:=13384) (picked:=picked) (price:=price)
    (start:=12747) (left:=21) (right:=22) block12747_21 block12768_22

private theorem block12704_86 : feeCheck 12704 86 = true := 
  check_join (G:=geometry) (hi:=13384) (picked:=picked) (price:=price)
    (start:=12704) (left:=43) (right:=43) block12704_43 block12747_43

private theorem block12790_21 : feeCheck 12790 21 = true := by decide +kernel

private theorem block12811_22 : feeCheck 12811 22 = true := by decide +kernel

private theorem block12790_43 : feeCheck 12790 43 = true := 
  check_join (G:=geometry) (hi:=13384) (picked:=picked) (price:=price)
    (start:=12790) (left:=21) (right:=22) block12790_21 block12811_22

private theorem block12833_21 : feeCheck 12833 21 = true := by decide +kernel

private theorem block12854_22 : feeCheck 12854 22 = true := by decide +kernel

private theorem block12833_43 : feeCheck 12833 43 = true := 
  check_join (G:=geometry) (hi:=13384) (picked:=picked) (price:=price)
    (start:=12833) (left:=21) (right:=22) block12833_21 block12854_22

private theorem block12790_86 : feeCheck 12790 86 = true := 
  check_join (G:=geometry) (hi:=13384) (picked:=picked) (price:=price)
    (start:=12790) (left:=43) (right:=43) block12790_43 block12833_43

private theorem block12704_172 : feeCheck 12704 172 = true := 
  check_join (G:=geometry) (hi:=13384) (picked:=picked) (price:=price)
    (start:=12704) (left:=86) (right:=86) block12704_86 block12790_86

private theorem block12876_21 : feeCheck 12876 21 = true := by decide +kernel

private theorem block12897_22 : feeCheck 12897 22 = true := by decide +kernel

private theorem block12876_43 : feeCheck 12876 43 = true := 
  check_join (G:=geometry) (hi:=13384) (picked:=picked) (price:=price)
    (start:=12876) (left:=21) (right:=22) block12876_21 block12897_22

private theorem block12919_21 : feeCheck 12919 21 = true := by decide +kernel

private theorem block12940_22 : feeCheck 12940 22 = true := by decide +kernel

private theorem block12919_43 : feeCheck 12919 43 = true := 
  check_join (G:=geometry) (hi:=13384) (picked:=picked) (price:=price)
    (start:=12919) (left:=21) (right:=22) block12919_21 block12940_22

private theorem block12876_86 : feeCheck 12876 86 = true := 
  check_join (G:=geometry) (hi:=13384) (picked:=picked) (price:=price)
    (start:=12876) (left:=43) (right:=43) block12876_43 block12919_43

private theorem block12962_21 : feeCheck 12962 21 = true := by decide +kernel

private theorem block12983_22 : feeCheck 12983 22 = true := by decide +kernel

private theorem block12962_43 : feeCheck 12962 43 = true := 
  check_join (G:=geometry) (hi:=13384) (picked:=picked) (price:=price)
    (start:=12962) (left:=21) (right:=22) block12962_21 block12983_22

private theorem block13005_21 : feeCheck 13005 21 = true := by decide +kernel

private theorem block13026_22 : feeCheck 13026 22 = true := by decide +kernel

private theorem block13005_43 : feeCheck 13005 43 = true := 
  check_join (G:=geometry) (hi:=13384) (picked:=picked) (price:=price)
    (start:=13005) (left:=21) (right:=22) block13005_21 block13026_22

private theorem block12962_86 : feeCheck 12962 86 = true := 
  check_join (G:=geometry) (hi:=13384) (picked:=picked) (price:=price)
    (start:=12962) (left:=43) (right:=43) block12962_43 block13005_43

private theorem block12876_172 : feeCheck 12876 172 = true := 
  check_join (G:=geometry) (hi:=13384) (picked:=picked) (price:=price)
    (start:=12876) (left:=86) (right:=86) block12876_86 block12962_86

private theorem block12704_344 : feeCheck 12704 344 = true := 
  check_join (G:=geometry) (hi:=13384) (picked:=picked) (price:=price)
    (start:=12704) (left:=172) (right:=172) block12704_172 block12876_172

private theorem block12360_688 : feeCheck 12360 688 = true := 
  check_join (G:=geometry) (hi:=13384) (picked:=picked) (price:=price)
    (start:=12360) (left:=344) (right:=344) block12360_344 block12704_344

private theorem block11673_1375 : feeCheck 11673 1375 = true := 
  check_join (G:=geometry) (hi:=13384) (picked:=picked) (price:=price)
    (start:=11673) (left:=687) (right:=688) block11673_687 block12360_688

private theorem block10298_2750 : feeCheck 10298 2750 = true := 
  check_join (G:=geometry) (hi:=13384) (picked:=picked) (price:=price)
    (start:=10298) (left:=1375) (right:=1375) block10298_1375 block11673_1375

private theorem block7548_5500 : feeCheck 7548 5500 = true := 
  check_join (G:=geometry) (hi:=13384) (picked:=picked) (price:=price)
    (start:=7548) (left:=2750) (right:=2750) block7548_2750 block10298_2750

private theorem block2048_11000 : feeCheck 2048 11000 = true := 
  check_join (G:=geometry) (hi:=13384) (picked:=picked) (price:=price)
    (start:=2048) (left:=5500) (right:=5500) block2048_5500 block7548_5500

theorem checked : feeCheck 2048 11000 = true := block2048_11000

end OppermannP2.HalfJoint.ThirdRefined
