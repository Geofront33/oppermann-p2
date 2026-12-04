import OppermannP2.HalfJointSecondRefinedPrices

namespace OppermannP2.HalfJoint.SecondRefined

open RefinedFamily

set_option Elab.async false
set_option maxRecDepth 50000
set_option maxHeartbeats 0

private theorem block2048_21 : feeCheck 2048 21 = true := by decide +kernel

private theorem block2069_21 : feeCheck 2069 21 = true := by decide +kernel

private theorem block2048_42 : feeCheck 2048 42 = true := 
  check_join (G:=geometry) (hi:=13256) (picked:=picked) (price:=price)
    (start:=2048) (left:=21) (right:=21) block2048_21 block2069_21

private theorem block2090_21 : feeCheck 2090 21 = true := by decide +kernel

private theorem block2111_21 : feeCheck 2111 21 = true := by decide +kernel

private theorem block2090_42 : feeCheck 2090 42 = true := 
  check_join (G:=geometry) (hi:=13256) (picked:=picked) (price:=price)
    (start:=2090) (left:=21) (right:=21) block2090_21 block2111_21

private theorem block2048_84 : feeCheck 2048 84 = true := 
  check_join (G:=geometry) (hi:=13256) (picked:=picked) (price:=price)
    (start:=2048) (left:=42) (right:=42) block2048_42 block2090_42

private theorem block2132_21 : feeCheck 2132 21 = true := by decide +kernel

private theorem block2153_21 : feeCheck 2153 21 = true := by decide +kernel

private theorem block2132_42 : feeCheck 2132 42 = true := 
  check_join (G:=geometry) (hi:=13256) (picked:=picked) (price:=price)
    (start:=2132) (left:=21) (right:=21) block2132_21 block2153_21

private theorem block2174_21 : feeCheck 2174 21 = true := by decide +kernel

private theorem block2195_22 : feeCheck 2195 22 = true := by decide +kernel

private theorem block2174_43 : feeCheck 2174 43 = true := 
  check_join (G:=geometry) (hi:=13256) (picked:=picked) (price:=price)
    (start:=2174) (left:=21) (right:=22) block2174_21 block2195_22

private theorem block2132_85 : feeCheck 2132 85 = true := 
  check_join (G:=geometry) (hi:=13256) (picked:=picked) (price:=price)
    (start:=2132) (left:=42) (right:=43) block2132_42 block2174_43

private theorem block2048_169 : feeCheck 2048 169 = true := 
  check_join (G:=geometry) (hi:=13256) (picked:=picked) (price:=price)
    (start:=2048) (left:=84) (right:=85) block2048_84 block2132_85

private theorem block2217_21 : feeCheck 2217 21 = true := by decide +kernel

private theorem block2238_21 : feeCheck 2238 21 = true := by decide +kernel

private theorem block2217_42 : feeCheck 2217 42 = true := 
  check_join (G:=geometry) (hi:=13256) (picked:=picked) (price:=price)
    (start:=2217) (left:=21) (right:=21) block2217_21 block2238_21

private theorem block2259_21 : feeCheck 2259 21 = true := by decide +kernel

private theorem block2280_22 : feeCheck 2280 22 = true := by decide +kernel

private theorem block2259_43 : feeCheck 2259 43 = true := 
  check_join (G:=geometry) (hi:=13256) (picked:=picked) (price:=price)
    (start:=2259) (left:=21) (right:=22) block2259_21 block2280_22

private theorem block2217_85 : feeCheck 2217 85 = true := 
  check_join (G:=geometry) (hi:=13256) (picked:=picked) (price:=price)
    (start:=2217) (left:=42) (right:=43) block2217_42 block2259_43

private theorem block2302_21 : feeCheck 2302 21 = true := by decide +kernel

private theorem block2323_21 : feeCheck 2323 21 = true := by decide +kernel

private theorem block2302_42 : feeCheck 2302 42 = true := 
  check_join (G:=geometry) (hi:=13256) (picked:=picked) (price:=price)
    (start:=2302) (left:=21) (right:=21) block2302_21 block2323_21

private theorem block2344_21 : feeCheck 2344 21 = true := by decide +kernel

private theorem block2365_22 : feeCheck 2365 22 = true := by decide +kernel

private theorem block2344_43 : feeCheck 2344 43 = true := 
  check_join (G:=geometry) (hi:=13256) (picked:=picked) (price:=price)
    (start:=2344) (left:=21) (right:=22) block2344_21 block2365_22

private theorem block2302_85 : feeCheck 2302 85 = true := 
  check_join (G:=geometry) (hi:=13256) (picked:=picked) (price:=price)
    (start:=2302) (left:=42) (right:=43) block2302_42 block2344_43

private theorem block2217_170 : feeCheck 2217 170 = true := 
  check_join (G:=geometry) (hi:=13256) (picked:=picked) (price:=price)
    (start:=2217) (left:=85) (right:=85) block2217_85 block2302_85

private theorem block2048_339 : feeCheck 2048 339 = true := 
  check_join (G:=geometry) (hi:=13256) (picked:=picked) (price:=price)
    (start:=2048) (left:=169) (right:=170) block2048_169 block2217_170

private theorem block2387_21 : feeCheck 2387 21 = true := by decide +kernel

private theorem block2408_21 : feeCheck 2408 21 = true := by decide +kernel

private theorem block2387_42 : feeCheck 2387 42 = true := 
  check_join (G:=geometry) (hi:=13256) (picked:=picked) (price:=price)
    (start:=2387) (left:=21) (right:=21) block2387_21 block2408_21

private theorem block2429_21 : feeCheck 2429 21 = true := by decide +kernel

private theorem block2450_22 : feeCheck 2450 22 = true := by decide +kernel

private theorem block2429_43 : feeCheck 2429 43 = true := 
  check_join (G:=geometry) (hi:=13256) (picked:=picked) (price:=price)
    (start:=2429) (left:=21) (right:=22) block2429_21 block2450_22

private theorem block2387_85 : feeCheck 2387 85 = true := 
  check_join (G:=geometry) (hi:=13256) (picked:=picked) (price:=price)
    (start:=2387) (left:=42) (right:=43) block2387_42 block2429_43

private theorem block2472_21 : feeCheck 2472 21 = true := by decide +kernel

private theorem block2493_21 : feeCheck 2493 21 = true := by decide +kernel

private theorem block2472_42 : feeCheck 2472 42 = true := 
  check_join (G:=geometry) (hi:=13256) (picked:=picked) (price:=price)
    (start:=2472) (left:=21) (right:=21) block2472_21 block2493_21

private theorem block2514_21 : feeCheck 2514 21 = true := by decide +kernel

private theorem block2535_22 : feeCheck 2535 22 = true := by decide +kernel

private theorem block2514_43 : feeCheck 2514 43 = true := 
  check_join (G:=geometry) (hi:=13256) (picked:=picked) (price:=price)
    (start:=2514) (left:=21) (right:=22) block2514_21 block2535_22

private theorem block2472_85 : feeCheck 2472 85 = true := 
  check_join (G:=geometry) (hi:=13256) (picked:=picked) (price:=price)
    (start:=2472) (left:=42) (right:=43) block2472_42 block2514_43

private theorem block2387_170 : feeCheck 2387 170 = true := 
  check_join (G:=geometry) (hi:=13256) (picked:=picked) (price:=price)
    (start:=2387) (left:=85) (right:=85) block2387_85 block2472_85

private theorem block2557_21 : feeCheck 2557 21 = true := by decide +kernel

private theorem block2578_21 : feeCheck 2578 21 = true := by decide +kernel

private theorem block2557_42 : feeCheck 2557 42 = true := 
  check_join (G:=geometry) (hi:=13256) (picked:=picked) (price:=price)
    (start:=2557) (left:=21) (right:=21) block2557_21 block2578_21

private theorem block2599_21 : feeCheck 2599 21 = true := by decide +kernel

private theorem block2620_22 : feeCheck 2620 22 = true := by decide +kernel

private theorem block2599_43 : feeCheck 2599 43 = true := 
  check_join (G:=geometry) (hi:=13256) (picked:=picked) (price:=price)
    (start:=2599) (left:=21) (right:=22) block2599_21 block2620_22

private theorem block2557_85 : feeCheck 2557 85 = true := 
  check_join (G:=geometry) (hi:=13256) (picked:=picked) (price:=price)
    (start:=2557) (left:=42) (right:=43) block2557_42 block2599_43

private theorem block2642_21 : feeCheck 2642 21 = true := by decide +kernel

private theorem block2663_21 : feeCheck 2663 21 = true := by decide +kernel

private theorem block2642_42 : feeCheck 2642 42 = true := 
  check_join (G:=geometry) (hi:=13256) (picked:=picked) (price:=price)
    (start:=2642) (left:=21) (right:=21) block2642_21 block2663_21

private theorem block2684_21 : feeCheck 2684 21 = true := by decide +kernel

private theorem block2705_22 : feeCheck 2705 22 = true := by decide +kernel

private theorem block2684_43 : feeCheck 2684 43 = true := 
  check_join (G:=geometry) (hi:=13256) (picked:=picked) (price:=price)
    (start:=2684) (left:=21) (right:=22) block2684_21 block2705_22

private theorem block2642_85 : feeCheck 2642 85 = true := 
  check_join (G:=geometry) (hi:=13256) (picked:=picked) (price:=price)
    (start:=2642) (left:=42) (right:=43) block2642_42 block2684_43

private theorem block2557_170 : feeCheck 2557 170 = true := 
  check_join (G:=geometry) (hi:=13256) (picked:=picked) (price:=price)
    (start:=2557) (left:=85) (right:=85) block2557_85 block2642_85

private theorem block2387_340 : feeCheck 2387 340 = true := 
  check_join (G:=geometry) (hi:=13256) (picked:=picked) (price:=price)
    (start:=2387) (left:=170) (right:=170) block2387_170 block2557_170

private theorem block2048_679 : feeCheck 2048 679 = true := 
  check_join (G:=geometry) (hi:=13256) (picked:=picked) (price:=price)
    (start:=2048) (left:=339) (right:=340) block2048_339 block2387_340

private theorem block2727_21 : feeCheck 2727 21 = true := by decide +kernel

private theorem block2748_21 : feeCheck 2748 21 = true := by decide +kernel

private theorem block2727_42 : feeCheck 2727 42 = true := 
  check_join (G:=geometry) (hi:=13256) (picked:=picked) (price:=price)
    (start:=2727) (left:=21) (right:=21) block2727_21 block2748_21

private theorem block2769_21 : feeCheck 2769 21 = true := by decide +kernel

private theorem block2790_22 : feeCheck 2790 22 = true := by decide +kernel

private theorem block2769_43 : feeCheck 2769 43 = true := 
  check_join (G:=geometry) (hi:=13256) (picked:=picked) (price:=price)
    (start:=2769) (left:=21) (right:=22) block2769_21 block2790_22

private theorem block2727_85 : feeCheck 2727 85 = true := 
  check_join (G:=geometry) (hi:=13256) (picked:=picked) (price:=price)
    (start:=2727) (left:=42) (right:=43) block2727_42 block2769_43

private theorem block2812_21 : feeCheck 2812 21 = true := by decide +kernel

private theorem block2833_21 : feeCheck 2833 21 = true := by decide +kernel

private theorem block2812_42 : feeCheck 2812 42 = true := 
  check_join (G:=geometry) (hi:=13256) (picked:=picked) (price:=price)
    (start:=2812) (left:=21) (right:=21) block2812_21 block2833_21

private theorem block2854_21 : feeCheck 2854 21 = true := by decide +kernel

private theorem block2875_22 : feeCheck 2875 22 = true := by decide +kernel

private theorem block2854_43 : feeCheck 2854 43 = true := 
  check_join (G:=geometry) (hi:=13256) (picked:=picked) (price:=price)
    (start:=2854) (left:=21) (right:=22) block2854_21 block2875_22

private theorem block2812_85 : feeCheck 2812 85 = true := 
  check_join (G:=geometry) (hi:=13256) (picked:=picked) (price:=price)
    (start:=2812) (left:=42) (right:=43) block2812_42 block2854_43

private theorem block2727_170 : feeCheck 2727 170 = true := 
  check_join (G:=geometry) (hi:=13256) (picked:=picked) (price:=price)
    (start:=2727) (left:=85) (right:=85) block2727_85 block2812_85

private theorem block2897_21 : feeCheck 2897 21 = true := by decide +kernel

private theorem block2918_21 : feeCheck 2918 21 = true := by decide +kernel

private theorem block2897_42 : feeCheck 2897 42 = true := 
  check_join (G:=geometry) (hi:=13256) (picked:=picked) (price:=price)
    (start:=2897) (left:=21) (right:=21) block2897_21 block2918_21

private theorem block2939_21 : feeCheck 2939 21 = true := by decide +kernel

private theorem block2960_22 : feeCheck 2960 22 = true := by decide +kernel

private theorem block2939_43 : feeCheck 2939 43 = true := 
  check_join (G:=geometry) (hi:=13256) (picked:=picked) (price:=price)
    (start:=2939) (left:=21) (right:=22) block2939_21 block2960_22

private theorem block2897_85 : feeCheck 2897 85 = true := 
  check_join (G:=geometry) (hi:=13256) (picked:=picked) (price:=price)
    (start:=2897) (left:=42) (right:=43) block2897_42 block2939_43

private theorem block2982_21 : feeCheck 2982 21 = true := by decide +kernel

private theorem block3003_21 : feeCheck 3003 21 = true := by decide +kernel

private theorem block2982_42 : feeCheck 2982 42 = true := 
  check_join (G:=geometry) (hi:=13256) (picked:=picked) (price:=price)
    (start:=2982) (left:=21) (right:=21) block2982_21 block3003_21

private theorem block3024_21 : feeCheck 3024 21 = true := by decide +kernel

private theorem block3045_22 : feeCheck 3045 22 = true := by decide +kernel

private theorem block3024_43 : feeCheck 3024 43 = true := 
  check_join (G:=geometry) (hi:=13256) (picked:=picked) (price:=price)
    (start:=3024) (left:=21) (right:=22) block3024_21 block3045_22

private theorem block2982_85 : feeCheck 2982 85 = true := 
  check_join (G:=geometry) (hi:=13256) (picked:=picked) (price:=price)
    (start:=2982) (left:=42) (right:=43) block2982_42 block3024_43

private theorem block2897_170 : feeCheck 2897 170 = true := 
  check_join (G:=geometry) (hi:=13256) (picked:=picked) (price:=price)
    (start:=2897) (left:=85) (right:=85) block2897_85 block2982_85

private theorem block2727_340 : feeCheck 2727 340 = true := 
  check_join (G:=geometry) (hi:=13256) (picked:=picked) (price:=price)
    (start:=2727) (left:=170) (right:=170) block2727_170 block2897_170

private theorem block3067_21 : feeCheck 3067 21 = true := by decide +kernel

private theorem block3088_21 : feeCheck 3088 21 = true := by decide +kernel

private theorem block3067_42 : feeCheck 3067 42 = true := 
  check_join (G:=geometry) (hi:=13256) (picked:=picked) (price:=price)
    (start:=3067) (left:=21) (right:=21) block3067_21 block3088_21

private theorem block3109_21 : feeCheck 3109 21 = true := by decide +kernel

private theorem block3130_22 : feeCheck 3130 22 = true := by decide +kernel

private theorem block3109_43 : feeCheck 3109 43 = true := 
  check_join (G:=geometry) (hi:=13256) (picked:=picked) (price:=price)
    (start:=3109) (left:=21) (right:=22) block3109_21 block3130_22

private theorem block3067_85 : feeCheck 3067 85 = true := 
  check_join (G:=geometry) (hi:=13256) (picked:=picked) (price:=price)
    (start:=3067) (left:=42) (right:=43) block3067_42 block3109_43

private theorem block3152_21 : feeCheck 3152 21 = true := by decide +kernel

private theorem block3173_21 : feeCheck 3173 21 = true := by decide +kernel

private theorem block3152_42 : feeCheck 3152 42 = true := 
  check_join (G:=geometry) (hi:=13256) (picked:=picked) (price:=price)
    (start:=3152) (left:=21) (right:=21) block3152_21 block3173_21

private theorem block3194_21 : feeCheck 3194 21 = true := by decide +kernel

private theorem block3215_22 : feeCheck 3215 22 = true := by decide +kernel

private theorem block3194_43 : feeCheck 3194 43 = true := 
  check_join (G:=geometry) (hi:=13256) (picked:=picked) (price:=price)
    (start:=3194) (left:=21) (right:=22) block3194_21 block3215_22

private theorem block3152_85 : feeCheck 3152 85 = true := 
  check_join (G:=geometry) (hi:=13256) (picked:=picked) (price:=price)
    (start:=3152) (left:=42) (right:=43) block3152_42 block3194_43

private theorem block3067_170 : feeCheck 3067 170 = true := 
  check_join (G:=geometry) (hi:=13256) (picked:=picked) (price:=price)
    (start:=3067) (left:=85) (right:=85) block3067_85 block3152_85

private theorem block3237_21 : feeCheck 3237 21 = true := by decide +kernel

private theorem block3258_21 : feeCheck 3258 21 = true := by decide +kernel

private theorem block3237_42 : feeCheck 3237 42 = true := 
  check_join (G:=geometry) (hi:=13256) (picked:=picked) (price:=price)
    (start:=3237) (left:=21) (right:=21) block3237_21 block3258_21

private theorem block3279_21 : feeCheck 3279 21 = true := by decide +kernel

private theorem block3300_22 : feeCheck 3300 22 = true := by decide +kernel

private theorem block3279_43 : feeCheck 3279 43 = true := 
  check_join (G:=geometry) (hi:=13256) (picked:=picked) (price:=price)
    (start:=3279) (left:=21) (right:=22) block3279_21 block3300_22

private theorem block3237_85 : feeCheck 3237 85 = true := 
  check_join (G:=geometry) (hi:=13256) (picked:=picked) (price:=price)
    (start:=3237) (left:=42) (right:=43) block3237_42 block3279_43

private theorem block3322_21 : feeCheck 3322 21 = true := by decide +kernel

private theorem block3343_21 : feeCheck 3343 21 = true := by decide +kernel

private theorem block3322_42 : feeCheck 3322 42 = true := 
  check_join (G:=geometry) (hi:=13256) (picked:=picked) (price:=price)
    (start:=3322) (left:=21) (right:=21) block3322_21 block3343_21

private theorem block3364_21 : feeCheck 3364 21 = true := by decide +kernel

private theorem block3385_22 : feeCheck 3385 22 = true := by decide +kernel

private theorem block3364_43 : feeCheck 3364 43 = true := 
  check_join (G:=geometry) (hi:=13256) (picked:=picked) (price:=price)
    (start:=3364) (left:=21) (right:=22) block3364_21 block3385_22

private theorem block3322_85 : feeCheck 3322 85 = true := 
  check_join (G:=geometry) (hi:=13256) (picked:=picked) (price:=price)
    (start:=3322) (left:=42) (right:=43) block3322_42 block3364_43

private theorem block3237_170 : feeCheck 3237 170 = true := 
  check_join (G:=geometry) (hi:=13256) (picked:=picked) (price:=price)
    (start:=3237) (left:=85) (right:=85) block3237_85 block3322_85

private theorem block3067_340 : feeCheck 3067 340 = true := 
  check_join (G:=geometry) (hi:=13256) (picked:=picked) (price:=price)
    (start:=3067) (left:=170) (right:=170) block3067_170 block3237_170

private theorem block2727_680 : feeCheck 2727 680 = true := 
  check_join (G:=geometry) (hi:=13256) (picked:=picked) (price:=price)
    (start:=2727) (left:=340) (right:=340) block2727_340 block3067_340

private theorem block2048_1359 : feeCheck 2048 1359 = true := 
  check_join (G:=geometry) (hi:=13256) (picked:=picked) (price:=price)
    (start:=2048) (left:=679) (right:=680) block2048_679 block2727_680

private theorem block3407_21 : feeCheck 3407 21 = true := by decide +kernel

private theorem block3428_21 : feeCheck 3428 21 = true := by decide +kernel

private theorem block3407_42 : feeCheck 3407 42 = true := 
  check_join (G:=geometry) (hi:=13256) (picked:=picked) (price:=price)
    (start:=3407) (left:=21) (right:=21) block3407_21 block3428_21

private theorem block3449_21 : feeCheck 3449 21 = true := by decide +kernel

private theorem block3470_21 : feeCheck 3470 21 = true := by decide +kernel

private theorem block3449_42 : feeCheck 3449 42 = true := 
  check_join (G:=geometry) (hi:=13256) (picked:=picked) (price:=price)
    (start:=3449) (left:=21) (right:=21) block3449_21 block3470_21

private theorem block3407_84 : feeCheck 3407 84 = true := 
  check_join (G:=geometry) (hi:=13256) (picked:=picked) (price:=price)
    (start:=3407) (left:=42) (right:=42) block3407_42 block3449_42

private theorem block3491_21 : feeCheck 3491 21 = true := by decide +kernel

private theorem block3512_21 : feeCheck 3512 21 = true := by decide +kernel

private theorem block3491_42 : feeCheck 3491 42 = true := 
  check_join (G:=geometry) (hi:=13256) (picked:=picked) (price:=price)
    (start:=3491) (left:=21) (right:=21) block3491_21 block3512_21

private theorem block3533_21 : feeCheck 3533 21 = true := by decide +kernel

private theorem block3554_22 : feeCheck 3554 22 = true := by decide +kernel

private theorem block3533_43 : feeCheck 3533 43 = true := 
  check_join (G:=geometry) (hi:=13256) (picked:=picked) (price:=price)
    (start:=3533) (left:=21) (right:=22) block3533_21 block3554_22

private theorem block3491_85 : feeCheck 3491 85 = true := 
  check_join (G:=geometry) (hi:=13256) (picked:=picked) (price:=price)
    (start:=3491) (left:=42) (right:=43) block3491_42 block3533_43

private theorem block3407_169 : feeCheck 3407 169 = true := 
  check_join (G:=geometry) (hi:=13256) (picked:=picked) (price:=price)
    (start:=3407) (left:=84) (right:=85) block3407_84 block3491_85

private theorem block3576_21 : feeCheck 3576 21 = true := by decide +kernel

private theorem block3597_21 : feeCheck 3597 21 = true := by decide +kernel

private theorem block3576_42 : feeCheck 3576 42 = true := 
  check_join (G:=geometry) (hi:=13256) (picked:=picked) (price:=price)
    (start:=3576) (left:=21) (right:=21) block3576_21 block3597_21

private theorem block3618_21 : feeCheck 3618 21 = true := by decide +kernel

private theorem block3639_22 : feeCheck 3639 22 = true := by decide +kernel

private theorem block3618_43 : feeCheck 3618 43 = true := 
  check_join (G:=geometry) (hi:=13256) (picked:=picked) (price:=price)
    (start:=3618) (left:=21) (right:=22) block3618_21 block3639_22

private theorem block3576_85 : feeCheck 3576 85 = true := 
  check_join (G:=geometry) (hi:=13256) (picked:=picked) (price:=price)
    (start:=3576) (left:=42) (right:=43) block3576_42 block3618_43

private theorem block3661_21 : feeCheck 3661 21 = true := by decide +kernel

private theorem block3682_21 : feeCheck 3682 21 = true := by decide +kernel

private theorem block3661_42 : feeCheck 3661 42 = true := 
  check_join (G:=geometry) (hi:=13256) (picked:=picked) (price:=price)
    (start:=3661) (left:=21) (right:=21) block3661_21 block3682_21

private theorem block3703_21 : feeCheck 3703 21 = true := by decide +kernel

private theorem block3724_22 : feeCheck 3724 22 = true := by decide +kernel

private theorem block3703_43 : feeCheck 3703 43 = true := 
  check_join (G:=geometry) (hi:=13256) (picked:=picked) (price:=price)
    (start:=3703) (left:=21) (right:=22) block3703_21 block3724_22

private theorem block3661_85 : feeCheck 3661 85 = true := 
  check_join (G:=geometry) (hi:=13256) (picked:=picked) (price:=price)
    (start:=3661) (left:=42) (right:=43) block3661_42 block3703_43

private theorem block3576_170 : feeCheck 3576 170 = true := 
  check_join (G:=geometry) (hi:=13256) (picked:=picked) (price:=price)
    (start:=3576) (left:=85) (right:=85) block3576_85 block3661_85

private theorem block3407_339 : feeCheck 3407 339 = true := 
  check_join (G:=geometry) (hi:=13256) (picked:=picked) (price:=price)
    (start:=3407) (left:=169) (right:=170) block3407_169 block3576_170

private theorem block3746_21 : feeCheck 3746 21 = true := by decide +kernel

private theorem block3767_21 : feeCheck 3767 21 = true := by decide +kernel

private theorem block3746_42 : feeCheck 3746 42 = true := 
  check_join (G:=geometry) (hi:=13256) (picked:=picked) (price:=price)
    (start:=3746) (left:=21) (right:=21) block3746_21 block3767_21

private theorem block3788_21 : feeCheck 3788 21 = true := by decide +kernel

private theorem block3809_22 : feeCheck 3809 22 = true := by decide +kernel

private theorem block3788_43 : feeCheck 3788 43 = true := 
  check_join (G:=geometry) (hi:=13256) (picked:=picked) (price:=price)
    (start:=3788) (left:=21) (right:=22) block3788_21 block3809_22

private theorem block3746_85 : feeCheck 3746 85 = true := 
  check_join (G:=geometry) (hi:=13256) (picked:=picked) (price:=price)
    (start:=3746) (left:=42) (right:=43) block3746_42 block3788_43

private theorem block3831_21 : feeCheck 3831 21 = true := by decide +kernel

private theorem block3852_21 : feeCheck 3852 21 = true := by decide +kernel

private theorem block3831_42 : feeCheck 3831 42 = true := 
  check_join (G:=geometry) (hi:=13256) (picked:=picked) (price:=price)
    (start:=3831) (left:=21) (right:=21) block3831_21 block3852_21

private theorem block3873_21 : feeCheck 3873 21 = true := by decide +kernel

private theorem block3894_22 : feeCheck 3894 22 = true := by decide +kernel

private theorem block3873_43 : feeCheck 3873 43 = true := 
  check_join (G:=geometry) (hi:=13256) (picked:=picked) (price:=price)
    (start:=3873) (left:=21) (right:=22) block3873_21 block3894_22

private theorem block3831_85 : feeCheck 3831 85 = true := 
  check_join (G:=geometry) (hi:=13256) (picked:=picked) (price:=price)
    (start:=3831) (left:=42) (right:=43) block3831_42 block3873_43

private theorem block3746_170 : feeCheck 3746 170 = true := 
  check_join (G:=geometry) (hi:=13256) (picked:=picked) (price:=price)
    (start:=3746) (left:=85) (right:=85) block3746_85 block3831_85

private theorem block3916_21 : feeCheck 3916 21 = true := by decide +kernel

private theorem block3937_21 : feeCheck 3937 21 = true := by decide +kernel

private theorem block3916_42 : feeCheck 3916 42 = true := 
  check_join (G:=geometry) (hi:=13256) (picked:=picked) (price:=price)
    (start:=3916) (left:=21) (right:=21) block3916_21 block3937_21

private theorem block3958_21 : feeCheck 3958 21 = true := by decide +kernel

private theorem block3979_22 : feeCheck 3979 22 = true := by decide +kernel

private theorem block3958_43 : feeCheck 3958 43 = true := 
  check_join (G:=geometry) (hi:=13256) (picked:=picked) (price:=price)
    (start:=3958) (left:=21) (right:=22) block3958_21 block3979_22

private theorem block3916_85 : feeCheck 3916 85 = true := 
  check_join (G:=geometry) (hi:=13256) (picked:=picked) (price:=price)
    (start:=3916) (left:=42) (right:=43) block3916_42 block3958_43

private theorem block4001_21 : feeCheck 4001 21 = true := by decide +kernel

private theorem block4022_21 : feeCheck 4022 21 = true := by decide +kernel

private theorem block4001_42 : feeCheck 4001 42 = true := 
  check_join (G:=geometry) (hi:=13256) (picked:=picked) (price:=price)
    (start:=4001) (left:=21) (right:=21) block4001_21 block4022_21

private theorem block4043_21 : feeCheck 4043 21 = true := by decide +kernel

private theorem block4064_22 : feeCheck 4064 22 = true := by decide +kernel

private theorem block4043_43 : feeCheck 4043 43 = true := 
  check_join (G:=geometry) (hi:=13256) (picked:=picked) (price:=price)
    (start:=4043) (left:=21) (right:=22) block4043_21 block4064_22

private theorem block4001_85 : feeCheck 4001 85 = true := 
  check_join (G:=geometry) (hi:=13256) (picked:=picked) (price:=price)
    (start:=4001) (left:=42) (right:=43) block4001_42 block4043_43

private theorem block3916_170 : feeCheck 3916 170 = true := 
  check_join (G:=geometry) (hi:=13256) (picked:=picked) (price:=price)
    (start:=3916) (left:=85) (right:=85) block3916_85 block4001_85

private theorem block3746_340 : feeCheck 3746 340 = true := 
  check_join (G:=geometry) (hi:=13256) (picked:=picked) (price:=price)
    (start:=3746) (left:=170) (right:=170) block3746_170 block3916_170

private theorem block3407_679 : feeCheck 3407 679 = true := 
  check_join (G:=geometry) (hi:=13256) (picked:=picked) (price:=price)
    (start:=3407) (left:=339) (right:=340) block3407_339 block3746_340

private theorem block4086_21 : feeCheck 4086 21 = true := by decide +kernel

private theorem block4107_21 : feeCheck 4107 21 = true := by decide +kernel

private theorem block4086_42 : feeCheck 4086 42 = true := 
  check_join (G:=geometry) (hi:=13256) (picked:=picked) (price:=price)
    (start:=4086) (left:=21) (right:=21) block4086_21 block4107_21

private theorem block4128_21 : feeCheck 4128 21 = true := by decide +kernel

private theorem block4149_22 : feeCheck 4149 22 = true := by decide +kernel

private theorem block4128_43 : feeCheck 4128 43 = true := 
  check_join (G:=geometry) (hi:=13256) (picked:=picked) (price:=price)
    (start:=4128) (left:=21) (right:=22) block4128_21 block4149_22

private theorem block4086_85 : feeCheck 4086 85 = true := 
  check_join (G:=geometry) (hi:=13256) (picked:=picked) (price:=price)
    (start:=4086) (left:=42) (right:=43) block4086_42 block4128_43

private theorem block4171_21 : feeCheck 4171 21 = true := by decide +kernel

private theorem block4192_21 : feeCheck 4192 21 = true := by decide +kernel

private theorem block4171_42 : feeCheck 4171 42 = true := 
  check_join (G:=geometry) (hi:=13256) (picked:=picked) (price:=price)
    (start:=4171) (left:=21) (right:=21) block4171_21 block4192_21

private theorem block4213_21 : feeCheck 4213 21 = true := by decide +kernel

private theorem block4234_22 : feeCheck 4234 22 = true := by decide +kernel

private theorem block4213_43 : feeCheck 4213 43 = true := 
  check_join (G:=geometry) (hi:=13256) (picked:=picked) (price:=price)
    (start:=4213) (left:=21) (right:=22) block4213_21 block4234_22

private theorem block4171_85 : feeCheck 4171 85 = true := 
  check_join (G:=geometry) (hi:=13256) (picked:=picked) (price:=price)
    (start:=4171) (left:=42) (right:=43) block4171_42 block4213_43

private theorem block4086_170 : feeCheck 4086 170 = true := 
  check_join (G:=geometry) (hi:=13256) (picked:=picked) (price:=price)
    (start:=4086) (left:=85) (right:=85) block4086_85 block4171_85

private theorem block4256_21 : feeCheck 4256 21 = true := by decide +kernel

private theorem block4277_21 : feeCheck 4277 21 = true := by decide +kernel

private theorem block4256_42 : feeCheck 4256 42 = true := 
  check_join (G:=geometry) (hi:=13256) (picked:=picked) (price:=price)
    (start:=4256) (left:=21) (right:=21) block4256_21 block4277_21

private theorem block4298_21 : feeCheck 4298 21 = true := by decide +kernel

private theorem block4319_22 : feeCheck 4319 22 = true := by decide +kernel

private theorem block4298_43 : feeCheck 4298 43 = true := 
  check_join (G:=geometry) (hi:=13256) (picked:=picked) (price:=price)
    (start:=4298) (left:=21) (right:=22) block4298_21 block4319_22

private theorem block4256_85 : feeCheck 4256 85 = true := 
  check_join (G:=geometry) (hi:=13256) (picked:=picked) (price:=price)
    (start:=4256) (left:=42) (right:=43) block4256_42 block4298_43

private theorem block4341_21 : feeCheck 4341 21 = true := by decide +kernel

private theorem block4362_21 : feeCheck 4362 21 = true := by decide +kernel

private theorem block4341_42 : feeCheck 4341 42 = true := 
  check_join (G:=geometry) (hi:=13256) (picked:=picked) (price:=price)
    (start:=4341) (left:=21) (right:=21) block4341_21 block4362_21

private theorem block4383_21 : feeCheck 4383 21 = true := by decide +kernel

private theorem block4404_22 : feeCheck 4404 22 = true := by decide +kernel

private theorem block4383_43 : feeCheck 4383 43 = true := 
  check_join (G:=geometry) (hi:=13256) (picked:=picked) (price:=price)
    (start:=4383) (left:=21) (right:=22) block4383_21 block4404_22

private theorem block4341_85 : feeCheck 4341 85 = true := 
  check_join (G:=geometry) (hi:=13256) (picked:=picked) (price:=price)
    (start:=4341) (left:=42) (right:=43) block4341_42 block4383_43

private theorem block4256_170 : feeCheck 4256 170 = true := 
  check_join (G:=geometry) (hi:=13256) (picked:=picked) (price:=price)
    (start:=4256) (left:=85) (right:=85) block4256_85 block4341_85

private theorem block4086_340 : feeCheck 4086 340 = true := 
  check_join (G:=geometry) (hi:=13256) (picked:=picked) (price:=price)
    (start:=4086) (left:=170) (right:=170) block4086_170 block4256_170

private theorem block4426_21 : feeCheck 4426 21 = true := by decide +kernel

private theorem block4447_21 : feeCheck 4447 21 = true := by decide +kernel

private theorem block4426_42 : feeCheck 4426 42 = true := 
  check_join (G:=geometry) (hi:=13256) (picked:=picked) (price:=price)
    (start:=4426) (left:=21) (right:=21) block4426_21 block4447_21

private theorem block4468_21 : feeCheck 4468 21 = true := by decide +kernel

private theorem block4489_22 : feeCheck 4489 22 = true := by decide +kernel

private theorem block4468_43 : feeCheck 4468 43 = true := 
  check_join (G:=geometry) (hi:=13256) (picked:=picked) (price:=price)
    (start:=4468) (left:=21) (right:=22) block4468_21 block4489_22

private theorem block4426_85 : feeCheck 4426 85 = true := 
  check_join (G:=geometry) (hi:=13256) (picked:=picked) (price:=price)
    (start:=4426) (left:=42) (right:=43) block4426_42 block4468_43

private theorem block4511_21 : feeCheck 4511 21 = true := by decide +kernel

private theorem block4532_21 : feeCheck 4532 21 = true := by decide +kernel

private theorem block4511_42 : feeCheck 4511 42 = true := 
  check_join (G:=geometry) (hi:=13256) (picked:=picked) (price:=price)
    (start:=4511) (left:=21) (right:=21) block4511_21 block4532_21

private theorem block4553_21 : feeCheck 4553 21 = true := by decide +kernel

private theorem block4574_22 : feeCheck 4574 22 = true := by decide +kernel

private theorem block4553_43 : feeCheck 4553 43 = true := 
  check_join (G:=geometry) (hi:=13256) (picked:=picked) (price:=price)
    (start:=4553) (left:=21) (right:=22) block4553_21 block4574_22

private theorem block4511_85 : feeCheck 4511 85 = true := 
  check_join (G:=geometry) (hi:=13256) (picked:=picked) (price:=price)
    (start:=4511) (left:=42) (right:=43) block4511_42 block4553_43

private theorem block4426_170 : feeCheck 4426 170 = true := 
  check_join (G:=geometry) (hi:=13256) (picked:=picked) (price:=price)
    (start:=4426) (left:=85) (right:=85) block4426_85 block4511_85

private theorem block4596_21 : feeCheck 4596 21 = true := by decide +kernel

private theorem block4617_21 : feeCheck 4617 21 = true := by decide +kernel

private theorem block4596_42 : feeCheck 4596 42 = true := 
  check_join (G:=geometry) (hi:=13256) (picked:=picked) (price:=price)
    (start:=4596) (left:=21) (right:=21) block4596_21 block4617_21

private theorem block4638_21 : feeCheck 4638 21 = true := by decide +kernel

private theorem block4659_22 : feeCheck 4659 22 = true := by decide +kernel

private theorem block4638_43 : feeCheck 4638 43 = true := 
  check_join (G:=geometry) (hi:=13256) (picked:=picked) (price:=price)
    (start:=4638) (left:=21) (right:=22) block4638_21 block4659_22

private theorem block4596_85 : feeCheck 4596 85 = true := 
  check_join (G:=geometry) (hi:=13256) (picked:=picked) (price:=price)
    (start:=4596) (left:=42) (right:=43) block4596_42 block4638_43

private theorem block4681_21 : feeCheck 4681 21 = true := by decide +kernel

private theorem block4702_21 : feeCheck 4702 21 = true := by decide +kernel

private theorem block4681_42 : feeCheck 4681 42 = true := 
  check_join (G:=geometry) (hi:=13256) (picked:=picked) (price:=price)
    (start:=4681) (left:=21) (right:=21) block4681_21 block4702_21

private theorem block4723_21 : feeCheck 4723 21 = true := by decide +kernel

private theorem block4744_22 : feeCheck 4744 22 = true := by decide +kernel

private theorem block4723_43 : feeCheck 4723 43 = true := 
  check_join (G:=geometry) (hi:=13256) (picked:=picked) (price:=price)
    (start:=4723) (left:=21) (right:=22) block4723_21 block4744_22

private theorem block4681_85 : feeCheck 4681 85 = true := 
  check_join (G:=geometry) (hi:=13256) (picked:=picked) (price:=price)
    (start:=4681) (left:=42) (right:=43) block4681_42 block4723_43

private theorem block4596_170 : feeCheck 4596 170 = true := 
  check_join (G:=geometry) (hi:=13256) (picked:=picked) (price:=price)
    (start:=4596) (left:=85) (right:=85) block4596_85 block4681_85

private theorem block4426_340 : feeCheck 4426 340 = true := 
  check_join (G:=geometry) (hi:=13256) (picked:=picked) (price:=price)
    (start:=4426) (left:=170) (right:=170) block4426_170 block4596_170

private theorem block4086_680 : feeCheck 4086 680 = true := 
  check_join (G:=geometry) (hi:=13256) (picked:=picked) (price:=price)
    (start:=4086) (left:=340) (right:=340) block4086_340 block4426_340

private theorem block3407_1359 : feeCheck 3407 1359 = true := 
  check_join (G:=geometry) (hi:=13256) (picked:=picked) (price:=price)
    (start:=3407) (left:=679) (right:=680) block3407_679 block4086_680

private theorem block2048_2718 : feeCheck 2048 2718 = true := 
  check_join (G:=geometry) (hi:=13256) (picked:=picked) (price:=price)
    (start:=2048) (left:=1359) (right:=1359) block2048_1359 block3407_1359

private theorem block4766_21 : feeCheck 4766 21 = true := by decide +kernel

private theorem block4787_21 : feeCheck 4787 21 = true := by decide +kernel

private theorem block4766_42 : feeCheck 4766 42 = true := 
  check_join (G:=geometry) (hi:=13256) (picked:=picked) (price:=price)
    (start:=4766) (left:=21) (right:=21) block4766_21 block4787_21

private theorem block4808_21 : feeCheck 4808 21 = true := by decide +kernel

private theorem block4829_21 : feeCheck 4829 21 = true := by decide +kernel

private theorem block4808_42 : feeCheck 4808 42 = true := 
  check_join (G:=geometry) (hi:=13256) (picked:=picked) (price:=price)
    (start:=4808) (left:=21) (right:=21) block4808_21 block4829_21

private theorem block4766_84 : feeCheck 4766 84 = true := 
  check_join (G:=geometry) (hi:=13256) (picked:=picked) (price:=price)
    (start:=4766) (left:=42) (right:=42) block4766_42 block4808_42

private theorem block4850_21 : feeCheck 4850 21 = true := by decide +kernel

private theorem block4871_21 : feeCheck 4871 21 = true := by decide +kernel

private theorem block4850_42 : feeCheck 4850 42 = true := 
  check_join (G:=geometry) (hi:=13256) (picked:=picked) (price:=price)
    (start:=4850) (left:=21) (right:=21) block4850_21 block4871_21

private theorem block4892_21 : feeCheck 4892 21 = true := by decide +kernel

private theorem block4913_22 : feeCheck 4913 22 = true := by decide +kernel

private theorem block4892_43 : feeCheck 4892 43 = true := 
  check_join (G:=geometry) (hi:=13256) (picked:=picked) (price:=price)
    (start:=4892) (left:=21) (right:=22) block4892_21 block4913_22

private theorem block4850_85 : feeCheck 4850 85 = true := 
  check_join (G:=geometry) (hi:=13256) (picked:=picked) (price:=price)
    (start:=4850) (left:=42) (right:=43) block4850_42 block4892_43

private theorem block4766_169 : feeCheck 4766 169 = true := 
  check_join (G:=geometry) (hi:=13256) (picked:=picked) (price:=price)
    (start:=4766) (left:=84) (right:=85) block4766_84 block4850_85

private theorem block4935_21 : feeCheck 4935 21 = true := by decide +kernel

private theorem block4956_21 : feeCheck 4956 21 = true := by decide +kernel

private theorem block4935_42 : feeCheck 4935 42 = true := 
  check_join (G:=geometry) (hi:=13256) (picked:=picked) (price:=price)
    (start:=4935) (left:=21) (right:=21) block4935_21 block4956_21

private theorem block4977_21 : feeCheck 4977 21 = true := by decide +kernel

private theorem block4998_22 : feeCheck 4998 22 = true := by decide +kernel

private theorem block4977_43 : feeCheck 4977 43 = true := 
  check_join (G:=geometry) (hi:=13256) (picked:=picked) (price:=price)
    (start:=4977) (left:=21) (right:=22) block4977_21 block4998_22

private theorem block4935_85 : feeCheck 4935 85 = true := 
  check_join (G:=geometry) (hi:=13256) (picked:=picked) (price:=price)
    (start:=4935) (left:=42) (right:=43) block4935_42 block4977_43

private theorem block5020_21 : feeCheck 5020 21 = true := by decide +kernel

private theorem block5041_21 : feeCheck 5041 21 = true := by decide +kernel

private theorem block5020_42 : feeCheck 5020 42 = true := 
  check_join (G:=geometry) (hi:=13256) (picked:=picked) (price:=price)
    (start:=5020) (left:=21) (right:=21) block5020_21 block5041_21

private theorem block5062_21 : feeCheck 5062 21 = true := by decide +kernel

private theorem block5083_22 : feeCheck 5083 22 = true := by decide +kernel

private theorem block5062_43 : feeCheck 5062 43 = true := 
  check_join (G:=geometry) (hi:=13256) (picked:=picked) (price:=price)
    (start:=5062) (left:=21) (right:=22) block5062_21 block5083_22

private theorem block5020_85 : feeCheck 5020 85 = true := 
  check_join (G:=geometry) (hi:=13256) (picked:=picked) (price:=price)
    (start:=5020) (left:=42) (right:=43) block5020_42 block5062_43

private theorem block4935_170 : feeCheck 4935 170 = true := 
  check_join (G:=geometry) (hi:=13256) (picked:=picked) (price:=price)
    (start:=4935) (left:=85) (right:=85) block4935_85 block5020_85

private theorem block4766_339 : feeCheck 4766 339 = true := 
  check_join (G:=geometry) (hi:=13256) (picked:=picked) (price:=price)
    (start:=4766) (left:=169) (right:=170) block4766_169 block4935_170

private theorem block5105_21 : feeCheck 5105 21 = true := by decide +kernel

private theorem block5126_21 : feeCheck 5126 21 = true := by decide +kernel

private theorem block5105_42 : feeCheck 5105 42 = true := 
  check_join (G:=geometry) (hi:=13256) (picked:=picked) (price:=price)
    (start:=5105) (left:=21) (right:=21) block5105_21 block5126_21

private theorem block5147_21 : feeCheck 5147 21 = true := by decide +kernel

private theorem block5168_22 : feeCheck 5168 22 = true := by decide +kernel

private theorem block5147_43 : feeCheck 5147 43 = true := 
  check_join (G:=geometry) (hi:=13256) (picked:=picked) (price:=price)
    (start:=5147) (left:=21) (right:=22) block5147_21 block5168_22

private theorem block5105_85 : feeCheck 5105 85 = true := 
  check_join (G:=geometry) (hi:=13256) (picked:=picked) (price:=price)
    (start:=5105) (left:=42) (right:=43) block5105_42 block5147_43

private theorem block5190_21 : feeCheck 5190 21 = true := by decide +kernel

private theorem block5211_21 : feeCheck 5211 21 = true := by decide +kernel

private theorem block5190_42 : feeCheck 5190 42 = true := 
  check_join (G:=geometry) (hi:=13256) (picked:=picked) (price:=price)
    (start:=5190) (left:=21) (right:=21) block5190_21 block5211_21

private theorem block5232_21 : feeCheck 5232 21 = true := by decide +kernel

private theorem block5253_22 : feeCheck 5253 22 = true := by decide +kernel

private theorem block5232_43 : feeCheck 5232 43 = true := 
  check_join (G:=geometry) (hi:=13256) (picked:=picked) (price:=price)
    (start:=5232) (left:=21) (right:=22) block5232_21 block5253_22

private theorem block5190_85 : feeCheck 5190 85 = true := 
  check_join (G:=geometry) (hi:=13256) (picked:=picked) (price:=price)
    (start:=5190) (left:=42) (right:=43) block5190_42 block5232_43

private theorem block5105_170 : feeCheck 5105 170 = true := 
  check_join (G:=geometry) (hi:=13256) (picked:=picked) (price:=price)
    (start:=5105) (left:=85) (right:=85) block5105_85 block5190_85

private theorem block5275_21 : feeCheck 5275 21 = true := by decide +kernel

private theorem block5296_21 : feeCheck 5296 21 = true := by decide +kernel

private theorem block5275_42 : feeCheck 5275 42 = true := 
  check_join (G:=geometry) (hi:=13256) (picked:=picked) (price:=price)
    (start:=5275) (left:=21) (right:=21) block5275_21 block5296_21

private theorem block5317_21 : feeCheck 5317 21 = true := by decide +kernel

private theorem block5338_22 : feeCheck 5338 22 = true := by decide +kernel

private theorem block5317_43 : feeCheck 5317 43 = true := 
  check_join (G:=geometry) (hi:=13256) (picked:=picked) (price:=price)
    (start:=5317) (left:=21) (right:=22) block5317_21 block5338_22

private theorem block5275_85 : feeCheck 5275 85 = true := 
  check_join (G:=geometry) (hi:=13256) (picked:=picked) (price:=price)
    (start:=5275) (left:=42) (right:=43) block5275_42 block5317_43

private theorem block5360_21 : feeCheck 5360 21 = true := by decide +kernel

private theorem block5381_21 : feeCheck 5381 21 = true := by decide +kernel

private theorem block5360_42 : feeCheck 5360 42 = true := 
  check_join (G:=geometry) (hi:=13256) (picked:=picked) (price:=price)
    (start:=5360) (left:=21) (right:=21) block5360_21 block5381_21

private theorem block5402_21 : feeCheck 5402 21 = true := by decide +kernel

private theorem block5423_22 : feeCheck 5423 22 = true := by decide +kernel

private theorem block5402_43 : feeCheck 5402 43 = true := 
  check_join (G:=geometry) (hi:=13256) (picked:=picked) (price:=price)
    (start:=5402) (left:=21) (right:=22) block5402_21 block5423_22

private theorem block5360_85 : feeCheck 5360 85 = true := 
  check_join (G:=geometry) (hi:=13256) (picked:=picked) (price:=price)
    (start:=5360) (left:=42) (right:=43) block5360_42 block5402_43

private theorem block5275_170 : feeCheck 5275 170 = true := 
  check_join (G:=geometry) (hi:=13256) (picked:=picked) (price:=price)
    (start:=5275) (left:=85) (right:=85) block5275_85 block5360_85

private theorem block5105_340 : feeCheck 5105 340 = true := 
  check_join (G:=geometry) (hi:=13256) (picked:=picked) (price:=price)
    (start:=5105) (left:=170) (right:=170) block5105_170 block5275_170

private theorem block4766_679 : feeCheck 4766 679 = true := 
  check_join (G:=geometry) (hi:=13256) (picked:=picked) (price:=price)
    (start:=4766) (left:=339) (right:=340) block4766_339 block5105_340

private theorem block5445_21 : feeCheck 5445 21 = true := by decide +kernel

private theorem block5466_21 : feeCheck 5466 21 = true := by decide +kernel

private theorem block5445_42 : feeCheck 5445 42 = true := 
  check_join (G:=geometry) (hi:=13256) (picked:=picked) (price:=price)
    (start:=5445) (left:=21) (right:=21) block5445_21 block5466_21

private theorem block5487_21 : feeCheck 5487 21 = true := by decide +kernel

private theorem block5508_22 : feeCheck 5508 22 = true := by decide +kernel

private theorem block5487_43 : feeCheck 5487 43 = true := 
  check_join (G:=geometry) (hi:=13256) (picked:=picked) (price:=price)
    (start:=5487) (left:=21) (right:=22) block5487_21 block5508_22

private theorem block5445_85 : feeCheck 5445 85 = true := 
  check_join (G:=geometry) (hi:=13256) (picked:=picked) (price:=price)
    (start:=5445) (left:=42) (right:=43) block5445_42 block5487_43

private theorem block5530_21 : feeCheck 5530 21 = true := by decide +kernel

private theorem block5551_21 : feeCheck 5551 21 = true := by decide +kernel

private theorem block5530_42 : feeCheck 5530 42 = true := 
  check_join (G:=geometry) (hi:=13256) (picked:=picked) (price:=price)
    (start:=5530) (left:=21) (right:=21) block5530_21 block5551_21

private theorem block5572_21 : feeCheck 5572 21 = true := by decide +kernel

private theorem block5593_22 : feeCheck 5593 22 = true := by decide +kernel

private theorem block5572_43 : feeCheck 5572 43 = true := 
  check_join (G:=geometry) (hi:=13256) (picked:=picked) (price:=price)
    (start:=5572) (left:=21) (right:=22) block5572_21 block5593_22

private theorem block5530_85 : feeCheck 5530 85 = true := 
  check_join (G:=geometry) (hi:=13256) (picked:=picked) (price:=price)
    (start:=5530) (left:=42) (right:=43) block5530_42 block5572_43

private theorem block5445_170 : feeCheck 5445 170 = true := 
  check_join (G:=geometry) (hi:=13256) (picked:=picked) (price:=price)
    (start:=5445) (left:=85) (right:=85) block5445_85 block5530_85

private theorem block5615_21 : feeCheck 5615 21 = true := by decide +kernel

private theorem block5636_21 : feeCheck 5636 21 = true := by decide +kernel

private theorem block5615_42 : feeCheck 5615 42 = true := 
  check_join (G:=geometry) (hi:=13256) (picked:=picked) (price:=price)
    (start:=5615) (left:=21) (right:=21) block5615_21 block5636_21

private theorem block5657_21 : feeCheck 5657 21 = true := by decide +kernel

private theorem block5678_22 : feeCheck 5678 22 = true := by decide +kernel

private theorem block5657_43 : feeCheck 5657 43 = true := 
  check_join (G:=geometry) (hi:=13256) (picked:=picked) (price:=price)
    (start:=5657) (left:=21) (right:=22) block5657_21 block5678_22

private theorem block5615_85 : feeCheck 5615 85 = true := 
  check_join (G:=geometry) (hi:=13256) (picked:=picked) (price:=price)
    (start:=5615) (left:=42) (right:=43) block5615_42 block5657_43

private theorem block5700_21 : feeCheck 5700 21 = true := by decide +kernel

private theorem block5721_21 : feeCheck 5721 21 = true := by decide +kernel

private theorem block5700_42 : feeCheck 5700 42 = true := 
  check_join (G:=geometry) (hi:=13256) (picked:=picked) (price:=price)
    (start:=5700) (left:=21) (right:=21) block5700_21 block5721_21

private theorem block5742_21 : feeCheck 5742 21 = true := by decide +kernel

private theorem block5763_22 : feeCheck 5763 22 = true := by decide +kernel

private theorem block5742_43 : feeCheck 5742 43 = true := 
  check_join (G:=geometry) (hi:=13256) (picked:=picked) (price:=price)
    (start:=5742) (left:=21) (right:=22) block5742_21 block5763_22

private theorem block5700_85 : feeCheck 5700 85 = true := 
  check_join (G:=geometry) (hi:=13256) (picked:=picked) (price:=price)
    (start:=5700) (left:=42) (right:=43) block5700_42 block5742_43

private theorem block5615_170 : feeCheck 5615 170 = true := 
  check_join (G:=geometry) (hi:=13256) (picked:=picked) (price:=price)
    (start:=5615) (left:=85) (right:=85) block5615_85 block5700_85

private theorem block5445_340 : feeCheck 5445 340 = true := 
  check_join (G:=geometry) (hi:=13256) (picked:=picked) (price:=price)
    (start:=5445) (left:=170) (right:=170) block5445_170 block5615_170

private theorem block5785_21 : feeCheck 5785 21 = true := by decide +kernel

private theorem block5806_21 : feeCheck 5806 21 = true := by decide +kernel

private theorem block5785_42 : feeCheck 5785 42 = true := 
  check_join (G:=geometry) (hi:=13256) (picked:=picked) (price:=price)
    (start:=5785) (left:=21) (right:=21) block5785_21 block5806_21

private theorem block5827_21 : feeCheck 5827 21 = true := by decide +kernel

private theorem block5848_22 : feeCheck 5848 22 = true := by decide +kernel

private theorem block5827_43 : feeCheck 5827 43 = true := 
  check_join (G:=geometry) (hi:=13256) (picked:=picked) (price:=price)
    (start:=5827) (left:=21) (right:=22) block5827_21 block5848_22

private theorem block5785_85 : feeCheck 5785 85 = true := 
  check_join (G:=geometry) (hi:=13256) (picked:=picked) (price:=price)
    (start:=5785) (left:=42) (right:=43) block5785_42 block5827_43

private theorem block5870_21 : feeCheck 5870 21 = true := by decide +kernel

private theorem block5891_21 : feeCheck 5891 21 = true := by decide +kernel

private theorem block5870_42 : feeCheck 5870 42 = true := 
  check_join (G:=geometry) (hi:=13256) (picked:=picked) (price:=price)
    (start:=5870) (left:=21) (right:=21) block5870_21 block5891_21

private theorem block5912_21 : feeCheck 5912 21 = true := by decide +kernel

private theorem block5933_22 : feeCheck 5933 22 = true := by decide +kernel

private theorem block5912_43 : feeCheck 5912 43 = true := 
  check_join (G:=geometry) (hi:=13256) (picked:=picked) (price:=price)
    (start:=5912) (left:=21) (right:=22) block5912_21 block5933_22

private theorem block5870_85 : feeCheck 5870 85 = true := 
  check_join (G:=geometry) (hi:=13256) (picked:=picked) (price:=price)
    (start:=5870) (left:=42) (right:=43) block5870_42 block5912_43

private theorem block5785_170 : feeCheck 5785 170 = true := 
  check_join (G:=geometry) (hi:=13256) (picked:=picked) (price:=price)
    (start:=5785) (left:=85) (right:=85) block5785_85 block5870_85

private theorem block5955_21 : feeCheck 5955 21 = true := by decide +kernel

private theorem block5976_21 : feeCheck 5976 21 = true := by decide +kernel

private theorem block5955_42 : feeCheck 5955 42 = true := 
  check_join (G:=geometry) (hi:=13256) (picked:=picked) (price:=price)
    (start:=5955) (left:=21) (right:=21) block5955_21 block5976_21

private theorem block5997_21 : feeCheck 5997 21 = true := by decide +kernel

private theorem block6018_22 : feeCheck 6018 22 = true := by decide +kernel

private theorem block5997_43 : feeCheck 5997 43 = true := 
  check_join (G:=geometry) (hi:=13256) (picked:=picked) (price:=price)
    (start:=5997) (left:=21) (right:=22) block5997_21 block6018_22

private theorem block5955_85 : feeCheck 5955 85 = true := 
  check_join (G:=geometry) (hi:=13256) (picked:=picked) (price:=price)
    (start:=5955) (left:=42) (right:=43) block5955_42 block5997_43

private theorem block6040_21 : feeCheck 6040 21 = true := by decide +kernel

private theorem block6061_21 : feeCheck 6061 21 = true := by decide +kernel

private theorem block6040_42 : feeCheck 6040 42 = true := 
  check_join (G:=geometry) (hi:=13256) (picked:=picked) (price:=price)
    (start:=6040) (left:=21) (right:=21) block6040_21 block6061_21

private theorem block6082_21 : feeCheck 6082 21 = true := by decide +kernel

private theorem block6103_22 : feeCheck 6103 22 = true := by decide +kernel

private theorem block6082_43 : feeCheck 6082 43 = true := 
  check_join (G:=geometry) (hi:=13256) (picked:=picked) (price:=price)
    (start:=6082) (left:=21) (right:=22) block6082_21 block6103_22

private theorem block6040_85 : feeCheck 6040 85 = true := 
  check_join (G:=geometry) (hi:=13256) (picked:=picked) (price:=price)
    (start:=6040) (left:=42) (right:=43) block6040_42 block6082_43

private theorem block5955_170 : feeCheck 5955 170 = true := 
  check_join (G:=geometry) (hi:=13256) (picked:=picked) (price:=price)
    (start:=5955) (left:=85) (right:=85) block5955_85 block6040_85

private theorem block5785_340 : feeCheck 5785 340 = true := 
  check_join (G:=geometry) (hi:=13256) (picked:=picked) (price:=price)
    (start:=5785) (left:=170) (right:=170) block5785_170 block5955_170

private theorem block5445_680 : feeCheck 5445 680 = true := 
  check_join (G:=geometry) (hi:=13256) (picked:=picked) (price:=price)
    (start:=5445) (left:=340) (right:=340) block5445_340 block5785_340

private theorem block4766_1359 : feeCheck 4766 1359 = true := 
  check_join (G:=geometry) (hi:=13256) (picked:=picked) (price:=price)
    (start:=4766) (left:=679) (right:=680) block4766_679 block5445_680

private theorem block6125_21 : feeCheck 6125 21 = true := by decide +kernel

private theorem block6146_21 : feeCheck 6146 21 = true := by decide +kernel

private theorem block6125_42 : feeCheck 6125 42 = true := 
  check_join (G:=geometry) (hi:=13256) (picked:=picked) (price:=price)
    (start:=6125) (left:=21) (right:=21) block6125_21 block6146_21

private theorem block6167_21 : feeCheck 6167 21 = true := by decide +kernel

private theorem block6188_21 : feeCheck 6188 21 = true := by decide +kernel

private theorem block6167_42 : feeCheck 6167 42 = true := 
  check_join (G:=geometry) (hi:=13256) (picked:=picked) (price:=price)
    (start:=6167) (left:=21) (right:=21) block6167_21 block6188_21

private theorem block6125_84 : feeCheck 6125 84 = true := 
  check_join (G:=geometry) (hi:=13256) (picked:=picked) (price:=price)
    (start:=6125) (left:=42) (right:=42) block6125_42 block6167_42

private theorem block6209_21 : feeCheck 6209 21 = true := by decide +kernel

private theorem block6230_21 : feeCheck 6230 21 = true := by decide +kernel

private theorem block6209_42 : feeCheck 6209 42 = true := 
  check_join (G:=geometry) (hi:=13256) (picked:=picked) (price:=price)
    (start:=6209) (left:=21) (right:=21) block6209_21 block6230_21

private theorem block6251_21 : feeCheck 6251 21 = true := by decide +kernel

private theorem block6272_22 : feeCheck 6272 22 = true := by decide +kernel

private theorem block6251_43 : feeCheck 6251 43 = true := 
  check_join (G:=geometry) (hi:=13256) (picked:=picked) (price:=price)
    (start:=6251) (left:=21) (right:=22) block6251_21 block6272_22

private theorem block6209_85 : feeCheck 6209 85 = true := 
  check_join (G:=geometry) (hi:=13256) (picked:=picked) (price:=price)
    (start:=6209) (left:=42) (right:=43) block6209_42 block6251_43

private theorem block6125_169 : feeCheck 6125 169 = true := 
  check_join (G:=geometry) (hi:=13256) (picked:=picked) (price:=price)
    (start:=6125) (left:=84) (right:=85) block6125_84 block6209_85

private theorem block6294_21 : feeCheck 6294 21 = true := by decide +kernel

private theorem block6315_21 : feeCheck 6315 21 = true := by decide +kernel

private theorem block6294_42 : feeCheck 6294 42 = true := 
  check_join (G:=geometry) (hi:=13256) (picked:=picked) (price:=price)
    (start:=6294) (left:=21) (right:=21) block6294_21 block6315_21

private theorem block6336_21 : feeCheck 6336 21 = true := by decide +kernel

private theorem block6357_22 : feeCheck 6357 22 = true := by decide +kernel

private theorem block6336_43 : feeCheck 6336 43 = true := 
  check_join (G:=geometry) (hi:=13256) (picked:=picked) (price:=price)
    (start:=6336) (left:=21) (right:=22) block6336_21 block6357_22

private theorem block6294_85 : feeCheck 6294 85 = true := 
  check_join (G:=geometry) (hi:=13256) (picked:=picked) (price:=price)
    (start:=6294) (left:=42) (right:=43) block6294_42 block6336_43

private theorem block6379_21 : feeCheck 6379 21 = true := by decide +kernel

private theorem block6400_21 : feeCheck 6400 21 = true := by decide +kernel

private theorem block6379_42 : feeCheck 6379 42 = true := 
  check_join (G:=geometry) (hi:=13256) (picked:=picked) (price:=price)
    (start:=6379) (left:=21) (right:=21) block6379_21 block6400_21

private theorem block6421_21 : feeCheck 6421 21 = true := by decide +kernel

private theorem block6442_22 : feeCheck 6442 22 = true := by decide +kernel

private theorem block6421_43 : feeCheck 6421 43 = true := 
  check_join (G:=geometry) (hi:=13256) (picked:=picked) (price:=price)
    (start:=6421) (left:=21) (right:=22) block6421_21 block6442_22

private theorem block6379_85 : feeCheck 6379 85 = true := 
  check_join (G:=geometry) (hi:=13256) (picked:=picked) (price:=price)
    (start:=6379) (left:=42) (right:=43) block6379_42 block6421_43

private theorem block6294_170 : feeCheck 6294 170 = true := 
  check_join (G:=geometry) (hi:=13256) (picked:=picked) (price:=price)
    (start:=6294) (left:=85) (right:=85) block6294_85 block6379_85

private theorem block6125_339 : feeCheck 6125 339 = true := 
  check_join (G:=geometry) (hi:=13256) (picked:=picked) (price:=price)
    (start:=6125) (left:=169) (right:=170) block6125_169 block6294_170

private theorem block6464_21 : feeCheck 6464 21 = true := by decide +kernel

private theorem block6485_21 : feeCheck 6485 21 = true := by decide +kernel

private theorem block6464_42 : feeCheck 6464 42 = true := 
  check_join (G:=geometry) (hi:=13256) (picked:=picked) (price:=price)
    (start:=6464) (left:=21) (right:=21) block6464_21 block6485_21

private theorem block6506_21 : feeCheck 6506 21 = true := by decide +kernel

private theorem block6527_22 : feeCheck 6527 22 = true := by decide +kernel

private theorem block6506_43 : feeCheck 6506 43 = true := 
  check_join (G:=geometry) (hi:=13256) (picked:=picked) (price:=price)
    (start:=6506) (left:=21) (right:=22) block6506_21 block6527_22

private theorem block6464_85 : feeCheck 6464 85 = true := 
  check_join (G:=geometry) (hi:=13256) (picked:=picked) (price:=price)
    (start:=6464) (left:=42) (right:=43) block6464_42 block6506_43

private theorem block6549_21 : feeCheck 6549 21 = true := by decide +kernel

private theorem block6570_21 : feeCheck 6570 21 = true := by decide +kernel

private theorem block6549_42 : feeCheck 6549 42 = true := 
  check_join (G:=geometry) (hi:=13256) (picked:=picked) (price:=price)
    (start:=6549) (left:=21) (right:=21) block6549_21 block6570_21

private theorem block6591_21 : feeCheck 6591 21 = true := by decide +kernel

private theorem block6612_22 : feeCheck 6612 22 = true := by decide +kernel

private theorem block6591_43 : feeCheck 6591 43 = true := 
  check_join (G:=geometry) (hi:=13256) (picked:=picked) (price:=price)
    (start:=6591) (left:=21) (right:=22) block6591_21 block6612_22

private theorem block6549_85 : feeCheck 6549 85 = true := 
  check_join (G:=geometry) (hi:=13256) (picked:=picked) (price:=price)
    (start:=6549) (left:=42) (right:=43) block6549_42 block6591_43

private theorem block6464_170 : feeCheck 6464 170 = true := 
  check_join (G:=geometry) (hi:=13256) (picked:=picked) (price:=price)
    (start:=6464) (left:=85) (right:=85) block6464_85 block6549_85

private theorem block6634_21 : feeCheck 6634 21 = true := by decide +kernel

private theorem block6655_21 : feeCheck 6655 21 = true := by decide +kernel

private theorem block6634_42 : feeCheck 6634 42 = true := 
  check_join (G:=geometry) (hi:=13256) (picked:=picked) (price:=price)
    (start:=6634) (left:=21) (right:=21) block6634_21 block6655_21

private theorem block6676_21 : feeCheck 6676 21 = true := by decide +kernel

private theorem block6697_22 : feeCheck 6697 22 = true := by decide +kernel

private theorem block6676_43 : feeCheck 6676 43 = true := 
  check_join (G:=geometry) (hi:=13256) (picked:=picked) (price:=price)
    (start:=6676) (left:=21) (right:=22) block6676_21 block6697_22

private theorem block6634_85 : feeCheck 6634 85 = true := 
  check_join (G:=geometry) (hi:=13256) (picked:=picked) (price:=price)
    (start:=6634) (left:=42) (right:=43) block6634_42 block6676_43

private theorem block6719_21 : feeCheck 6719 21 = true := by decide +kernel

private theorem block6740_21 : feeCheck 6740 21 = true := by decide +kernel

private theorem block6719_42 : feeCheck 6719 42 = true := 
  check_join (G:=geometry) (hi:=13256) (picked:=picked) (price:=price)
    (start:=6719) (left:=21) (right:=21) block6719_21 block6740_21

private theorem block6761_21 : feeCheck 6761 21 = true := by decide +kernel

private theorem block6782_22 : feeCheck 6782 22 = true := by decide +kernel

private theorem block6761_43 : feeCheck 6761 43 = true := 
  check_join (G:=geometry) (hi:=13256) (picked:=picked) (price:=price)
    (start:=6761) (left:=21) (right:=22) block6761_21 block6782_22

private theorem block6719_85 : feeCheck 6719 85 = true := 
  check_join (G:=geometry) (hi:=13256) (picked:=picked) (price:=price)
    (start:=6719) (left:=42) (right:=43) block6719_42 block6761_43

private theorem block6634_170 : feeCheck 6634 170 = true := 
  check_join (G:=geometry) (hi:=13256) (picked:=picked) (price:=price)
    (start:=6634) (left:=85) (right:=85) block6634_85 block6719_85

private theorem block6464_340 : feeCheck 6464 340 = true := 
  check_join (G:=geometry) (hi:=13256) (picked:=picked) (price:=price)
    (start:=6464) (left:=170) (right:=170) block6464_170 block6634_170

private theorem block6125_679 : feeCheck 6125 679 = true := 
  check_join (G:=geometry) (hi:=13256) (picked:=picked) (price:=price)
    (start:=6125) (left:=339) (right:=340) block6125_339 block6464_340

private theorem block6804_21 : feeCheck 6804 21 = true := by decide +kernel

private theorem block6825_21 : feeCheck 6825 21 = true := by decide +kernel

private theorem block6804_42 : feeCheck 6804 42 = true := 
  check_join (G:=geometry) (hi:=13256) (picked:=picked) (price:=price)
    (start:=6804) (left:=21) (right:=21) block6804_21 block6825_21

private theorem block6846_21 : feeCheck 6846 21 = true := by decide +kernel

private theorem block6867_22 : feeCheck 6867 22 = true := by decide +kernel

private theorem block6846_43 : feeCheck 6846 43 = true := 
  check_join (G:=geometry) (hi:=13256) (picked:=picked) (price:=price)
    (start:=6846) (left:=21) (right:=22) block6846_21 block6867_22

private theorem block6804_85 : feeCheck 6804 85 = true := 
  check_join (G:=geometry) (hi:=13256) (picked:=picked) (price:=price)
    (start:=6804) (left:=42) (right:=43) block6804_42 block6846_43

private theorem block6889_21 : feeCheck 6889 21 = true := by decide +kernel

private theorem block6910_21 : feeCheck 6910 21 = true := by decide +kernel

private theorem block6889_42 : feeCheck 6889 42 = true := 
  check_join (G:=geometry) (hi:=13256) (picked:=picked) (price:=price)
    (start:=6889) (left:=21) (right:=21) block6889_21 block6910_21

private theorem block6931_21 : feeCheck 6931 21 = true := by decide +kernel

private theorem block6952_22 : feeCheck 6952 22 = true := by decide +kernel

private theorem block6931_43 : feeCheck 6931 43 = true := 
  check_join (G:=geometry) (hi:=13256) (picked:=picked) (price:=price)
    (start:=6931) (left:=21) (right:=22) block6931_21 block6952_22

private theorem block6889_85 : feeCheck 6889 85 = true := 
  check_join (G:=geometry) (hi:=13256) (picked:=picked) (price:=price)
    (start:=6889) (left:=42) (right:=43) block6889_42 block6931_43

private theorem block6804_170 : feeCheck 6804 170 = true := 
  check_join (G:=geometry) (hi:=13256) (picked:=picked) (price:=price)
    (start:=6804) (left:=85) (right:=85) block6804_85 block6889_85

private theorem block6974_21 : feeCheck 6974 21 = true := by decide +kernel

private theorem block6995_21 : feeCheck 6995 21 = true := by decide +kernel

private theorem block6974_42 : feeCheck 6974 42 = true := 
  check_join (G:=geometry) (hi:=13256) (picked:=picked) (price:=price)
    (start:=6974) (left:=21) (right:=21) block6974_21 block6995_21

private theorem block7016_21 : feeCheck 7016 21 = true := by decide +kernel

private theorem block7037_22 : feeCheck 7037 22 = true := by decide +kernel

private theorem block7016_43 : feeCheck 7016 43 = true := 
  check_join (G:=geometry) (hi:=13256) (picked:=picked) (price:=price)
    (start:=7016) (left:=21) (right:=22) block7016_21 block7037_22

private theorem block6974_85 : feeCheck 6974 85 = true := 
  check_join (G:=geometry) (hi:=13256) (picked:=picked) (price:=price)
    (start:=6974) (left:=42) (right:=43) block6974_42 block7016_43

private theorem block7059_21 : feeCheck 7059 21 = true := by decide +kernel

private theorem block7080_21 : feeCheck 7080 21 = true := by decide +kernel

private theorem block7059_42 : feeCheck 7059 42 = true := 
  check_join (G:=geometry) (hi:=13256) (picked:=picked) (price:=price)
    (start:=7059) (left:=21) (right:=21) block7059_21 block7080_21

private theorem block7101_21 : feeCheck 7101 21 = true := by decide +kernel

private theorem block7122_22 : feeCheck 7122 22 = true := by decide +kernel

private theorem block7101_43 : feeCheck 7101 43 = true := 
  check_join (G:=geometry) (hi:=13256) (picked:=picked) (price:=price)
    (start:=7101) (left:=21) (right:=22) block7101_21 block7122_22

private theorem block7059_85 : feeCheck 7059 85 = true := 
  check_join (G:=geometry) (hi:=13256) (picked:=picked) (price:=price)
    (start:=7059) (left:=42) (right:=43) block7059_42 block7101_43

private theorem block6974_170 : feeCheck 6974 170 = true := 
  check_join (G:=geometry) (hi:=13256) (picked:=picked) (price:=price)
    (start:=6974) (left:=85) (right:=85) block6974_85 block7059_85

private theorem block6804_340 : feeCheck 6804 340 = true := 
  check_join (G:=geometry) (hi:=13256) (picked:=picked) (price:=price)
    (start:=6804) (left:=170) (right:=170) block6804_170 block6974_170

private theorem block7144_21 : feeCheck 7144 21 = true := by decide +kernel

private theorem block7165_21 : feeCheck 7165 21 = true := by decide +kernel

private theorem block7144_42 : feeCheck 7144 42 = true := 
  check_join (G:=geometry) (hi:=13256) (picked:=picked) (price:=price)
    (start:=7144) (left:=21) (right:=21) block7144_21 block7165_21

private theorem block7186_21 : feeCheck 7186 21 = true := by decide +kernel

private theorem block7207_22 : feeCheck 7207 22 = true := by decide +kernel

private theorem block7186_43 : feeCheck 7186 43 = true := 
  check_join (G:=geometry) (hi:=13256) (picked:=picked) (price:=price)
    (start:=7186) (left:=21) (right:=22) block7186_21 block7207_22

private theorem block7144_85 : feeCheck 7144 85 = true := 
  check_join (G:=geometry) (hi:=13256) (picked:=picked) (price:=price)
    (start:=7144) (left:=42) (right:=43) block7144_42 block7186_43

private theorem block7229_21 : feeCheck 7229 21 = true := by decide +kernel

private theorem block7250_21 : feeCheck 7250 21 = true := by decide +kernel

private theorem block7229_42 : feeCheck 7229 42 = true := 
  check_join (G:=geometry) (hi:=13256) (picked:=picked) (price:=price)
    (start:=7229) (left:=21) (right:=21) block7229_21 block7250_21

private theorem block7271_21 : feeCheck 7271 21 = true := by decide +kernel

private theorem block7292_22 : feeCheck 7292 22 = true := by decide +kernel

private theorem block7271_43 : feeCheck 7271 43 = true := 
  check_join (G:=geometry) (hi:=13256) (picked:=picked) (price:=price)
    (start:=7271) (left:=21) (right:=22) block7271_21 block7292_22

private theorem block7229_85 : feeCheck 7229 85 = true := 
  check_join (G:=geometry) (hi:=13256) (picked:=picked) (price:=price)
    (start:=7229) (left:=42) (right:=43) block7229_42 block7271_43

private theorem block7144_170 : feeCheck 7144 170 = true := 
  check_join (G:=geometry) (hi:=13256) (picked:=picked) (price:=price)
    (start:=7144) (left:=85) (right:=85) block7144_85 block7229_85

private theorem block7314_21 : feeCheck 7314 21 = true := by decide +kernel

private theorem block7335_21 : feeCheck 7335 21 = true := by decide +kernel

private theorem block7314_42 : feeCheck 7314 42 = true := 
  check_join (G:=geometry) (hi:=13256) (picked:=picked) (price:=price)
    (start:=7314) (left:=21) (right:=21) block7314_21 block7335_21

private theorem block7356_21 : feeCheck 7356 21 = true := by decide +kernel

private theorem block7377_22 : feeCheck 7377 22 = true := by decide +kernel

private theorem block7356_43 : feeCheck 7356 43 = true := 
  check_join (G:=geometry) (hi:=13256) (picked:=picked) (price:=price)
    (start:=7356) (left:=21) (right:=22) block7356_21 block7377_22

private theorem block7314_85 : feeCheck 7314 85 = true := 
  check_join (G:=geometry) (hi:=13256) (picked:=picked) (price:=price)
    (start:=7314) (left:=42) (right:=43) block7314_42 block7356_43

private theorem block7399_21 : feeCheck 7399 21 = true := by decide +kernel

private theorem block7420_21 : feeCheck 7420 21 = true := by decide +kernel

private theorem block7399_42 : feeCheck 7399 42 = true := 
  check_join (G:=geometry) (hi:=13256) (picked:=picked) (price:=price)
    (start:=7399) (left:=21) (right:=21) block7399_21 block7420_21

private theorem block7441_21 : feeCheck 7441 21 = true := by decide +kernel

private theorem block7462_22 : feeCheck 7462 22 = true := by decide +kernel

private theorem block7441_43 : feeCheck 7441 43 = true := 
  check_join (G:=geometry) (hi:=13256) (picked:=picked) (price:=price)
    (start:=7441) (left:=21) (right:=22) block7441_21 block7462_22

private theorem block7399_85 : feeCheck 7399 85 = true := 
  check_join (G:=geometry) (hi:=13256) (picked:=picked) (price:=price)
    (start:=7399) (left:=42) (right:=43) block7399_42 block7441_43

private theorem block7314_170 : feeCheck 7314 170 = true := 
  check_join (G:=geometry) (hi:=13256) (picked:=picked) (price:=price)
    (start:=7314) (left:=85) (right:=85) block7314_85 block7399_85

private theorem block7144_340 : feeCheck 7144 340 = true := 
  check_join (G:=geometry) (hi:=13256) (picked:=picked) (price:=price)
    (start:=7144) (left:=170) (right:=170) block7144_170 block7314_170

private theorem block6804_680 : feeCheck 6804 680 = true := 
  check_join (G:=geometry) (hi:=13256) (picked:=picked) (price:=price)
    (start:=6804) (left:=340) (right:=340) block6804_340 block7144_340

private theorem block6125_1359 : feeCheck 6125 1359 = true := 
  check_join (G:=geometry) (hi:=13256) (picked:=picked) (price:=price)
    (start:=6125) (left:=679) (right:=680) block6125_679 block6804_680

private theorem block4766_2718 : feeCheck 4766 2718 = true := 
  check_join (G:=geometry) (hi:=13256) (picked:=picked) (price:=price)
    (start:=4766) (left:=1359) (right:=1359) block4766_1359 block6125_1359

private theorem block2048_5436 : feeCheck 2048 5436 = true := 
  check_join (G:=geometry) (hi:=13256) (picked:=picked) (price:=price)
    (start:=2048) (left:=2718) (right:=2718) block2048_2718 block4766_2718

private theorem block7484_21 : feeCheck 7484 21 = true := by decide +kernel

private theorem block7505_21 : feeCheck 7505 21 = true := by decide +kernel

private theorem block7484_42 : feeCheck 7484 42 = true := 
  check_join (G:=geometry) (hi:=13256) (picked:=picked) (price:=price)
    (start:=7484) (left:=21) (right:=21) block7484_21 block7505_21

private theorem block7526_21 : feeCheck 7526 21 = true := by decide +kernel

private theorem block7547_21 : feeCheck 7547 21 = true := by decide +kernel

private theorem block7526_42 : feeCheck 7526 42 = true := 
  check_join (G:=geometry) (hi:=13256) (picked:=picked) (price:=price)
    (start:=7526) (left:=21) (right:=21) block7526_21 block7547_21

private theorem block7484_84 : feeCheck 7484 84 = true := 
  check_join (G:=geometry) (hi:=13256) (picked:=picked) (price:=price)
    (start:=7484) (left:=42) (right:=42) block7484_42 block7526_42

private theorem block7568_21 : feeCheck 7568 21 = true := by decide +kernel

private theorem block7589_21 : feeCheck 7589 21 = true := by decide +kernel

private theorem block7568_42 : feeCheck 7568 42 = true := 
  check_join (G:=geometry) (hi:=13256) (picked:=picked) (price:=price)
    (start:=7568) (left:=21) (right:=21) block7568_21 block7589_21

private theorem block7610_21 : feeCheck 7610 21 = true := by decide +kernel

private theorem block7631_22 : feeCheck 7631 22 = true := by decide +kernel

private theorem block7610_43 : feeCheck 7610 43 = true := 
  check_join (G:=geometry) (hi:=13256) (picked:=picked) (price:=price)
    (start:=7610) (left:=21) (right:=22) block7610_21 block7631_22

private theorem block7568_85 : feeCheck 7568 85 = true := 
  check_join (G:=geometry) (hi:=13256) (picked:=picked) (price:=price)
    (start:=7568) (left:=42) (right:=43) block7568_42 block7610_43

private theorem block7484_169 : feeCheck 7484 169 = true := 
  check_join (G:=geometry) (hi:=13256) (picked:=picked) (price:=price)
    (start:=7484) (left:=84) (right:=85) block7484_84 block7568_85

private theorem block7653_21 : feeCheck 7653 21 = true := by decide +kernel

private theorem block7674_21 : feeCheck 7674 21 = true := by decide +kernel

private theorem block7653_42 : feeCheck 7653 42 = true := 
  check_join (G:=geometry) (hi:=13256) (picked:=picked) (price:=price)
    (start:=7653) (left:=21) (right:=21) block7653_21 block7674_21

private theorem block7695_21 : feeCheck 7695 21 = true := by decide +kernel

private theorem block7716_22 : feeCheck 7716 22 = true := by decide +kernel

private theorem block7695_43 : feeCheck 7695 43 = true := 
  check_join (G:=geometry) (hi:=13256) (picked:=picked) (price:=price)
    (start:=7695) (left:=21) (right:=22) block7695_21 block7716_22

private theorem block7653_85 : feeCheck 7653 85 = true := 
  check_join (G:=geometry) (hi:=13256) (picked:=picked) (price:=price)
    (start:=7653) (left:=42) (right:=43) block7653_42 block7695_43

private theorem block7738_21 : feeCheck 7738 21 = true := by decide +kernel

private theorem block7759_21 : feeCheck 7759 21 = true := by decide +kernel

private theorem block7738_42 : feeCheck 7738 42 = true := 
  check_join (G:=geometry) (hi:=13256) (picked:=picked) (price:=price)
    (start:=7738) (left:=21) (right:=21) block7738_21 block7759_21

private theorem block7780_21 : feeCheck 7780 21 = true := by decide +kernel

private theorem block7801_22 : feeCheck 7801 22 = true := by decide +kernel

private theorem block7780_43 : feeCheck 7780 43 = true := 
  check_join (G:=geometry) (hi:=13256) (picked:=picked) (price:=price)
    (start:=7780) (left:=21) (right:=22) block7780_21 block7801_22

private theorem block7738_85 : feeCheck 7738 85 = true := 
  check_join (G:=geometry) (hi:=13256) (picked:=picked) (price:=price)
    (start:=7738) (left:=42) (right:=43) block7738_42 block7780_43

private theorem block7653_170 : feeCheck 7653 170 = true := 
  check_join (G:=geometry) (hi:=13256) (picked:=picked) (price:=price)
    (start:=7653) (left:=85) (right:=85) block7653_85 block7738_85

private theorem block7484_339 : feeCheck 7484 339 = true := 
  check_join (G:=geometry) (hi:=13256) (picked:=picked) (price:=price)
    (start:=7484) (left:=169) (right:=170) block7484_169 block7653_170

private theorem block7823_21 : feeCheck 7823 21 = true := by decide +kernel

private theorem block7844_21 : feeCheck 7844 21 = true := by decide +kernel

private theorem block7823_42 : feeCheck 7823 42 = true := 
  check_join (G:=geometry) (hi:=13256) (picked:=picked) (price:=price)
    (start:=7823) (left:=21) (right:=21) block7823_21 block7844_21

private theorem block7865_21 : feeCheck 7865 21 = true := by decide +kernel

private theorem block7886_22 : feeCheck 7886 22 = true := by decide +kernel

private theorem block7865_43 : feeCheck 7865 43 = true := 
  check_join (G:=geometry) (hi:=13256) (picked:=picked) (price:=price)
    (start:=7865) (left:=21) (right:=22) block7865_21 block7886_22

private theorem block7823_85 : feeCheck 7823 85 = true := 
  check_join (G:=geometry) (hi:=13256) (picked:=picked) (price:=price)
    (start:=7823) (left:=42) (right:=43) block7823_42 block7865_43

private theorem block7908_21 : feeCheck 7908 21 = true := by decide +kernel

private theorem block7929_21 : feeCheck 7929 21 = true := by decide +kernel

private theorem block7908_42 : feeCheck 7908 42 = true := 
  check_join (G:=geometry) (hi:=13256) (picked:=picked) (price:=price)
    (start:=7908) (left:=21) (right:=21) block7908_21 block7929_21

private theorem block7950_21 : feeCheck 7950 21 = true := by decide +kernel

private theorem block7971_22 : feeCheck 7971 22 = true := by decide +kernel

private theorem block7950_43 : feeCheck 7950 43 = true := 
  check_join (G:=geometry) (hi:=13256) (picked:=picked) (price:=price)
    (start:=7950) (left:=21) (right:=22) block7950_21 block7971_22

private theorem block7908_85 : feeCheck 7908 85 = true := 
  check_join (G:=geometry) (hi:=13256) (picked:=picked) (price:=price)
    (start:=7908) (left:=42) (right:=43) block7908_42 block7950_43

private theorem block7823_170 : feeCheck 7823 170 = true := 
  check_join (G:=geometry) (hi:=13256) (picked:=picked) (price:=price)
    (start:=7823) (left:=85) (right:=85) block7823_85 block7908_85

private theorem block7993_21 : feeCheck 7993 21 = true := by decide +kernel

private theorem block8014_21 : feeCheck 8014 21 = true := by decide +kernel

private theorem block7993_42 : feeCheck 7993 42 = true := 
  check_join (G:=geometry) (hi:=13256) (picked:=picked) (price:=price)
    (start:=7993) (left:=21) (right:=21) block7993_21 block8014_21

private theorem block8035_21 : feeCheck 8035 21 = true := by decide +kernel

private theorem block8056_22 : feeCheck 8056 22 = true := by decide +kernel

private theorem block8035_43 : feeCheck 8035 43 = true := 
  check_join (G:=geometry) (hi:=13256) (picked:=picked) (price:=price)
    (start:=8035) (left:=21) (right:=22) block8035_21 block8056_22

private theorem block7993_85 : feeCheck 7993 85 = true := 
  check_join (G:=geometry) (hi:=13256) (picked:=picked) (price:=price)
    (start:=7993) (left:=42) (right:=43) block7993_42 block8035_43

private theorem block8078_21 : feeCheck 8078 21 = true := by decide +kernel

private theorem block8099_21 : feeCheck 8099 21 = true := by decide +kernel

private theorem block8078_42 : feeCheck 8078 42 = true := 
  check_join (G:=geometry) (hi:=13256) (picked:=picked) (price:=price)
    (start:=8078) (left:=21) (right:=21) block8078_21 block8099_21

private theorem block8120_21 : feeCheck 8120 21 = true := by decide +kernel

private theorem block8141_22 : feeCheck 8141 22 = true := by decide +kernel

private theorem block8120_43 : feeCheck 8120 43 = true := 
  check_join (G:=geometry) (hi:=13256) (picked:=picked) (price:=price)
    (start:=8120) (left:=21) (right:=22) block8120_21 block8141_22

private theorem block8078_85 : feeCheck 8078 85 = true := 
  check_join (G:=geometry) (hi:=13256) (picked:=picked) (price:=price)
    (start:=8078) (left:=42) (right:=43) block8078_42 block8120_43

private theorem block7993_170 : feeCheck 7993 170 = true := 
  check_join (G:=geometry) (hi:=13256) (picked:=picked) (price:=price)
    (start:=7993) (left:=85) (right:=85) block7993_85 block8078_85

private theorem block7823_340 : feeCheck 7823 340 = true := 
  check_join (G:=geometry) (hi:=13256) (picked:=picked) (price:=price)
    (start:=7823) (left:=170) (right:=170) block7823_170 block7993_170

private theorem block7484_679 : feeCheck 7484 679 = true := 
  check_join (G:=geometry) (hi:=13256) (picked:=picked) (price:=price)
    (start:=7484) (left:=339) (right:=340) block7484_339 block7823_340

private theorem block8163_21 : feeCheck 8163 21 = true := by decide +kernel

private theorem block8184_21 : feeCheck 8184 21 = true := by decide +kernel

private theorem block8163_42 : feeCheck 8163 42 = true := 
  check_join (G:=geometry) (hi:=13256) (picked:=picked) (price:=price)
    (start:=8163) (left:=21) (right:=21) block8163_21 block8184_21

private theorem block8205_21 : feeCheck 8205 21 = true := by decide +kernel

private theorem block8226_22 : feeCheck 8226 22 = true := by decide +kernel

private theorem block8205_43 : feeCheck 8205 43 = true := 
  check_join (G:=geometry) (hi:=13256) (picked:=picked) (price:=price)
    (start:=8205) (left:=21) (right:=22) block8205_21 block8226_22

private theorem block8163_85 : feeCheck 8163 85 = true := 
  check_join (G:=geometry) (hi:=13256) (picked:=picked) (price:=price)
    (start:=8163) (left:=42) (right:=43) block8163_42 block8205_43

private theorem block8248_21 : feeCheck 8248 21 = true := by decide +kernel

private theorem block8269_21 : feeCheck 8269 21 = true := by decide +kernel

private theorem block8248_42 : feeCheck 8248 42 = true := 
  check_join (G:=geometry) (hi:=13256) (picked:=picked) (price:=price)
    (start:=8248) (left:=21) (right:=21) block8248_21 block8269_21

private theorem block8290_21 : feeCheck 8290 21 = true := by decide +kernel

private theorem block8311_22 : feeCheck 8311 22 = true := by decide +kernel

private theorem block8290_43 : feeCheck 8290 43 = true := 
  check_join (G:=geometry) (hi:=13256) (picked:=picked) (price:=price)
    (start:=8290) (left:=21) (right:=22) block8290_21 block8311_22

private theorem block8248_85 : feeCheck 8248 85 = true := 
  check_join (G:=geometry) (hi:=13256) (picked:=picked) (price:=price)
    (start:=8248) (left:=42) (right:=43) block8248_42 block8290_43

private theorem block8163_170 : feeCheck 8163 170 = true := 
  check_join (G:=geometry) (hi:=13256) (picked:=picked) (price:=price)
    (start:=8163) (left:=85) (right:=85) block8163_85 block8248_85

private theorem block8333_21 : feeCheck 8333 21 = true := by decide +kernel

private theorem block8354_21 : feeCheck 8354 21 = true := by decide +kernel

private theorem block8333_42 : feeCheck 8333 42 = true := 
  check_join (G:=geometry) (hi:=13256) (picked:=picked) (price:=price)
    (start:=8333) (left:=21) (right:=21) block8333_21 block8354_21

private theorem block8375_21 : feeCheck 8375 21 = true := by decide +kernel

private theorem block8396_22 : feeCheck 8396 22 = true := by decide +kernel

private theorem block8375_43 : feeCheck 8375 43 = true := 
  check_join (G:=geometry) (hi:=13256) (picked:=picked) (price:=price)
    (start:=8375) (left:=21) (right:=22) block8375_21 block8396_22

private theorem block8333_85 : feeCheck 8333 85 = true := 
  check_join (G:=geometry) (hi:=13256) (picked:=picked) (price:=price)
    (start:=8333) (left:=42) (right:=43) block8333_42 block8375_43

private theorem block8418_21 : feeCheck 8418 21 = true := by decide +kernel

private theorem block8439_21 : feeCheck 8439 21 = true := by decide +kernel

private theorem block8418_42 : feeCheck 8418 42 = true := 
  check_join (G:=geometry) (hi:=13256) (picked:=picked) (price:=price)
    (start:=8418) (left:=21) (right:=21) block8418_21 block8439_21

private theorem block8460_21 : feeCheck 8460 21 = true := by decide +kernel

private theorem block8481_22 : feeCheck 8481 22 = true := by decide +kernel

private theorem block8460_43 : feeCheck 8460 43 = true := 
  check_join (G:=geometry) (hi:=13256) (picked:=picked) (price:=price)
    (start:=8460) (left:=21) (right:=22) block8460_21 block8481_22

private theorem block8418_85 : feeCheck 8418 85 = true := 
  check_join (G:=geometry) (hi:=13256) (picked:=picked) (price:=price)
    (start:=8418) (left:=42) (right:=43) block8418_42 block8460_43

private theorem block8333_170 : feeCheck 8333 170 = true := 
  check_join (G:=geometry) (hi:=13256) (picked:=picked) (price:=price)
    (start:=8333) (left:=85) (right:=85) block8333_85 block8418_85

private theorem block8163_340 : feeCheck 8163 340 = true := 
  check_join (G:=geometry) (hi:=13256) (picked:=picked) (price:=price)
    (start:=8163) (left:=170) (right:=170) block8163_170 block8333_170

private theorem block8503_21 : feeCheck 8503 21 = true := by decide +kernel

private theorem block8524_21 : feeCheck 8524 21 = true := by decide +kernel

private theorem block8503_42 : feeCheck 8503 42 = true := 
  check_join (G:=geometry) (hi:=13256) (picked:=picked) (price:=price)
    (start:=8503) (left:=21) (right:=21) block8503_21 block8524_21

private theorem block8545_21 : feeCheck 8545 21 = true := by decide +kernel

private theorem block8566_22 : feeCheck 8566 22 = true := by decide +kernel

private theorem block8545_43 : feeCheck 8545 43 = true := 
  check_join (G:=geometry) (hi:=13256) (picked:=picked) (price:=price)
    (start:=8545) (left:=21) (right:=22) block8545_21 block8566_22

private theorem block8503_85 : feeCheck 8503 85 = true := 
  check_join (G:=geometry) (hi:=13256) (picked:=picked) (price:=price)
    (start:=8503) (left:=42) (right:=43) block8503_42 block8545_43

private theorem block8588_21 : feeCheck 8588 21 = true := by decide +kernel

private theorem block8609_21 : feeCheck 8609 21 = true := by decide +kernel

private theorem block8588_42 : feeCheck 8588 42 = true := 
  check_join (G:=geometry) (hi:=13256) (picked:=picked) (price:=price)
    (start:=8588) (left:=21) (right:=21) block8588_21 block8609_21

private theorem block8630_21 : feeCheck 8630 21 = true := by decide +kernel

private theorem block8651_22 : feeCheck 8651 22 = true := by decide +kernel

private theorem block8630_43 : feeCheck 8630 43 = true := 
  check_join (G:=geometry) (hi:=13256) (picked:=picked) (price:=price)
    (start:=8630) (left:=21) (right:=22) block8630_21 block8651_22

private theorem block8588_85 : feeCheck 8588 85 = true := 
  check_join (G:=geometry) (hi:=13256) (picked:=picked) (price:=price)
    (start:=8588) (left:=42) (right:=43) block8588_42 block8630_43

private theorem block8503_170 : feeCheck 8503 170 = true := 
  check_join (G:=geometry) (hi:=13256) (picked:=picked) (price:=price)
    (start:=8503) (left:=85) (right:=85) block8503_85 block8588_85

private theorem block8673_21 : feeCheck 8673 21 = true := by decide +kernel

private theorem block8694_21 : feeCheck 8694 21 = true := by decide +kernel

private theorem block8673_42 : feeCheck 8673 42 = true := 
  check_join (G:=geometry) (hi:=13256) (picked:=picked) (price:=price)
    (start:=8673) (left:=21) (right:=21) block8673_21 block8694_21

private theorem block8715_21 : feeCheck 8715 21 = true := by decide +kernel

private theorem block8736_22 : feeCheck 8736 22 = true := by decide +kernel

private theorem block8715_43 : feeCheck 8715 43 = true := 
  check_join (G:=geometry) (hi:=13256) (picked:=picked) (price:=price)
    (start:=8715) (left:=21) (right:=22) block8715_21 block8736_22

private theorem block8673_85 : feeCheck 8673 85 = true := 
  check_join (G:=geometry) (hi:=13256) (picked:=picked) (price:=price)
    (start:=8673) (left:=42) (right:=43) block8673_42 block8715_43

private theorem block8758_21 : feeCheck 8758 21 = true := by decide +kernel

private theorem block8779_21 : feeCheck 8779 21 = true := by decide +kernel

private theorem block8758_42 : feeCheck 8758 42 = true := 
  check_join (G:=geometry) (hi:=13256) (picked:=picked) (price:=price)
    (start:=8758) (left:=21) (right:=21) block8758_21 block8779_21

private theorem block8800_21 : feeCheck 8800 21 = true := by decide +kernel

private theorem block8821_22 : feeCheck 8821 22 = true := by decide +kernel

private theorem block8800_43 : feeCheck 8800 43 = true := 
  check_join (G:=geometry) (hi:=13256) (picked:=picked) (price:=price)
    (start:=8800) (left:=21) (right:=22) block8800_21 block8821_22

private theorem block8758_85 : feeCheck 8758 85 = true := 
  check_join (G:=geometry) (hi:=13256) (picked:=picked) (price:=price)
    (start:=8758) (left:=42) (right:=43) block8758_42 block8800_43

private theorem block8673_170 : feeCheck 8673 170 = true := 
  check_join (G:=geometry) (hi:=13256) (picked:=picked) (price:=price)
    (start:=8673) (left:=85) (right:=85) block8673_85 block8758_85

private theorem block8503_340 : feeCheck 8503 340 = true := 
  check_join (G:=geometry) (hi:=13256) (picked:=picked) (price:=price)
    (start:=8503) (left:=170) (right:=170) block8503_170 block8673_170

private theorem block8163_680 : feeCheck 8163 680 = true := 
  check_join (G:=geometry) (hi:=13256) (picked:=picked) (price:=price)
    (start:=8163) (left:=340) (right:=340) block8163_340 block8503_340

private theorem block7484_1359 : feeCheck 7484 1359 = true := 
  check_join (G:=geometry) (hi:=13256) (picked:=picked) (price:=price)
    (start:=7484) (left:=679) (right:=680) block7484_679 block8163_680

private theorem block8843_21 : feeCheck 8843 21 = true := by decide +kernel

private theorem block8864_21 : feeCheck 8864 21 = true := by decide +kernel

private theorem block8843_42 : feeCheck 8843 42 = true := 
  check_join (G:=geometry) (hi:=13256) (picked:=picked) (price:=price)
    (start:=8843) (left:=21) (right:=21) block8843_21 block8864_21

private theorem block8885_21 : feeCheck 8885 21 = true := by decide +kernel

private theorem block8906_21 : feeCheck 8906 21 = true := by decide +kernel

private theorem block8885_42 : feeCheck 8885 42 = true := 
  check_join (G:=geometry) (hi:=13256) (picked:=picked) (price:=price)
    (start:=8885) (left:=21) (right:=21) block8885_21 block8906_21

private theorem block8843_84 : feeCheck 8843 84 = true := 
  check_join (G:=geometry) (hi:=13256) (picked:=picked) (price:=price)
    (start:=8843) (left:=42) (right:=42) block8843_42 block8885_42

private theorem block8927_21 : feeCheck 8927 21 = true := by decide +kernel

private theorem block8948_21 : feeCheck 8948 21 = true := by decide +kernel

private theorem block8927_42 : feeCheck 8927 42 = true := 
  check_join (G:=geometry) (hi:=13256) (picked:=picked) (price:=price)
    (start:=8927) (left:=21) (right:=21) block8927_21 block8948_21

private theorem block8969_21 : feeCheck 8969 21 = true := by decide +kernel

private theorem block8990_22 : feeCheck 8990 22 = true := by decide +kernel

private theorem block8969_43 : feeCheck 8969 43 = true := 
  check_join (G:=geometry) (hi:=13256) (picked:=picked) (price:=price)
    (start:=8969) (left:=21) (right:=22) block8969_21 block8990_22

private theorem block8927_85 : feeCheck 8927 85 = true := 
  check_join (G:=geometry) (hi:=13256) (picked:=picked) (price:=price)
    (start:=8927) (left:=42) (right:=43) block8927_42 block8969_43

private theorem block8843_169 : feeCheck 8843 169 = true := 
  check_join (G:=geometry) (hi:=13256) (picked:=picked) (price:=price)
    (start:=8843) (left:=84) (right:=85) block8843_84 block8927_85

private theorem block9012_21 : feeCheck 9012 21 = true := by decide +kernel

private theorem block9033_21 : feeCheck 9033 21 = true := by decide +kernel

private theorem block9012_42 : feeCheck 9012 42 = true := 
  check_join (G:=geometry) (hi:=13256) (picked:=picked) (price:=price)
    (start:=9012) (left:=21) (right:=21) block9012_21 block9033_21

private theorem block9054_21 : feeCheck 9054 21 = true := by decide +kernel

private theorem block9075_22 : feeCheck 9075 22 = true := by decide +kernel

private theorem block9054_43 : feeCheck 9054 43 = true := 
  check_join (G:=geometry) (hi:=13256) (picked:=picked) (price:=price)
    (start:=9054) (left:=21) (right:=22) block9054_21 block9075_22

private theorem block9012_85 : feeCheck 9012 85 = true := 
  check_join (G:=geometry) (hi:=13256) (picked:=picked) (price:=price)
    (start:=9012) (left:=42) (right:=43) block9012_42 block9054_43

private theorem block9097_21 : feeCheck 9097 21 = true := by decide +kernel

private theorem block9118_21 : feeCheck 9118 21 = true := by decide +kernel

private theorem block9097_42 : feeCheck 9097 42 = true := 
  check_join (G:=geometry) (hi:=13256) (picked:=picked) (price:=price)
    (start:=9097) (left:=21) (right:=21) block9097_21 block9118_21

private theorem block9139_21 : feeCheck 9139 21 = true := by decide +kernel

private theorem block9160_22 : feeCheck 9160 22 = true := by decide +kernel

private theorem block9139_43 : feeCheck 9139 43 = true := 
  check_join (G:=geometry) (hi:=13256) (picked:=picked) (price:=price)
    (start:=9139) (left:=21) (right:=22) block9139_21 block9160_22

private theorem block9097_85 : feeCheck 9097 85 = true := 
  check_join (G:=geometry) (hi:=13256) (picked:=picked) (price:=price)
    (start:=9097) (left:=42) (right:=43) block9097_42 block9139_43

private theorem block9012_170 : feeCheck 9012 170 = true := 
  check_join (G:=geometry) (hi:=13256) (picked:=picked) (price:=price)
    (start:=9012) (left:=85) (right:=85) block9012_85 block9097_85

private theorem block8843_339 : feeCheck 8843 339 = true := 
  check_join (G:=geometry) (hi:=13256) (picked:=picked) (price:=price)
    (start:=8843) (left:=169) (right:=170) block8843_169 block9012_170

private theorem block9182_21 : feeCheck 9182 21 = true := by decide +kernel

private theorem block9203_21 : feeCheck 9203 21 = true := by decide +kernel

private theorem block9182_42 : feeCheck 9182 42 = true := 
  check_join (G:=geometry) (hi:=13256) (picked:=picked) (price:=price)
    (start:=9182) (left:=21) (right:=21) block9182_21 block9203_21

private theorem block9224_21 : feeCheck 9224 21 = true := by decide +kernel

private theorem block9245_22 : feeCheck 9245 22 = true := by decide +kernel

private theorem block9224_43 : feeCheck 9224 43 = true := 
  check_join (G:=geometry) (hi:=13256) (picked:=picked) (price:=price)
    (start:=9224) (left:=21) (right:=22) block9224_21 block9245_22

private theorem block9182_85 : feeCheck 9182 85 = true := 
  check_join (G:=geometry) (hi:=13256) (picked:=picked) (price:=price)
    (start:=9182) (left:=42) (right:=43) block9182_42 block9224_43

private theorem block9267_21 : feeCheck 9267 21 = true := by decide +kernel

private theorem block9288_21 : feeCheck 9288 21 = true := by decide +kernel

private theorem block9267_42 : feeCheck 9267 42 = true := 
  check_join (G:=geometry) (hi:=13256) (picked:=picked) (price:=price)
    (start:=9267) (left:=21) (right:=21) block9267_21 block9288_21

private theorem block9309_21 : feeCheck 9309 21 = true := by decide +kernel

private theorem block9330_22 : feeCheck 9330 22 = true := by decide +kernel

private theorem block9309_43 : feeCheck 9309 43 = true := 
  check_join (G:=geometry) (hi:=13256) (picked:=picked) (price:=price)
    (start:=9309) (left:=21) (right:=22) block9309_21 block9330_22

private theorem block9267_85 : feeCheck 9267 85 = true := 
  check_join (G:=geometry) (hi:=13256) (picked:=picked) (price:=price)
    (start:=9267) (left:=42) (right:=43) block9267_42 block9309_43

private theorem block9182_170 : feeCheck 9182 170 = true := 
  check_join (G:=geometry) (hi:=13256) (picked:=picked) (price:=price)
    (start:=9182) (left:=85) (right:=85) block9182_85 block9267_85

private theorem block9352_21 : feeCheck 9352 21 = true := by decide +kernel

private theorem block9373_21 : feeCheck 9373 21 = true := by decide +kernel

private theorem block9352_42 : feeCheck 9352 42 = true := 
  check_join (G:=geometry) (hi:=13256) (picked:=picked) (price:=price)
    (start:=9352) (left:=21) (right:=21) block9352_21 block9373_21

private theorem block9394_21 : feeCheck 9394 21 = true := by decide +kernel

private theorem block9415_22 : feeCheck 9415 22 = true := by decide +kernel

private theorem block9394_43 : feeCheck 9394 43 = true := 
  check_join (G:=geometry) (hi:=13256) (picked:=picked) (price:=price)
    (start:=9394) (left:=21) (right:=22) block9394_21 block9415_22

private theorem block9352_85 : feeCheck 9352 85 = true := 
  check_join (G:=geometry) (hi:=13256) (picked:=picked) (price:=price)
    (start:=9352) (left:=42) (right:=43) block9352_42 block9394_43

private theorem block9437_21 : feeCheck 9437 21 = true := by decide +kernel

private theorem block9458_21 : feeCheck 9458 21 = true := by decide +kernel

private theorem block9437_42 : feeCheck 9437 42 = true := 
  check_join (G:=geometry) (hi:=13256) (picked:=picked) (price:=price)
    (start:=9437) (left:=21) (right:=21) block9437_21 block9458_21

private theorem block9479_21 : feeCheck 9479 21 = true := by decide +kernel

private theorem block9500_22 : feeCheck 9500 22 = true := by decide +kernel

private theorem block9479_43 : feeCheck 9479 43 = true := 
  check_join (G:=geometry) (hi:=13256) (picked:=picked) (price:=price)
    (start:=9479) (left:=21) (right:=22) block9479_21 block9500_22

private theorem block9437_85 : feeCheck 9437 85 = true := 
  check_join (G:=geometry) (hi:=13256) (picked:=picked) (price:=price)
    (start:=9437) (left:=42) (right:=43) block9437_42 block9479_43

private theorem block9352_170 : feeCheck 9352 170 = true := 
  check_join (G:=geometry) (hi:=13256) (picked:=picked) (price:=price)
    (start:=9352) (left:=85) (right:=85) block9352_85 block9437_85

private theorem block9182_340 : feeCheck 9182 340 = true := 
  check_join (G:=geometry) (hi:=13256) (picked:=picked) (price:=price)
    (start:=9182) (left:=170) (right:=170) block9182_170 block9352_170

private theorem block8843_679 : feeCheck 8843 679 = true := 
  check_join (G:=geometry) (hi:=13256) (picked:=picked) (price:=price)
    (start:=8843) (left:=339) (right:=340) block8843_339 block9182_340

private theorem block9522_21 : feeCheck 9522 21 = true := by decide +kernel

private theorem block9543_21 : feeCheck 9543 21 = true := by decide +kernel

private theorem block9522_42 : feeCheck 9522 42 = true := 
  check_join (G:=geometry) (hi:=13256) (picked:=picked) (price:=price)
    (start:=9522) (left:=21) (right:=21) block9522_21 block9543_21

private theorem block9564_21 : feeCheck 9564 21 = true := by decide +kernel

private theorem block9585_22 : feeCheck 9585 22 = true := by decide +kernel

private theorem block9564_43 : feeCheck 9564 43 = true := 
  check_join (G:=geometry) (hi:=13256) (picked:=picked) (price:=price)
    (start:=9564) (left:=21) (right:=22) block9564_21 block9585_22

private theorem block9522_85 : feeCheck 9522 85 = true := 
  check_join (G:=geometry) (hi:=13256) (picked:=picked) (price:=price)
    (start:=9522) (left:=42) (right:=43) block9522_42 block9564_43

private theorem block9607_21 : feeCheck 9607 21 = true := by decide +kernel

private theorem block9628_21 : feeCheck 9628 21 = true := by decide +kernel

private theorem block9607_42 : feeCheck 9607 42 = true := 
  check_join (G:=geometry) (hi:=13256) (picked:=picked) (price:=price)
    (start:=9607) (left:=21) (right:=21) block9607_21 block9628_21

private theorem block9649_21 : feeCheck 9649 21 = true := by decide +kernel

private theorem block9670_22 : feeCheck 9670 22 = true := by decide +kernel

private theorem block9649_43 : feeCheck 9649 43 = true := 
  check_join (G:=geometry) (hi:=13256) (picked:=picked) (price:=price)
    (start:=9649) (left:=21) (right:=22) block9649_21 block9670_22

private theorem block9607_85 : feeCheck 9607 85 = true := 
  check_join (G:=geometry) (hi:=13256) (picked:=picked) (price:=price)
    (start:=9607) (left:=42) (right:=43) block9607_42 block9649_43

private theorem block9522_170 : feeCheck 9522 170 = true := 
  check_join (G:=geometry) (hi:=13256) (picked:=picked) (price:=price)
    (start:=9522) (left:=85) (right:=85) block9522_85 block9607_85

private theorem block9692_21 : feeCheck 9692 21 = true := by decide +kernel

private theorem block9713_21 : feeCheck 9713 21 = true := by decide +kernel

private theorem block9692_42 : feeCheck 9692 42 = true := 
  check_join (G:=geometry) (hi:=13256) (picked:=picked) (price:=price)
    (start:=9692) (left:=21) (right:=21) block9692_21 block9713_21

private theorem block9734_21 : feeCheck 9734 21 = true := by decide +kernel

private theorem block9755_22 : feeCheck 9755 22 = true := by decide +kernel

private theorem block9734_43 : feeCheck 9734 43 = true := 
  check_join (G:=geometry) (hi:=13256) (picked:=picked) (price:=price)
    (start:=9734) (left:=21) (right:=22) block9734_21 block9755_22

private theorem block9692_85 : feeCheck 9692 85 = true := 
  check_join (G:=geometry) (hi:=13256) (picked:=picked) (price:=price)
    (start:=9692) (left:=42) (right:=43) block9692_42 block9734_43

private theorem block9777_21 : feeCheck 9777 21 = true := by decide +kernel

private theorem block9798_21 : feeCheck 9798 21 = true := by decide +kernel

private theorem block9777_42 : feeCheck 9777 42 = true := 
  check_join (G:=geometry) (hi:=13256) (picked:=picked) (price:=price)
    (start:=9777) (left:=21) (right:=21) block9777_21 block9798_21

private theorem block9819_21 : feeCheck 9819 21 = true := by decide +kernel

private theorem block9840_22 : feeCheck 9840 22 = true := by decide +kernel

private theorem block9819_43 : feeCheck 9819 43 = true := 
  check_join (G:=geometry) (hi:=13256) (picked:=picked) (price:=price)
    (start:=9819) (left:=21) (right:=22) block9819_21 block9840_22

private theorem block9777_85 : feeCheck 9777 85 = true := 
  check_join (G:=geometry) (hi:=13256) (picked:=picked) (price:=price)
    (start:=9777) (left:=42) (right:=43) block9777_42 block9819_43

private theorem block9692_170 : feeCheck 9692 170 = true := 
  check_join (G:=geometry) (hi:=13256) (picked:=picked) (price:=price)
    (start:=9692) (left:=85) (right:=85) block9692_85 block9777_85

private theorem block9522_340 : feeCheck 9522 340 = true := 
  check_join (G:=geometry) (hi:=13256) (picked:=picked) (price:=price)
    (start:=9522) (left:=170) (right:=170) block9522_170 block9692_170

private theorem block9862_21 : feeCheck 9862 21 = true := by decide +kernel

private theorem block9883_21 : feeCheck 9883 21 = true := by decide +kernel

private theorem block9862_42 : feeCheck 9862 42 = true := 
  check_join (G:=geometry) (hi:=13256) (picked:=picked) (price:=price)
    (start:=9862) (left:=21) (right:=21) block9862_21 block9883_21

private theorem block9904_21 : feeCheck 9904 21 = true := by decide +kernel

private theorem block9925_22 : feeCheck 9925 22 = true := by decide +kernel

private theorem block9904_43 : feeCheck 9904 43 = true := 
  check_join (G:=geometry) (hi:=13256) (picked:=picked) (price:=price)
    (start:=9904) (left:=21) (right:=22) block9904_21 block9925_22

private theorem block9862_85 : feeCheck 9862 85 = true := 
  check_join (G:=geometry) (hi:=13256) (picked:=picked) (price:=price)
    (start:=9862) (left:=42) (right:=43) block9862_42 block9904_43

private theorem block9947_21 : feeCheck 9947 21 = true := by decide +kernel

private theorem block9968_21 : feeCheck 9968 21 = true := by decide +kernel

private theorem block9947_42 : feeCheck 9947 42 = true := 
  check_join (G:=geometry) (hi:=13256) (picked:=picked) (price:=price)
    (start:=9947) (left:=21) (right:=21) block9947_21 block9968_21

private theorem block9989_21 : feeCheck 9989 21 = true := by decide +kernel

private theorem block10010_22 : feeCheck 10010 22 = true := by decide +kernel

private theorem block9989_43 : feeCheck 9989 43 = true := 
  check_join (G:=geometry) (hi:=13256) (picked:=picked) (price:=price)
    (start:=9989) (left:=21) (right:=22) block9989_21 block10010_22

private theorem block9947_85 : feeCheck 9947 85 = true := 
  check_join (G:=geometry) (hi:=13256) (picked:=picked) (price:=price)
    (start:=9947) (left:=42) (right:=43) block9947_42 block9989_43

private theorem block9862_170 : feeCheck 9862 170 = true := 
  check_join (G:=geometry) (hi:=13256) (picked:=picked) (price:=price)
    (start:=9862) (left:=85) (right:=85) block9862_85 block9947_85

private theorem block10032_21 : feeCheck 10032 21 = true := by decide +kernel

private theorem block10053_21 : feeCheck 10053 21 = true := by decide +kernel

private theorem block10032_42 : feeCheck 10032 42 = true := 
  check_join (G:=geometry) (hi:=13256) (picked:=picked) (price:=price)
    (start:=10032) (left:=21) (right:=21) block10032_21 block10053_21

private theorem block10074_21 : feeCheck 10074 21 = true := by decide +kernel

private theorem block10095_22 : feeCheck 10095 22 = true := by decide +kernel

private theorem block10074_43 : feeCheck 10074 43 = true := 
  check_join (G:=geometry) (hi:=13256) (picked:=picked) (price:=price)
    (start:=10074) (left:=21) (right:=22) block10074_21 block10095_22

private theorem block10032_85 : feeCheck 10032 85 = true := 
  check_join (G:=geometry) (hi:=13256) (picked:=picked) (price:=price)
    (start:=10032) (left:=42) (right:=43) block10032_42 block10074_43

private theorem block10117_21 : feeCheck 10117 21 = true := by decide +kernel

private theorem block10138_21 : feeCheck 10138 21 = true := by decide +kernel

private theorem block10117_42 : feeCheck 10117 42 = true := 
  check_join (G:=geometry) (hi:=13256) (picked:=picked) (price:=price)
    (start:=10117) (left:=21) (right:=21) block10117_21 block10138_21

private theorem block10159_21 : feeCheck 10159 21 = true := by decide +kernel

private theorem block10180_22 : feeCheck 10180 22 = true := by decide +kernel

private theorem block10159_43 : feeCheck 10159 43 = true := 
  check_join (G:=geometry) (hi:=13256) (picked:=picked) (price:=price)
    (start:=10159) (left:=21) (right:=22) block10159_21 block10180_22

private theorem block10117_85 : feeCheck 10117 85 = true := 
  check_join (G:=geometry) (hi:=13256) (picked:=picked) (price:=price)
    (start:=10117) (left:=42) (right:=43) block10117_42 block10159_43

private theorem block10032_170 : feeCheck 10032 170 = true := 
  check_join (G:=geometry) (hi:=13256) (picked:=picked) (price:=price)
    (start:=10032) (left:=85) (right:=85) block10032_85 block10117_85

private theorem block9862_340 : feeCheck 9862 340 = true := 
  check_join (G:=geometry) (hi:=13256) (picked:=picked) (price:=price)
    (start:=9862) (left:=170) (right:=170) block9862_170 block10032_170

private theorem block9522_680 : feeCheck 9522 680 = true := 
  check_join (G:=geometry) (hi:=13256) (picked:=picked) (price:=price)
    (start:=9522) (left:=340) (right:=340) block9522_340 block9862_340

private theorem block8843_1359 : feeCheck 8843 1359 = true := 
  check_join (G:=geometry) (hi:=13256) (picked:=picked) (price:=price)
    (start:=8843) (left:=679) (right:=680) block8843_679 block9522_680

private theorem block7484_2718 : feeCheck 7484 2718 = true := 
  check_join (G:=geometry) (hi:=13256) (picked:=picked) (price:=price)
    (start:=7484) (left:=1359) (right:=1359) block7484_1359 block8843_1359

private theorem block10202_21 : feeCheck 10202 21 = true := by decide +kernel

private theorem block10223_21 : feeCheck 10223 21 = true := by decide +kernel

private theorem block10202_42 : feeCheck 10202 42 = true := 
  check_join (G:=geometry) (hi:=13256) (picked:=picked) (price:=price)
    (start:=10202) (left:=21) (right:=21) block10202_21 block10223_21

private theorem block10244_21 : feeCheck 10244 21 = true := by decide +kernel

private theorem block10265_21 : feeCheck 10265 21 = true := by decide +kernel

private theorem block10244_42 : feeCheck 10244 42 = true := 
  check_join (G:=geometry) (hi:=13256) (picked:=picked) (price:=price)
    (start:=10244) (left:=21) (right:=21) block10244_21 block10265_21

private theorem block10202_84 : feeCheck 10202 84 = true := 
  check_join (G:=geometry) (hi:=13256) (picked:=picked) (price:=price)
    (start:=10202) (left:=42) (right:=42) block10202_42 block10244_42

private theorem block10286_21 : feeCheck 10286 21 = true := by decide +kernel

private theorem block10307_21 : feeCheck 10307 21 = true := by decide +kernel

private theorem block10286_42 : feeCheck 10286 42 = true := 
  check_join (G:=geometry) (hi:=13256) (picked:=picked) (price:=price)
    (start:=10286) (left:=21) (right:=21) block10286_21 block10307_21

private theorem block10328_21 : feeCheck 10328 21 = true := by decide +kernel

private theorem block10349_22 : feeCheck 10349 22 = true := by decide +kernel

private theorem block10328_43 : feeCheck 10328 43 = true := 
  check_join (G:=geometry) (hi:=13256) (picked:=picked) (price:=price)
    (start:=10328) (left:=21) (right:=22) block10328_21 block10349_22

private theorem block10286_85 : feeCheck 10286 85 = true := 
  check_join (G:=geometry) (hi:=13256) (picked:=picked) (price:=price)
    (start:=10286) (left:=42) (right:=43) block10286_42 block10328_43

private theorem block10202_169 : feeCheck 10202 169 = true := 
  check_join (G:=geometry) (hi:=13256) (picked:=picked) (price:=price)
    (start:=10202) (left:=84) (right:=85) block10202_84 block10286_85

private theorem block10371_21 : feeCheck 10371 21 = true := by decide +kernel

private theorem block10392_21 : feeCheck 10392 21 = true := by decide +kernel

private theorem block10371_42 : feeCheck 10371 42 = true := 
  check_join (G:=geometry) (hi:=13256) (picked:=picked) (price:=price)
    (start:=10371) (left:=21) (right:=21) block10371_21 block10392_21

private theorem block10413_21 : feeCheck 10413 21 = true := by decide +kernel

private theorem block10434_22 : feeCheck 10434 22 = true := by decide +kernel

private theorem block10413_43 : feeCheck 10413 43 = true := 
  check_join (G:=geometry) (hi:=13256) (picked:=picked) (price:=price)
    (start:=10413) (left:=21) (right:=22) block10413_21 block10434_22

private theorem block10371_85 : feeCheck 10371 85 = true := 
  check_join (G:=geometry) (hi:=13256) (picked:=picked) (price:=price)
    (start:=10371) (left:=42) (right:=43) block10371_42 block10413_43

private theorem block10456_21 : feeCheck 10456 21 = true := by decide +kernel

private theorem block10477_21 : feeCheck 10477 21 = true := by decide +kernel

private theorem block10456_42 : feeCheck 10456 42 = true := 
  check_join (G:=geometry) (hi:=13256) (picked:=picked) (price:=price)
    (start:=10456) (left:=21) (right:=21) block10456_21 block10477_21

private theorem block10498_21 : feeCheck 10498 21 = true := by decide +kernel

private theorem block10519_22 : feeCheck 10519 22 = true := by decide +kernel

private theorem block10498_43 : feeCheck 10498 43 = true := 
  check_join (G:=geometry) (hi:=13256) (picked:=picked) (price:=price)
    (start:=10498) (left:=21) (right:=22) block10498_21 block10519_22

private theorem block10456_85 : feeCheck 10456 85 = true := 
  check_join (G:=geometry) (hi:=13256) (picked:=picked) (price:=price)
    (start:=10456) (left:=42) (right:=43) block10456_42 block10498_43

private theorem block10371_170 : feeCheck 10371 170 = true := 
  check_join (G:=geometry) (hi:=13256) (picked:=picked) (price:=price)
    (start:=10371) (left:=85) (right:=85) block10371_85 block10456_85

private theorem block10202_339 : feeCheck 10202 339 = true := 
  check_join (G:=geometry) (hi:=13256) (picked:=picked) (price:=price)
    (start:=10202) (left:=169) (right:=170) block10202_169 block10371_170

private theorem block10541_21 : feeCheck 10541 21 = true := by decide +kernel

private theorem block10562_21 : feeCheck 10562 21 = true := by decide +kernel

private theorem block10541_42 : feeCheck 10541 42 = true := 
  check_join (G:=geometry) (hi:=13256) (picked:=picked) (price:=price)
    (start:=10541) (left:=21) (right:=21) block10541_21 block10562_21

private theorem block10583_21 : feeCheck 10583 21 = true := by decide +kernel

private theorem block10604_22 : feeCheck 10604 22 = true := by decide +kernel

private theorem block10583_43 : feeCheck 10583 43 = true := 
  check_join (G:=geometry) (hi:=13256) (picked:=picked) (price:=price)
    (start:=10583) (left:=21) (right:=22) block10583_21 block10604_22

private theorem block10541_85 : feeCheck 10541 85 = true := 
  check_join (G:=geometry) (hi:=13256) (picked:=picked) (price:=price)
    (start:=10541) (left:=42) (right:=43) block10541_42 block10583_43

private theorem block10626_21 : feeCheck 10626 21 = true := by decide +kernel

private theorem block10647_21 : feeCheck 10647 21 = true := by decide +kernel

private theorem block10626_42 : feeCheck 10626 42 = true := 
  check_join (G:=geometry) (hi:=13256) (picked:=picked) (price:=price)
    (start:=10626) (left:=21) (right:=21) block10626_21 block10647_21

private theorem block10668_21 : feeCheck 10668 21 = true := by decide +kernel

private theorem block10689_22 : feeCheck 10689 22 = true := by decide +kernel

private theorem block10668_43 : feeCheck 10668 43 = true := 
  check_join (G:=geometry) (hi:=13256) (picked:=picked) (price:=price)
    (start:=10668) (left:=21) (right:=22) block10668_21 block10689_22

private theorem block10626_85 : feeCheck 10626 85 = true := 
  check_join (G:=geometry) (hi:=13256) (picked:=picked) (price:=price)
    (start:=10626) (left:=42) (right:=43) block10626_42 block10668_43

private theorem block10541_170 : feeCheck 10541 170 = true := 
  check_join (G:=geometry) (hi:=13256) (picked:=picked) (price:=price)
    (start:=10541) (left:=85) (right:=85) block10541_85 block10626_85

private theorem block10711_21 : feeCheck 10711 21 = true := by decide +kernel

private theorem block10732_21 : feeCheck 10732 21 = true := by decide +kernel

private theorem block10711_42 : feeCheck 10711 42 = true := 
  check_join (G:=geometry) (hi:=13256) (picked:=picked) (price:=price)
    (start:=10711) (left:=21) (right:=21) block10711_21 block10732_21

private theorem block10753_21 : feeCheck 10753 21 = true := by decide +kernel

private theorem block10774_22 : feeCheck 10774 22 = true := by decide +kernel

private theorem block10753_43 : feeCheck 10753 43 = true := 
  check_join (G:=geometry) (hi:=13256) (picked:=picked) (price:=price)
    (start:=10753) (left:=21) (right:=22) block10753_21 block10774_22

private theorem block10711_85 : feeCheck 10711 85 = true := 
  check_join (G:=geometry) (hi:=13256) (picked:=picked) (price:=price)
    (start:=10711) (left:=42) (right:=43) block10711_42 block10753_43

private theorem block10796_21 : feeCheck 10796 21 = true := by decide +kernel

private theorem block10817_21 : feeCheck 10817 21 = true := by decide +kernel

private theorem block10796_42 : feeCheck 10796 42 = true := 
  check_join (G:=geometry) (hi:=13256) (picked:=picked) (price:=price)
    (start:=10796) (left:=21) (right:=21) block10796_21 block10817_21

private theorem block10838_21 : feeCheck 10838 21 = true := by decide +kernel

private theorem block10859_22 : feeCheck 10859 22 = true := by decide +kernel

private theorem block10838_43 : feeCheck 10838 43 = true := 
  check_join (G:=geometry) (hi:=13256) (picked:=picked) (price:=price)
    (start:=10838) (left:=21) (right:=22) block10838_21 block10859_22

private theorem block10796_85 : feeCheck 10796 85 = true := 
  check_join (G:=geometry) (hi:=13256) (picked:=picked) (price:=price)
    (start:=10796) (left:=42) (right:=43) block10796_42 block10838_43

private theorem block10711_170 : feeCheck 10711 170 = true := 
  check_join (G:=geometry) (hi:=13256) (picked:=picked) (price:=price)
    (start:=10711) (left:=85) (right:=85) block10711_85 block10796_85

private theorem block10541_340 : feeCheck 10541 340 = true := 
  check_join (G:=geometry) (hi:=13256) (picked:=picked) (price:=price)
    (start:=10541) (left:=170) (right:=170) block10541_170 block10711_170

private theorem block10202_679 : feeCheck 10202 679 = true := 
  check_join (G:=geometry) (hi:=13256) (picked:=picked) (price:=price)
    (start:=10202) (left:=339) (right:=340) block10202_339 block10541_340

private theorem block10881_21 : feeCheck 10881 21 = true := by decide +kernel

private theorem block10902_21 : feeCheck 10902 21 = true := by decide +kernel

private theorem block10881_42 : feeCheck 10881 42 = true := 
  check_join (G:=geometry) (hi:=13256) (picked:=picked) (price:=price)
    (start:=10881) (left:=21) (right:=21) block10881_21 block10902_21

private theorem block10923_21 : feeCheck 10923 21 = true := by decide +kernel

private theorem block10944_22 : feeCheck 10944 22 = true := by decide +kernel

private theorem block10923_43 : feeCheck 10923 43 = true := 
  check_join (G:=geometry) (hi:=13256) (picked:=picked) (price:=price)
    (start:=10923) (left:=21) (right:=22) block10923_21 block10944_22

private theorem block10881_85 : feeCheck 10881 85 = true := 
  check_join (G:=geometry) (hi:=13256) (picked:=picked) (price:=price)
    (start:=10881) (left:=42) (right:=43) block10881_42 block10923_43

private theorem block10966_21 : feeCheck 10966 21 = true := by decide +kernel

private theorem block10987_21 : feeCheck 10987 21 = true := by decide +kernel

private theorem block10966_42 : feeCheck 10966 42 = true := 
  check_join (G:=geometry) (hi:=13256) (picked:=picked) (price:=price)
    (start:=10966) (left:=21) (right:=21) block10966_21 block10987_21

private theorem block11008_21 : feeCheck 11008 21 = true := by decide +kernel

private theorem block11029_22 : feeCheck 11029 22 = true := by decide +kernel

private theorem block11008_43 : feeCheck 11008 43 = true := 
  check_join (G:=geometry) (hi:=13256) (picked:=picked) (price:=price)
    (start:=11008) (left:=21) (right:=22) block11008_21 block11029_22

private theorem block10966_85 : feeCheck 10966 85 = true := 
  check_join (G:=geometry) (hi:=13256) (picked:=picked) (price:=price)
    (start:=10966) (left:=42) (right:=43) block10966_42 block11008_43

private theorem block10881_170 : feeCheck 10881 170 = true := 
  check_join (G:=geometry) (hi:=13256) (picked:=picked) (price:=price)
    (start:=10881) (left:=85) (right:=85) block10881_85 block10966_85

private theorem block11051_21 : feeCheck 11051 21 = true := by decide +kernel

private theorem block11072_21 : feeCheck 11072 21 = true := by decide +kernel

private theorem block11051_42 : feeCheck 11051 42 = true := 
  check_join (G:=geometry) (hi:=13256) (picked:=picked) (price:=price)
    (start:=11051) (left:=21) (right:=21) block11051_21 block11072_21

private theorem block11093_21 : feeCheck 11093 21 = true := by decide +kernel

private theorem block11114_22 : feeCheck 11114 22 = true := by decide +kernel

private theorem block11093_43 : feeCheck 11093 43 = true := 
  check_join (G:=geometry) (hi:=13256) (picked:=picked) (price:=price)
    (start:=11093) (left:=21) (right:=22) block11093_21 block11114_22

private theorem block11051_85 : feeCheck 11051 85 = true := 
  check_join (G:=geometry) (hi:=13256) (picked:=picked) (price:=price)
    (start:=11051) (left:=42) (right:=43) block11051_42 block11093_43

private theorem block11136_21 : feeCheck 11136 21 = true := by decide +kernel

private theorem block11157_21 : feeCheck 11157 21 = true := by decide +kernel

private theorem block11136_42 : feeCheck 11136 42 = true := 
  check_join (G:=geometry) (hi:=13256) (picked:=picked) (price:=price)
    (start:=11136) (left:=21) (right:=21) block11136_21 block11157_21

private theorem block11178_21 : feeCheck 11178 21 = true := by decide +kernel

private theorem block11199_22 : feeCheck 11199 22 = true := by decide +kernel

private theorem block11178_43 : feeCheck 11178 43 = true := 
  check_join (G:=geometry) (hi:=13256) (picked:=picked) (price:=price)
    (start:=11178) (left:=21) (right:=22) block11178_21 block11199_22

private theorem block11136_85 : feeCheck 11136 85 = true := 
  check_join (G:=geometry) (hi:=13256) (picked:=picked) (price:=price)
    (start:=11136) (left:=42) (right:=43) block11136_42 block11178_43

private theorem block11051_170 : feeCheck 11051 170 = true := 
  check_join (G:=geometry) (hi:=13256) (picked:=picked) (price:=price)
    (start:=11051) (left:=85) (right:=85) block11051_85 block11136_85

private theorem block10881_340 : feeCheck 10881 340 = true := 
  check_join (G:=geometry) (hi:=13256) (picked:=picked) (price:=price)
    (start:=10881) (left:=170) (right:=170) block10881_170 block11051_170

private theorem block11221_21 : feeCheck 11221 21 = true := by decide +kernel

private theorem block11242_21 : feeCheck 11242 21 = true := by decide +kernel

private theorem block11221_42 : feeCheck 11221 42 = true := 
  check_join (G:=geometry) (hi:=13256) (picked:=picked) (price:=price)
    (start:=11221) (left:=21) (right:=21) block11221_21 block11242_21

private theorem block11263_21 : feeCheck 11263 21 = true := by decide +kernel

private theorem block11284_22 : feeCheck 11284 22 = true := by decide +kernel

private theorem block11263_43 : feeCheck 11263 43 = true := 
  check_join (G:=geometry) (hi:=13256) (picked:=picked) (price:=price)
    (start:=11263) (left:=21) (right:=22) block11263_21 block11284_22

private theorem block11221_85 : feeCheck 11221 85 = true := 
  check_join (G:=geometry) (hi:=13256) (picked:=picked) (price:=price)
    (start:=11221) (left:=42) (right:=43) block11221_42 block11263_43

private theorem block11306_21 : feeCheck 11306 21 = true := by decide +kernel

private theorem block11327_21 : feeCheck 11327 21 = true := by decide +kernel

private theorem block11306_42 : feeCheck 11306 42 = true := 
  check_join (G:=geometry) (hi:=13256) (picked:=picked) (price:=price)
    (start:=11306) (left:=21) (right:=21) block11306_21 block11327_21

private theorem block11348_21 : feeCheck 11348 21 = true := by decide +kernel

private theorem block11369_22 : feeCheck 11369 22 = true := by decide +kernel

private theorem block11348_43 : feeCheck 11348 43 = true := 
  check_join (G:=geometry) (hi:=13256) (picked:=picked) (price:=price)
    (start:=11348) (left:=21) (right:=22) block11348_21 block11369_22

private theorem block11306_85 : feeCheck 11306 85 = true := 
  check_join (G:=geometry) (hi:=13256) (picked:=picked) (price:=price)
    (start:=11306) (left:=42) (right:=43) block11306_42 block11348_43

private theorem block11221_170 : feeCheck 11221 170 = true := 
  check_join (G:=geometry) (hi:=13256) (picked:=picked) (price:=price)
    (start:=11221) (left:=85) (right:=85) block11221_85 block11306_85

private theorem block11391_21 : feeCheck 11391 21 = true := by decide +kernel

private theorem block11412_21 : feeCheck 11412 21 = true := by decide +kernel

private theorem block11391_42 : feeCheck 11391 42 = true := 
  check_join (G:=geometry) (hi:=13256) (picked:=picked) (price:=price)
    (start:=11391) (left:=21) (right:=21) block11391_21 block11412_21

private theorem block11433_21 : feeCheck 11433 21 = true := by decide +kernel

private theorem block11454_22 : feeCheck 11454 22 = true := by decide +kernel

private theorem block11433_43 : feeCheck 11433 43 = true := 
  check_join (G:=geometry) (hi:=13256) (picked:=picked) (price:=price)
    (start:=11433) (left:=21) (right:=22) block11433_21 block11454_22

private theorem block11391_85 : feeCheck 11391 85 = true := 
  check_join (G:=geometry) (hi:=13256) (picked:=picked) (price:=price)
    (start:=11391) (left:=42) (right:=43) block11391_42 block11433_43

private theorem block11476_21 : feeCheck 11476 21 = true := by decide +kernel

private theorem block11497_21 : feeCheck 11497 21 = true := by decide +kernel

private theorem block11476_42 : feeCheck 11476 42 = true := 
  check_join (G:=geometry) (hi:=13256) (picked:=picked) (price:=price)
    (start:=11476) (left:=21) (right:=21) block11476_21 block11497_21

private theorem block11518_21 : feeCheck 11518 21 = true := by decide +kernel

private theorem block11539_22 : feeCheck 11539 22 = true := by decide +kernel

private theorem block11518_43 : feeCheck 11518 43 = true := 
  check_join (G:=geometry) (hi:=13256) (picked:=picked) (price:=price)
    (start:=11518) (left:=21) (right:=22) block11518_21 block11539_22

private theorem block11476_85 : feeCheck 11476 85 = true := 
  check_join (G:=geometry) (hi:=13256) (picked:=picked) (price:=price)
    (start:=11476) (left:=42) (right:=43) block11476_42 block11518_43

private theorem block11391_170 : feeCheck 11391 170 = true := 
  check_join (G:=geometry) (hi:=13256) (picked:=picked) (price:=price)
    (start:=11391) (left:=85) (right:=85) block11391_85 block11476_85

private theorem block11221_340 : feeCheck 11221 340 = true := 
  check_join (G:=geometry) (hi:=13256) (picked:=picked) (price:=price)
    (start:=11221) (left:=170) (right:=170) block11221_170 block11391_170

private theorem block10881_680 : feeCheck 10881 680 = true := 
  check_join (G:=geometry) (hi:=13256) (picked:=picked) (price:=price)
    (start:=10881) (left:=340) (right:=340) block10881_340 block11221_340

private theorem block10202_1359 : feeCheck 10202 1359 = true := 
  check_join (G:=geometry) (hi:=13256) (picked:=picked) (price:=price)
    (start:=10202) (left:=679) (right:=680) block10202_679 block10881_680

private theorem block11561_21 : feeCheck 11561 21 = true := by decide +kernel

private theorem block11582_21 : feeCheck 11582 21 = true := by decide +kernel

private theorem block11561_42 : feeCheck 11561 42 = true := 
  check_join (G:=geometry) (hi:=13256) (picked:=picked) (price:=price)
    (start:=11561) (left:=21) (right:=21) block11561_21 block11582_21

private theorem block11603_21 : feeCheck 11603 21 = true := by decide +kernel

private theorem block11624_21 : feeCheck 11624 21 = true := by decide +kernel

private theorem block11603_42 : feeCheck 11603 42 = true := 
  check_join (G:=geometry) (hi:=13256) (picked:=picked) (price:=price)
    (start:=11603) (left:=21) (right:=21) block11603_21 block11624_21

private theorem block11561_84 : feeCheck 11561 84 = true := 
  check_join (G:=geometry) (hi:=13256) (picked:=picked) (price:=price)
    (start:=11561) (left:=42) (right:=42) block11561_42 block11603_42

private theorem block11645_21 : feeCheck 11645 21 = true := by decide +kernel

private theorem block11666_21 : feeCheck 11666 21 = true := by decide +kernel

private theorem block11645_42 : feeCheck 11645 42 = true := 
  check_join (G:=geometry) (hi:=13256) (picked:=picked) (price:=price)
    (start:=11645) (left:=21) (right:=21) block11645_21 block11666_21

private theorem block11687_21 : feeCheck 11687 21 = true := by decide +kernel

private theorem block11708_22 : feeCheck 11708 22 = true := by decide +kernel

private theorem block11687_43 : feeCheck 11687 43 = true := 
  check_join (G:=geometry) (hi:=13256) (picked:=picked) (price:=price)
    (start:=11687) (left:=21) (right:=22) block11687_21 block11708_22

private theorem block11645_85 : feeCheck 11645 85 = true := 
  check_join (G:=geometry) (hi:=13256) (picked:=picked) (price:=price)
    (start:=11645) (left:=42) (right:=43) block11645_42 block11687_43

private theorem block11561_169 : feeCheck 11561 169 = true := 
  check_join (G:=geometry) (hi:=13256) (picked:=picked) (price:=price)
    (start:=11561) (left:=84) (right:=85) block11561_84 block11645_85

private theorem block11730_21 : feeCheck 11730 21 = true := by decide +kernel

private theorem block11751_21 : feeCheck 11751 21 = true := by decide +kernel

private theorem block11730_42 : feeCheck 11730 42 = true := 
  check_join (G:=geometry) (hi:=13256) (picked:=picked) (price:=price)
    (start:=11730) (left:=21) (right:=21) block11730_21 block11751_21

private theorem block11772_21 : feeCheck 11772 21 = true := by decide +kernel

private theorem block11793_22 : feeCheck 11793 22 = true := by decide +kernel

private theorem block11772_43 : feeCheck 11772 43 = true := 
  check_join (G:=geometry) (hi:=13256) (picked:=picked) (price:=price)
    (start:=11772) (left:=21) (right:=22) block11772_21 block11793_22

private theorem block11730_85 : feeCheck 11730 85 = true := 
  check_join (G:=geometry) (hi:=13256) (picked:=picked) (price:=price)
    (start:=11730) (left:=42) (right:=43) block11730_42 block11772_43

private theorem block11815_21 : feeCheck 11815 21 = true := by decide +kernel

private theorem block11836_21 : feeCheck 11836 21 = true := by decide +kernel

private theorem block11815_42 : feeCheck 11815 42 = true := 
  check_join (G:=geometry) (hi:=13256) (picked:=picked) (price:=price)
    (start:=11815) (left:=21) (right:=21) block11815_21 block11836_21

private theorem block11857_21 : feeCheck 11857 21 = true := by decide +kernel

private theorem block11878_22 : feeCheck 11878 22 = true := by decide +kernel

private theorem block11857_43 : feeCheck 11857 43 = true := 
  check_join (G:=geometry) (hi:=13256) (picked:=picked) (price:=price)
    (start:=11857) (left:=21) (right:=22) block11857_21 block11878_22

private theorem block11815_85 : feeCheck 11815 85 = true := 
  check_join (G:=geometry) (hi:=13256) (picked:=picked) (price:=price)
    (start:=11815) (left:=42) (right:=43) block11815_42 block11857_43

private theorem block11730_170 : feeCheck 11730 170 = true := 
  check_join (G:=geometry) (hi:=13256) (picked:=picked) (price:=price)
    (start:=11730) (left:=85) (right:=85) block11730_85 block11815_85

private theorem block11561_339 : feeCheck 11561 339 = true := 
  check_join (G:=geometry) (hi:=13256) (picked:=picked) (price:=price)
    (start:=11561) (left:=169) (right:=170) block11561_169 block11730_170

private theorem block11900_21 : feeCheck 11900 21 = true := by decide +kernel

private theorem block11921_21 : feeCheck 11921 21 = true := by decide +kernel

private theorem block11900_42 : feeCheck 11900 42 = true := 
  check_join (G:=geometry) (hi:=13256) (picked:=picked) (price:=price)
    (start:=11900) (left:=21) (right:=21) block11900_21 block11921_21

private theorem block11942_21 : feeCheck 11942 21 = true := by decide +kernel

private theorem block11963_22 : feeCheck 11963 22 = true := by decide +kernel

private theorem block11942_43 : feeCheck 11942 43 = true := 
  check_join (G:=geometry) (hi:=13256) (picked:=picked) (price:=price)
    (start:=11942) (left:=21) (right:=22) block11942_21 block11963_22

private theorem block11900_85 : feeCheck 11900 85 = true := 
  check_join (G:=geometry) (hi:=13256) (picked:=picked) (price:=price)
    (start:=11900) (left:=42) (right:=43) block11900_42 block11942_43

private theorem block11985_21 : feeCheck 11985 21 = true := by decide +kernel

private theorem block12006_21 : feeCheck 12006 21 = true := by decide +kernel

private theorem block11985_42 : feeCheck 11985 42 = true := 
  check_join (G:=geometry) (hi:=13256) (picked:=picked) (price:=price)
    (start:=11985) (left:=21) (right:=21) block11985_21 block12006_21

private theorem block12027_21 : feeCheck 12027 21 = true := by decide +kernel

private theorem block12048_22 : feeCheck 12048 22 = true := by decide +kernel

private theorem block12027_43 : feeCheck 12027 43 = true := 
  check_join (G:=geometry) (hi:=13256) (picked:=picked) (price:=price)
    (start:=12027) (left:=21) (right:=22) block12027_21 block12048_22

private theorem block11985_85 : feeCheck 11985 85 = true := 
  check_join (G:=geometry) (hi:=13256) (picked:=picked) (price:=price)
    (start:=11985) (left:=42) (right:=43) block11985_42 block12027_43

private theorem block11900_170 : feeCheck 11900 170 = true := 
  check_join (G:=geometry) (hi:=13256) (picked:=picked) (price:=price)
    (start:=11900) (left:=85) (right:=85) block11900_85 block11985_85

private theorem block12070_21 : feeCheck 12070 21 = true := by decide +kernel

private theorem block12091_21 : feeCheck 12091 21 = true := by decide +kernel

private theorem block12070_42 : feeCheck 12070 42 = true := 
  check_join (G:=geometry) (hi:=13256) (picked:=picked) (price:=price)
    (start:=12070) (left:=21) (right:=21) block12070_21 block12091_21

private theorem block12112_21 : feeCheck 12112 21 = true := by decide +kernel

private theorem block12133_22 : feeCheck 12133 22 = true := by decide +kernel

private theorem block12112_43 : feeCheck 12112 43 = true := 
  check_join (G:=geometry) (hi:=13256) (picked:=picked) (price:=price)
    (start:=12112) (left:=21) (right:=22) block12112_21 block12133_22

private theorem block12070_85 : feeCheck 12070 85 = true := 
  check_join (G:=geometry) (hi:=13256) (picked:=picked) (price:=price)
    (start:=12070) (left:=42) (right:=43) block12070_42 block12112_43

private theorem block12155_21 : feeCheck 12155 21 = true := by decide +kernel

private theorem block12176_21 : feeCheck 12176 21 = true := by decide +kernel

private theorem block12155_42 : feeCheck 12155 42 = true := 
  check_join (G:=geometry) (hi:=13256) (picked:=picked) (price:=price)
    (start:=12155) (left:=21) (right:=21) block12155_21 block12176_21

private theorem block12197_21 : feeCheck 12197 21 = true := by decide +kernel

private theorem block12218_22 : feeCheck 12218 22 = true := by decide +kernel

private theorem block12197_43 : feeCheck 12197 43 = true := 
  check_join (G:=geometry) (hi:=13256) (picked:=picked) (price:=price)
    (start:=12197) (left:=21) (right:=22) block12197_21 block12218_22

private theorem block12155_85 : feeCheck 12155 85 = true := 
  check_join (G:=geometry) (hi:=13256) (picked:=picked) (price:=price)
    (start:=12155) (left:=42) (right:=43) block12155_42 block12197_43

private theorem block12070_170 : feeCheck 12070 170 = true := 
  check_join (G:=geometry) (hi:=13256) (picked:=picked) (price:=price)
    (start:=12070) (left:=85) (right:=85) block12070_85 block12155_85

private theorem block11900_340 : feeCheck 11900 340 = true := 
  check_join (G:=geometry) (hi:=13256) (picked:=picked) (price:=price)
    (start:=11900) (left:=170) (right:=170) block11900_170 block12070_170

private theorem block11561_679 : feeCheck 11561 679 = true := 
  check_join (G:=geometry) (hi:=13256) (picked:=picked) (price:=price)
    (start:=11561) (left:=339) (right:=340) block11561_339 block11900_340

private theorem block12240_21 : feeCheck 12240 21 = true := by decide +kernel

private theorem block12261_21 : feeCheck 12261 21 = true := by decide +kernel

private theorem block12240_42 : feeCheck 12240 42 = true := 
  check_join (G:=geometry) (hi:=13256) (picked:=picked) (price:=price)
    (start:=12240) (left:=21) (right:=21) block12240_21 block12261_21

private theorem block12282_21 : feeCheck 12282 21 = true := by decide +kernel

private theorem block12303_22 : feeCheck 12303 22 = true := by decide +kernel

private theorem block12282_43 : feeCheck 12282 43 = true := 
  check_join (G:=geometry) (hi:=13256) (picked:=picked) (price:=price)
    (start:=12282) (left:=21) (right:=22) block12282_21 block12303_22

private theorem block12240_85 : feeCheck 12240 85 = true := 
  check_join (G:=geometry) (hi:=13256) (picked:=picked) (price:=price)
    (start:=12240) (left:=42) (right:=43) block12240_42 block12282_43

private theorem block12325_21 : feeCheck 12325 21 = true := by decide +kernel

private theorem block12346_21 : feeCheck 12346 21 = true := by decide +kernel

private theorem block12325_42 : feeCheck 12325 42 = true := 
  check_join (G:=geometry) (hi:=13256) (picked:=picked) (price:=price)
    (start:=12325) (left:=21) (right:=21) block12325_21 block12346_21

private theorem block12367_21 : feeCheck 12367 21 = true := by decide +kernel

private theorem block12388_22 : feeCheck 12388 22 = true := by decide +kernel

private theorem block12367_43 : feeCheck 12367 43 = true := 
  check_join (G:=geometry) (hi:=13256) (picked:=picked) (price:=price)
    (start:=12367) (left:=21) (right:=22) block12367_21 block12388_22

private theorem block12325_85 : feeCheck 12325 85 = true := 
  check_join (G:=geometry) (hi:=13256) (picked:=picked) (price:=price)
    (start:=12325) (left:=42) (right:=43) block12325_42 block12367_43

private theorem block12240_170 : feeCheck 12240 170 = true := 
  check_join (G:=geometry) (hi:=13256) (picked:=picked) (price:=price)
    (start:=12240) (left:=85) (right:=85) block12240_85 block12325_85

private theorem block12410_21 : feeCheck 12410 21 = true := by decide +kernel

private theorem block12431_21 : feeCheck 12431 21 = true := by decide +kernel

private theorem block12410_42 : feeCheck 12410 42 = true := 
  check_join (G:=geometry) (hi:=13256) (picked:=picked) (price:=price)
    (start:=12410) (left:=21) (right:=21) block12410_21 block12431_21

private theorem block12452_21 : feeCheck 12452 21 = true := by decide +kernel

private theorem block12473_22 : feeCheck 12473 22 = true := by decide +kernel

private theorem block12452_43 : feeCheck 12452 43 = true := 
  check_join (G:=geometry) (hi:=13256) (picked:=picked) (price:=price)
    (start:=12452) (left:=21) (right:=22) block12452_21 block12473_22

private theorem block12410_85 : feeCheck 12410 85 = true := 
  check_join (G:=geometry) (hi:=13256) (picked:=picked) (price:=price)
    (start:=12410) (left:=42) (right:=43) block12410_42 block12452_43

private theorem block12495_21 : feeCheck 12495 21 = true := by decide +kernel

private theorem block12516_21 : feeCheck 12516 21 = true := by decide +kernel

private theorem block12495_42 : feeCheck 12495 42 = true := 
  check_join (G:=geometry) (hi:=13256) (picked:=picked) (price:=price)
    (start:=12495) (left:=21) (right:=21) block12495_21 block12516_21

private theorem block12537_21 : feeCheck 12537 21 = true := by decide +kernel

private theorem block12558_22 : feeCheck 12558 22 = true := by decide +kernel

private theorem block12537_43 : feeCheck 12537 43 = true := 
  check_join (G:=geometry) (hi:=13256) (picked:=picked) (price:=price)
    (start:=12537) (left:=21) (right:=22) block12537_21 block12558_22

private theorem block12495_85 : feeCheck 12495 85 = true := 
  check_join (G:=geometry) (hi:=13256) (picked:=picked) (price:=price)
    (start:=12495) (left:=42) (right:=43) block12495_42 block12537_43

private theorem block12410_170 : feeCheck 12410 170 = true := 
  check_join (G:=geometry) (hi:=13256) (picked:=picked) (price:=price)
    (start:=12410) (left:=85) (right:=85) block12410_85 block12495_85

private theorem block12240_340 : feeCheck 12240 340 = true := 
  check_join (G:=geometry) (hi:=13256) (picked:=picked) (price:=price)
    (start:=12240) (left:=170) (right:=170) block12240_170 block12410_170

private theorem block12580_21 : feeCheck 12580 21 = true := by decide +kernel

private theorem block12601_21 : feeCheck 12601 21 = true := by decide +kernel

private theorem block12580_42 : feeCheck 12580 42 = true := 
  check_join (G:=geometry) (hi:=13256) (picked:=picked) (price:=price)
    (start:=12580) (left:=21) (right:=21) block12580_21 block12601_21

private theorem block12622_21 : feeCheck 12622 21 = true := by decide +kernel

private theorem block12643_22 : feeCheck 12643 22 = true := by decide +kernel

private theorem block12622_43 : feeCheck 12622 43 = true := 
  check_join (G:=geometry) (hi:=13256) (picked:=picked) (price:=price)
    (start:=12622) (left:=21) (right:=22) block12622_21 block12643_22

private theorem block12580_85 : feeCheck 12580 85 = true := 
  check_join (G:=geometry) (hi:=13256) (picked:=picked) (price:=price)
    (start:=12580) (left:=42) (right:=43) block12580_42 block12622_43

private theorem block12665_21 : feeCheck 12665 21 = true := by decide +kernel

private theorem block12686_21 : feeCheck 12686 21 = true := by decide +kernel

private theorem block12665_42 : feeCheck 12665 42 = true := 
  check_join (G:=geometry) (hi:=13256) (picked:=picked) (price:=price)
    (start:=12665) (left:=21) (right:=21) block12665_21 block12686_21

private theorem block12707_21 : feeCheck 12707 21 = true := by decide +kernel

private theorem block12728_22 : feeCheck 12728 22 = true := by decide +kernel

private theorem block12707_43 : feeCheck 12707 43 = true := 
  check_join (G:=geometry) (hi:=13256) (picked:=picked) (price:=price)
    (start:=12707) (left:=21) (right:=22) block12707_21 block12728_22

private theorem block12665_85 : feeCheck 12665 85 = true := 
  check_join (G:=geometry) (hi:=13256) (picked:=picked) (price:=price)
    (start:=12665) (left:=42) (right:=43) block12665_42 block12707_43

private theorem block12580_170 : feeCheck 12580 170 = true := 
  check_join (G:=geometry) (hi:=13256) (picked:=picked) (price:=price)
    (start:=12580) (left:=85) (right:=85) block12580_85 block12665_85

private theorem block12750_21 : feeCheck 12750 21 = true := by decide +kernel

private theorem block12771_21 : feeCheck 12771 21 = true := by decide +kernel

private theorem block12750_42 : feeCheck 12750 42 = true := 
  check_join (G:=geometry) (hi:=13256) (picked:=picked) (price:=price)
    (start:=12750) (left:=21) (right:=21) block12750_21 block12771_21

private theorem block12792_21 : feeCheck 12792 21 = true := by decide +kernel

private theorem block12813_22 : feeCheck 12813 22 = true := by decide +kernel

private theorem block12792_43 : feeCheck 12792 43 = true := 
  check_join (G:=geometry) (hi:=13256) (picked:=picked) (price:=price)
    (start:=12792) (left:=21) (right:=22) block12792_21 block12813_22

private theorem block12750_85 : feeCheck 12750 85 = true := 
  check_join (G:=geometry) (hi:=13256) (picked:=picked) (price:=price)
    (start:=12750) (left:=42) (right:=43) block12750_42 block12792_43

private theorem block12835_21 : feeCheck 12835 21 = true := by decide +kernel

private theorem block12856_21 : feeCheck 12856 21 = true := by decide +kernel

private theorem block12835_42 : feeCheck 12835 42 = true := 
  check_join (G:=geometry) (hi:=13256) (picked:=picked) (price:=price)
    (start:=12835) (left:=21) (right:=21) block12835_21 block12856_21

private theorem block12877_21 : feeCheck 12877 21 = true := by decide +kernel

private theorem block12898_22 : feeCheck 12898 22 = true := by decide +kernel

private theorem block12877_43 : feeCheck 12877 43 = true := 
  check_join (G:=geometry) (hi:=13256) (picked:=picked) (price:=price)
    (start:=12877) (left:=21) (right:=22) block12877_21 block12898_22

private theorem block12835_85 : feeCheck 12835 85 = true := 
  check_join (G:=geometry) (hi:=13256) (picked:=picked) (price:=price)
    (start:=12835) (left:=42) (right:=43) block12835_42 block12877_43

private theorem block12750_170 : feeCheck 12750 170 = true := 
  check_join (G:=geometry) (hi:=13256) (picked:=picked) (price:=price)
    (start:=12750) (left:=85) (right:=85) block12750_85 block12835_85

private theorem block12580_340 : feeCheck 12580 340 = true := 
  check_join (G:=geometry) (hi:=13256) (picked:=picked) (price:=price)
    (start:=12580) (left:=170) (right:=170) block12580_170 block12750_170

private theorem block12240_680 : feeCheck 12240 680 = true := 
  check_join (G:=geometry) (hi:=13256) (picked:=picked) (price:=price)
    (start:=12240) (left:=340) (right:=340) block12240_340 block12580_340

private theorem block11561_1359 : feeCheck 11561 1359 = true := 
  check_join (G:=geometry) (hi:=13256) (picked:=picked) (price:=price)
    (start:=11561) (left:=679) (right:=680) block11561_679 block12240_680

private theorem block10202_2718 : feeCheck 10202 2718 = true := 
  check_join (G:=geometry) (hi:=13256) (picked:=picked) (price:=price)
    (start:=10202) (left:=1359) (right:=1359) block10202_1359 block11561_1359

private theorem block7484_5436 : feeCheck 7484 5436 = true := 
  check_join (G:=geometry) (hi:=13256) (picked:=picked) (price:=price)
    (start:=7484) (left:=2718) (right:=2718) block7484_2718 block10202_2718

private theorem block2048_10872 : feeCheck 2048 10872 = true := 
  check_join (G:=geometry) (hi:=13256) (picked:=picked) (price:=price)
    (start:=2048) (left:=5436) (right:=5436) block2048_5436 block7484_5436

theorem checked : feeCheck 2048 10872 = true := block2048_10872

end OppermannP2.HalfJoint.SecondRefined
