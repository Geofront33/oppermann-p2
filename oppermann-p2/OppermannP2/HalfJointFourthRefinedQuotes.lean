import OppermannP2.HalfJointFourthRefinedPrices

namespace OppermannP2.HalfJoint.FourthRefined

open RefinedFamily

set_option Elab.async false
set_option maxRecDepth 50000
set_option maxHeartbeats 0

private theorem block2048_21 : feeCheck 2048 21 = true := by decide +kernel

private theorem block2069_22 : feeCheck 2069 22 = true := by decide +kernel

private theorem block2048_43 : feeCheck 2048 43 = true := 
  check_join (G:=geometry) (hi:=13512) (picked:=picked) (price:=price)
    (start:=2048) (left:=21) (right:=22) block2048_21 block2069_22

private theorem block2091_21 : feeCheck 2091 21 = true := by decide +kernel

private theorem block2112_22 : feeCheck 2112 22 = true := by decide +kernel

private theorem block2091_43 : feeCheck 2091 43 = true := 
  check_join (G:=geometry) (hi:=13512) (picked:=picked) (price:=price)
    (start:=2091) (left:=21) (right:=22) block2091_21 block2112_22

private theorem block2048_86 : feeCheck 2048 86 = true := 
  check_join (G:=geometry) (hi:=13512) (picked:=picked) (price:=price)
    (start:=2048) (left:=43) (right:=43) block2048_43 block2091_43

private theorem block2134_21 : feeCheck 2134 21 = true := by decide +kernel

private theorem block2155_22 : feeCheck 2155 22 = true := by decide +kernel

private theorem block2134_43 : feeCheck 2134 43 = true := 
  check_join (G:=geometry) (hi:=13512) (picked:=picked) (price:=price)
    (start:=2134) (left:=21) (right:=22) block2134_21 block2155_22

private theorem block2177_22 : feeCheck 2177 22 = true := by decide +kernel

private theorem block2199_22 : feeCheck 2199 22 = true := by decide +kernel

private theorem block2177_44 : feeCheck 2177 44 = true := 
  check_join (G:=geometry) (hi:=13512) (picked:=picked) (price:=price)
    (start:=2177) (left:=22) (right:=22) block2177_22 block2199_22

private theorem block2134_87 : feeCheck 2134 87 = true := 
  check_join (G:=geometry) (hi:=13512) (picked:=picked) (price:=price)
    (start:=2134) (left:=43) (right:=44) block2134_43 block2177_44

private theorem block2048_173 : feeCheck 2048 173 = true := 
  check_join (G:=geometry) (hi:=13512) (picked:=picked) (price:=price)
    (start:=2048) (left:=86) (right:=87) block2048_86 block2134_87

private theorem block2221_21 : feeCheck 2221 21 = true := by decide +kernel

private theorem block2242_22 : feeCheck 2242 22 = true := by decide +kernel

private theorem block2221_43 : feeCheck 2221 43 = true := 
  check_join (G:=geometry) (hi:=13512) (picked:=picked) (price:=price)
    (start:=2221) (left:=21) (right:=22) block2221_21 block2242_22

private theorem block2264_22 : feeCheck 2264 22 = true := by decide +kernel

private theorem block2286_22 : feeCheck 2286 22 = true := by decide +kernel

private theorem block2264_44 : feeCheck 2264 44 = true := 
  check_join (G:=geometry) (hi:=13512) (picked:=picked) (price:=price)
    (start:=2264) (left:=22) (right:=22) block2264_22 block2286_22

private theorem block2221_87 : feeCheck 2221 87 = true := 
  check_join (G:=geometry) (hi:=13512) (picked:=picked) (price:=price)
    (start:=2221) (left:=43) (right:=44) block2221_43 block2264_44

private theorem block2308_21 : feeCheck 2308 21 = true := by decide +kernel

private theorem block2329_22 : feeCheck 2329 22 = true := by decide +kernel

private theorem block2308_43 : feeCheck 2308 43 = true := 
  check_join (G:=geometry) (hi:=13512) (picked:=picked) (price:=price)
    (start:=2308) (left:=21) (right:=22) block2308_21 block2329_22

private theorem block2351_22 : feeCheck 2351 22 = true := by decide +kernel

private theorem block2373_22 : feeCheck 2373 22 = true := by decide +kernel

private theorem block2351_44 : feeCheck 2351 44 = true := 
  check_join (G:=geometry) (hi:=13512) (picked:=picked) (price:=price)
    (start:=2351) (left:=22) (right:=22) block2351_22 block2373_22

private theorem block2308_87 : feeCheck 2308 87 = true := 
  check_join (G:=geometry) (hi:=13512) (picked:=picked) (price:=price)
    (start:=2308) (left:=43) (right:=44) block2308_43 block2351_44

private theorem block2221_174 : feeCheck 2221 174 = true := 
  check_join (G:=geometry) (hi:=13512) (picked:=picked) (price:=price)
    (start:=2221) (left:=87) (right:=87) block2221_87 block2308_87

private theorem block2048_347 : feeCheck 2048 347 = true := 
  check_join (G:=geometry) (hi:=13512) (picked:=picked) (price:=price)
    (start:=2048) (left:=173) (right:=174) block2048_173 block2221_174

private theorem block2395_21 : feeCheck 2395 21 = true := by decide +kernel

private theorem block2416_22 : feeCheck 2416 22 = true := by decide +kernel

private theorem block2395_43 : feeCheck 2395 43 = true := 
  check_join (G:=geometry) (hi:=13512) (picked:=picked) (price:=price)
    (start:=2395) (left:=21) (right:=22) block2395_21 block2416_22

private theorem block2438_22 : feeCheck 2438 22 = true := by decide +kernel

private theorem block2460_22 : feeCheck 2460 22 = true := by decide +kernel

private theorem block2438_44 : feeCheck 2438 44 = true := 
  check_join (G:=geometry) (hi:=13512) (picked:=picked) (price:=price)
    (start:=2438) (left:=22) (right:=22) block2438_22 block2460_22

private theorem block2395_87 : feeCheck 2395 87 = true := 
  check_join (G:=geometry) (hi:=13512) (picked:=picked) (price:=price)
    (start:=2395) (left:=43) (right:=44) block2395_43 block2438_44

private theorem block2482_21 : feeCheck 2482 21 = true := by decide +kernel

private theorem block2503_22 : feeCheck 2503 22 = true := by decide +kernel

private theorem block2482_43 : feeCheck 2482 43 = true := 
  check_join (G:=geometry) (hi:=13512) (picked:=picked) (price:=price)
    (start:=2482) (left:=21) (right:=22) block2482_21 block2503_22

private theorem block2525_22 : feeCheck 2525 22 = true := by decide +kernel

private theorem block2547_22 : feeCheck 2547 22 = true := by decide +kernel

private theorem block2525_44 : feeCheck 2525 44 = true := 
  check_join (G:=geometry) (hi:=13512) (picked:=picked) (price:=price)
    (start:=2525) (left:=22) (right:=22) block2525_22 block2547_22

private theorem block2482_87 : feeCheck 2482 87 = true := 
  check_join (G:=geometry) (hi:=13512) (picked:=picked) (price:=price)
    (start:=2482) (left:=43) (right:=44) block2482_43 block2525_44

private theorem block2395_174 : feeCheck 2395 174 = true := 
  check_join (G:=geometry) (hi:=13512) (picked:=picked) (price:=price)
    (start:=2395) (left:=87) (right:=87) block2395_87 block2482_87

private theorem block2569_21 : feeCheck 2569 21 = true := by decide +kernel

private theorem block2590_22 : feeCheck 2590 22 = true := by decide +kernel

private theorem block2569_43 : feeCheck 2569 43 = true := 
  check_join (G:=geometry) (hi:=13512) (picked:=picked) (price:=price)
    (start:=2569) (left:=21) (right:=22) block2569_21 block2590_22

private theorem block2612_22 : feeCheck 2612 22 = true := by decide +kernel

private theorem block2634_22 : feeCheck 2634 22 = true := by decide +kernel

private theorem block2612_44 : feeCheck 2612 44 = true := 
  check_join (G:=geometry) (hi:=13512) (picked:=picked) (price:=price)
    (start:=2612) (left:=22) (right:=22) block2612_22 block2634_22

private theorem block2569_87 : feeCheck 2569 87 = true := 
  check_join (G:=geometry) (hi:=13512) (picked:=picked) (price:=price)
    (start:=2569) (left:=43) (right:=44) block2569_43 block2612_44

private theorem block2656_21 : feeCheck 2656 21 = true := by decide +kernel

private theorem block2677_22 : feeCheck 2677 22 = true := by decide +kernel

private theorem block2656_43 : feeCheck 2656 43 = true := 
  check_join (G:=geometry) (hi:=13512) (picked:=picked) (price:=price)
    (start:=2656) (left:=21) (right:=22) block2656_21 block2677_22

private theorem block2699_22 : feeCheck 2699 22 = true := by decide +kernel

private theorem block2721_22 : feeCheck 2721 22 = true := by decide +kernel

private theorem block2699_44 : feeCheck 2699 44 = true := 
  check_join (G:=geometry) (hi:=13512) (picked:=picked) (price:=price)
    (start:=2699) (left:=22) (right:=22) block2699_22 block2721_22

private theorem block2656_87 : feeCheck 2656 87 = true := 
  check_join (G:=geometry) (hi:=13512) (picked:=picked) (price:=price)
    (start:=2656) (left:=43) (right:=44) block2656_43 block2699_44

private theorem block2569_174 : feeCheck 2569 174 = true := 
  check_join (G:=geometry) (hi:=13512) (picked:=picked) (price:=price)
    (start:=2569) (left:=87) (right:=87) block2569_87 block2656_87

private theorem block2395_348 : feeCheck 2395 348 = true := 
  check_join (G:=geometry) (hi:=13512) (picked:=picked) (price:=price)
    (start:=2395) (left:=174) (right:=174) block2395_174 block2569_174

private theorem block2048_695 : feeCheck 2048 695 = true := 
  check_join (G:=geometry) (hi:=13512) (picked:=picked) (price:=price)
    (start:=2048) (left:=347) (right:=348) block2048_347 block2395_348

private theorem block2743_21 : feeCheck 2743 21 = true := by decide +kernel

private theorem block2764_22 : feeCheck 2764 22 = true := by decide +kernel

private theorem block2743_43 : feeCheck 2743 43 = true := 
  check_join (G:=geometry) (hi:=13512) (picked:=picked) (price:=price)
    (start:=2743) (left:=21) (right:=22) block2743_21 block2764_22

private theorem block2786_22 : feeCheck 2786 22 = true := by decide +kernel

private theorem block2808_22 : feeCheck 2808 22 = true := by decide +kernel

private theorem block2786_44 : feeCheck 2786 44 = true := 
  check_join (G:=geometry) (hi:=13512) (picked:=picked) (price:=price)
    (start:=2786) (left:=22) (right:=22) block2786_22 block2808_22

private theorem block2743_87 : feeCheck 2743 87 = true := 
  check_join (G:=geometry) (hi:=13512) (picked:=picked) (price:=price)
    (start:=2743) (left:=43) (right:=44) block2743_43 block2786_44

private theorem block2830_21 : feeCheck 2830 21 = true := by decide +kernel

private theorem block2851_22 : feeCheck 2851 22 = true := by decide +kernel

private theorem block2830_43 : feeCheck 2830 43 = true := 
  check_join (G:=geometry) (hi:=13512) (picked:=picked) (price:=price)
    (start:=2830) (left:=21) (right:=22) block2830_21 block2851_22

private theorem block2873_22 : feeCheck 2873 22 = true := by decide +kernel

private theorem block2895_22 : feeCheck 2895 22 = true := by decide +kernel

private theorem block2873_44 : feeCheck 2873 44 = true := 
  check_join (G:=geometry) (hi:=13512) (picked:=picked) (price:=price)
    (start:=2873) (left:=22) (right:=22) block2873_22 block2895_22

private theorem block2830_87 : feeCheck 2830 87 = true := 
  check_join (G:=geometry) (hi:=13512) (picked:=picked) (price:=price)
    (start:=2830) (left:=43) (right:=44) block2830_43 block2873_44

private theorem block2743_174 : feeCheck 2743 174 = true := 
  check_join (G:=geometry) (hi:=13512) (picked:=picked) (price:=price)
    (start:=2743) (left:=87) (right:=87) block2743_87 block2830_87

private theorem block2917_21 : feeCheck 2917 21 = true := by decide +kernel

private theorem block2938_22 : feeCheck 2938 22 = true := by decide +kernel

private theorem block2917_43 : feeCheck 2917 43 = true := 
  check_join (G:=geometry) (hi:=13512) (picked:=picked) (price:=price)
    (start:=2917) (left:=21) (right:=22) block2917_21 block2938_22

private theorem block2960_22 : feeCheck 2960 22 = true := by decide +kernel

private theorem block2982_22 : feeCheck 2982 22 = true := by decide +kernel

private theorem block2960_44 : feeCheck 2960 44 = true := 
  check_join (G:=geometry) (hi:=13512) (picked:=picked) (price:=price)
    (start:=2960) (left:=22) (right:=22) block2960_22 block2982_22

private theorem block2917_87 : feeCheck 2917 87 = true := 
  check_join (G:=geometry) (hi:=13512) (picked:=picked) (price:=price)
    (start:=2917) (left:=43) (right:=44) block2917_43 block2960_44

private theorem block3004_21 : feeCheck 3004 21 = true := by decide +kernel

private theorem block3025_22 : feeCheck 3025 22 = true := by decide +kernel

private theorem block3004_43 : feeCheck 3004 43 = true := 
  check_join (G:=geometry) (hi:=13512) (picked:=picked) (price:=price)
    (start:=3004) (left:=21) (right:=22) block3004_21 block3025_22

private theorem block3047_22 : feeCheck 3047 22 = true := by decide +kernel

private theorem block3069_22 : feeCheck 3069 22 = true := by decide +kernel

private theorem block3047_44 : feeCheck 3047 44 = true := 
  check_join (G:=geometry) (hi:=13512) (picked:=picked) (price:=price)
    (start:=3047) (left:=22) (right:=22) block3047_22 block3069_22

private theorem block3004_87 : feeCheck 3004 87 = true := 
  check_join (G:=geometry) (hi:=13512) (picked:=picked) (price:=price)
    (start:=3004) (left:=43) (right:=44) block3004_43 block3047_44

private theorem block2917_174 : feeCheck 2917 174 = true := 
  check_join (G:=geometry) (hi:=13512) (picked:=picked) (price:=price)
    (start:=2917) (left:=87) (right:=87) block2917_87 block3004_87

private theorem block2743_348 : feeCheck 2743 348 = true := 
  check_join (G:=geometry) (hi:=13512) (picked:=picked) (price:=price)
    (start:=2743) (left:=174) (right:=174) block2743_174 block2917_174

private theorem block3091_21 : feeCheck 3091 21 = true := by decide +kernel

private theorem block3112_22 : feeCheck 3112 22 = true := by decide +kernel

private theorem block3091_43 : feeCheck 3091 43 = true := 
  check_join (G:=geometry) (hi:=13512) (picked:=picked) (price:=price)
    (start:=3091) (left:=21) (right:=22) block3091_21 block3112_22

private theorem block3134_22 : feeCheck 3134 22 = true := by decide +kernel

private theorem block3156_22 : feeCheck 3156 22 = true := by decide +kernel

private theorem block3134_44 : feeCheck 3134 44 = true := 
  check_join (G:=geometry) (hi:=13512) (picked:=picked) (price:=price)
    (start:=3134) (left:=22) (right:=22) block3134_22 block3156_22

private theorem block3091_87 : feeCheck 3091 87 = true := 
  check_join (G:=geometry) (hi:=13512) (picked:=picked) (price:=price)
    (start:=3091) (left:=43) (right:=44) block3091_43 block3134_44

private theorem block3178_21 : feeCheck 3178 21 = true := by decide +kernel

private theorem block3199_22 : feeCheck 3199 22 = true := by decide +kernel

private theorem block3178_43 : feeCheck 3178 43 = true := 
  check_join (G:=geometry) (hi:=13512) (picked:=picked) (price:=price)
    (start:=3178) (left:=21) (right:=22) block3178_21 block3199_22

private theorem block3221_22 : feeCheck 3221 22 = true := by decide +kernel

private theorem block3243_22 : feeCheck 3243 22 = true := by decide +kernel

private theorem block3221_44 : feeCheck 3221 44 = true := 
  check_join (G:=geometry) (hi:=13512) (picked:=picked) (price:=price)
    (start:=3221) (left:=22) (right:=22) block3221_22 block3243_22

private theorem block3178_87 : feeCheck 3178 87 = true := 
  check_join (G:=geometry) (hi:=13512) (picked:=picked) (price:=price)
    (start:=3178) (left:=43) (right:=44) block3178_43 block3221_44

private theorem block3091_174 : feeCheck 3091 174 = true := 
  check_join (G:=geometry) (hi:=13512) (picked:=picked) (price:=price)
    (start:=3091) (left:=87) (right:=87) block3091_87 block3178_87

private theorem block3265_21 : feeCheck 3265 21 = true := by decide +kernel

private theorem block3286_22 : feeCheck 3286 22 = true := by decide +kernel

private theorem block3265_43 : feeCheck 3265 43 = true := 
  check_join (G:=geometry) (hi:=13512) (picked:=picked) (price:=price)
    (start:=3265) (left:=21) (right:=22) block3265_21 block3286_22

private theorem block3308_22 : feeCheck 3308 22 = true := by decide +kernel

private theorem block3330_22 : feeCheck 3330 22 = true := by decide +kernel

private theorem block3308_44 : feeCheck 3308 44 = true := 
  check_join (G:=geometry) (hi:=13512) (picked:=picked) (price:=price)
    (start:=3308) (left:=22) (right:=22) block3308_22 block3330_22

private theorem block3265_87 : feeCheck 3265 87 = true := 
  check_join (G:=geometry) (hi:=13512) (picked:=picked) (price:=price)
    (start:=3265) (left:=43) (right:=44) block3265_43 block3308_44

private theorem block3352_21 : feeCheck 3352 21 = true := by decide +kernel

private theorem block3373_22 : feeCheck 3373 22 = true := by decide +kernel

private theorem block3352_43 : feeCheck 3352 43 = true := 
  check_join (G:=geometry) (hi:=13512) (picked:=picked) (price:=price)
    (start:=3352) (left:=21) (right:=22) block3352_21 block3373_22

private theorem block3395_22 : feeCheck 3395 22 = true := by decide +kernel

private theorem block3417_22 : feeCheck 3417 22 = true := by decide +kernel

private theorem block3395_44 : feeCheck 3395 44 = true := 
  check_join (G:=geometry) (hi:=13512) (picked:=picked) (price:=price)
    (start:=3395) (left:=22) (right:=22) block3395_22 block3417_22

private theorem block3352_87 : feeCheck 3352 87 = true := 
  check_join (G:=geometry) (hi:=13512) (picked:=picked) (price:=price)
    (start:=3352) (left:=43) (right:=44) block3352_43 block3395_44

private theorem block3265_174 : feeCheck 3265 174 = true := 
  check_join (G:=geometry) (hi:=13512) (picked:=picked) (price:=price)
    (start:=3265) (left:=87) (right:=87) block3265_87 block3352_87

private theorem block3091_348 : feeCheck 3091 348 = true := 
  check_join (G:=geometry) (hi:=13512) (picked:=picked) (price:=price)
    (start:=3091) (left:=174) (right:=174) block3091_174 block3265_174

private theorem block2743_696 : feeCheck 2743 696 = true := 
  check_join (G:=geometry) (hi:=13512) (picked:=picked) (price:=price)
    (start:=2743) (left:=348) (right:=348) block2743_348 block3091_348

private theorem block2048_1391 : feeCheck 2048 1391 = true := 
  check_join (G:=geometry) (hi:=13512) (picked:=picked) (price:=price)
    (start:=2048) (left:=695) (right:=696) block2048_695 block2743_696

private theorem block3439_21 : feeCheck 3439 21 = true := by decide +kernel

private theorem block3460_22 : feeCheck 3460 22 = true := by decide +kernel

private theorem block3439_43 : feeCheck 3439 43 = true := 
  check_join (G:=geometry) (hi:=13512) (picked:=picked) (price:=price)
    (start:=3439) (left:=21) (right:=22) block3439_21 block3460_22

private theorem block3482_21 : feeCheck 3482 21 = true := by decide +kernel

private theorem block3503_22 : feeCheck 3503 22 = true := by decide +kernel

private theorem block3482_43 : feeCheck 3482 43 = true := 
  check_join (G:=geometry) (hi:=13512) (picked:=picked) (price:=price)
    (start:=3482) (left:=21) (right:=22) block3482_21 block3503_22

private theorem block3439_86 : feeCheck 3439 86 = true := 
  check_join (G:=geometry) (hi:=13512) (picked:=picked) (price:=price)
    (start:=3439) (left:=43) (right:=43) block3439_43 block3482_43

private theorem block3525_21 : feeCheck 3525 21 = true := by decide +kernel

private theorem block3546_22 : feeCheck 3546 22 = true := by decide +kernel

private theorem block3525_43 : feeCheck 3525 43 = true := 
  check_join (G:=geometry) (hi:=13512) (picked:=picked) (price:=price)
    (start:=3525) (left:=21) (right:=22) block3525_21 block3546_22

private theorem block3568_22 : feeCheck 3568 22 = true := by decide +kernel

private theorem block3590_22 : feeCheck 3590 22 = true := by decide +kernel

private theorem block3568_44 : feeCheck 3568 44 = true := 
  check_join (G:=geometry) (hi:=13512) (picked:=picked) (price:=price)
    (start:=3568) (left:=22) (right:=22) block3568_22 block3590_22

private theorem block3525_87 : feeCheck 3525 87 = true := 
  check_join (G:=geometry) (hi:=13512) (picked:=picked) (price:=price)
    (start:=3525) (left:=43) (right:=44) block3525_43 block3568_44

private theorem block3439_173 : feeCheck 3439 173 = true := 
  check_join (G:=geometry) (hi:=13512) (picked:=picked) (price:=price)
    (start:=3439) (left:=86) (right:=87) block3439_86 block3525_87

private theorem block3612_21 : feeCheck 3612 21 = true := by decide +kernel

private theorem block3633_22 : feeCheck 3633 22 = true := by decide +kernel

private theorem block3612_43 : feeCheck 3612 43 = true := 
  check_join (G:=geometry) (hi:=13512) (picked:=picked) (price:=price)
    (start:=3612) (left:=21) (right:=22) block3612_21 block3633_22

private theorem block3655_22 : feeCheck 3655 22 = true := by decide +kernel

private theorem block3677_22 : feeCheck 3677 22 = true := by decide +kernel

private theorem block3655_44 : feeCheck 3655 44 = true := 
  check_join (G:=geometry) (hi:=13512) (picked:=picked) (price:=price)
    (start:=3655) (left:=22) (right:=22) block3655_22 block3677_22

private theorem block3612_87 : feeCheck 3612 87 = true := 
  check_join (G:=geometry) (hi:=13512) (picked:=picked) (price:=price)
    (start:=3612) (left:=43) (right:=44) block3612_43 block3655_44

private theorem block3699_21 : feeCheck 3699 21 = true := by decide +kernel

private theorem block3720_22 : feeCheck 3720 22 = true := by decide +kernel

private theorem block3699_43 : feeCheck 3699 43 = true := 
  check_join (G:=geometry) (hi:=13512) (picked:=picked) (price:=price)
    (start:=3699) (left:=21) (right:=22) block3699_21 block3720_22

private theorem block3742_22 : feeCheck 3742 22 = true := by decide +kernel

private theorem block3764_22 : feeCheck 3764 22 = true := by decide +kernel

private theorem block3742_44 : feeCheck 3742 44 = true := 
  check_join (G:=geometry) (hi:=13512) (picked:=picked) (price:=price)
    (start:=3742) (left:=22) (right:=22) block3742_22 block3764_22

private theorem block3699_87 : feeCheck 3699 87 = true := 
  check_join (G:=geometry) (hi:=13512) (picked:=picked) (price:=price)
    (start:=3699) (left:=43) (right:=44) block3699_43 block3742_44

private theorem block3612_174 : feeCheck 3612 174 = true := 
  check_join (G:=geometry) (hi:=13512) (picked:=picked) (price:=price)
    (start:=3612) (left:=87) (right:=87) block3612_87 block3699_87

private theorem block3439_347 : feeCheck 3439 347 = true := 
  check_join (G:=geometry) (hi:=13512) (picked:=picked) (price:=price)
    (start:=3439) (left:=173) (right:=174) block3439_173 block3612_174

private theorem block3786_21 : feeCheck 3786 21 = true := by decide +kernel

private theorem block3807_22 : feeCheck 3807 22 = true := by decide +kernel

private theorem block3786_43 : feeCheck 3786 43 = true := 
  check_join (G:=geometry) (hi:=13512) (picked:=picked) (price:=price)
    (start:=3786) (left:=21) (right:=22) block3786_21 block3807_22

private theorem block3829_22 : feeCheck 3829 22 = true := by decide +kernel

private theorem block3851_22 : feeCheck 3851 22 = true := by decide +kernel

private theorem block3829_44 : feeCheck 3829 44 = true := 
  check_join (G:=geometry) (hi:=13512) (picked:=picked) (price:=price)
    (start:=3829) (left:=22) (right:=22) block3829_22 block3851_22

private theorem block3786_87 : feeCheck 3786 87 = true := 
  check_join (G:=geometry) (hi:=13512) (picked:=picked) (price:=price)
    (start:=3786) (left:=43) (right:=44) block3786_43 block3829_44

private theorem block3873_21 : feeCheck 3873 21 = true := by decide +kernel

private theorem block3894_22 : feeCheck 3894 22 = true := by decide +kernel

private theorem block3873_43 : feeCheck 3873 43 = true := 
  check_join (G:=geometry) (hi:=13512) (picked:=picked) (price:=price)
    (start:=3873) (left:=21) (right:=22) block3873_21 block3894_22

private theorem block3916_22 : feeCheck 3916 22 = true := by decide +kernel

private theorem block3938_22 : feeCheck 3938 22 = true := by decide +kernel

private theorem block3916_44 : feeCheck 3916 44 = true := 
  check_join (G:=geometry) (hi:=13512) (picked:=picked) (price:=price)
    (start:=3916) (left:=22) (right:=22) block3916_22 block3938_22

private theorem block3873_87 : feeCheck 3873 87 = true := 
  check_join (G:=geometry) (hi:=13512) (picked:=picked) (price:=price)
    (start:=3873) (left:=43) (right:=44) block3873_43 block3916_44

private theorem block3786_174 : feeCheck 3786 174 = true := 
  check_join (G:=geometry) (hi:=13512) (picked:=picked) (price:=price)
    (start:=3786) (left:=87) (right:=87) block3786_87 block3873_87

private theorem block3960_21 : feeCheck 3960 21 = true := by decide +kernel

private theorem block3981_22 : feeCheck 3981 22 = true := by decide +kernel

private theorem block3960_43 : feeCheck 3960 43 = true := 
  check_join (G:=geometry) (hi:=13512) (picked:=picked) (price:=price)
    (start:=3960) (left:=21) (right:=22) block3960_21 block3981_22

private theorem block4003_22 : feeCheck 4003 22 = true := by decide +kernel

private theorem block4025_22 : feeCheck 4025 22 = true := by decide +kernel

private theorem block4003_44 : feeCheck 4003 44 = true := 
  check_join (G:=geometry) (hi:=13512) (picked:=picked) (price:=price)
    (start:=4003) (left:=22) (right:=22) block4003_22 block4025_22

private theorem block3960_87 : feeCheck 3960 87 = true := 
  check_join (G:=geometry) (hi:=13512) (picked:=picked) (price:=price)
    (start:=3960) (left:=43) (right:=44) block3960_43 block4003_44

private theorem block4047_21 : feeCheck 4047 21 = true := by decide +kernel

private theorem block4068_22 : feeCheck 4068 22 = true := by decide +kernel

private theorem block4047_43 : feeCheck 4047 43 = true := 
  check_join (G:=geometry) (hi:=13512) (picked:=picked) (price:=price)
    (start:=4047) (left:=21) (right:=22) block4047_21 block4068_22

private theorem block4090_22 : feeCheck 4090 22 = true := by decide +kernel

private theorem block4112_22 : feeCheck 4112 22 = true := by decide +kernel

private theorem block4090_44 : feeCheck 4090 44 = true := 
  check_join (G:=geometry) (hi:=13512) (picked:=picked) (price:=price)
    (start:=4090) (left:=22) (right:=22) block4090_22 block4112_22

private theorem block4047_87 : feeCheck 4047 87 = true := 
  check_join (G:=geometry) (hi:=13512) (picked:=picked) (price:=price)
    (start:=4047) (left:=43) (right:=44) block4047_43 block4090_44

private theorem block3960_174 : feeCheck 3960 174 = true := 
  check_join (G:=geometry) (hi:=13512) (picked:=picked) (price:=price)
    (start:=3960) (left:=87) (right:=87) block3960_87 block4047_87

private theorem block3786_348 : feeCheck 3786 348 = true := 
  check_join (G:=geometry) (hi:=13512) (picked:=picked) (price:=price)
    (start:=3786) (left:=174) (right:=174) block3786_174 block3960_174

private theorem block3439_695 : feeCheck 3439 695 = true := 
  check_join (G:=geometry) (hi:=13512) (picked:=picked) (price:=price)
    (start:=3439) (left:=347) (right:=348) block3439_347 block3786_348

private theorem block4134_21 : feeCheck 4134 21 = true := by decide +kernel

private theorem block4155_22 : feeCheck 4155 22 = true := by decide +kernel

private theorem block4134_43 : feeCheck 4134 43 = true := 
  check_join (G:=geometry) (hi:=13512) (picked:=picked) (price:=price)
    (start:=4134) (left:=21) (right:=22) block4134_21 block4155_22

private theorem block4177_22 : feeCheck 4177 22 = true := by decide +kernel

private theorem block4199_22 : feeCheck 4199 22 = true := by decide +kernel

private theorem block4177_44 : feeCheck 4177 44 = true := 
  check_join (G:=geometry) (hi:=13512) (picked:=picked) (price:=price)
    (start:=4177) (left:=22) (right:=22) block4177_22 block4199_22

private theorem block4134_87 : feeCheck 4134 87 = true := 
  check_join (G:=geometry) (hi:=13512) (picked:=picked) (price:=price)
    (start:=4134) (left:=43) (right:=44) block4134_43 block4177_44

private theorem block4221_21 : feeCheck 4221 21 = true := by decide +kernel

private theorem block4242_22 : feeCheck 4242 22 = true := by decide +kernel

private theorem block4221_43 : feeCheck 4221 43 = true := 
  check_join (G:=geometry) (hi:=13512) (picked:=picked) (price:=price)
    (start:=4221) (left:=21) (right:=22) block4221_21 block4242_22

private theorem block4264_22 : feeCheck 4264 22 = true := by decide +kernel

private theorem block4286_22 : feeCheck 4286 22 = true := by decide +kernel

private theorem block4264_44 : feeCheck 4264 44 = true := 
  check_join (G:=geometry) (hi:=13512) (picked:=picked) (price:=price)
    (start:=4264) (left:=22) (right:=22) block4264_22 block4286_22

private theorem block4221_87 : feeCheck 4221 87 = true := 
  check_join (G:=geometry) (hi:=13512) (picked:=picked) (price:=price)
    (start:=4221) (left:=43) (right:=44) block4221_43 block4264_44

private theorem block4134_174 : feeCheck 4134 174 = true := 
  check_join (G:=geometry) (hi:=13512) (picked:=picked) (price:=price)
    (start:=4134) (left:=87) (right:=87) block4134_87 block4221_87

private theorem block4308_21 : feeCheck 4308 21 = true := by decide +kernel

private theorem block4329_22 : feeCheck 4329 22 = true := by decide +kernel

private theorem block4308_43 : feeCheck 4308 43 = true := 
  check_join (G:=geometry) (hi:=13512) (picked:=picked) (price:=price)
    (start:=4308) (left:=21) (right:=22) block4308_21 block4329_22

private theorem block4351_22 : feeCheck 4351 22 = true := by decide +kernel

private theorem block4373_22 : feeCheck 4373 22 = true := by decide +kernel

private theorem block4351_44 : feeCheck 4351 44 = true := 
  check_join (G:=geometry) (hi:=13512) (picked:=picked) (price:=price)
    (start:=4351) (left:=22) (right:=22) block4351_22 block4373_22

private theorem block4308_87 : feeCheck 4308 87 = true := 
  check_join (G:=geometry) (hi:=13512) (picked:=picked) (price:=price)
    (start:=4308) (left:=43) (right:=44) block4308_43 block4351_44

private theorem block4395_21 : feeCheck 4395 21 = true := by decide +kernel

private theorem block4416_22 : feeCheck 4416 22 = true := by decide +kernel

private theorem block4395_43 : feeCheck 4395 43 = true := 
  check_join (G:=geometry) (hi:=13512) (picked:=picked) (price:=price)
    (start:=4395) (left:=21) (right:=22) block4395_21 block4416_22

private theorem block4438_22 : feeCheck 4438 22 = true := by decide +kernel

private theorem block4460_22 : feeCheck 4460 22 = true := by decide +kernel

private theorem block4438_44 : feeCheck 4438 44 = true := 
  check_join (G:=geometry) (hi:=13512) (picked:=picked) (price:=price)
    (start:=4438) (left:=22) (right:=22) block4438_22 block4460_22

private theorem block4395_87 : feeCheck 4395 87 = true := 
  check_join (G:=geometry) (hi:=13512) (picked:=picked) (price:=price)
    (start:=4395) (left:=43) (right:=44) block4395_43 block4438_44

private theorem block4308_174 : feeCheck 4308 174 = true := 
  check_join (G:=geometry) (hi:=13512) (picked:=picked) (price:=price)
    (start:=4308) (left:=87) (right:=87) block4308_87 block4395_87

private theorem block4134_348 : feeCheck 4134 348 = true := 
  check_join (G:=geometry) (hi:=13512) (picked:=picked) (price:=price)
    (start:=4134) (left:=174) (right:=174) block4134_174 block4308_174

private theorem block4482_21 : feeCheck 4482 21 = true := by decide +kernel

private theorem block4503_22 : feeCheck 4503 22 = true := by decide +kernel

private theorem block4482_43 : feeCheck 4482 43 = true := 
  check_join (G:=geometry) (hi:=13512) (picked:=picked) (price:=price)
    (start:=4482) (left:=21) (right:=22) block4482_21 block4503_22

private theorem block4525_22 : feeCheck 4525 22 = true := by decide +kernel

private theorem block4547_22 : feeCheck 4547 22 = true := by decide +kernel

private theorem block4525_44 : feeCheck 4525 44 = true := 
  check_join (G:=geometry) (hi:=13512) (picked:=picked) (price:=price)
    (start:=4525) (left:=22) (right:=22) block4525_22 block4547_22

private theorem block4482_87 : feeCheck 4482 87 = true := 
  check_join (G:=geometry) (hi:=13512) (picked:=picked) (price:=price)
    (start:=4482) (left:=43) (right:=44) block4482_43 block4525_44

private theorem block4569_21 : feeCheck 4569 21 = true := by decide +kernel

private theorem block4590_22 : feeCheck 4590 22 = true := by decide +kernel

private theorem block4569_43 : feeCheck 4569 43 = true := 
  check_join (G:=geometry) (hi:=13512) (picked:=picked) (price:=price)
    (start:=4569) (left:=21) (right:=22) block4569_21 block4590_22

private theorem block4612_22 : feeCheck 4612 22 = true := by decide +kernel

private theorem block4634_22 : feeCheck 4634 22 = true := by decide +kernel

private theorem block4612_44 : feeCheck 4612 44 = true := 
  check_join (G:=geometry) (hi:=13512) (picked:=picked) (price:=price)
    (start:=4612) (left:=22) (right:=22) block4612_22 block4634_22

private theorem block4569_87 : feeCheck 4569 87 = true := 
  check_join (G:=geometry) (hi:=13512) (picked:=picked) (price:=price)
    (start:=4569) (left:=43) (right:=44) block4569_43 block4612_44

private theorem block4482_174 : feeCheck 4482 174 = true := 
  check_join (G:=geometry) (hi:=13512) (picked:=picked) (price:=price)
    (start:=4482) (left:=87) (right:=87) block4482_87 block4569_87

private theorem block4656_21 : feeCheck 4656 21 = true := by decide +kernel

private theorem block4677_22 : feeCheck 4677 22 = true := by decide +kernel

private theorem block4656_43 : feeCheck 4656 43 = true := 
  check_join (G:=geometry) (hi:=13512) (picked:=picked) (price:=price)
    (start:=4656) (left:=21) (right:=22) block4656_21 block4677_22

private theorem block4699_22 : feeCheck 4699 22 = true := by decide +kernel

private theorem block4721_22 : feeCheck 4721 22 = true := by decide +kernel

private theorem block4699_44 : feeCheck 4699 44 = true := 
  check_join (G:=geometry) (hi:=13512) (picked:=picked) (price:=price)
    (start:=4699) (left:=22) (right:=22) block4699_22 block4721_22

private theorem block4656_87 : feeCheck 4656 87 = true := 
  check_join (G:=geometry) (hi:=13512) (picked:=picked) (price:=price)
    (start:=4656) (left:=43) (right:=44) block4656_43 block4699_44

private theorem block4743_21 : feeCheck 4743 21 = true := by decide +kernel

private theorem block4764_22 : feeCheck 4764 22 = true := by decide +kernel

private theorem block4743_43 : feeCheck 4743 43 = true := 
  check_join (G:=geometry) (hi:=13512) (picked:=picked) (price:=price)
    (start:=4743) (left:=21) (right:=22) block4743_21 block4764_22

private theorem block4786_22 : feeCheck 4786 22 = true := by decide +kernel

private theorem block4808_22 : feeCheck 4808 22 = true := by decide +kernel

private theorem block4786_44 : feeCheck 4786 44 = true := 
  check_join (G:=geometry) (hi:=13512) (picked:=picked) (price:=price)
    (start:=4786) (left:=22) (right:=22) block4786_22 block4808_22

private theorem block4743_87 : feeCheck 4743 87 = true := 
  check_join (G:=geometry) (hi:=13512) (picked:=picked) (price:=price)
    (start:=4743) (left:=43) (right:=44) block4743_43 block4786_44

private theorem block4656_174 : feeCheck 4656 174 = true := 
  check_join (G:=geometry) (hi:=13512) (picked:=picked) (price:=price)
    (start:=4656) (left:=87) (right:=87) block4656_87 block4743_87

private theorem block4482_348 : feeCheck 4482 348 = true := 
  check_join (G:=geometry) (hi:=13512) (picked:=picked) (price:=price)
    (start:=4482) (left:=174) (right:=174) block4482_174 block4656_174

private theorem block4134_696 : feeCheck 4134 696 = true := 
  check_join (G:=geometry) (hi:=13512) (picked:=picked) (price:=price)
    (start:=4134) (left:=348) (right:=348) block4134_348 block4482_348

private theorem block3439_1391 : feeCheck 3439 1391 = true := 
  check_join (G:=geometry) (hi:=13512) (picked:=picked) (price:=price)
    (start:=3439) (left:=695) (right:=696) block3439_695 block4134_696

private theorem block2048_2782 : feeCheck 2048 2782 = true := 
  check_join (G:=geometry) (hi:=13512) (picked:=picked) (price:=price)
    (start:=2048) (left:=1391) (right:=1391) block2048_1391 block3439_1391

private theorem block4830_21 : feeCheck 4830 21 = true := by decide +kernel

private theorem block4851_22 : feeCheck 4851 22 = true := by decide +kernel

private theorem block4830_43 : feeCheck 4830 43 = true := 
  check_join (G:=geometry) (hi:=13512) (picked:=picked) (price:=price)
    (start:=4830) (left:=21) (right:=22) block4830_21 block4851_22

private theorem block4873_21 : feeCheck 4873 21 = true := by decide +kernel

private theorem block4894_22 : feeCheck 4894 22 = true := by decide +kernel

private theorem block4873_43 : feeCheck 4873 43 = true := 
  check_join (G:=geometry) (hi:=13512) (picked:=picked) (price:=price)
    (start:=4873) (left:=21) (right:=22) block4873_21 block4894_22

private theorem block4830_86 : feeCheck 4830 86 = true := 
  check_join (G:=geometry) (hi:=13512) (picked:=picked) (price:=price)
    (start:=4830) (left:=43) (right:=43) block4830_43 block4873_43

private theorem block4916_21 : feeCheck 4916 21 = true := by decide +kernel

private theorem block4937_22 : feeCheck 4937 22 = true := by decide +kernel

private theorem block4916_43 : feeCheck 4916 43 = true := 
  check_join (G:=geometry) (hi:=13512) (picked:=picked) (price:=price)
    (start:=4916) (left:=21) (right:=22) block4916_21 block4937_22

private theorem block4959_22 : feeCheck 4959 22 = true := by decide +kernel

private theorem block4981_22 : feeCheck 4981 22 = true := by decide +kernel

private theorem block4959_44 : feeCheck 4959 44 = true := 
  check_join (G:=geometry) (hi:=13512) (picked:=picked) (price:=price)
    (start:=4959) (left:=22) (right:=22) block4959_22 block4981_22

private theorem block4916_87 : feeCheck 4916 87 = true := 
  check_join (G:=geometry) (hi:=13512) (picked:=picked) (price:=price)
    (start:=4916) (left:=43) (right:=44) block4916_43 block4959_44

private theorem block4830_173 : feeCheck 4830 173 = true := 
  check_join (G:=geometry) (hi:=13512) (picked:=picked) (price:=price)
    (start:=4830) (left:=86) (right:=87) block4830_86 block4916_87

private theorem block5003_21 : feeCheck 5003 21 = true := by decide +kernel

private theorem block5024_22 : feeCheck 5024 22 = true := by decide +kernel

private theorem block5003_43 : feeCheck 5003 43 = true := 
  check_join (G:=geometry) (hi:=13512) (picked:=picked) (price:=price)
    (start:=5003) (left:=21) (right:=22) block5003_21 block5024_22

private theorem block5046_22 : feeCheck 5046 22 = true := by decide +kernel

private theorem block5068_22 : feeCheck 5068 22 = true := by decide +kernel

private theorem block5046_44 : feeCheck 5046 44 = true := 
  check_join (G:=geometry) (hi:=13512) (picked:=picked) (price:=price)
    (start:=5046) (left:=22) (right:=22) block5046_22 block5068_22

private theorem block5003_87 : feeCheck 5003 87 = true := 
  check_join (G:=geometry) (hi:=13512) (picked:=picked) (price:=price)
    (start:=5003) (left:=43) (right:=44) block5003_43 block5046_44

private theorem block5090_21 : feeCheck 5090 21 = true := by decide +kernel

private theorem block5111_22 : feeCheck 5111 22 = true := by decide +kernel

private theorem block5090_43 : feeCheck 5090 43 = true := 
  check_join (G:=geometry) (hi:=13512) (picked:=picked) (price:=price)
    (start:=5090) (left:=21) (right:=22) block5090_21 block5111_22

private theorem block5133_22 : feeCheck 5133 22 = true := by decide +kernel

private theorem block5155_22 : feeCheck 5155 22 = true := by decide +kernel

private theorem block5133_44 : feeCheck 5133 44 = true := 
  check_join (G:=geometry) (hi:=13512) (picked:=picked) (price:=price)
    (start:=5133) (left:=22) (right:=22) block5133_22 block5155_22

private theorem block5090_87 : feeCheck 5090 87 = true := 
  check_join (G:=geometry) (hi:=13512) (picked:=picked) (price:=price)
    (start:=5090) (left:=43) (right:=44) block5090_43 block5133_44

private theorem block5003_174 : feeCheck 5003 174 = true := 
  check_join (G:=geometry) (hi:=13512) (picked:=picked) (price:=price)
    (start:=5003) (left:=87) (right:=87) block5003_87 block5090_87

private theorem block4830_347 : feeCheck 4830 347 = true := 
  check_join (G:=geometry) (hi:=13512) (picked:=picked) (price:=price)
    (start:=4830) (left:=173) (right:=174) block4830_173 block5003_174

private theorem block5177_21 : feeCheck 5177 21 = true := by decide +kernel

private theorem block5198_22 : feeCheck 5198 22 = true := by decide +kernel

private theorem block5177_43 : feeCheck 5177 43 = true := 
  check_join (G:=geometry) (hi:=13512) (picked:=picked) (price:=price)
    (start:=5177) (left:=21) (right:=22) block5177_21 block5198_22

private theorem block5220_22 : feeCheck 5220 22 = true := by decide +kernel

private theorem block5242_22 : feeCheck 5242 22 = true := by decide +kernel

private theorem block5220_44 : feeCheck 5220 44 = true := 
  check_join (G:=geometry) (hi:=13512) (picked:=picked) (price:=price)
    (start:=5220) (left:=22) (right:=22) block5220_22 block5242_22

private theorem block5177_87 : feeCheck 5177 87 = true := 
  check_join (G:=geometry) (hi:=13512) (picked:=picked) (price:=price)
    (start:=5177) (left:=43) (right:=44) block5177_43 block5220_44

private theorem block5264_21 : feeCheck 5264 21 = true := by decide +kernel

private theorem block5285_22 : feeCheck 5285 22 = true := by decide +kernel

private theorem block5264_43 : feeCheck 5264 43 = true := 
  check_join (G:=geometry) (hi:=13512) (picked:=picked) (price:=price)
    (start:=5264) (left:=21) (right:=22) block5264_21 block5285_22

private theorem block5307_22 : feeCheck 5307 22 = true := by decide +kernel

private theorem block5329_22 : feeCheck 5329 22 = true := by decide +kernel

private theorem block5307_44 : feeCheck 5307 44 = true := 
  check_join (G:=geometry) (hi:=13512) (picked:=picked) (price:=price)
    (start:=5307) (left:=22) (right:=22) block5307_22 block5329_22

private theorem block5264_87 : feeCheck 5264 87 = true := 
  check_join (G:=geometry) (hi:=13512) (picked:=picked) (price:=price)
    (start:=5264) (left:=43) (right:=44) block5264_43 block5307_44

private theorem block5177_174 : feeCheck 5177 174 = true := 
  check_join (G:=geometry) (hi:=13512) (picked:=picked) (price:=price)
    (start:=5177) (left:=87) (right:=87) block5177_87 block5264_87

private theorem block5351_21 : feeCheck 5351 21 = true := by decide +kernel

private theorem block5372_22 : feeCheck 5372 22 = true := by decide +kernel

private theorem block5351_43 : feeCheck 5351 43 = true := 
  check_join (G:=geometry) (hi:=13512) (picked:=picked) (price:=price)
    (start:=5351) (left:=21) (right:=22) block5351_21 block5372_22

private theorem block5394_22 : feeCheck 5394 22 = true := by decide +kernel

private theorem block5416_22 : feeCheck 5416 22 = true := by decide +kernel

private theorem block5394_44 : feeCheck 5394 44 = true := 
  check_join (G:=geometry) (hi:=13512) (picked:=picked) (price:=price)
    (start:=5394) (left:=22) (right:=22) block5394_22 block5416_22

private theorem block5351_87 : feeCheck 5351 87 = true := 
  check_join (G:=geometry) (hi:=13512) (picked:=picked) (price:=price)
    (start:=5351) (left:=43) (right:=44) block5351_43 block5394_44

private theorem block5438_21 : feeCheck 5438 21 = true := by decide +kernel

private theorem block5459_22 : feeCheck 5459 22 = true := by decide +kernel

private theorem block5438_43 : feeCheck 5438 43 = true := 
  check_join (G:=geometry) (hi:=13512) (picked:=picked) (price:=price)
    (start:=5438) (left:=21) (right:=22) block5438_21 block5459_22

private theorem block5481_22 : feeCheck 5481 22 = true := by decide +kernel

private theorem block5503_22 : feeCheck 5503 22 = true := by decide +kernel

private theorem block5481_44 : feeCheck 5481 44 = true := 
  check_join (G:=geometry) (hi:=13512) (picked:=picked) (price:=price)
    (start:=5481) (left:=22) (right:=22) block5481_22 block5503_22

private theorem block5438_87 : feeCheck 5438 87 = true := 
  check_join (G:=geometry) (hi:=13512) (picked:=picked) (price:=price)
    (start:=5438) (left:=43) (right:=44) block5438_43 block5481_44

private theorem block5351_174 : feeCheck 5351 174 = true := 
  check_join (G:=geometry) (hi:=13512) (picked:=picked) (price:=price)
    (start:=5351) (left:=87) (right:=87) block5351_87 block5438_87

private theorem block5177_348 : feeCheck 5177 348 = true := 
  check_join (G:=geometry) (hi:=13512) (picked:=picked) (price:=price)
    (start:=5177) (left:=174) (right:=174) block5177_174 block5351_174

private theorem block4830_695 : feeCheck 4830 695 = true := 
  check_join (G:=geometry) (hi:=13512) (picked:=picked) (price:=price)
    (start:=4830) (left:=347) (right:=348) block4830_347 block5177_348

private theorem block5525_21 : feeCheck 5525 21 = true := by decide +kernel

private theorem block5546_22 : feeCheck 5546 22 = true := by decide +kernel

private theorem block5525_43 : feeCheck 5525 43 = true := 
  check_join (G:=geometry) (hi:=13512) (picked:=picked) (price:=price)
    (start:=5525) (left:=21) (right:=22) block5525_21 block5546_22

private theorem block5568_22 : feeCheck 5568 22 = true := by decide +kernel

private theorem block5590_22 : feeCheck 5590 22 = true := by decide +kernel

private theorem block5568_44 : feeCheck 5568 44 = true := 
  check_join (G:=geometry) (hi:=13512) (picked:=picked) (price:=price)
    (start:=5568) (left:=22) (right:=22) block5568_22 block5590_22

private theorem block5525_87 : feeCheck 5525 87 = true := 
  check_join (G:=geometry) (hi:=13512) (picked:=picked) (price:=price)
    (start:=5525) (left:=43) (right:=44) block5525_43 block5568_44

private theorem block5612_21 : feeCheck 5612 21 = true := by decide +kernel

private theorem block5633_22 : feeCheck 5633 22 = true := by decide +kernel

private theorem block5612_43 : feeCheck 5612 43 = true := 
  check_join (G:=geometry) (hi:=13512) (picked:=picked) (price:=price)
    (start:=5612) (left:=21) (right:=22) block5612_21 block5633_22

private theorem block5655_22 : feeCheck 5655 22 = true := by decide +kernel

private theorem block5677_22 : feeCheck 5677 22 = true := by decide +kernel

private theorem block5655_44 : feeCheck 5655 44 = true := 
  check_join (G:=geometry) (hi:=13512) (picked:=picked) (price:=price)
    (start:=5655) (left:=22) (right:=22) block5655_22 block5677_22

private theorem block5612_87 : feeCheck 5612 87 = true := 
  check_join (G:=geometry) (hi:=13512) (picked:=picked) (price:=price)
    (start:=5612) (left:=43) (right:=44) block5612_43 block5655_44

private theorem block5525_174 : feeCheck 5525 174 = true := 
  check_join (G:=geometry) (hi:=13512) (picked:=picked) (price:=price)
    (start:=5525) (left:=87) (right:=87) block5525_87 block5612_87

private theorem block5699_21 : feeCheck 5699 21 = true := by decide +kernel

private theorem block5720_22 : feeCheck 5720 22 = true := by decide +kernel

private theorem block5699_43 : feeCheck 5699 43 = true := 
  check_join (G:=geometry) (hi:=13512) (picked:=picked) (price:=price)
    (start:=5699) (left:=21) (right:=22) block5699_21 block5720_22

private theorem block5742_22 : feeCheck 5742 22 = true := by decide +kernel

private theorem block5764_22 : feeCheck 5764 22 = true := by decide +kernel

private theorem block5742_44 : feeCheck 5742 44 = true := 
  check_join (G:=geometry) (hi:=13512) (picked:=picked) (price:=price)
    (start:=5742) (left:=22) (right:=22) block5742_22 block5764_22

private theorem block5699_87 : feeCheck 5699 87 = true := 
  check_join (G:=geometry) (hi:=13512) (picked:=picked) (price:=price)
    (start:=5699) (left:=43) (right:=44) block5699_43 block5742_44

private theorem block5786_21 : feeCheck 5786 21 = true := by decide +kernel

private theorem block5807_22 : feeCheck 5807 22 = true := by decide +kernel

private theorem block5786_43 : feeCheck 5786 43 = true := 
  check_join (G:=geometry) (hi:=13512) (picked:=picked) (price:=price)
    (start:=5786) (left:=21) (right:=22) block5786_21 block5807_22

private theorem block5829_22 : feeCheck 5829 22 = true := by decide +kernel

private theorem block5851_22 : feeCheck 5851 22 = true := by decide +kernel

private theorem block5829_44 : feeCheck 5829 44 = true := 
  check_join (G:=geometry) (hi:=13512) (picked:=picked) (price:=price)
    (start:=5829) (left:=22) (right:=22) block5829_22 block5851_22

private theorem block5786_87 : feeCheck 5786 87 = true := 
  check_join (G:=geometry) (hi:=13512) (picked:=picked) (price:=price)
    (start:=5786) (left:=43) (right:=44) block5786_43 block5829_44

private theorem block5699_174 : feeCheck 5699 174 = true := 
  check_join (G:=geometry) (hi:=13512) (picked:=picked) (price:=price)
    (start:=5699) (left:=87) (right:=87) block5699_87 block5786_87

private theorem block5525_348 : feeCheck 5525 348 = true := 
  check_join (G:=geometry) (hi:=13512) (picked:=picked) (price:=price)
    (start:=5525) (left:=174) (right:=174) block5525_174 block5699_174

private theorem block5873_21 : feeCheck 5873 21 = true := by decide +kernel

private theorem block5894_22 : feeCheck 5894 22 = true := by decide +kernel

private theorem block5873_43 : feeCheck 5873 43 = true := 
  check_join (G:=geometry) (hi:=13512) (picked:=picked) (price:=price)
    (start:=5873) (left:=21) (right:=22) block5873_21 block5894_22

private theorem block5916_22 : feeCheck 5916 22 = true := by decide +kernel

private theorem block5938_22 : feeCheck 5938 22 = true := by decide +kernel

private theorem block5916_44 : feeCheck 5916 44 = true := 
  check_join (G:=geometry) (hi:=13512) (picked:=picked) (price:=price)
    (start:=5916) (left:=22) (right:=22) block5916_22 block5938_22

private theorem block5873_87 : feeCheck 5873 87 = true := 
  check_join (G:=geometry) (hi:=13512) (picked:=picked) (price:=price)
    (start:=5873) (left:=43) (right:=44) block5873_43 block5916_44

private theorem block5960_21 : feeCheck 5960 21 = true := by decide +kernel

private theorem block5981_22 : feeCheck 5981 22 = true := by decide +kernel

private theorem block5960_43 : feeCheck 5960 43 = true := 
  check_join (G:=geometry) (hi:=13512) (picked:=picked) (price:=price)
    (start:=5960) (left:=21) (right:=22) block5960_21 block5981_22

private theorem block6003_22 : feeCheck 6003 22 = true := by decide +kernel

private theorem block6025_22 : feeCheck 6025 22 = true := by decide +kernel

private theorem block6003_44 : feeCheck 6003 44 = true := 
  check_join (G:=geometry) (hi:=13512) (picked:=picked) (price:=price)
    (start:=6003) (left:=22) (right:=22) block6003_22 block6025_22

private theorem block5960_87 : feeCheck 5960 87 = true := 
  check_join (G:=geometry) (hi:=13512) (picked:=picked) (price:=price)
    (start:=5960) (left:=43) (right:=44) block5960_43 block6003_44

private theorem block5873_174 : feeCheck 5873 174 = true := 
  check_join (G:=geometry) (hi:=13512) (picked:=picked) (price:=price)
    (start:=5873) (left:=87) (right:=87) block5873_87 block5960_87

private theorem block6047_21 : feeCheck 6047 21 = true := by decide +kernel

private theorem block6068_22 : feeCheck 6068 22 = true := by decide +kernel

private theorem block6047_43 : feeCheck 6047 43 = true := 
  check_join (G:=geometry) (hi:=13512) (picked:=picked) (price:=price)
    (start:=6047) (left:=21) (right:=22) block6047_21 block6068_22

private theorem block6090_22 : feeCheck 6090 22 = true := by decide +kernel

private theorem block6112_22 : feeCheck 6112 22 = true := by decide +kernel

private theorem block6090_44 : feeCheck 6090 44 = true := 
  check_join (G:=geometry) (hi:=13512) (picked:=picked) (price:=price)
    (start:=6090) (left:=22) (right:=22) block6090_22 block6112_22

private theorem block6047_87 : feeCheck 6047 87 = true := 
  check_join (G:=geometry) (hi:=13512) (picked:=picked) (price:=price)
    (start:=6047) (left:=43) (right:=44) block6047_43 block6090_44

private theorem block6134_21 : feeCheck 6134 21 = true := by decide +kernel

private theorem block6155_22 : feeCheck 6155 22 = true := by decide +kernel

private theorem block6134_43 : feeCheck 6134 43 = true := 
  check_join (G:=geometry) (hi:=13512) (picked:=picked) (price:=price)
    (start:=6134) (left:=21) (right:=22) block6134_21 block6155_22

private theorem block6177_22 : feeCheck 6177 22 = true := by decide +kernel

private theorem block6199_22 : feeCheck 6199 22 = true := by decide +kernel

private theorem block6177_44 : feeCheck 6177 44 = true := 
  check_join (G:=geometry) (hi:=13512) (picked:=picked) (price:=price)
    (start:=6177) (left:=22) (right:=22) block6177_22 block6199_22

private theorem block6134_87 : feeCheck 6134 87 = true := 
  check_join (G:=geometry) (hi:=13512) (picked:=picked) (price:=price)
    (start:=6134) (left:=43) (right:=44) block6134_43 block6177_44

private theorem block6047_174 : feeCheck 6047 174 = true := 
  check_join (G:=geometry) (hi:=13512) (picked:=picked) (price:=price)
    (start:=6047) (left:=87) (right:=87) block6047_87 block6134_87

private theorem block5873_348 : feeCheck 5873 348 = true := 
  check_join (G:=geometry) (hi:=13512) (picked:=picked) (price:=price)
    (start:=5873) (left:=174) (right:=174) block5873_174 block6047_174

private theorem block5525_696 : feeCheck 5525 696 = true := 
  check_join (G:=geometry) (hi:=13512) (picked:=picked) (price:=price)
    (start:=5525) (left:=348) (right:=348) block5525_348 block5873_348

private theorem block4830_1391 : feeCheck 4830 1391 = true := 
  check_join (G:=geometry) (hi:=13512) (picked:=picked) (price:=price)
    (start:=4830) (left:=695) (right:=696) block4830_695 block5525_696

private theorem block6221_21 : feeCheck 6221 21 = true := by decide +kernel

private theorem block6242_22 : feeCheck 6242 22 = true := by decide +kernel

private theorem block6221_43 : feeCheck 6221 43 = true := 
  check_join (G:=geometry) (hi:=13512) (picked:=picked) (price:=price)
    (start:=6221) (left:=21) (right:=22) block6221_21 block6242_22

private theorem block6264_21 : feeCheck 6264 21 = true := by decide +kernel

private theorem block6285_22 : feeCheck 6285 22 = true := by decide +kernel

private theorem block6264_43 : feeCheck 6264 43 = true := 
  check_join (G:=geometry) (hi:=13512) (picked:=picked) (price:=price)
    (start:=6264) (left:=21) (right:=22) block6264_21 block6285_22

private theorem block6221_86 : feeCheck 6221 86 = true := 
  check_join (G:=geometry) (hi:=13512) (picked:=picked) (price:=price)
    (start:=6221) (left:=43) (right:=43) block6221_43 block6264_43

private theorem block6307_21 : feeCheck 6307 21 = true := by decide +kernel

private theorem block6328_22 : feeCheck 6328 22 = true := by decide +kernel

private theorem block6307_43 : feeCheck 6307 43 = true := 
  check_join (G:=geometry) (hi:=13512) (picked:=picked) (price:=price)
    (start:=6307) (left:=21) (right:=22) block6307_21 block6328_22

private theorem block6350_22 : feeCheck 6350 22 = true := by decide +kernel

private theorem block6372_22 : feeCheck 6372 22 = true := by decide +kernel

private theorem block6350_44 : feeCheck 6350 44 = true := 
  check_join (G:=geometry) (hi:=13512) (picked:=picked) (price:=price)
    (start:=6350) (left:=22) (right:=22) block6350_22 block6372_22

private theorem block6307_87 : feeCheck 6307 87 = true := 
  check_join (G:=geometry) (hi:=13512) (picked:=picked) (price:=price)
    (start:=6307) (left:=43) (right:=44) block6307_43 block6350_44

private theorem block6221_173 : feeCheck 6221 173 = true := 
  check_join (G:=geometry) (hi:=13512) (picked:=picked) (price:=price)
    (start:=6221) (left:=86) (right:=87) block6221_86 block6307_87

private theorem block6394_21 : feeCheck 6394 21 = true := by decide +kernel

private theorem block6415_22 : feeCheck 6415 22 = true := by decide +kernel

private theorem block6394_43 : feeCheck 6394 43 = true := 
  check_join (G:=geometry) (hi:=13512) (picked:=picked) (price:=price)
    (start:=6394) (left:=21) (right:=22) block6394_21 block6415_22

private theorem block6437_22 : feeCheck 6437 22 = true := by decide +kernel

private theorem block6459_22 : feeCheck 6459 22 = true := by decide +kernel

private theorem block6437_44 : feeCheck 6437 44 = true := 
  check_join (G:=geometry) (hi:=13512) (picked:=picked) (price:=price)
    (start:=6437) (left:=22) (right:=22) block6437_22 block6459_22

private theorem block6394_87 : feeCheck 6394 87 = true := 
  check_join (G:=geometry) (hi:=13512) (picked:=picked) (price:=price)
    (start:=6394) (left:=43) (right:=44) block6394_43 block6437_44

private theorem block6481_21 : feeCheck 6481 21 = true := by decide +kernel

private theorem block6502_22 : feeCheck 6502 22 = true := by decide +kernel

private theorem block6481_43 : feeCheck 6481 43 = true := 
  check_join (G:=geometry) (hi:=13512) (picked:=picked) (price:=price)
    (start:=6481) (left:=21) (right:=22) block6481_21 block6502_22

private theorem block6524_22 : feeCheck 6524 22 = true := by decide +kernel

private theorem block6546_22 : feeCheck 6546 22 = true := by decide +kernel

private theorem block6524_44 : feeCheck 6524 44 = true := 
  check_join (G:=geometry) (hi:=13512) (picked:=picked) (price:=price)
    (start:=6524) (left:=22) (right:=22) block6524_22 block6546_22

private theorem block6481_87 : feeCheck 6481 87 = true := 
  check_join (G:=geometry) (hi:=13512) (picked:=picked) (price:=price)
    (start:=6481) (left:=43) (right:=44) block6481_43 block6524_44

private theorem block6394_174 : feeCheck 6394 174 = true := 
  check_join (G:=geometry) (hi:=13512) (picked:=picked) (price:=price)
    (start:=6394) (left:=87) (right:=87) block6394_87 block6481_87

private theorem block6221_347 : feeCheck 6221 347 = true := 
  check_join (G:=geometry) (hi:=13512) (picked:=picked) (price:=price)
    (start:=6221) (left:=173) (right:=174) block6221_173 block6394_174

private theorem block6568_21 : feeCheck 6568 21 = true := by decide +kernel

private theorem block6589_22 : feeCheck 6589 22 = true := by decide +kernel

private theorem block6568_43 : feeCheck 6568 43 = true := 
  check_join (G:=geometry) (hi:=13512) (picked:=picked) (price:=price)
    (start:=6568) (left:=21) (right:=22) block6568_21 block6589_22

private theorem block6611_22 : feeCheck 6611 22 = true := by decide +kernel

private theorem block6633_22 : feeCheck 6633 22 = true := by decide +kernel

private theorem block6611_44 : feeCheck 6611 44 = true := 
  check_join (G:=geometry) (hi:=13512) (picked:=picked) (price:=price)
    (start:=6611) (left:=22) (right:=22) block6611_22 block6633_22

private theorem block6568_87 : feeCheck 6568 87 = true := 
  check_join (G:=geometry) (hi:=13512) (picked:=picked) (price:=price)
    (start:=6568) (left:=43) (right:=44) block6568_43 block6611_44

private theorem block6655_21 : feeCheck 6655 21 = true := by decide +kernel

private theorem block6676_22 : feeCheck 6676 22 = true := by decide +kernel

private theorem block6655_43 : feeCheck 6655 43 = true := 
  check_join (G:=geometry) (hi:=13512) (picked:=picked) (price:=price)
    (start:=6655) (left:=21) (right:=22) block6655_21 block6676_22

private theorem block6698_22 : feeCheck 6698 22 = true := by decide +kernel

private theorem block6720_22 : feeCheck 6720 22 = true := by decide +kernel

private theorem block6698_44 : feeCheck 6698 44 = true := 
  check_join (G:=geometry) (hi:=13512) (picked:=picked) (price:=price)
    (start:=6698) (left:=22) (right:=22) block6698_22 block6720_22

private theorem block6655_87 : feeCheck 6655 87 = true := 
  check_join (G:=geometry) (hi:=13512) (picked:=picked) (price:=price)
    (start:=6655) (left:=43) (right:=44) block6655_43 block6698_44

private theorem block6568_174 : feeCheck 6568 174 = true := 
  check_join (G:=geometry) (hi:=13512) (picked:=picked) (price:=price)
    (start:=6568) (left:=87) (right:=87) block6568_87 block6655_87

private theorem block6742_21 : feeCheck 6742 21 = true := by decide +kernel

private theorem block6763_22 : feeCheck 6763 22 = true := by decide +kernel

private theorem block6742_43 : feeCheck 6742 43 = true := 
  check_join (G:=geometry) (hi:=13512) (picked:=picked) (price:=price)
    (start:=6742) (left:=21) (right:=22) block6742_21 block6763_22

private theorem block6785_22 : feeCheck 6785 22 = true := by decide +kernel

private theorem block6807_22 : feeCheck 6807 22 = true := by decide +kernel

private theorem block6785_44 : feeCheck 6785 44 = true := 
  check_join (G:=geometry) (hi:=13512) (picked:=picked) (price:=price)
    (start:=6785) (left:=22) (right:=22) block6785_22 block6807_22

private theorem block6742_87 : feeCheck 6742 87 = true := 
  check_join (G:=geometry) (hi:=13512) (picked:=picked) (price:=price)
    (start:=6742) (left:=43) (right:=44) block6742_43 block6785_44

private theorem block6829_21 : feeCheck 6829 21 = true := by decide +kernel

private theorem block6850_22 : feeCheck 6850 22 = true := by decide +kernel

private theorem block6829_43 : feeCheck 6829 43 = true := 
  check_join (G:=geometry) (hi:=13512) (picked:=picked) (price:=price)
    (start:=6829) (left:=21) (right:=22) block6829_21 block6850_22

private theorem block6872_22 : feeCheck 6872 22 = true := by decide +kernel

private theorem block6894_22 : feeCheck 6894 22 = true := by decide +kernel

private theorem block6872_44 : feeCheck 6872 44 = true := 
  check_join (G:=geometry) (hi:=13512) (picked:=picked) (price:=price)
    (start:=6872) (left:=22) (right:=22) block6872_22 block6894_22

private theorem block6829_87 : feeCheck 6829 87 = true := 
  check_join (G:=geometry) (hi:=13512) (picked:=picked) (price:=price)
    (start:=6829) (left:=43) (right:=44) block6829_43 block6872_44

private theorem block6742_174 : feeCheck 6742 174 = true := 
  check_join (G:=geometry) (hi:=13512) (picked:=picked) (price:=price)
    (start:=6742) (left:=87) (right:=87) block6742_87 block6829_87

private theorem block6568_348 : feeCheck 6568 348 = true := 
  check_join (G:=geometry) (hi:=13512) (picked:=picked) (price:=price)
    (start:=6568) (left:=174) (right:=174) block6568_174 block6742_174

private theorem block6221_695 : feeCheck 6221 695 = true := 
  check_join (G:=geometry) (hi:=13512) (picked:=picked) (price:=price)
    (start:=6221) (left:=347) (right:=348) block6221_347 block6568_348

private theorem block6916_21 : feeCheck 6916 21 = true := by decide +kernel

private theorem block6937_22 : feeCheck 6937 22 = true := by decide +kernel

private theorem block6916_43 : feeCheck 6916 43 = true := 
  check_join (G:=geometry) (hi:=13512) (picked:=picked) (price:=price)
    (start:=6916) (left:=21) (right:=22) block6916_21 block6937_22

private theorem block6959_22 : feeCheck 6959 22 = true := by decide +kernel

private theorem block6981_22 : feeCheck 6981 22 = true := by decide +kernel

private theorem block6959_44 : feeCheck 6959 44 = true := 
  check_join (G:=geometry) (hi:=13512) (picked:=picked) (price:=price)
    (start:=6959) (left:=22) (right:=22) block6959_22 block6981_22

private theorem block6916_87 : feeCheck 6916 87 = true := 
  check_join (G:=geometry) (hi:=13512) (picked:=picked) (price:=price)
    (start:=6916) (left:=43) (right:=44) block6916_43 block6959_44

private theorem block7003_21 : feeCheck 7003 21 = true := by decide +kernel

private theorem block7024_22 : feeCheck 7024 22 = true := by decide +kernel

private theorem block7003_43 : feeCheck 7003 43 = true := 
  check_join (G:=geometry) (hi:=13512) (picked:=picked) (price:=price)
    (start:=7003) (left:=21) (right:=22) block7003_21 block7024_22

private theorem block7046_22 : feeCheck 7046 22 = true := by decide +kernel

private theorem block7068_22 : feeCheck 7068 22 = true := by decide +kernel

private theorem block7046_44 : feeCheck 7046 44 = true := 
  check_join (G:=geometry) (hi:=13512) (picked:=picked) (price:=price)
    (start:=7046) (left:=22) (right:=22) block7046_22 block7068_22

private theorem block7003_87 : feeCheck 7003 87 = true := 
  check_join (G:=geometry) (hi:=13512) (picked:=picked) (price:=price)
    (start:=7003) (left:=43) (right:=44) block7003_43 block7046_44

private theorem block6916_174 : feeCheck 6916 174 = true := 
  check_join (G:=geometry) (hi:=13512) (picked:=picked) (price:=price)
    (start:=6916) (left:=87) (right:=87) block6916_87 block7003_87

private theorem block7090_21 : feeCheck 7090 21 = true := by decide +kernel

private theorem block7111_22 : feeCheck 7111 22 = true := by decide +kernel

private theorem block7090_43 : feeCheck 7090 43 = true := 
  check_join (G:=geometry) (hi:=13512) (picked:=picked) (price:=price)
    (start:=7090) (left:=21) (right:=22) block7090_21 block7111_22

private theorem block7133_22 : feeCheck 7133 22 = true := by decide +kernel

private theorem block7155_22 : feeCheck 7155 22 = true := by decide +kernel

private theorem block7133_44 : feeCheck 7133 44 = true := 
  check_join (G:=geometry) (hi:=13512) (picked:=picked) (price:=price)
    (start:=7133) (left:=22) (right:=22) block7133_22 block7155_22

private theorem block7090_87 : feeCheck 7090 87 = true := 
  check_join (G:=geometry) (hi:=13512) (picked:=picked) (price:=price)
    (start:=7090) (left:=43) (right:=44) block7090_43 block7133_44

private theorem block7177_21 : feeCheck 7177 21 = true := by decide +kernel

private theorem block7198_22 : feeCheck 7198 22 = true := by decide +kernel

private theorem block7177_43 : feeCheck 7177 43 = true := 
  check_join (G:=geometry) (hi:=13512) (picked:=picked) (price:=price)
    (start:=7177) (left:=21) (right:=22) block7177_21 block7198_22

private theorem block7220_22 : feeCheck 7220 22 = true := by decide +kernel

private theorem block7242_22 : feeCheck 7242 22 = true := by decide +kernel

private theorem block7220_44 : feeCheck 7220 44 = true := 
  check_join (G:=geometry) (hi:=13512) (picked:=picked) (price:=price)
    (start:=7220) (left:=22) (right:=22) block7220_22 block7242_22

private theorem block7177_87 : feeCheck 7177 87 = true := 
  check_join (G:=geometry) (hi:=13512) (picked:=picked) (price:=price)
    (start:=7177) (left:=43) (right:=44) block7177_43 block7220_44

private theorem block7090_174 : feeCheck 7090 174 = true := 
  check_join (G:=geometry) (hi:=13512) (picked:=picked) (price:=price)
    (start:=7090) (left:=87) (right:=87) block7090_87 block7177_87

private theorem block6916_348 : feeCheck 6916 348 = true := 
  check_join (G:=geometry) (hi:=13512) (picked:=picked) (price:=price)
    (start:=6916) (left:=174) (right:=174) block6916_174 block7090_174

private theorem block7264_21 : feeCheck 7264 21 = true := by decide +kernel

private theorem block7285_22 : feeCheck 7285 22 = true := by decide +kernel

private theorem block7264_43 : feeCheck 7264 43 = true := 
  check_join (G:=geometry) (hi:=13512) (picked:=picked) (price:=price)
    (start:=7264) (left:=21) (right:=22) block7264_21 block7285_22

private theorem block7307_22 : feeCheck 7307 22 = true := by decide +kernel

private theorem block7329_22 : feeCheck 7329 22 = true := by decide +kernel

private theorem block7307_44 : feeCheck 7307 44 = true := 
  check_join (G:=geometry) (hi:=13512) (picked:=picked) (price:=price)
    (start:=7307) (left:=22) (right:=22) block7307_22 block7329_22

private theorem block7264_87 : feeCheck 7264 87 = true := 
  check_join (G:=geometry) (hi:=13512) (picked:=picked) (price:=price)
    (start:=7264) (left:=43) (right:=44) block7264_43 block7307_44

private theorem block7351_21 : feeCheck 7351 21 = true := by decide +kernel

private theorem block7372_22 : feeCheck 7372 22 = true := by decide +kernel

private theorem block7351_43 : feeCheck 7351 43 = true := 
  check_join (G:=geometry) (hi:=13512) (picked:=picked) (price:=price)
    (start:=7351) (left:=21) (right:=22) block7351_21 block7372_22

private theorem block7394_22 : feeCheck 7394 22 = true := by decide +kernel

private theorem block7416_22 : feeCheck 7416 22 = true := by decide +kernel

private theorem block7394_44 : feeCheck 7394 44 = true := 
  check_join (G:=geometry) (hi:=13512) (picked:=picked) (price:=price)
    (start:=7394) (left:=22) (right:=22) block7394_22 block7416_22

private theorem block7351_87 : feeCheck 7351 87 = true := 
  check_join (G:=geometry) (hi:=13512) (picked:=picked) (price:=price)
    (start:=7351) (left:=43) (right:=44) block7351_43 block7394_44

private theorem block7264_174 : feeCheck 7264 174 = true := 
  check_join (G:=geometry) (hi:=13512) (picked:=picked) (price:=price)
    (start:=7264) (left:=87) (right:=87) block7264_87 block7351_87

private theorem block7438_21 : feeCheck 7438 21 = true := by decide +kernel

private theorem block7459_22 : feeCheck 7459 22 = true := by decide +kernel

private theorem block7438_43 : feeCheck 7438 43 = true := 
  check_join (G:=geometry) (hi:=13512) (picked:=picked) (price:=price)
    (start:=7438) (left:=21) (right:=22) block7438_21 block7459_22

private theorem block7481_22 : feeCheck 7481 22 = true := by decide +kernel

private theorem block7503_22 : feeCheck 7503 22 = true := by decide +kernel

private theorem block7481_44 : feeCheck 7481 44 = true := 
  check_join (G:=geometry) (hi:=13512) (picked:=picked) (price:=price)
    (start:=7481) (left:=22) (right:=22) block7481_22 block7503_22

private theorem block7438_87 : feeCheck 7438 87 = true := 
  check_join (G:=geometry) (hi:=13512) (picked:=picked) (price:=price)
    (start:=7438) (left:=43) (right:=44) block7438_43 block7481_44

private theorem block7525_21 : feeCheck 7525 21 = true := by decide +kernel

private theorem block7546_22 : feeCheck 7546 22 = true := by decide +kernel

private theorem block7525_43 : feeCheck 7525 43 = true := 
  check_join (G:=geometry) (hi:=13512) (picked:=picked) (price:=price)
    (start:=7525) (left:=21) (right:=22) block7525_21 block7546_22

private theorem block7568_22 : feeCheck 7568 22 = true := by decide +kernel

private theorem block7590_22 : feeCheck 7590 22 = true := by decide +kernel

private theorem block7568_44 : feeCheck 7568 44 = true := 
  check_join (G:=geometry) (hi:=13512) (picked:=picked) (price:=price)
    (start:=7568) (left:=22) (right:=22) block7568_22 block7590_22

private theorem block7525_87 : feeCheck 7525 87 = true := 
  check_join (G:=geometry) (hi:=13512) (picked:=picked) (price:=price)
    (start:=7525) (left:=43) (right:=44) block7525_43 block7568_44

private theorem block7438_174 : feeCheck 7438 174 = true := 
  check_join (G:=geometry) (hi:=13512) (picked:=picked) (price:=price)
    (start:=7438) (left:=87) (right:=87) block7438_87 block7525_87

private theorem block7264_348 : feeCheck 7264 348 = true := 
  check_join (G:=geometry) (hi:=13512) (picked:=picked) (price:=price)
    (start:=7264) (left:=174) (right:=174) block7264_174 block7438_174

private theorem block6916_696 : feeCheck 6916 696 = true := 
  check_join (G:=geometry) (hi:=13512) (picked:=picked) (price:=price)
    (start:=6916) (left:=348) (right:=348) block6916_348 block7264_348

private theorem block6221_1391 : feeCheck 6221 1391 = true := 
  check_join (G:=geometry) (hi:=13512) (picked:=picked) (price:=price)
    (start:=6221) (left:=695) (right:=696) block6221_695 block6916_696

private theorem block4830_2782 : feeCheck 4830 2782 = true := 
  check_join (G:=geometry) (hi:=13512) (picked:=picked) (price:=price)
    (start:=4830) (left:=1391) (right:=1391) block4830_1391 block6221_1391

private theorem block2048_5564 : feeCheck 2048 5564 = true := 
  check_join (G:=geometry) (hi:=13512) (picked:=picked) (price:=price)
    (start:=2048) (left:=2782) (right:=2782) block2048_2782 block4830_2782

private theorem block7612_21 : feeCheck 7612 21 = true := by decide +kernel

private theorem block7633_22 : feeCheck 7633 22 = true := by decide +kernel

private theorem block7612_43 : feeCheck 7612 43 = true := 
  check_join (G:=geometry) (hi:=13512) (picked:=picked) (price:=price)
    (start:=7612) (left:=21) (right:=22) block7612_21 block7633_22

private theorem block7655_21 : feeCheck 7655 21 = true := by decide +kernel

private theorem block7676_22 : feeCheck 7676 22 = true := by decide +kernel

private theorem block7655_43 : feeCheck 7655 43 = true := 
  check_join (G:=geometry) (hi:=13512) (picked:=picked) (price:=price)
    (start:=7655) (left:=21) (right:=22) block7655_21 block7676_22

private theorem block7612_86 : feeCheck 7612 86 = true := 
  check_join (G:=geometry) (hi:=13512) (picked:=picked) (price:=price)
    (start:=7612) (left:=43) (right:=43) block7612_43 block7655_43

private theorem block7698_21 : feeCheck 7698 21 = true := by decide +kernel

private theorem block7719_22 : feeCheck 7719 22 = true := by decide +kernel

private theorem block7698_43 : feeCheck 7698 43 = true := 
  check_join (G:=geometry) (hi:=13512) (picked:=picked) (price:=price)
    (start:=7698) (left:=21) (right:=22) block7698_21 block7719_22

private theorem block7741_22 : feeCheck 7741 22 = true := by decide +kernel

private theorem block7763_22 : feeCheck 7763 22 = true := by decide +kernel

private theorem block7741_44 : feeCheck 7741 44 = true := 
  check_join (G:=geometry) (hi:=13512) (picked:=picked) (price:=price)
    (start:=7741) (left:=22) (right:=22) block7741_22 block7763_22

private theorem block7698_87 : feeCheck 7698 87 = true := 
  check_join (G:=geometry) (hi:=13512) (picked:=picked) (price:=price)
    (start:=7698) (left:=43) (right:=44) block7698_43 block7741_44

private theorem block7612_173 : feeCheck 7612 173 = true := 
  check_join (G:=geometry) (hi:=13512) (picked:=picked) (price:=price)
    (start:=7612) (left:=86) (right:=87) block7612_86 block7698_87

private theorem block7785_21 : feeCheck 7785 21 = true := by decide +kernel

private theorem block7806_22 : feeCheck 7806 22 = true := by decide +kernel

private theorem block7785_43 : feeCheck 7785 43 = true := 
  check_join (G:=geometry) (hi:=13512) (picked:=picked) (price:=price)
    (start:=7785) (left:=21) (right:=22) block7785_21 block7806_22

private theorem block7828_22 : feeCheck 7828 22 = true := by decide +kernel

private theorem block7850_22 : feeCheck 7850 22 = true := by decide +kernel

private theorem block7828_44 : feeCheck 7828 44 = true := 
  check_join (G:=geometry) (hi:=13512) (picked:=picked) (price:=price)
    (start:=7828) (left:=22) (right:=22) block7828_22 block7850_22

private theorem block7785_87 : feeCheck 7785 87 = true := 
  check_join (G:=geometry) (hi:=13512) (picked:=picked) (price:=price)
    (start:=7785) (left:=43) (right:=44) block7785_43 block7828_44

private theorem block7872_21 : feeCheck 7872 21 = true := by decide +kernel

private theorem block7893_22 : feeCheck 7893 22 = true := by decide +kernel

private theorem block7872_43 : feeCheck 7872 43 = true := 
  check_join (G:=geometry) (hi:=13512) (picked:=picked) (price:=price)
    (start:=7872) (left:=21) (right:=22) block7872_21 block7893_22

private theorem block7915_22 : feeCheck 7915 22 = true := by decide +kernel

private theorem block7937_22 : feeCheck 7937 22 = true := by decide +kernel

private theorem block7915_44 : feeCheck 7915 44 = true := 
  check_join (G:=geometry) (hi:=13512) (picked:=picked) (price:=price)
    (start:=7915) (left:=22) (right:=22) block7915_22 block7937_22

private theorem block7872_87 : feeCheck 7872 87 = true := 
  check_join (G:=geometry) (hi:=13512) (picked:=picked) (price:=price)
    (start:=7872) (left:=43) (right:=44) block7872_43 block7915_44

private theorem block7785_174 : feeCheck 7785 174 = true := 
  check_join (G:=geometry) (hi:=13512) (picked:=picked) (price:=price)
    (start:=7785) (left:=87) (right:=87) block7785_87 block7872_87

private theorem block7612_347 : feeCheck 7612 347 = true := 
  check_join (G:=geometry) (hi:=13512) (picked:=picked) (price:=price)
    (start:=7612) (left:=173) (right:=174) block7612_173 block7785_174

private theorem block7959_21 : feeCheck 7959 21 = true := by decide +kernel

private theorem block7980_22 : feeCheck 7980 22 = true := by decide +kernel

private theorem block7959_43 : feeCheck 7959 43 = true := 
  check_join (G:=geometry) (hi:=13512) (picked:=picked) (price:=price)
    (start:=7959) (left:=21) (right:=22) block7959_21 block7980_22

private theorem block8002_22 : feeCheck 8002 22 = true := by decide +kernel

private theorem block8024_22 : feeCheck 8024 22 = true := by decide +kernel

private theorem block8002_44 : feeCheck 8002 44 = true := 
  check_join (G:=geometry) (hi:=13512) (picked:=picked) (price:=price)
    (start:=8002) (left:=22) (right:=22) block8002_22 block8024_22

private theorem block7959_87 : feeCheck 7959 87 = true := 
  check_join (G:=geometry) (hi:=13512) (picked:=picked) (price:=price)
    (start:=7959) (left:=43) (right:=44) block7959_43 block8002_44

private theorem block8046_21 : feeCheck 8046 21 = true := by decide +kernel

private theorem block8067_22 : feeCheck 8067 22 = true := by decide +kernel

private theorem block8046_43 : feeCheck 8046 43 = true := 
  check_join (G:=geometry) (hi:=13512) (picked:=picked) (price:=price)
    (start:=8046) (left:=21) (right:=22) block8046_21 block8067_22

private theorem block8089_22 : feeCheck 8089 22 = true := by decide +kernel

private theorem block8111_22 : feeCheck 8111 22 = true := by decide +kernel

private theorem block8089_44 : feeCheck 8089 44 = true := 
  check_join (G:=geometry) (hi:=13512) (picked:=picked) (price:=price)
    (start:=8089) (left:=22) (right:=22) block8089_22 block8111_22

private theorem block8046_87 : feeCheck 8046 87 = true := 
  check_join (G:=geometry) (hi:=13512) (picked:=picked) (price:=price)
    (start:=8046) (left:=43) (right:=44) block8046_43 block8089_44

private theorem block7959_174 : feeCheck 7959 174 = true := 
  check_join (G:=geometry) (hi:=13512) (picked:=picked) (price:=price)
    (start:=7959) (left:=87) (right:=87) block7959_87 block8046_87

private theorem block8133_21 : feeCheck 8133 21 = true := by decide +kernel

private theorem block8154_22 : feeCheck 8154 22 = true := by decide +kernel

private theorem block8133_43 : feeCheck 8133 43 = true := 
  check_join (G:=geometry) (hi:=13512) (picked:=picked) (price:=price)
    (start:=8133) (left:=21) (right:=22) block8133_21 block8154_22

private theorem block8176_22 : feeCheck 8176 22 = true := by decide +kernel

private theorem block8198_22 : feeCheck 8198 22 = true := by decide +kernel

private theorem block8176_44 : feeCheck 8176 44 = true := 
  check_join (G:=geometry) (hi:=13512) (picked:=picked) (price:=price)
    (start:=8176) (left:=22) (right:=22) block8176_22 block8198_22

private theorem block8133_87 : feeCheck 8133 87 = true := 
  check_join (G:=geometry) (hi:=13512) (picked:=picked) (price:=price)
    (start:=8133) (left:=43) (right:=44) block8133_43 block8176_44

private theorem block8220_21 : feeCheck 8220 21 = true := by decide +kernel

private theorem block8241_22 : feeCheck 8241 22 = true := by decide +kernel

private theorem block8220_43 : feeCheck 8220 43 = true := 
  check_join (G:=geometry) (hi:=13512) (picked:=picked) (price:=price)
    (start:=8220) (left:=21) (right:=22) block8220_21 block8241_22

private theorem block8263_22 : feeCheck 8263 22 = true := by decide +kernel

private theorem block8285_22 : feeCheck 8285 22 = true := by decide +kernel

private theorem block8263_44 : feeCheck 8263 44 = true := 
  check_join (G:=geometry) (hi:=13512) (picked:=picked) (price:=price)
    (start:=8263) (left:=22) (right:=22) block8263_22 block8285_22

private theorem block8220_87 : feeCheck 8220 87 = true := 
  check_join (G:=geometry) (hi:=13512) (picked:=picked) (price:=price)
    (start:=8220) (left:=43) (right:=44) block8220_43 block8263_44

private theorem block8133_174 : feeCheck 8133 174 = true := 
  check_join (G:=geometry) (hi:=13512) (picked:=picked) (price:=price)
    (start:=8133) (left:=87) (right:=87) block8133_87 block8220_87

private theorem block7959_348 : feeCheck 7959 348 = true := 
  check_join (G:=geometry) (hi:=13512) (picked:=picked) (price:=price)
    (start:=7959) (left:=174) (right:=174) block7959_174 block8133_174

private theorem block7612_695 : feeCheck 7612 695 = true := 
  check_join (G:=geometry) (hi:=13512) (picked:=picked) (price:=price)
    (start:=7612) (left:=347) (right:=348) block7612_347 block7959_348

private theorem block8307_21 : feeCheck 8307 21 = true := by decide +kernel

private theorem block8328_22 : feeCheck 8328 22 = true := by decide +kernel

private theorem block8307_43 : feeCheck 8307 43 = true := 
  check_join (G:=geometry) (hi:=13512) (picked:=picked) (price:=price)
    (start:=8307) (left:=21) (right:=22) block8307_21 block8328_22

private theorem block8350_22 : feeCheck 8350 22 = true := by decide +kernel

private theorem block8372_22 : feeCheck 8372 22 = true := by decide +kernel

private theorem block8350_44 : feeCheck 8350 44 = true := 
  check_join (G:=geometry) (hi:=13512) (picked:=picked) (price:=price)
    (start:=8350) (left:=22) (right:=22) block8350_22 block8372_22

private theorem block8307_87 : feeCheck 8307 87 = true := 
  check_join (G:=geometry) (hi:=13512) (picked:=picked) (price:=price)
    (start:=8307) (left:=43) (right:=44) block8307_43 block8350_44

private theorem block8394_21 : feeCheck 8394 21 = true := by decide +kernel

private theorem block8415_22 : feeCheck 8415 22 = true := by decide +kernel

private theorem block8394_43 : feeCheck 8394 43 = true := 
  check_join (G:=geometry) (hi:=13512) (picked:=picked) (price:=price)
    (start:=8394) (left:=21) (right:=22) block8394_21 block8415_22

private theorem block8437_22 : feeCheck 8437 22 = true := by decide +kernel

private theorem block8459_22 : feeCheck 8459 22 = true := by decide +kernel

private theorem block8437_44 : feeCheck 8437 44 = true := 
  check_join (G:=geometry) (hi:=13512) (picked:=picked) (price:=price)
    (start:=8437) (left:=22) (right:=22) block8437_22 block8459_22

private theorem block8394_87 : feeCheck 8394 87 = true := 
  check_join (G:=geometry) (hi:=13512) (picked:=picked) (price:=price)
    (start:=8394) (left:=43) (right:=44) block8394_43 block8437_44

private theorem block8307_174 : feeCheck 8307 174 = true := 
  check_join (G:=geometry) (hi:=13512) (picked:=picked) (price:=price)
    (start:=8307) (left:=87) (right:=87) block8307_87 block8394_87

private theorem block8481_21 : feeCheck 8481 21 = true := by decide +kernel

private theorem block8502_22 : feeCheck 8502 22 = true := by decide +kernel

private theorem block8481_43 : feeCheck 8481 43 = true := 
  check_join (G:=geometry) (hi:=13512) (picked:=picked) (price:=price)
    (start:=8481) (left:=21) (right:=22) block8481_21 block8502_22

private theorem block8524_22 : feeCheck 8524 22 = true := by decide +kernel

private theorem block8546_22 : feeCheck 8546 22 = true := by decide +kernel

private theorem block8524_44 : feeCheck 8524 44 = true := 
  check_join (G:=geometry) (hi:=13512) (picked:=picked) (price:=price)
    (start:=8524) (left:=22) (right:=22) block8524_22 block8546_22

private theorem block8481_87 : feeCheck 8481 87 = true := 
  check_join (G:=geometry) (hi:=13512) (picked:=picked) (price:=price)
    (start:=8481) (left:=43) (right:=44) block8481_43 block8524_44

private theorem block8568_21 : feeCheck 8568 21 = true := by decide +kernel

private theorem block8589_22 : feeCheck 8589 22 = true := by decide +kernel

private theorem block8568_43 : feeCheck 8568 43 = true := 
  check_join (G:=geometry) (hi:=13512) (picked:=picked) (price:=price)
    (start:=8568) (left:=21) (right:=22) block8568_21 block8589_22

private theorem block8611_22 : feeCheck 8611 22 = true := by decide +kernel

private theorem block8633_22 : feeCheck 8633 22 = true := by decide +kernel

private theorem block8611_44 : feeCheck 8611 44 = true := 
  check_join (G:=geometry) (hi:=13512) (picked:=picked) (price:=price)
    (start:=8611) (left:=22) (right:=22) block8611_22 block8633_22

private theorem block8568_87 : feeCheck 8568 87 = true := 
  check_join (G:=geometry) (hi:=13512) (picked:=picked) (price:=price)
    (start:=8568) (left:=43) (right:=44) block8568_43 block8611_44

private theorem block8481_174 : feeCheck 8481 174 = true := 
  check_join (G:=geometry) (hi:=13512) (picked:=picked) (price:=price)
    (start:=8481) (left:=87) (right:=87) block8481_87 block8568_87

private theorem block8307_348 : feeCheck 8307 348 = true := 
  check_join (G:=geometry) (hi:=13512) (picked:=picked) (price:=price)
    (start:=8307) (left:=174) (right:=174) block8307_174 block8481_174

private theorem block8655_21 : feeCheck 8655 21 = true := by decide +kernel

private theorem block8676_22 : feeCheck 8676 22 = true := by decide +kernel

private theorem block8655_43 : feeCheck 8655 43 = true := 
  check_join (G:=geometry) (hi:=13512) (picked:=picked) (price:=price)
    (start:=8655) (left:=21) (right:=22) block8655_21 block8676_22

private theorem block8698_22 : feeCheck 8698 22 = true := by decide +kernel

private theorem block8720_22 : feeCheck 8720 22 = true := by decide +kernel

private theorem block8698_44 : feeCheck 8698 44 = true := 
  check_join (G:=geometry) (hi:=13512) (picked:=picked) (price:=price)
    (start:=8698) (left:=22) (right:=22) block8698_22 block8720_22

private theorem block8655_87 : feeCheck 8655 87 = true := 
  check_join (G:=geometry) (hi:=13512) (picked:=picked) (price:=price)
    (start:=8655) (left:=43) (right:=44) block8655_43 block8698_44

private theorem block8742_21 : feeCheck 8742 21 = true := by decide +kernel

private theorem block8763_22 : feeCheck 8763 22 = true := by decide +kernel

private theorem block8742_43 : feeCheck 8742 43 = true := 
  check_join (G:=geometry) (hi:=13512) (picked:=picked) (price:=price)
    (start:=8742) (left:=21) (right:=22) block8742_21 block8763_22

private theorem block8785_22 : feeCheck 8785 22 = true := by decide +kernel

private theorem block8807_22 : feeCheck 8807 22 = true := by decide +kernel

private theorem block8785_44 : feeCheck 8785 44 = true := 
  check_join (G:=geometry) (hi:=13512) (picked:=picked) (price:=price)
    (start:=8785) (left:=22) (right:=22) block8785_22 block8807_22

private theorem block8742_87 : feeCheck 8742 87 = true := 
  check_join (G:=geometry) (hi:=13512) (picked:=picked) (price:=price)
    (start:=8742) (left:=43) (right:=44) block8742_43 block8785_44

private theorem block8655_174 : feeCheck 8655 174 = true := 
  check_join (G:=geometry) (hi:=13512) (picked:=picked) (price:=price)
    (start:=8655) (left:=87) (right:=87) block8655_87 block8742_87

private theorem block8829_21 : feeCheck 8829 21 = true := by decide +kernel

private theorem block8850_22 : feeCheck 8850 22 = true := by decide +kernel

private theorem block8829_43 : feeCheck 8829 43 = true := 
  check_join (G:=geometry) (hi:=13512) (picked:=picked) (price:=price)
    (start:=8829) (left:=21) (right:=22) block8829_21 block8850_22

private theorem block8872_22 : feeCheck 8872 22 = true := by decide +kernel

private theorem block8894_22 : feeCheck 8894 22 = true := by decide +kernel

private theorem block8872_44 : feeCheck 8872 44 = true := 
  check_join (G:=geometry) (hi:=13512) (picked:=picked) (price:=price)
    (start:=8872) (left:=22) (right:=22) block8872_22 block8894_22

private theorem block8829_87 : feeCheck 8829 87 = true := 
  check_join (G:=geometry) (hi:=13512) (picked:=picked) (price:=price)
    (start:=8829) (left:=43) (right:=44) block8829_43 block8872_44

private theorem block8916_21 : feeCheck 8916 21 = true := by decide +kernel

private theorem block8937_22 : feeCheck 8937 22 = true := by decide +kernel

private theorem block8916_43 : feeCheck 8916 43 = true := 
  check_join (G:=geometry) (hi:=13512) (picked:=picked) (price:=price)
    (start:=8916) (left:=21) (right:=22) block8916_21 block8937_22

private theorem block8959_22 : feeCheck 8959 22 = true := by decide +kernel

private theorem block8981_22 : feeCheck 8981 22 = true := by decide +kernel

private theorem block8959_44 : feeCheck 8959 44 = true := 
  check_join (G:=geometry) (hi:=13512) (picked:=picked) (price:=price)
    (start:=8959) (left:=22) (right:=22) block8959_22 block8981_22

private theorem block8916_87 : feeCheck 8916 87 = true := 
  check_join (G:=geometry) (hi:=13512) (picked:=picked) (price:=price)
    (start:=8916) (left:=43) (right:=44) block8916_43 block8959_44

private theorem block8829_174 : feeCheck 8829 174 = true := 
  check_join (G:=geometry) (hi:=13512) (picked:=picked) (price:=price)
    (start:=8829) (left:=87) (right:=87) block8829_87 block8916_87

private theorem block8655_348 : feeCheck 8655 348 = true := 
  check_join (G:=geometry) (hi:=13512) (picked:=picked) (price:=price)
    (start:=8655) (left:=174) (right:=174) block8655_174 block8829_174

private theorem block8307_696 : feeCheck 8307 696 = true := 
  check_join (G:=geometry) (hi:=13512) (picked:=picked) (price:=price)
    (start:=8307) (left:=348) (right:=348) block8307_348 block8655_348

private theorem block7612_1391 : feeCheck 7612 1391 = true := 
  check_join (G:=geometry) (hi:=13512) (picked:=picked) (price:=price)
    (start:=7612) (left:=695) (right:=696) block7612_695 block8307_696

private theorem block9003_21 : feeCheck 9003 21 = true := by decide +kernel

private theorem block9024_22 : feeCheck 9024 22 = true := by decide +kernel

private theorem block9003_43 : feeCheck 9003 43 = true := 
  check_join (G:=geometry) (hi:=13512) (picked:=picked) (price:=price)
    (start:=9003) (left:=21) (right:=22) block9003_21 block9024_22

private theorem block9046_21 : feeCheck 9046 21 = true := by decide +kernel

private theorem block9067_22 : feeCheck 9067 22 = true := by decide +kernel

private theorem block9046_43 : feeCheck 9046 43 = true := 
  check_join (G:=geometry) (hi:=13512) (picked:=picked) (price:=price)
    (start:=9046) (left:=21) (right:=22) block9046_21 block9067_22

private theorem block9003_86 : feeCheck 9003 86 = true := 
  check_join (G:=geometry) (hi:=13512) (picked:=picked) (price:=price)
    (start:=9003) (left:=43) (right:=43) block9003_43 block9046_43

private theorem block9089_21 : feeCheck 9089 21 = true := by decide +kernel

private theorem block9110_22 : feeCheck 9110 22 = true := by decide +kernel

private theorem block9089_43 : feeCheck 9089 43 = true := 
  check_join (G:=geometry) (hi:=13512) (picked:=picked) (price:=price)
    (start:=9089) (left:=21) (right:=22) block9089_21 block9110_22

private theorem block9132_22 : feeCheck 9132 22 = true := by decide +kernel

private theorem block9154_22 : feeCheck 9154 22 = true := by decide +kernel

private theorem block9132_44 : feeCheck 9132 44 = true := 
  check_join (G:=geometry) (hi:=13512) (picked:=picked) (price:=price)
    (start:=9132) (left:=22) (right:=22) block9132_22 block9154_22

private theorem block9089_87 : feeCheck 9089 87 = true := 
  check_join (G:=geometry) (hi:=13512) (picked:=picked) (price:=price)
    (start:=9089) (left:=43) (right:=44) block9089_43 block9132_44

private theorem block9003_173 : feeCheck 9003 173 = true := 
  check_join (G:=geometry) (hi:=13512) (picked:=picked) (price:=price)
    (start:=9003) (left:=86) (right:=87) block9003_86 block9089_87

private theorem block9176_21 : feeCheck 9176 21 = true := by decide +kernel

private theorem block9197_22 : feeCheck 9197 22 = true := by decide +kernel

private theorem block9176_43 : feeCheck 9176 43 = true := 
  check_join (G:=geometry) (hi:=13512) (picked:=picked) (price:=price)
    (start:=9176) (left:=21) (right:=22) block9176_21 block9197_22

private theorem block9219_22 : feeCheck 9219 22 = true := by decide +kernel

private theorem block9241_22 : feeCheck 9241 22 = true := by decide +kernel

private theorem block9219_44 : feeCheck 9219 44 = true := 
  check_join (G:=geometry) (hi:=13512) (picked:=picked) (price:=price)
    (start:=9219) (left:=22) (right:=22) block9219_22 block9241_22

private theorem block9176_87 : feeCheck 9176 87 = true := 
  check_join (G:=geometry) (hi:=13512) (picked:=picked) (price:=price)
    (start:=9176) (left:=43) (right:=44) block9176_43 block9219_44

private theorem block9263_21 : feeCheck 9263 21 = true := by decide +kernel

private theorem block9284_22 : feeCheck 9284 22 = true := by decide +kernel

private theorem block9263_43 : feeCheck 9263 43 = true := 
  check_join (G:=geometry) (hi:=13512) (picked:=picked) (price:=price)
    (start:=9263) (left:=21) (right:=22) block9263_21 block9284_22

private theorem block9306_22 : feeCheck 9306 22 = true := by decide +kernel

private theorem block9328_22 : feeCheck 9328 22 = true := by decide +kernel

private theorem block9306_44 : feeCheck 9306 44 = true := 
  check_join (G:=geometry) (hi:=13512) (picked:=picked) (price:=price)
    (start:=9306) (left:=22) (right:=22) block9306_22 block9328_22

private theorem block9263_87 : feeCheck 9263 87 = true := 
  check_join (G:=geometry) (hi:=13512) (picked:=picked) (price:=price)
    (start:=9263) (left:=43) (right:=44) block9263_43 block9306_44

private theorem block9176_174 : feeCheck 9176 174 = true := 
  check_join (G:=geometry) (hi:=13512) (picked:=picked) (price:=price)
    (start:=9176) (left:=87) (right:=87) block9176_87 block9263_87

private theorem block9003_347 : feeCheck 9003 347 = true := 
  check_join (G:=geometry) (hi:=13512) (picked:=picked) (price:=price)
    (start:=9003) (left:=173) (right:=174) block9003_173 block9176_174

private theorem block9350_21 : feeCheck 9350 21 = true := by decide +kernel

private theorem block9371_22 : feeCheck 9371 22 = true := by decide +kernel

private theorem block9350_43 : feeCheck 9350 43 = true := 
  check_join (G:=geometry) (hi:=13512) (picked:=picked) (price:=price)
    (start:=9350) (left:=21) (right:=22) block9350_21 block9371_22

private theorem block9393_22 : feeCheck 9393 22 = true := by decide +kernel

private theorem block9415_22 : feeCheck 9415 22 = true := by decide +kernel

private theorem block9393_44 : feeCheck 9393 44 = true := 
  check_join (G:=geometry) (hi:=13512) (picked:=picked) (price:=price)
    (start:=9393) (left:=22) (right:=22) block9393_22 block9415_22

private theorem block9350_87 : feeCheck 9350 87 = true := 
  check_join (G:=geometry) (hi:=13512) (picked:=picked) (price:=price)
    (start:=9350) (left:=43) (right:=44) block9350_43 block9393_44

private theorem block9437_21 : feeCheck 9437 21 = true := by decide +kernel

private theorem block9458_22 : feeCheck 9458 22 = true := by decide +kernel

private theorem block9437_43 : feeCheck 9437 43 = true := 
  check_join (G:=geometry) (hi:=13512) (picked:=picked) (price:=price)
    (start:=9437) (left:=21) (right:=22) block9437_21 block9458_22

private theorem block9480_22 : feeCheck 9480 22 = true := by decide +kernel

private theorem block9502_22 : feeCheck 9502 22 = true := by decide +kernel

private theorem block9480_44 : feeCheck 9480 44 = true := 
  check_join (G:=geometry) (hi:=13512) (picked:=picked) (price:=price)
    (start:=9480) (left:=22) (right:=22) block9480_22 block9502_22

private theorem block9437_87 : feeCheck 9437 87 = true := 
  check_join (G:=geometry) (hi:=13512) (picked:=picked) (price:=price)
    (start:=9437) (left:=43) (right:=44) block9437_43 block9480_44

private theorem block9350_174 : feeCheck 9350 174 = true := 
  check_join (G:=geometry) (hi:=13512) (picked:=picked) (price:=price)
    (start:=9350) (left:=87) (right:=87) block9350_87 block9437_87

private theorem block9524_21 : feeCheck 9524 21 = true := by decide +kernel

private theorem block9545_22 : feeCheck 9545 22 = true := by decide +kernel

private theorem block9524_43 : feeCheck 9524 43 = true := 
  check_join (G:=geometry) (hi:=13512) (picked:=picked) (price:=price)
    (start:=9524) (left:=21) (right:=22) block9524_21 block9545_22

private theorem block9567_22 : feeCheck 9567 22 = true := by decide +kernel

private theorem block9589_22 : feeCheck 9589 22 = true := by decide +kernel

private theorem block9567_44 : feeCheck 9567 44 = true := 
  check_join (G:=geometry) (hi:=13512) (picked:=picked) (price:=price)
    (start:=9567) (left:=22) (right:=22) block9567_22 block9589_22

private theorem block9524_87 : feeCheck 9524 87 = true := 
  check_join (G:=geometry) (hi:=13512) (picked:=picked) (price:=price)
    (start:=9524) (left:=43) (right:=44) block9524_43 block9567_44

private theorem block9611_21 : feeCheck 9611 21 = true := by decide +kernel

private theorem block9632_22 : feeCheck 9632 22 = true := by decide +kernel

private theorem block9611_43 : feeCheck 9611 43 = true := 
  check_join (G:=geometry) (hi:=13512) (picked:=picked) (price:=price)
    (start:=9611) (left:=21) (right:=22) block9611_21 block9632_22

private theorem block9654_22 : feeCheck 9654 22 = true := by decide +kernel

private theorem block9676_22 : feeCheck 9676 22 = true := by decide +kernel

private theorem block9654_44 : feeCheck 9654 44 = true := 
  check_join (G:=geometry) (hi:=13512) (picked:=picked) (price:=price)
    (start:=9654) (left:=22) (right:=22) block9654_22 block9676_22

private theorem block9611_87 : feeCheck 9611 87 = true := 
  check_join (G:=geometry) (hi:=13512) (picked:=picked) (price:=price)
    (start:=9611) (left:=43) (right:=44) block9611_43 block9654_44

private theorem block9524_174 : feeCheck 9524 174 = true := 
  check_join (G:=geometry) (hi:=13512) (picked:=picked) (price:=price)
    (start:=9524) (left:=87) (right:=87) block9524_87 block9611_87

private theorem block9350_348 : feeCheck 9350 348 = true := 
  check_join (G:=geometry) (hi:=13512) (picked:=picked) (price:=price)
    (start:=9350) (left:=174) (right:=174) block9350_174 block9524_174

private theorem block9003_695 : feeCheck 9003 695 = true := 
  check_join (G:=geometry) (hi:=13512) (picked:=picked) (price:=price)
    (start:=9003) (left:=347) (right:=348) block9003_347 block9350_348

private theorem block9698_21 : feeCheck 9698 21 = true := by decide +kernel

private theorem block9719_22 : feeCheck 9719 22 = true := by decide +kernel

private theorem block9698_43 : feeCheck 9698 43 = true := 
  check_join (G:=geometry) (hi:=13512) (picked:=picked) (price:=price)
    (start:=9698) (left:=21) (right:=22) block9698_21 block9719_22

private theorem block9741_22 : feeCheck 9741 22 = true := by decide +kernel

private theorem block9763_22 : feeCheck 9763 22 = true := by decide +kernel

private theorem block9741_44 : feeCheck 9741 44 = true := 
  check_join (G:=geometry) (hi:=13512) (picked:=picked) (price:=price)
    (start:=9741) (left:=22) (right:=22) block9741_22 block9763_22

private theorem block9698_87 : feeCheck 9698 87 = true := 
  check_join (G:=geometry) (hi:=13512) (picked:=picked) (price:=price)
    (start:=9698) (left:=43) (right:=44) block9698_43 block9741_44

private theorem block9785_21 : feeCheck 9785 21 = true := by decide +kernel

private theorem block9806_22 : feeCheck 9806 22 = true := by decide +kernel

private theorem block9785_43 : feeCheck 9785 43 = true := 
  check_join (G:=geometry) (hi:=13512) (picked:=picked) (price:=price)
    (start:=9785) (left:=21) (right:=22) block9785_21 block9806_22

private theorem block9828_22 : feeCheck 9828 22 = true := by decide +kernel

private theorem block9850_22 : feeCheck 9850 22 = true := by decide +kernel

private theorem block9828_44 : feeCheck 9828 44 = true := 
  check_join (G:=geometry) (hi:=13512) (picked:=picked) (price:=price)
    (start:=9828) (left:=22) (right:=22) block9828_22 block9850_22

private theorem block9785_87 : feeCheck 9785 87 = true := 
  check_join (G:=geometry) (hi:=13512) (picked:=picked) (price:=price)
    (start:=9785) (left:=43) (right:=44) block9785_43 block9828_44

private theorem block9698_174 : feeCheck 9698 174 = true := 
  check_join (G:=geometry) (hi:=13512) (picked:=picked) (price:=price)
    (start:=9698) (left:=87) (right:=87) block9698_87 block9785_87

private theorem block9872_21 : feeCheck 9872 21 = true := by decide +kernel

private theorem block9893_22 : feeCheck 9893 22 = true := by decide +kernel

private theorem block9872_43 : feeCheck 9872 43 = true := 
  check_join (G:=geometry) (hi:=13512) (picked:=picked) (price:=price)
    (start:=9872) (left:=21) (right:=22) block9872_21 block9893_22

private theorem block9915_22 : feeCheck 9915 22 = true := by decide +kernel

private theorem block9937_22 : feeCheck 9937 22 = true := by decide +kernel

private theorem block9915_44 : feeCheck 9915 44 = true := 
  check_join (G:=geometry) (hi:=13512) (picked:=picked) (price:=price)
    (start:=9915) (left:=22) (right:=22) block9915_22 block9937_22

private theorem block9872_87 : feeCheck 9872 87 = true := 
  check_join (G:=geometry) (hi:=13512) (picked:=picked) (price:=price)
    (start:=9872) (left:=43) (right:=44) block9872_43 block9915_44

private theorem block9959_21 : feeCheck 9959 21 = true := by decide +kernel

private theorem block9980_22 : feeCheck 9980 22 = true := by decide +kernel

private theorem block9959_43 : feeCheck 9959 43 = true := 
  check_join (G:=geometry) (hi:=13512) (picked:=picked) (price:=price)
    (start:=9959) (left:=21) (right:=22) block9959_21 block9980_22

private theorem block10002_22 : feeCheck 10002 22 = true := by decide +kernel

private theorem block10024_22 : feeCheck 10024 22 = true := by decide +kernel

private theorem block10002_44 : feeCheck 10002 44 = true := 
  check_join (G:=geometry) (hi:=13512) (picked:=picked) (price:=price)
    (start:=10002) (left:=22) (right:=22) block10002_22 block10024_22

private theorem block9959_87 : feeCheck 9959 87 = true := 
  check_join (G:=geometry) (hi:=13512) (picked:=picked) (price:=price)
    (start:=9959) (left:=43) (right:=44) block9959_43 block10002_44

private theorem block9872_174 : feeCheck 9872 174 = true := 
  check_join (G:=geometry) (hi:=13512) (picked:=picked) (price:=price)
    (start:=9872) (left:=87) (right:=87) block9872_87 block9959_87

private theorem block9698_348 : feeCheck 9698 348 = true := 
  check_join (G:=geometry) (hi:=13512) (picked:=picked) (price:=price)
    (start:=9698) (left:=174) (right:=174) block9698_174 block9872_174

private theorem block10046_21 : feeCheck 10046 21 = true := by decide +kernel

private theorem block10067_22 : feeCheck 10067 22 = true := by decide +kernel

private theorem block10046_43 : feeCheck 10046 43 = true := 
  check_join (G:=geometry) (hi:=13512) (picked:=picked) (price:=price)
    (start:=10046) (left:=21) (right:=22) block10046_21 block10067_22

private theorem block10089_22 : feeCheck 10089 22 = true := by decide +kernel

private theorem block10111_22 : feeCheck 10111 22 = true := by decide +kernel

private theorem block10089_44 : feeCheck 10089 44 = true := 
  check_join (G:=geometry) (hi:=13512) (picked:=picked) (price:=price)
    (start:=10089) (left:=22) (right:=22) block10089_22 block10111_22

private theorem block10046_87 : feeCheck 10046 87 = true := 
  check_join (G:=geometry) (hi:=13512) (picked:=picked) (price:=price)
    (start:=10046) (left:=43) (right:=44) block10046_43 block10089_44

private theorem block10133_21 : feeCheck 10133 21 = true := by decide +kernel

private theorem block10154_22 : feeCheck 10154 22 = true := by decide +kernel

private theorem block10133_43 : feeCheck 10133 43 = true := 
  check_join (G:=geometry) (hi:=13512) (picked:=picked) (price:=price)
    (start:=10133) (left:=21) (right:=22) block10133_21 block10154_22

private theorem block10176_22 : feeCheck 10176 22 = true := by decide +kernel

private theorem block10198_22 : feeCheck 10198 22 = true := by decide +kernel

private theorem block10176_44 : feeCheck 10176 44 = true := 
  check_join (G:=geometry) (hi:=13512) (picked:=picked) (price:=price)
    (start:=10176) (left:=22) (right:=22) block10176_22 block10198_22

private theorem block10133_87 : feeCheck 10133 87 = true := 
  check_join (G:=geometry) (hi:=13512) (picked:=picked) (price:=price)
    (start:=10133) (left:=43) (right:=44) block10133_43 block10176_44

private theorem block10046_174 : feeCheck 10046 174 = true := 
  check_join (G:=geometry) (hi:=13512) (picked:=picked) (price:=price)
    (start:=10046) (left:=87) (right:=87) block10046_87 block10133_87

private theorem block10220_21 : feeCheck 10220 21 = true := by decide +kernel

private theorem block10241_22 : feeCheck 10241 22 = true := by decide +kernel

private theorem block10220_43 : feeCheck 10220 43 = true := 
  check_join (G:=geometry) (hi:=13512) (picked:=picked) (price:=price)
    (start:=10220) (left:=21) (right:=22) block10220_21 block10241_22

private theorem block10263_22 : feeCheck 10263 22 = true := by decide +kernel

private theorem block10285_22 : feeCheck 10285 22 = true := by decide +kernel

private theorem block10263_44 : feeCheck 10263 44 = true := 
  check_join (G:=geometry) (hi:=13512) (picked:=picked) (price:=price)
    (start:=10263) (left:=22) (right:=22) block10263_22 block10285_22

private theorem block10220_87 : feeCheck 10220 87 = true := 
  check_join (G:=geometry) (hi:=13512) (picked:=picked) (price:=price)
    (start:=10220) (left:=43) (right:=44) block10220_43 block10263_44

private theorem block10307_21 : feeCheck 10307 21 = true := by decide +kernel

private theorem block10328_22 : feeCheck 10328 22 = true := by decide +kernel

private theorem block10307_43 : feeCheck 10307 43 = true := 
  check_join (G:=geometry) (hi:=13512) (picked:=picked) (price:=price)
    (start:=10307) (left:=21) (right:=22) block10307_21 block10328_22

private theorem block10350_22 : feeCheck 10350 22 = true := by decide +kernel

private theorem block10372_22 : feeCheck 10372 22 = true := by decide +kernel

private theorem block10350_44 : feeCheck 10350 44 = true := 
  check_join (G:=geometry) (hi:=13512) (picked:=picked) (price:=price)
    (start:=10350) (left:=22) (right:=22) block10350_22 block10372_22

private theorem block10307_87 : feeCheck 10307 87 = true := 
  check_join (G:=geometry) (hi:=13512) (picked:=picked) (price:=price)
    (start:=10307) (left:=43) (right:=44) block10307_43 block10350_44

private theorem block10220_174 : feeCheck 10220 174 = true := 
  check_join (G:=geometry) (hi:=13512) (picked:=picked) (price:=price)
    (start:=10220) (left:=87) (right:=87) block10220_87 block10307_87

private theorem block10046_348 : feeCheck 10046 348 = true := 
  check_join (G:=geometry) (hi:=13512) (picked:=picked) (price:=price)
    (start:=10046) (left:=174) (right:=174) block10046_174 block10220_174

private theorem block9698_696 : feeCheck 9698 696 = true := 
  check_join (G:=geometry) (hi:=13512) (picked:=picked) (price:=price)
    (start:=9698) (left:=348) (right:=348) block9698_348 block10046_348

private theorem block9003_1391 : feeCheck 9003 1391 = true := 
  check_join (G:=geometry) (hi:=13512) (picked:=picked) (price:=price)
    (start:=9003) (left:=695) (right:=696) block9003_695 block9698_696

private theorem block7612_2782 : feeCheck 7612 2782 = true := 
  check_join (G:=geometry) (hi:=13512) (picked:=picked) (price:=price)
    (start:=7612) (left:=1391) (right:=1391) block7612_1391 block9003_1391

private theorem block10394_21 : feeCheck 10394 21 = true := by decide +kernel

private theorem block10415_22 : feeCheck 10415 22 = true := by decide +kernel

private theorem block10394_43 : feeCheck 10394 43 = true := 
  check_join (G:=geometry) (hi:=13512) (picked:=picked) (price:=price)
    (start:=10394) (left:=21) (right:=22) block10394_21 block10415_22

private theorem block10437_21 : feeCheck 10437 21 = true := by decide +kernel

private theorem block10458_22 : feeCheck 10458 22 = true := by decide +kernel

private theorem block10437_43 : feeCheck 10437 43 = true := 
  check_join (G:=geometry) (hi:=13512) (picked:=picked) (price:=price)
    (start:=10437) (left:=21) (right:=22) block10437_21 block10458_22

private theorem block10394_86 : feeCheck 10394 86 = true := 
  check_join (G:=geometry) (hi:=13512) (picked:=picked) (price:=price)
    (start:=10394) (left:=43) (right:=43) block10394_43 block10437_43

private theorem block10480_21 : feeCheck 10480 21 = true := by decide +kernel

private theorem block10501_22 : feeCheck 10501 22 = true := by decide +kernel

private theorem block10480_43 : feeCheck 10480 43 = true := 
  check_join (G:=geometry) (hi:=13512) (picked:=picked) (price:=price)
    (start:=10480) (left:=21) (right:=22) block10480_21 block10501_22

private theorem block10523_22 : feeCheck 10523 22 = true := by decide +kernel

private theorem block10545_22 : feeCheck 10545 22 = true := by decide +kernel

private theorem block10523_44 : feeCheck 10523 44 = true := 
  check_join (G:=geometry) (hi:=13512) (picked:=picked) (price:=price)
    (start:=10523) (left:=22) (right:=22) block10523_22 block10545_22

private theorem block10480_87 : feeCheck 10480 87 = true := 
  check_join (G:=geometry) (hi:=13512) (picked:=picked) (price:=price)
    (start:=10480) (left:=43) (right:=44) block10480_43 block10523_44

private theorem block10394_173 : feeCheck 10394 173 = true := 
  check_join (G:=geometry) (hi:=13512) (picked:=picked) (price:=price)
    (start:=10394) (left:=86) (right:=87) block10394_86 block10480_87

private theorem block10567_21 : feeCheck 10567 21 = true := by decide +kernel

private theorem block10588_22 : feeCheck 10588 22 = true := by decide +kernel

private theorem block10567_43 : feeCheck 10567 43 = true := 
  check_join (G:=geometry) (hi:=13512) (picked:=picked) (price:=price)
    (start:=10567) (left:=21) (right:=22) block10567_21 block10588_22

private theorem block10610_22 : feeCheck 10610 22 = true := by decide +kernel

private theorem block10632_22 : feeCheck 10632 22 = true := by decide +kernel

private theorem block10610_44 : feeCheck 10610 44 = true := 
  check_join (G:=geometry) (hi:=13512) (picked:=picked) (price:=price)
    (start:=10610) (left:=22) (right:=22) block10610_22 block10632_22

private theorem block10567_87 : feeCheck 10567 87 = true := 
  check_join (G:=geometry) (hi:=13512) (picked:=picked) (price:=price)
    (start:=10567) (left:=43) (right:=44) block10567_43 block10610_44

private theorem block10654_21 : feeCheck 10654 21 = true := by decide +kernel

private theorem block10675_22 : feeCheck 10675 22 = true := by decide +kernel

private theorem block10654_43 : feeCheck 10654 43 = true := 
  check_join (G:=geometry) (hi:=13512) (picked:=picked) (price:=price)
    (start:=10654) (left:=21) (right:=22) block10654_21 block10675_22

private theorem block10697_22 : feeCheck 10697 22 = true := by decide +kernel

private theorem block10719_22 : feeCheck 10719 22 = true := by decide +kernel

private theorem block10697_44 : feeCheck 10697 44 = true := 
  check_join (G:=geometry) (hi:=13512) (picked:=picked) (price:=price)
    (start:=10697) (left:=22) (right:=22) block10697_22 block10719_22

private theorem block10654_87 : feeCheck 10654 87 = true := 
  check_join (G:=geometry) (hi:=13512) (picked:=picked) (price:=price)
    (start:=10654) (left:=43) (right:=44) block10654_43 block10697_44

private theorem block10567_174 : feeCheck 10567 174 = true := 
  check_join (G:=geometry) (hi:=13512) (picked:=picked) (price:=price)
    (start:=10567) (left:=87) (right:=87) block10567_87 block10654_87

private theorem block10394_347 : feeCheck 10394 347 = true := 
  check_join (G:=geometry) (hi:=13512) (picked:=picked) (price:=price)
    (start:=10394) (left:=173) (right:=174) block10394_173 block10567_174

private theorem block10741_21 : feeCheck 10741 21 = true := by decide +kernel

private theorem block10762_22 : feeCheck 10762 22 = true := by decide +kernel

private theorem block10741_43 : feeCheck 10741 43 = true := 
  check_join (G:=geometry) (hi:=13512) (picked:=picked) (price:=price)
    (start:=10741) (left:=21) (right:=22) block10741_21 block10762_22

private theorem block10784_22 : feeCheck 10784 22 = true := by decide +kernel

private theorem block10806_22 : feeCheck 10806 22 = true := by decide +kernel

private theorem block10784_44 : feeCheck 10784 44 = true := 
  check_join (G:=geometry) (hi:=13512) (picked:=picked) (price:=price)
    (start:=10784) (left:=22) (right:=22) block10784_22 block10806_22

private theorem block10741_87 : feeCheck 10741 87 = true := 
  check_join (G:=geometry) (hi:=13512) (picked:=picked) (price:=price)
    (start:=10741) (left:=43) (right:=44) block10741_43 block10784_44

private theorem block10828_21 : feeCheck 10828 21 = true := by decide +kernel

private theorem block10849_22 : feeCheck 10849 22 = true := by decide +kernel

private theorem block10828_43 : feeCheck 10828 43 = true := 
  check_join (G:=geometry) (hi:=13512) (picked:=picked) (price:=price)
    (start:=10828) (left:=21) (right:=22) block10828_21 block10849_22

private theorem block10871_22 : feeCheck 10871 22 = true := by decide +kernel

private theorem block10893_22 : feeCheck 10893 22 = true := by decide +kernel

private theorem block10871_44 : feeCheck 10871 44 = true := 
  check_join (G:=geometry) (hi:=13512) (picked:=picked) (price:=price)
    (start:=10871) (left:=22) (right:=22) block10871_22 block10893_22

private theorem block10828_87 : feeCheck 10828 87 = true := 
  check_join (G:=geometry) (hi:=13512) (picked:=picked) (price:=price)
    (start:=10828) (left:=43) (right:=44) block10828_43 block10871_44

private theorem block10741_174 : feeCheck 10741 174 = true := 
  check_join (G:=geometry) (hi:=13512) (picked:=picked) (price:=price)
    (start:=10741) (left:=87) (right:=87) block10741_87 block10828_87

private theorem block10915_21 : feeCheck 10915 21 = true := by decide +kernel

private theorem block10936_22 : feeCheck 10936 22 = true := by decide +kernel

private theorem block10915_43 : feeCheck 10915 43 = true := 
  check_join (G:=geometry) (hi:=13512) (picked:=picked) (price:=price)
    (start:=10915) (left:=21) (right:=22) block10915_21 block10936_22

private theorem block10958_22 : feeCheck 10958 22 = true := by decide +kernel

private theorem block10980_22 : feeCheck 10980 22 = true := by decide +kernel

private theorem block10958_44 : feeCheck 10958 44 = true := 
  check_join (G:=geometry) (hi:=13512) (picked:=picked) (price:=price)
    (start:=10958) (left:=22) (right:=22) block10958_22 block10980_22

private theorem block10915_87 : feeCheck 10915 87 = true := 
  check_join (G:=geometry) (hi:=13512) (picked:=picked) (price:=price)
    (start:=10915) (left:=43) (right:=44) block10915_43 block10958_44

private theorem block11002_21 : feeCheck 11002 21 = true := by decide +kernel

private theorem block11023_22 : feeCheck 11023 22 = true := by decide +kernel

private theorem block11002_43 : feeCheck 11002 43 = true := 
  check_join (G:=geometry) (hi:=13512) (picked:=picked) (price:=price)
    (start:=11002) (left:=21) (right:=22) block11002_21 block11023_22

private theorem block11045_22 : feeCheck 11045 22 = true := by decide +kernel

private theorem block11067_22 : feeCheck 11067 22 = true := by decide +kernel

private theorem block11045_44 : feeCheck 11045 44 = true := 
  check_join (G:=geometry) (hi:=13512) (picked:=picked) (price:=price)
    (start:=11045) (left:=22) (right:=22) block11045_22 block11067_22

private theorem block11002_87 : feeCheck 11002 87 = true := 
  check_join (G:=geometry) (hi:=13512) (picked:=picked) (price:=price)
    (start:=11002) (left:=43) (right:=44) block11002_43 block11045_44

private theorem block10915_174 : feeCheck 10915 174 = true := 
  check_join (G:=geometry) (hi:=13512) (picked:=picked) (price:=price)
    (start:=10915) (left:=87) (right:=87) block10915_87 block11002_87

private theorem block10741_348 : feeCheck 10741 348 = true := 
  check_join (G:=geometry) (hi:=13512) (picked:=picked) (price:=price)
    (start:=10741) (left:=174) (right:=174) block10741_174 block10915_174

private theorem block10394_695 : feeCheck 10394 695 = true := 
  check_join (G:=geometry) (hi:=13512) (picked:=picked) (price:=price)
    (start:=10394) (left:=347) (right:=348) block10394_347 block10741_348

private theorem block11089_21 : feeCheck 11089 21 = true := by decide +kernel

private theorem block11110_22 : feeCheck 11110 22 = true := by decide +kernel

private theorem block11089_43 : feeCheck 11089 43 = true := 
  check_join (G:=geometry) (hi:=13512) (picked:=picked) (price:=price)
    (start:=11089) (left:=21) (right:=22) block11089_21 block11110_22

private theorem block11132_22 : feeCheck 11132 22 = true := by decide +kernel

private theorem block11154_22 : feeCheck 11154 22 = true := by decide +kernel

private theorem block11132_44 : feeCheck 11132 44 = true := 
  check_join (G:=geometry) (hi:=13512) (picked:=picked) (price:=price)
    (start:=11132) (left:=22) (right:=22) block11132_22 block11154_22

private theorem block11089_87 : feeCheck 11089 87 = true := 
  check_join (G:=geometry) (hi:=13512) (picked:=picked) (price:=price)
    (start:=11089) (left:=43) (right:=44) block11089_43 block11132_44

private theorem block11176_21 : feeCheck 11176 21 = true := by decide +kernel

private theorem block11197_22 : feeCheck 11197 22 = true := by decide +kernel

private theorem block11176_43 : feeCheck 11176 43 = true := 
  check_join (G:=geometry) (hi:=13512) (picked:=picked) (price:=price)
    (start:=11176) (left:=21) (right:=22) block11176_21 block11197_22

private theorem block11219_22 : feeCheck 11219 22 = true := by decide +kernel

private theorem block11241_22 : feeCheck 11241 22 = true := by decide +kernel

private theorem block11219_44 : feeCheck 11219 44 = true := 
  check_join (G:=geometry) (hi:=13512) (picked:=picked) (price:=price)
    (start:=11219) (left:=22) (right:=22) block11219_22 block11241_22

private theorem block11176_87 : feeCheck 11176 87 = true := 
  check_join (G:=geometry) (hi:=13512) (picked:=picked) (price:=price)
    (start:=11176) (left:=43) (right:=44) block11176_43 block11219_44

private theorem block11089_174 : feeCheck 11089 174 = true := 
  check_join (G:=geometry) (hi:=13512) (picked:=picked) (price:=price)
    (start:=11089) (left:=87) (right:=87) block11089_87 block11176_87

private theorem block11263_21 : feeCheck 11263 21 = true := by decide +kernel

private theorem block11284_22 : feeCheck 11284 22 = true := by decide +kernel

private theorem block11263_43 : feeCheck 11263 43 = true := 
  check_join (G:=geometry) (hi:=13512) (picked:=picked) (price:=price)
    (start:=11263) (left:=21) (right:=22) block11263_21 block11284_22

private theorem block11306_22 : feeCheck 11306 22 = true := by decide +kernel

private theorem block11328_22 : feeCheck 11328 22 = true := by decide +kernel

private theorem block11306_44 : feeCheck 11306 44 = true := 
  check_join (G:=geometry) (hi:=13512) (picked:=picked) (price:=price)
    (start:=11306) (left:=22) (right:=22) block11306_22 block11328_22

private theorem block11263_87 : feeCheck 11263 87 = true := 
  check_join (G:=geometry) (hi:=13512) (picked:=picked) (price:=price)
    (start:=11263) (left:=43) (right:=44) block11263_43 block11306_44

private theorem block11350_21 : feeCheck 11350 21 = true := by decide +kernel

private theorem block11371_22 : feeCheck 11371 22 = true := by decide +kernel

private theorem block11350_43 : feeCheck 11350 43 = true := 
  check_join (G:=geometry) (hi:=13512) (picked:=picked) (price:=price)
    (start:=11350) (left:=21) (right:=22) block11350_21 block11371_22

private theorem block11393_22 : feeCheck 11393 22 = true := by decide +kernel

private theorem block11415_22 : feeCheck 11415 22 = true := by decide +kernel

private theorem block11393_44 : feeCheck 11393 44 = true := 
  check_join (G:=geometry) (hi:=13512) (picked:=picked) (price:=price)
    (start:=11393) (left:=22) (right:=22) block11393_22 block11415_22

private theorem block11350_87 : feeCheck 11350 87 = true := 
  check_join (G:=geometry) (hi:=13512) (picked:=picked) (price:=price)
    (start:=11350) (left:=43) (right:=44) block11350_43 block11393_44

private theorem block11263_174 : feeCheck 11263 174 = true := 
  check_join (G:=geometry) (hi:=13512) (picked:=picked) (price:=price)
    (start:=11263) (left:=87) (right:=87) block11263_87 block11350_87

private theorem block11089_348 : feeCheck 11089 348 = true := 
  check_join (G:=geometry) (hi:=13512) (picked:=picked) (price:=price)
    (start:=11089) (left:=174) (right:=174) block11089_174 block11263_174

private theorem block11437_21 : feeCheck 11437 21 = true := by decide +kernel

private theorem block11458_22 : feeCheck 11458 22 = true := by decide +kernel

private theorem block11437_43 : feeCheck 11437 43 = true := 
  check_join (G:=geometry) (hi:=13512) (picked:=picked) (price:=price)
    (start:=11437) (left:=21) (right:=22) block11437_21 block11458_22

private theorem block11480_22 : feeCheck 11480 22 = true := by decide +kernel

private theorem block11502_22 : feeCheck 11502 22 = true := by decide +kernel

private theorem block11480_44 : feeCheck 11480 44 = true := 
  check_join (G:=geometry) (hi:=13512) (picked:=picked) (price:=price)
    (start:=11480) (left:=22) (right:=22) block11480_22 block11502_22

private theorem block11437_87 : feeCheck 11437 87 = true := 
  check_join (G:=geometry) (hi:=13512) (picked:=picked) (price:=price)
    (start:=11437) (left:=43) (right:=44) block11437_43 block11480_44

private theorem block11524_21 : feeCheck 11524 21 = true := by decide +kernel

private theorem block11545_22 : feeCheck 11545 22 = true := by decide +kernel

private theorem block11524_43 : feeCheck 11524 43 = true := 
  check_join (G:=geometry) (hi:=13512) (picked:=picked) (price:=price)
    (start:=11524) (left:=21) (right:=22) block11524_21 block11545_22

private theorem block11567_22 : feeCheck 11567 22 = true := by decide +kernel

private theorem block11589_22 : feeCheck 11589 22 = true := by decide +kernel

private theorem block11567_44 : feeCheck 11567 44 = true := 
  check_join (G:=geometry) (hi:=13512) (picked:=picked) (price:=price)
    (start:=11567) (left:=22) (right:=22) block11567_22 block11589_22

private theorem block11524_87 : feeCheck 11524 87 = true := 
  check_join (G:=geometry) (hi:=13512) (picked:=picked) (price:=price)
    (start:=11524) (left:=43) (right:=44) block11524_43 block11567_44

private theorem block11437_174 : feeCheck 11437 174 = true := 
  check_join (G:=geometry) (hi:=13512) (picked:=picked) (price:=price)
    (start:=11437) (left:=87) (right:=87) block11437_87 block11524_87

private theorem block11611_21 : feeCheck 11611 21 = true := by decide +kernel

private theorem block11632_22 : feeCheck 11632 22 = true := by decide +kernel

private theorem block11611_43 : feeCheck 11611 43 = true := 
  check_join (G:=geometry) (hi:=13512) (picked:=picked) (price:=price)
    (start:=11611) (left:=21) (right:=22) block11611_21 block11632_22

private theorem block11654_22 : feeCheck 11654 22 = true := by decide +kernel

private theorem block11676_22 : feeCheck 11676 22 = true := by decide +kernel

private theorem block11654_44 : feeCheck 11654 44 = true := 
  check_join (G:=geometry) (hi:=13512) (picked:=picked) (price:=price)
    (start:=11654) (left:=22) (right:=22) block11654_22 block11676_22

private theorem block11611_87 : feeCheck 11611 87 = true := 
  check_join (G:=geometry) (hi:=13512) (picked:=picked) (price:=price)
    (start:=11611) (left:=43) (right:=44) block11611_43 block11654_44

private theorem block11698_21 : feeCheck 11698 21 = true := by decide +kernel

private theorem block11719_22 : feeCheck 11719 22 = true := by decide +kernel

private theorem block11698_43 : feeCheck 11698 43 = true := 
  check_join (G:=geometry) (hi:=13512) (picked:=picked) (price:=price)
    (start:=11698) (left:=21) (right:=22) block11698_21 block11719_22

private theorem block11741_22 : feeCheck 11741 22 = true := by decide +kernel

private theorem block11763_22 : feeCheck 11763 22 = true := by decide +kernel

private theorem block11741_44 : feeCheck 11741 44 = true := 
  check_join (G:=geometry) (hi:=13512) (picked:=picked) (price:=price)
    (start:=11741) (left:=22) (right:=22) block11741_22 block11763_22

private theorem block11698_87 : feeCheck 11698 87 = true := 
  check_join (G:=geometry) (hi:=13512) (picked:=picked) (price:=price)
    (start:=11698) (left:=43) (right:=44) block11698_43 block11741_44

private theorem block11611_174 : feeCheck 11611 174 = true := 
  check_join (G:=geometry) (hi:=13512) (picked:=picked) (price:=price)
    (start:=11611) (left:=87) (right:=87) block11611_87 block11698_87

private theorem block11437_348 : feeCheck 11437 348 = true := 
  check_join (G:=geometry) (hi:=13512) (picked:=picked) (price:=price)
    (start:=11437) (left:=174) (right:=174) block11437_174 block11611_174

private theorem block11089_696 : feeCheck 11089 696 = true := 
  check_join (G:=geometry) (hi:=13512) (picked:=picked) (price:=price)
    (start:=11089) (left:=348) (right:=348) block11089_348 block11437_348

private theorem block10394_1391 : feeCheck 10394 1391 = true := 
  check_join (G:=geometry) (hi:=13512) (picked:=picked) (price:=price)
    (start:=10394) (left:=695) (right:=696) block10394_695 block11089_696

private theorem block11785_21 : feeCheck 11785 21 = true := by decide +kernel

private theorem block11806_22 : feeCheck 11806 22 = true := by decide +kernel

private theorem block11785_43 : feeCheck 11785 43 = true := 
  check_join (G:=geometry) (hi:=13512) (picked:=picked) (price:=price)
    (start:=11785) (left:=21) (right:=22) block11785_21 block11806_22

private theorem block11828_21 : feeCheck 11828 21 = true := by decide +kernel

private theorem block11849_22 : feeCheck 11849 22 = true := by decide +kernel

private theorem block11828_43 : feeCheck 11828 43 = true := 
  check_join (G:=geometry) (hi:=13512) (picked:=picked) (price:=price)
    (start:=11828) (left:=21) (right:=22) block11828_21 block11849_22

private theorem block11785_86 : feeCheck 11785 86 = true := 
  check_join (G:=geometry) (hi:=13512) (picked:=picked) (price:=price)
    (start:=11785) (left:=43) (right:=43) block11785_43 block11828_43

private theorem block11871_21 : feeCheck 11871 21 = true := by decide +kernel

private theorem block11892_22 : feeCheck 11892 22 = true := by decide +kernel

private theorem block11871_43 : feeCheck 11871 43 = true := 
  check_join (G:=geometry) (hi:=13512) (picked:=picked) (price:=price)
    (start:=11871) (left:=21) (right:=22) block11871_21 block11892_22

private theorem block11914_22 : feeCheck 11914 22 = true := by decide +kernel

private theorem block11936_22 : feeCheck 11936 22 = true := by decide +kernel

private theorem block11914_44 : feeCheck 11914 44 = true := 
  check_join (G:=geometry) (hi:=13512) (picked:=picked) (price:=price)
    (start:=11914) (left:=22) (right:=22) block11914_22 block11936_22

private theorem block11871_87 : feeCheck 11871 87 = true := 
  check_join (G:=geometry) (hi:=13512) (picked:=picked) (price:=price)
    (start:=11871) (left:=43) (right:=44) block11871_43 block11914_44

private theorem block11785_173 : feeCheck 11785 173 = true := 
  check_join (G:=geometry) (hi:=13512) (picked:=picked) (price:=price)
    (start:=11785) (left:=86) (right:=87) block11785_86 block11871_87

private theorem block11958_21 : feeCheck 11958 21 = true := by decide +kernel

private theorem block11979_22 : feeCheck 11979 22 = true := by decide +kernel

private theorem block11958_43 : feeCheck 11958 43 = true := 
  check_join (G:=geometry) (hi:=13512) (picked:=picked) (price:=price)
    (start:=11958) (left:=21) (right:=22) block11958_21 block11979_22

private theorem block12001_22 : feeCheck 12001 22 = true := by decide +kernel

private theorem block12023_22 : feeCheck 12023 22 = true := by decide +kernel

private theorem block12001_44 : feeCheck 12001 44 = true := 
  check_join (G:=geometry) (hi:=13512) (picked:=picked) (price:=price)
    (start:=12001) (left:=22) (right:=22) block12001_22 block12023_22

private theorem block11958_87 : feeCheck 11958 87 = true := 
  check_join (G:=geometry) (hi:=13512) (picked:=picked) (price:=price)
    (start:=11958) (left:=43) (right:=44) block11958_43 block12001_44

private theorem block12045_21 : feeCheck 12045 21 = true := by decide +kernel

private theorem block12066_22 : feeCheck 12066 22 = true := by decide +kernel

private theorem block12045_43 : feeCheck 12045 43 = true := 
  check_join (G:=geometry) (hi:=13512) (picked:=picked) (price:=price)
    (start:=12045) (left:=21) (right:=22) block12045_21 block12066_22

private theorem block12088_22 : feeCheck 12088 22 = true := by decide +kernel

private theorem block12110_22 : feeCheck 12110 22 = true := by decide +kernel

private theorem block12088_44 : feeCheck 12088 44 = true := 
  check_join (G:=geometry) (hi:=13512) (picked:=picked) (price:=price)
    (start:=12088) (left:=22) (right:=22) block12088_22 block12110_22

private theorem block12045_87 : feeCheck 12045 87 = true := 
  check_join (G:=geometry) (hi:=13512) (picked:=picked) (price:=price)
    (start:=12045) (left:=43) (right:=44) block12045_43 block12088_44

private theorem block11958_174 : feeCheck 11958 174 = true := 
  check_join (G:=geometry) (hi:=13512) (picked:=picked) (price:=price)
    (start:=11958) (left:=87) (right:=87) block11958_87 block12045_87

private theorem block11785_347 : feeCheck 11785 347 = true := 
  check_join (G:=geometry) (hi:=13512) (picked:=picked) (price:=price)
    (start:=11785) (left:=173) (right:=174) block11785_173 block11958_174

private theorem block12132_21 : feeCheck 12132 21 = true := by decide +kernel

private theorem block12153_22 : feeCheck 12153 22 = true := by decide +kernel

private theorem block12132_43 : feeCheck 12132 43 = true := 
  check_join (G:=geometry) (hi:=13512) (picked:=picked) (price:=price)
    (start:=12132) (left:=21) (right:=22) block12132_21 block12153_22

private theorem block12175_22 : feeCheck 12175 22 = true := by decide +kernel

private theorem block12197_22 : feeCheck 12197 22 = true := by decide +kernel

private theorem block12175_44 : feeCheck 12175 44 = true := 
  check_join (G:=geometry) (hi:=13512) (picked:=picked) (price:=price)
    (start:=12175) (left:=22) (right:=22) block12175_22 block12197_22

private theorem block12132_87 : feeCheck 12132 87 = true := 
  check_join (G:=geometry) (hi:=13512) (picked:=picked) (price:=price)
    (start:=12132) (left:=43) (right:=44) block12132_43 block12175_44

private theorem block12219_21 : feeCheck 12219 21 = true := by decide +kernel

private theorem block12240_22 : feeCheck 12240 22 = true := by decide +kernel

private theorem block12219_43 : feeCheck 12219 43 = true := 
  check_join (G:=geometry) (hi:=13512) (picked:=picked) (price:=price)
    (start:=12219) (left:=21) (right:=22) block12219_21 block12240_22

private theorem block12262_22 : feeCheck 12262 22 = true := by decide +kernel

private theorem block12284_22 : feeCheck 12284 22 = true := by decide +kernel

private theorem block12262_44 : feeCheck 12262 44 = true := 
  check_join (G:=geometry) (hi:=13512) (picked:=picked) (price:=price)
    (start:=12262) (left:=22) (right:=22) block12262_22 block12284_22

private theorem block12219_87 : feeCheck 12219 87 = true := 
  check_join (G:=geometry) (hi:=13512) (picked:=picked) (price:=price)
    (start:=12219) (left:=43) (right:=44) block12219_43 block12262_44

private theorem block12132_174 : feeCheck 12132 174 = true := 
  check_join (G:=geometry) (hi:=13512) (picked:=picked) (price:=price)
    (start:=12132) (left:=87) (right:=87) block12132_87 block12219_87

private theorem block12306_21 : feeCheck 12306 21 = true := by decide +kernel

private theorem block12327_22 : feeCheck 12327 22 = true := by decide +kernel

private theorem block12306_43 : feeCheck 12306 43 = true := 
  check_join (G:=geometry) (hi:=13512) (picked:=picked) (price:=price)
    (start:=12306) (left:=21) (right:=22) block12306_21 block12327_22

private theorem block12349_22 : feeCheck 12349 22 = true := by decide +kernel

private theorem block12371_22 : feeCheck 12371 22 = true := by decide +kernel

private theorem block12349_44 : feeCheck 12349 44 = true := 
  check_join (G:=geometry) (hi:=13512) (picked:=picked) (price:=price)
    (start:=12349) (left:=22) (right:=22) block12349_22 block12371_22

private theorem block12306_87 : feeCheck 12306 87 = true := 
  check_join (G:=geometry) (hi:=13512) (picked:=picked) (price:=price)
    (start:=12306) (left:=43) (right:=44) block12306_43 block12349_44

private theorem block12393_21 : feeCheck 12393 21 = true := by decide +kernel

private theorem block12414_22 : feeCheck 12414 22 = true := by decide +kernel

private theorem block12393_43 : feeCheck 12393 43 = true := 
  check_join (G:=geometry) (hi:=13512) (picked:=picked) (price:=price)
    (start:=12393) (left:=21) (right:=22) block12393_21 block12414_22

private theorem block12436_22 : feeCheck 12436 22 = true := by decide +kernel

private theorem block12458_22 : feeCheck 12458 22 = true := by decide +kernel

private theorem block12436_44 : feeCheck 12436 44 = true := 
  check_join (G:=geometry) (hi:=13512) (picked:=picked) (price:=price)
    (start:=12436) (left:=22) (right:=22) block12436_22 block12458_22

private theorem block12393_87 : feeCheck 12393 87 = true := 
  check_join (G:=geometry) (hi:=13512) (picked:=picked) (price:=price)
    (start:=12393) (left:=43) (right:=44) block12393_43 block12436_44

private theorem block12306_174 : feeCheck 12306 174 = true := 
  check_join (G:=geometry) (hi:=13512) (picked:=picked) (price:=price)
    (start:=12306) (left:=87) (right:=87) block12306_87 block12393_87

private theorem block12132_348 : feeCheck 12132 348 = true := 
  check_join (G:=geometry) (hi:=13512) (picked:=picked) (price:=price)
    (start:=12132) (left:=174) (right:=174) block12132_174 block12306_174

private theorem block11785_695 : feeCheck 11785 695 = true := 
  check_join (G:=geometry) (hi:=13512) (picked:=picked) (price:=price)
    (start:=11785) (left:=347) (right:=348) block11785_347 block12132_348

private theorem block12480_21 : feeCheck 12480 21 = true := by decide +kernel

private theorem block12501_22 : feeCheck 12501 22 = true := by decide +kernel

private theorem block12480_43 : feeCheck 12480 43 = true := 
  check_join (G:=geometry) (hi:=13512) (picked:=picked) (price:=price)
    (start:=12480) (left:=21) (right:=22) block12480_21 block12501_22

private theorem block12523_22 : feeCheck 12523 22 = true := by decide +kernel

private theorem block12545_22 : feeCheck 12545 22 = true := by decide +kernel

private theorem block12523_44 : feeCheck 12523 44 = true := 
  check_join (G:=geometry) (hi:=13512) (picked:=picked) (price:=price)
    (start:=12523) (left:=22) (right:=22) block12523_22 block12545_22

private theorem block12480_87 : feeCheck 12480 87 = true := 
  check_join (G:=geometry) (hi:=13512) (picked:=picked) (price:=price)
    (start:=12480) (left:=43) (right:=44) block12480_43 block12523_44

private theorem block12567_21 : feeCheck 12567 21 = true := by decide +kernel

private theorem block12588_22 : feeCheck 12588 22 = true := by decide +kernel

private theorem block12567_43 : feeCheck 12567 43 = true := 
  check_join (G:=geometry) (hi:=13512) (picked:=picked) (price:=price)
    (start:=12567) (left:=21) (right:=22) block12567_21 block12588_22

private theorem block12610_22 : feeCheck 12610 22 = true := by decide +kernel

private theorem block12632_22 : feeCheck 12632 22 = true := by decide +kernel

private theorem block12610_44 : feeCheck 12610 44 = true := 
  check_join (G:=geometry) (hi:=13512) (picked:=picked) (price:=price)
    (start:=12610) (left:=22) (right:=22) block12610_22 block12632_22

private theorem block12567_87 : feeCheck 12567 87 = true := 
  check_join (G:=geometry) (hi:=13512) (picked:=picked) (price:=price)
    (start:=12567) (left:=43) (right:=44) block12567_43 block12610_44

private theorem block12480_174 : feeCheck 12480 174 = true := 
  check_join (G:=geometry) (hi:=13512) (picked:=picked) (price:=price)
    (start:=12480) (left:=87) (right:=87) block12480_87 block12567_87

private theorem block12654_21 : feeCheck 12654 21 = true := by decide +kernel

private theorem block12675_22 : feeCheck 12675 22 = true := by decide +kernel

private theorem block12654_43 : feeCheck 12654 43 = true := 
  check_join (G:=geometry) (hi:=13512) (picked:=picked) (price:=price)
    (start:=12654) (left:=21) (right:=22) block12654_21 block12675_22

private theorem block12697_22 : feeCheck 12697 22 = true := by decide +kernel

private theorem block12719_22 : feeCheck 12719 22 = true := by decide +kernel

private theorem block12697_44 : feeCheck 12697 44 = true := 
  check_join (G:=geometry) (hi:=13512) (picked:=picked) (price:=price)
    (start:=12697) (left:=22) (right:=22) block12697_22 block12719_22

private theorem block12654_87 : feeCheck 12654 87 = true := 
  check_join (G:=geometry) (hi:=13512) (picked:=picked) (price:=price)
    (start:=12654) (left:=43) (right:=44) block12654_43 block12697_44

private theorem block12741_21 : feeCheck 12741 21 = true := by decide +kernel

private theorem block12762_22 : feeCheck 12762 22 = true := by decide +kernel

private theorem block12741_43 : feeCheck 12741 43 = true := 
  check_join (G:=geometry) (hi:=13512) (picked:=picked) (price:=price)
    (start:=12741) (left:=21) (right:=22) block12741_21 block12762_22

private theorem block12784_22 : feeCheck 12784 22 = true := by decide +kernel

private theorem block12806_22 : feeCheck 12806 22 = true := by decide +kernel

private theorem block12784_44 : feeCheck 12784 44 = true := 
  check_join (G:=geometry) (hi:=13512) (picked:=picked) (price:=price)
    (start:=12784) (left:=22) (right:=22) block12784_22 block12806_22

private theorem block12741_87 : feeCheck 12741 87 = true := 
  check_join (G:=geometry) (hi:=13512) (picked:=picked) (price:=price)
    (start:=12741) (left:=43) (right:=44) block12741_43 block12784_44

private theorem block12654_174 : feeCheck 12654 174 = true := 
  check_join (G:=geometry) (hi:=13512) (picked:=picked) (price:=price)
    (start:=12654) (left:=87) (right:=87) block12654_87 block12741_87

private theorem block12480_348 : feeCheck 12480 348 = true := 
  check_join (G:=geometry) (hi:=13512) (picked:=picked) (price:=price)
    (start:=12480) (left:=174) (right:=174) block12480_174 block12654_174

private theorem block12828_21 : feeCheck 12828 21 = true := by decide +kernel

private theorem block12849_22 : feeCheck 12849 22 = true := by decide +kernel

private theorem block12828_43 : feeCheck 12828 43 = true := 
  check_join (G:=geometry) (hi:=13512) (picked:=picked) (price:=price)
    (start:=12828) (left:=21) (right:=22) block12828_21 block12849_22

private theorem block12871_22 : feeCheck 12871 22 = true := by decide +kernel

private theorem block12893_22 : feeCheck 12893 22 = true := by decide +kernel

private theorem block12871_44 : feeCheck 12871 44 = true := 
  check_join (G:=geometry) (hi:=13512) (picked:=picked) (price:=price)
    (start:=12871) (left:=22) (right:=22) block12871_22 block12893_22

private theorem block12828_87 : feeCheck 12828 87 = true := 
  check_join (G:=geometry) (hi:=13512) (picked:=picked) (price:=price)
    (start:=12828) (left:=43) (right:=44) block12828_43 block12871_44

private theorem block12915_21 : feeCheck 12915 21 = true := by decide +kernel

private theorem block12936_22 : feeCheck 12936 22 = true := by decide +kernel

private theorem block12915_43 : feeCheck 12915 43 = true := 
  check_join (G:=geometry) (hi:=13512) (picked:=picked) (price:=price)
    (start:=12915) (left:=21) (right:=22) block12915_21 block12936_22

private theorem block12958_22 : feeCheck 12958 22 = true := by decide +kernel

private theorem block12980_22 : feeCheck 12980 22 = true := by decide +kernel

private theorem block12958_44 : feeCheck 12958 44 = true := 
  check_join (G:=geometry) (hi:=13512) (picked:=picked) (price:=price)
    (start:=12958) (left:=22) (right:=22) block12958_22 block12980_22

private theorem block12915_87 : feeCheck 12915 87 = true := 
  check_join (G:=geometry) (hi:=13512) (picked:=picked) (price:=price)
    (start:=12915) (left:=43) (right:=44) block12915_43 block12958_44

private theorem block12828_174 : feeCheck 12828 174 = true := 
  check_join (G:=geometry) (hi:=13512) (picked:=picked) (price:=price)
    (start:=12828) (left:=87) (right:=87) block12828_87 block12915_87

private theorem block13002_21 : feeCheck 13002 21 = true := by decide +kernel

private theorem block13023_22 : feeCheck 13023 22 = true := by decide +kernel

private theorem block13002_43 : feeCheck 13002 43 = true := 
  check_join (G:=geometry) (hi:=13512) (picked:=picked) (price:=price)
    (start:=13002) (left:=21) (right:=22) block13002_21 block13023_22

private theorem block13045_22 : feeCheck 13045 22 = true := by decide +kernel

private theorem block13067_22 : feeCheck 13067 22 = true := by decide +kernel

private theorem block13045_44 : feeCheck 13045 44 = true := 
  check_join (G:=geometry) (hi:=13512) (picked:=picked) (price:=price)
    (start:=13045) (left:=22) (right:=22) block13045_22 block13067_22

private theorem block13002_87 : feeCheck 13002 87 = true := 
  check_join (G:=geometry) (hi:=13512) (picked:=picked) (price:=price)
    (start:=13002) (left:=43) (right:=44) block13002_43 block13045_44

private theorem block13089_21 : feeCheck 13089 21 = true := by decide +kernel

private theorem block13110_22 : feeCheck 13110 22 = true := by decide +kernel

private theorem block13089_43 : feeCheck 13089 43 = true := 
  check_join (G:=geometry) (hi:=13512) (picked:=picked) (price:=price)
    (start:=13089) (left:=21) (right:=22) block13089_21 block13110_22

private theorem block13132_22 : feeCheck 13132 22 = true := by decide +kernel

private theorem block13154_22 : feeCheck 13154 22 = true := by decide +kernel

private theorem block13132_44 : feeCheck 13132 44 = true := 
  check_join (G:=geometry) (hi:=13512) (picked:=picked) (price:=price)
    (start:=13132) (left:=22) (right:=22) block13132_22 block13154_22

private theorem block13089_87 : feeCheck 13089 87 = true := 
  check_join (G:=geometry) (hi:=13512) (picked:=picked) (price:=price)
    (start:=13089) (left:=43) (right:=44) block13089_43 block13132_44

private theorem block13002_174 : feeCheck 13002 174 = true := 
  check_join (G:=geometry) (hi:=13512) (picked:=picked) (price:=price)
    (start:=13002) (left:=87) (right:=87) block13002_87 block13089_87

private theorem block12828_348 : feeCheck 12828 348 = true := 
  check_join (G:=geometry) (hi:=13512) (picked:=picked) (price:=price)
    (start:=12828) (left:=174) (right:=174) block12828_174 block13002_174

private theorem block12480_696 : feeCheck 12480 696 = true := 
  check_join (G:=geometry) (hi:=13512) (picked:=picked) (price:=price)
    (start:=12480) (left:=348) (right:=348) block12480_348 block12828_348

private theorem block11785_1391 : feeCheck 11785 1391 = true := 
  check_join (G:=geometry) (hi:=13512) (picked:=picked) (price:=price)
    (start:=11785) (left:=695) (right:=696) block11785_695 block12480_696

private theorem block10394_2782 : feeCheck 10394 2782 = true := 
  check_join (G:=geometry) (hi:=13512) (picked:=picked) (price:=price)
    (start:=10394) (left:=1391) (right:=1391) block10394_1391 block11785_1391

private theorem block7612_5564 : feeCheck 7612 5564 = true := 
  check_join (G:=geometry) (hi:=13512) (picked:=picked) (price:=price)
    (start:=7612) (left:=2782) (right:=2782) block7612_2782 block10394_2782

private theorem block2048_11128 : feeCheck 2048 11128 = true := 
  check_join (G:=geometry) (hi:=13512) (picked:=picked) (price:=price)
    (start:=2048) (left:=5564) (right:=5564) block2048_5564 block7612_5564

theorem checked : feeCheck 2048 11128 = true := block2048_11128

end OppermannP2.HalfJoint.FourthRefined
