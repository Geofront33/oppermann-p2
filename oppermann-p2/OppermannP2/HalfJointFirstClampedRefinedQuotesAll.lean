import OppermannP2.HalfJointFirstClampedRefinedQuotes

namespace OppermannP2.HalfJoint.FirstClamped.RefinedQuotes

set_option Elab.async false
set_option maxRecDepth 50000
set_option maxHeartbeats 0

private theorem segment2048_20 : check 2048 20 = true := by decide +kernel

private theorem segment2068_21 : check 2068 21 = true := by decide +kernel

private theorem segment2048_41 : check 2048 41 = true := 
  check_join (start := 2048) (left := 20) (right := 21)
    segment2048_20 segment2068_21

private theorem segment2089_21 : check 2089 21 = true := by decide +kernel

private theorem segment2110_21 : check 2110 21 = true := by decide +kernel

private theorem segment2089_42 : check 2089 42 = true := 
  check_join (start := 2089) (left := 21) (right := 21)
    segment2089_21 segment2110_21

private theorem segment2048_83 : check 2048 83 = true := 
  check_join (start := 2048) (left := 41) (right := 42)
    segment2048_41 segment2089_42

private theorem segment2131_21 : check 2131 21 = true := by decide +kernel

private theorem segment2152_21 : check 2152 21 = true := by decide +kernel

private theorem segment2131_42 : check 2131 42 = true := 
  check_join (start := 2131) (left := 21) (right := 21)
    segment2131_21 segment2152_21

private theorem segment2173_21 : check 2173 21 = true := by decide +kernel

private theorem segment2194_21 : check 2194 21 = true := by decide +kernel

private theorem segment2173_42 : check 2173 42 = true := 
  check_join (start := 2173) (left := 21) (right := 21)
    segment2173_21 segment2194_21

private theorem segment2131_84 : check 2131 84 = true := 
  check_join (start := 2131) (left := 42) (right := 42)
    segment2131_42 segment2173_42

private theorem segment2048_167 : check 2048 167 = true := 
  check_join (start := 2048) (left := 83) (right := 84)
    segment2048_83 segment2131_84

private theorem segment2215_21 : check 2215 21 = true := by decide +kernel

private theorem segment2236_21 : check 2236 21 = true := by decide +kernel

private theorem segment2215_42 : check 2215 42 = true := 
  check_join (start := 2215) (left := 21) (right := 21)
    segment2215_21 segment2236_21

private theorem segment2257_21 : check 2257 21 = true := by decide +kernel

private theorem segment2278_21 : check 2278 21 = true := by decide +kernel

private theorem segment2257_42 : check 2257 42 = true := 
  check_join (start := 2257) (left := 21) (right := 21)
    segment2257_21 segment2278_21

private theorem segment2215_84 : check 2215 84 = true := 
  check_join (start := 2215) (left := 42) (right := 42)
    segment2215_42 segment2257_42

private theorem segment2299_21 : check 2299 21 = true := by decide +kernel

private theorem segment2320_21 : check 2320 21 = true := by decide +kernel

private theorem segment2299_42 : check 2299 42 = true := 
  check_join (start := 2299) (left := 21) (right := 21)
    segment2299_21 segment2320_21

private theorem segment2341_21 : check 2341 21 = true := by decide +kernel

private theorem segment2362_21 : check 2362 21 = true := by decide +kernel

private theorem segment2341_42 : check 2341 42 = true := 
  check_join (start := 2341) (left := 21) (right := 21)
    segment2341_21 segment2362_21

private theorem segment2299_84 : check 2299 84 = true := 
  check_join (start := 2299) (left := 42) (right := 42)
    segment2299_42 segment2341_42

private theorem segment2215_168 : check 2215 168 = true := 
  check_join (start := 2215) (left := 84) (right := 84)
    segment2215_84 segment2299_84

private theorem segment2048_335 : check 2048 335 = true := 
  check_join (start := 2048) (left := 167) (right := 168)
    segment2048_167 segment2215_168

private theorem segment2383_21 : check 2383 21 = true := by decide +kernel

private theorem segment2404_21 : check 2404 21 = true := by decide +kernel

private theorem segment2383_42 : check 2383 42 = true := 
  check_join (start := 2383) (left := 21) (right := 21)
    segment2383_21 segment2404_21

private theorem segment2425_21 : check 2425 21 = true := by decide +kernel

private theorem segment2446_21 : check 2446 21 = true := by decide +kernel

private theorem segment2425_42 : check 2425 42 = true := 
  check_join (start := 2425) (left := 21) (right := 21)
    segment2425_21 segment2446_21

private theorem segment2383_84 : check 2383 84 = true := 
  check_join (start := 2383) (left := 42) (right := 42)
    segment2383_42 segment2425_42

private theorem segment2467_21 : check 2467 21 = true := by decide +kernel

private theorem segment2488_21 : check 2488 21 = true := by decide +kernel

private theorem segment2467_42 : check 2467 42 = true := 
  check_join (start := 2467) (left := 21) (right := 21)
    segment2467_21 segment2488_21

private theorem segment2509_21 : check 2509 21 = true := by decide +kernel

private theorem segment2530_21 : check 2530 21 = true := by decide +kernel

private theorem segment2509_42 : check 2509 42 = true := 
  check_join (start := 2509) (left := 21) (right := 21)
    segment2509_21 segment2530_21

private theorem segment2467_84 : check 2467 84 = true := 
  check_join (start := 2467) (left := 42) (right := 42)
    segment2467_42 segment2509_42

private theorem segment2383_168 : check 2383 168 = true := 
  check_join (start := 2383) (left := 84) (right := 84)
    segment2383_84 segment2467_84

private theorem segment2551_21 : check 2551 21 = true := by decide +kernel

private theorem segment2572_21 : check 2572 21 = true := by decide +kernel

private theorem segment2551_42 : check 2551 42 = true := 
  check_join (start := 2551) (left := 21) (right := 21)
    segment2551_21 segment2572_21

private theorem segment2593_21 : check 2593 21 = true := by decide +kernel

private theorem segment2614_21 : check 2614 21 = true := by decide +kernel

private theorem segment2593_42 : check 2593 42 = true := 
  check_join (start := 2593) (left := 21) (right := 21)
    segment2593_21 segment2614_21

private theorem segment2551_84 : check 2551 84 = true := 
  check_join (start := 2551) (left := 42) (right := 42)
    segment2551_42 segment2593_42

private theorem segment2635_21 : check 2635 21 = true := by decide +kernel

private theorem segment2656_21 : check 2656 21 = true := by decide +kernel

private theorem segment2635_42 : check 2635 42 = true := 
  check_join (start := 2635) (left := 21) (right := 21)
    segment2635_21 segment2656_21

private theorem segment2677_21 : check 2677 21 = true := by decide +kernel

private theorem segment2698_21 : check 2698 21 = true := by decide +kernel

private theorem segment2677_42 : check 2677 42 = true := 
  check_join (start := 2677) (left := 21) (right := 21)
    segment2677_21 segment2698_21

private theorem segment2635_84 : check 2635 84 = true := 
  check_join (start := 2635) (left := 42) (right := 42)
    segment2635_42 segment2677_42

private theorem segment2551_168 : check 2551 168 = true := 
  check_join (start := 2551) (left := 84) (right := 84)
    segment2551_84 segment2635_84

private theorem segment2383_336 : check 2383 336 = true := 
  check_join (start := 2383) (left := 168) (right := 168)
    segment2383_168 segment2551_168

private theorem segment2048_671 : check 2048 671 = true := 
  check_join (start := 2048) (left := 335) (right := 336)
    segment2048_335 segment2383_336

private theorem segment2719_21 : check 2719 21 = true := by decide +kernel

private theorem segment2740_21 : check 2740 21 = true := by decide +kernel

private theorem segment2719_42 : check 2719 42 = true := 
  check_join (start := 2719) (left := 21) (right := 21)
    segment2719_21 segment2740_21

private theorem segment2761_21 : check 2761 21 = true := by decide +kernel

private theorem segment2782_21 : check 2782 21 = true := by decide +kernel

private theorem segment2761_42 : check 2761 42 = true := 
  check_join (start := 2761) (left := 21) (right := 21)
    segment2761_21 segment2782_21

private theorem segment2719_84 : check 2719 84 = true := 
  check_join (start := 2719) (left := 42) (right := 42)
    segment2719_42 segment2761_42

private theorem segment2803_21 : check 2803 21 = true := by decide +kernel

private theorem segment2824_21 : check 2824 21 = true := by decide +kernel

private theorem segment2803_42 : check 2803 42 = true := 
  check_join (start := 2803) (left := 21) (right := 21)
    segment2803_21 segment2824_21

private theorem segment2845_21 : check 2845 21 = true := by decide +kernel

private theorem segment2866_21 : check 2866 21 = true := by decide +kernel

private theorem segment2845_42 : check 2845 42 = true := 
  check_join (start := 2845) (left := 21) (right := 21)
    segment2845_21 segment2866_21

private theorem segment2803_84 : check 2803 84 = true := 
  check_join (start := 2803) (left := 42) (right := 42)
    segment2803_42 segment2845_42

private theorem segment2719_168 : check 2719 168 = true := 
  check_join (start := 2719) (left := 84) (right := 84)
    segment2719_84 segment2803_84

private theorem segment2887_21 : check 2887 21 = true := by decide +kernel

private theorem segment2908_21 : check 2908 21 = true := by decide +kernel

private theorem segment2887_42 : check 2887 42 = true := 
  check_join (start := 2887) (left := 21) (right := 21)
    segment2887_21 segment2908_21

private theorem segment2929_21 : check 2929 21 = true := by decide +kernel

private theorem segment2950_21 : check 2950 21 = true := by decide +kernel

private theorem segment2929_42 : check 2929 42 = true := 
  check_join (start := 2929) (left := 21) (right := 21)
    segment2929_21 segment2950_21

private theorem segment2887_84 : check 2887 84 = true := 
  check_join (start := 2887) (left := 42) (right := 42)
    segment2887_42 segment2929_42

private theorem segment2971_21 : check 2971 21 = true := by decide +kernel

private theorem segment2992_21 : check 2992 21 = true := by decide +kernel

private theorem segment2971_42 : check 2971 42 = true := 
  check_join (start := 2971) (left := 21) (right := 21)
    segment2971_21 segment2992_21

private theorem segment3013_21 : check 3013 21 = true := by decide +kernel

private theorem segment3034_21 : check 3034 21 = true := by decide +kernel

private theorem segment3013_42 : check 3013 42 = true := 
  check_join (start := 3013) (left := 21) (right := 21)
    segment3013_21 segment3034_21

private theorem segment2971_84 : check 2971 84 = true := 
  check_join (start := 2971) (left := 42) (right := 42)
    segment2971_42 segment3013_42

private theorem segment2887_168 : check 2887 168 = true := 
  check_join (start := 2887) (left := 84) (right := 84)
    segment2887_84 segment2971_84

private theorem segment2719_336 : check 2719 336 = true := 
  check_join (start := 2719) (left := 168) (right := 168)
    segment2719_168 segment2887_168

private theorem segment3055_21 : check 3055 21 = true := by decide +kernel

private theorem segment3076_21 : check 3076 21 = true := by decide +kernel

private theorem segment3055_42 : check 3055 42 = true := 
  check_join (start := 3055) (left := 21) (right := 21)
    segment3055_21 segment3076_21

private theorem segment3097_21 : check 3097 21 = true := by decide +kernel

private theorem segment3118_21 : check 3118 21 = true := by decide +kernel

private theorem segment3097_42 : check 3097 42 = true := 
  check_join (start := 3097) (left := 21) (right := 21)
    segment3097_21 segment3118_21

private theorem segment3055_84 : check 3055 84 = true := 
  check_join (start := 3055) (left := 42) (right := 42)
    segment3055_42 segment3097_42

private theorem segment3139_21 : check 3139 21 = true := by decide +kernel

private theorem segment3160_21 : check 3160 21 = true := by decide +kernel

private theorem segment3139_42 : check 3139 42 = true := 
  check_join (start := 3139) (left := 21) (right := 21)
    segment3139_21 segment3160_21

private theorem segment3181_21 : check 3181 21 = true := by decide +kernel

private theorem segment3202_21 : check 3202 21 = true := by decide +kernel

private theorem segment3181_42 : check 3181 42 = true := 
  check_join (start := 3181) (left := 21) (right := 21)
    segment3181_21 segment3202_21

private theorem segment3139_84 : check 3139 84 = true := 
  check_join (start := 3139) (left := 42) (right := 42)
    segment3139_42 segment3181_42

private theorem segment3055_168 : check 3055 168 = true := 
  check_join (start := 3055) (left := 84) (right := 84)
    segment3055_84 segment3139_84

private theorem segment3223_21 : check 3223 21 = true := by decide +kernel

private theorem segment3244_21 : check 3244 21 = true := by decide +kernel

private theorem segment3223_42 : check 3223 42 = true := 
  check_join (start := 3223) (left := 21) (right := 21)
    segment3223_21 segment3244_21

private theorem segment3265_21 : check 3265 21 = true := by decide +kernel

private theorem segment3286_21 : check 3286 21 = true := by decide +kernel

private theorem segment3265_42 : check 3265 42 = true := 
  check_join (start := 3265) (left := 21) (right := 21)
    segment3265_21 segment3286_21

private theorem segment3223_84 : check 3223 84 = true := 
  check_join (start := 3223) (left := 42) (right := 42)
    segment3223_42 segment3265_42

private theorem segment3307_21 : check 3307 21 = true := by decide +kernel

private theorem segment3328_21 : check 3328 21 = true := by decide +kernel

private theorem segment3307_42 : check 3307 42 = true := 
  check_join (start := 3307) (left := 21) (right := 21)
    segment3307_21 segment3328_21

private theorem segment3349_21 : check 3349 21 = true := by decide +kernel

private theorem segment3370_21 : check 3370 21 = true := by decide +kernel

private theorem segment3349_42 : check 3349 42 = true := 
  check_join (start := 3349) (left := 21) (right := 21)
    segment3349_21 segment3370_21

private theorem segment3307_84 : check 3307 84 = true := 
  check_join (start := 3307) (left := 42) (right := 42)
    segment3307_42 segment3349_42

private theorem segment3223_168 : check 3223 168 = true := 
  check_join (start := 3223) (left := 84) (right := 84)
    segment3223_84 segment3307_84

private theorem segment3055_336 : check 3055 336 = true := 
  check_join (start := 3055) (left := 168) (right := 168)
    segment3055_168 segment3223_168

private theorem segment2719_672 : check 2719 672 = true := 
  check_join (start := 2719) (left := 336) (right := 336)
    segment2719_336 segment3055_336

private theorem segment2048_1343 : check 2048 1343 = true := 
  check_join (start := 2048) (left := 671) (right := 672)
    segment2048_671 segment2719_672

private theorem segment3391_20 : check 3391 20 = true := by decide +kernel

private theorem segment3411_21 : check 3411 21 = true := by decide +kernel

private theorem segment3391_41 : check 3391 41 = true := 
  check_join (start := 3391) (left := 20) (right := 21)
    segment3391_20 segment3411_21

private theorem segment3432_21 : check 3432 21 = true := by decide +kernel

private theorem segment3453_21 : check 3453 21 = true := by decide +kernel

private theorem segment3432_42 : check 3432 42 = true := 
  check_join (start := 3432) (left := 21) (right := 21)
    segment3432_21 segment3453_21

private theorem segment3391_83 : check 3391 83 = true := 
  check_join (start := 3391) (left := 41) (right := 42)
    segment3391_41 segment3432_42

private theorem segment3474_21 : check 3474 21 = true := by decide +kernel

private theorem segment3495_21 : check 3495 21 = true := by decide +kernel

private theorem segment3474_42 : check 3474 42 = true := 
  check_join (start := 3474) (left := 21) (right := 21)
    segment3474_21 segment3495_21

private theorem segment3516_21 : check 3516 21 = true := by decide +kernel

private theorem segment3537_21 : check 3537 21 = true := by decide +kernel

private theorem segment3516_42 : check 3516 42 = true := 
  check_join (start := 3516) (left := 21) (right := 21)
    segment3516_21 segment3537_21

private theorem segment3474_84 : check 3474 84 = true := 
  check_join (start := 3474) (left := 42) (right := 42)
    segment3474_42 segment3516_42

private theorem segment3391_167 : check 3391 167 = true := 
  check_join (start := 3391) (left := 83) (right := 84)
    segment3391_83 segment3474_84

private theorem segment3558_21 : check 3558 21 = true := by decide +kernel

private theorem segment3579_21 : check 3579 21 = true := by decide +kernel

private theorem segment3558_42 : check 3558 42 = true := 
  check_join (start := 3558) (left := 21) (right := 21)
    segment3558_21 segment3579_21

private theorem segment3600_21 : check 3600 21 = true := by decide +kernel

private theorem segment3621_21 : check 3621 21 = true := by decide +kernel

private theorem segment3600_42 : check 3600 42 = true := 
  check_join (start := 3600) (left := 21) (right := 21)
    segment3600_21 segment3621_21

private theorem segment3558_84 : check 3558 84 = true := 
  check_join (start := 3558) (left := 42) (right := 42)
    segment3558_42 segment3600_42

private theorem segment3642_21 : check 3642 21 = true := by decide +kernel

private theorem segment3663_21 : check 3663 21 = true := by decide +kernel

private theorem segment3642_42 : check 3642 42 = true := 
  check_join (start := 3642) (left := 21) (right := 21)
    segment3642_21 segment3663_21

private theorem segment3684_21 : check 3684 21 = true := by decide +kernel

private theorem segment3705_21 : check 3705 21 = true := by decide +kernel

private theorem segment3684_42 : check 3684 42 = true := 
  check_join (start := 3684) (left := 21) (right := 21)
    segment3684_21 segment3705_21

private theorem segment3642_84 : check 3642 84 = true := 
  check_join (start := 3642) (left := 42) (right := 42)
    segment3642_42 segment3684_42

private theorem segment3558_168 : check 3558 168 = true := 
  check_join (start := 3558) (left := 84) (right := 84)
    segment3558_84 segment3642_84

private theorem segment3391_335 : check 3391 335 = true := 
  check_join (start := 3391) (left := 167) (right := 168)
    segment3391_167 segment3558_168

private theorem segment3726_21 : check 3726 21 = true := by decide +kernel

private theorem segment3747_21 : check 3747 21 = true := by decide +kernel

private theorem segment3726_42 : check 3726 42 = true := 
  check_join (start := 3726) (left := 21) (right := 21)
    segment3726_21 segment3747_21

private theorem segment3768_21 : check 3768 21 = true := by decide +kernel

private theorem segment3789_21 : check 3789 21 = true := by decide +kernel

private theorem segment3768_42 : check 3768 42 = true := 
  check_join (start := 3768) (left := 21) (right := 21)
    segment3768_21 segment3789_21

private theorem segment3726_84 : check 3726 84 = true := 
  check_join (start := 3726) (left := 42) (right := 42)
    segment3726_42 segment3768_42

private theorem segment3810_21 : check 3810 21 = true := by decide +kernel

private theorem segment3831_21 : check 3831 21 = true := by decide +kernel

private theorem segment3810_42 : check 3810 42 = true := 
  check_join (start := 3810) (left := 21) (right := 21)
    segment3810_21 segment3831_21

private theorem segment3852_21 : check 3852 21 = true := by decide +kernel

private theorem segment3873_21 : check 3873 21 = true := by decide +kernel

private theorem segment3852_42 : check 3852 42 = true := 
  check_join (start := 3852) (left := 21) (right := 21)
    segment3852_21 segment3873_21

private theorem segment3810_84 : check 3810 84 = true := 
  check_join (start := 3810) (left := 42) (right := 42)
    segment3810_42 segment3852_42

private theorem segment3726_168 : check 3726 168 = true := 
  check_join (start := 3726) (left := 84) (right := 84)
    segment3726_84 segment3810_84

private theorem segment3894_21 : check 3894 21 = true := by decide +kernel

private theorem segment3915_21 : check 3915 21 = true := by decide +kernel

private theorem segment3894_42 : check 3894 42 = true := 
  check_join (start := 3894) (left := 21) (right := 21)
    segment3894_21 segment3915_21

private theorem segment3936_21 : check 3936 21 = true := by decide +kernel

private theorem segment3957_21 : check 3957 21 = true := by decide +kernel

private theorem segment3936_42 : check 3936 42 = true := 
  check_join (start := 3936) (left := 21) (right := 21)
    segment3936_21 segment3957_21

private theorem segment3894_84 : check 3894 84 = true := 
  check_join (start := 3894) (left := 42) (right := 42)
    segment3894_42 segment3936_42

private theorem segment3978_21 : check 3978 21 = true := by decide +kernel

private theorem segment3999_21 : check 3999 21 = true := by decide +kernel

private theorem segment3978_42 : check 3978 42 = true := 
  check_join (start := 3978) (left := 21) (right := 21)
    segment3978_21 segment3999_21

private theorem segment4020_21 : check 4020 21 = true := by decide +kernel

private theorem segment4041_21 : check 4041 21 = true := by decide +kernel

private theorem segment4020_42 : check 4020 42 = true := 
  check_join (start := 4020) (left := 21) (right := 21)
    segment4020_21 segment4041_21

private theorem segment3978_84 : check 3978 84 = true := 
  check_join (start := 3978) (left := 42) (right := 42)
    segment3978_42 segment4020_42

private theorem segment3894_168 : check 3894 168 = true := 
  check_join (start := 3894) (left := 84) (right := 84)
    segment3894_84 segment3978_84

private theorem segment3726_336 : check 3726 336 = true := 
  check_join (start := 3726) (left := 168) (right := 168)
    segment3726_168 segment3894_168

private theorem segment3391_671 : check 3391 671 = true := 
  check_join (start := 3391) (left := 335) (right := 336)
    segment3391_335 segment3726_336

private theorem segment4062_21 : check 4062 21 = true := by decide +kernel

private theorem segment4083_21 : check 4083 21 = true := by decide +kernel

private theorem segment4062_42 : check 4062 42 = true := 
  check_join (start := 4062) (left := 21) (right := 21)
    segment4062_21 segment4083_21

private theorem segment4104_21 : check 4104 21 = true := by decide +kernel

private theorem segment4125_21 : check 4125 21 = true := by decide +kernel

private theorem segment4104_42 : check 4104 42 = true := 
  check_join (start := 4104) (left := 21) (right := 21)
    segment4104_21 segment4125_21

private theorem segment4062_84 : check 4062 84 = true := 
  check_join (start := 4062) (left := 42) (right := 42)
    segment4062_42 segment4104_42

private theorem segment4146_21 : check 4146 21 = true := by decide +kernel

private theorem segment4167_21 : check 4167 21 = true := by decide +kernel

private theorem segment4146_42 : check 4146 42 = true := 
  check_join (start := 4146) (left := 21) (right := 21)
    segment4146_21 segment4167_21

private theorem segment4188_21 : check 4188 21 = true := by decide +kernel

private theorem segment4209_21 : check 4209 21 = true := by decide +kernel

private theorem segment4188_42 : check 4188 42 = true := 
  check_join (start := 4188) (left := 21) (right := 21)
    segment4188_21 segment4209_21

private theorem segment4146_84 : check 4146 84 = true := 
  check_join (start := 4146) (left := 42) (right := 42)
    segment4146_42 segment4188_42

private theorem segment4062_168 : check 4062 168 = true := 
  check_join (start := 4062) (left := 84) (right := 84)
    segment4062_84 segment4146_84

private theorem segment4230_21 : check 4230 21 = true := by decide +kernel

private theorem segment4251_21 : check 4251 21 = true := by decide +kernel

private theorem segment4230_42 : check 4230 42 = true := 
  check_join (start := 4230) (left := 21) (right := 21)
    segment4230_21 segment4251_21

private theorem segment4272_21 : check 4272 21 = true := by decide +kernel

private theorem segment4293_21 : check 4293 21 = true := by decide +kernel

private theorem segment4272_42 : check 4272 42 = true := 
  check_join (start := 4272) (left := 21) (right := 21)
    segment4272_21 segment4293_21

private theorem segment4230_84 : check 4230 84 = true := 
  check_join (start := 4230) (left := 42) (right := 42)
    segment4230_42 segment4272_42

private theorem segment4314_21 : check 4314 21 = true := by decide +kernel

private theorem segment4335_21 : check 4335 21 = true := by decide +kernel

private theorem segment4314_42 : check 4314 42 = true := 
  check_join (start := 4314) (left := 21) (right := 21)
    segment4314_21 segment4335_21

private theorem segment4356_21 : check 4356 21 = true := by decide +kernel

private theorem segment4377_21 : check 4377 21 = true := by decide +kernel

private theorem segment4356_42 : check 4356 42 = true := 
  check_join (start := 4356) (left := 21) (right := 21)
    segment4356_21 segment4377_21

private theorem segment4314_84 : check 4314 84 = true := 
  check_join (start := 4314) (left := 42) (right := 42)
    segment4314_42 segment4356_42

private theorem segment4230_168 : check 4230 168 = true := 
  check_join (start := 4230) (left := 84) (right := 84)
    segment4230_84 segment4314_84

private theorem segment4062_336 : check 4062 336 = true := 
  check_join (start := 4062) (left := 168) (right := 168)
    segment4062_168 segment4230_168

private theorem segment4398_21 : check 4398 21 = true := by decide +kernel

private theorem segment4419_21 : check 4419 21 = true := by decide +kernel

private theorem segment4398_42 : check 4398 42 = true := 
  check_join (start := 4398) (left := 21) (right := 21)
    segment4398_21 segment4419_21

private theorem segment4440_21 : check 4440 21 = true := by decide +kernel

private theorem segment4461_21 : check 4461 21 = true := by decide +kernel

private theorem segment4440_42 : check 4440 42 = true := 
  check_join (start := 4440) (left := 21) (right := 21)
    segment4440_21 segment4461_21

private theorem segment4398_84 : check 4398 84 = true := 
  check_join (start := 4398) (left := 42) (right := 42)
    segment4398_42 segment4440_42

private theorem segment4482_21 : check 4482 21 = true := by decide +kernel

private theorem segment4503_21 : check 4503 21 = true := by decide +kernel

private theorem segment4482_42 : check 4482 42 = true := 
  check_join (start := 4482) (left := 21) (right := 21)
    segment4482_21 segment4503_21

private theorem segment4524_21 : check 4524 21 = true := by decide +kernel

private theorem segment4545_21 : check 4545 21 = true := by decide +kernel

private theorem segment4524_42 : check 4524 42 = true := 
  check_join (start := 4524) (left := 21) (right := 21)
    segment4524_21 segment4545_21

private theorem segment4482_84 : check 4482 84 = true := 
  check_join (start := 4482) (left := 42) (right := 42)
    segment4482_42 segment4524_42

private theorem segment4398_168 : check 4398 168 = true := 
  check_join (start := 4398) (left := 84) (right := 84)
    segment4398_84 segment4482_84

private theorem segment4566_21 : check 4566 21 = true := by decide +kernel

private theorem segment4587_21 : check 4587 21 = true := by decide +kernel

private theorem segment4566_42 : check 4566 42 = true := 
  check_join (start := 4566) (left := 21) (right := 21)
    segment4566_21 segment4587_21

private theorem segment4608_21 : check 4608 21 = true := by decide +kernel

private theorem segment4629_21 : check 4629 21 = true := by decide +kernel

private theorem segment4608_42 : check 4608 42 = true := 
  check_join (start := 4608) (left := 21) (right := 21)
    segment4608_21 segment4629_21

private theorem segment4566_84 : check 4566 84 = true := 
  check_join (start := 4566) (left := 42) (right := 42)
    segment4566_42 segment4608_42

private theorem segment4650_21 : check 4650 21 = true := by decide +kernel

private theorem segment4671_21 : check 4671 21 = true := by decide +kernel

private theorem segment4650_42 : check 4650 42 = true := 
  check_join (start := 4650) (left := 21) (right := 21)
    segment4650_21 segment4671_21

private theorem segment4692_21 : check 4692 21 = true := by decide +kernel

private theorem segment4713_21 : check 4713 21 = true := by decide +kernel

private theorem segment4692_42 : check 4692 42 = true := 
  check_join (start := 4692) (left := 21) (right := 21)
    segment4692_21 segment4713_21

private theorem segment4650_84 : check 4650 84 = true := 
  check_join (start := 4650) (left := 42) (right := 42)
    segment4650_42 segment4692_42

private theorem segment4566_168 : check 4566 168 = true := 
  check_join (start := 4566) (left := 84) (right := 84)
    segment4566_84 segment4650_84

private theorem segment4398_336 : check 4398 336 = true := 
  check_join (start := 4398) (left := 168) (right := 168)
    segment4398_168 segment4566_168

private theorem segment4062_672 : check 4062 672 = true := 
  check_join (start := 4062) (left := 336) (right := 336)
    segment4062_336 segment4398_336

private theorem segment3391_1343 : check 3391 1343 = true := 
  check_join (start := 3391) (left := 671) (right := 672)
    segment3391_671 segment4062_672

private theorem segment2048_2686 : check 2048 2686 = true := 
  check_join (start := 2048) (left := 1343) (right := 1343)
    segment2048_1343 segment3391_1343

private theorem segment4734_20 : check 4734 20 = true := by decide +kernel

private theorem segment4754_21 : check 4754 21 = true := by decide +kernel

private theorem segment4734_41 : check 4734 41 = true := 
  check_join (start := 4734) (left := 20) (right := 21)
    segment4734_20 segment4754_21

private theorem segment4775_21 : check 4775 21 = true := by decide +kernel

private theorem segment4796_21 : check 4796 21 = true := by decide +kernel

private theorem segment4775_42 : check 4775 42 = true := 
  check_join (start := 4775) (left := 21) (right := 21)
    segment4775_21 segment4796_21

private theorem segment4734_83 : check 4734 83 = true := 
  check_join (start := 4734) (left := 41) (right := 42)
    segment4734_41 segment4775_42

private theorem segment4817_21 : check 4817 21 = true := by decide +kernel

private theorem segment4838_21 : check 4838 21 = true := by decide +kernel

private theorem segment4817_42 : check 4817 42 = true := 
  check_join (start := 4817) (left := 21) (right := 21)
    segment4817_21 segment4838_21

private theorem segment4859_21 : check 4859 21 = true := by decide +kernel

private theorem segment4880_21 : check 4880 21 = true := by decide +kernel

private theorem segment4859_42 : check 4859 42 = true := 
  check_join (start := 4859) (left := 21) (right := 21)
    segment4859_21 segment4880_21

private theorem segment4817_84 : check 4817 84 = true := 
  check_join (start := 4817) (left := 42) (right := 42)
    segment4817_42 segment4859_42

private theorem segment4734_167 : check 4734 167 = true := 
  check_join (start := 4734) (left := 83) (right := 84)
    segment4734_83 segment4817_84

private theorem segment4901_21 : check 4901 21 = true := by decide +kernel

private theorem segment4922_21 : check 4922 21 = true := by decide +kernel

private theorem segment4901_42 : check 4901 42 = true := 
  check_join (start := 4901) (left := 21) (right := 21)
    segment4901_21 segment4922_21

private theorem segment4943_21 : check 4943 21 = true := by decide +kernel

private theorem segment4964_21 : check 4964 21 = true := by decide +kernel

private theorem segment4943_42 : check 4943 42 = true := 
  check_join (start := 4943) (left := 21) (right := 21)
    segment4943_21 segment4964_21

private theorem segment4901_84 : check 4901 84 = true := 
  check_join (start := 4901) (left := 42) (right := 42)
    segment4901_42 segment4943_42

private theorem segment4985_21 : check 4985 21 = true := by decide +kernel

private theorem segment5006_21 : check 5006 21 = true := by decide +kernel

private theorem segment4985_42 : check 4985 42 = true := 
  check_join (start := 4985) (left := 21) (right := 21)
    segment4985_21 segment5006_21

private theorem segment5027_21 : check 5027 21 = true := by decide +kernel

private theorem segment5048_21 : check 5048 21 = true := by decide +kernel

private theorem segment5027_42 : check 5027 42 = true := 
  check_join (start := 5027) (left := 21) (right := 21)
    segment5027_21 segment5048_21

private theorem segment4985_84 : check 4985 84 = true := 
  check_join (start := 4985) (left := 42) (right := 42)
    segment4985_42 segment5027_42

private theorem segment4901_168 : check 4901 168 = true := 
  check_join (start := 4901) (left := 84) (right := 84)
    segment4901_84 segment4985_84

private theorem segment4734_335 : check 4734 335 = true := 
  check_join (start := 4734) (left := 167) (right := 168)
    segment4734_167 segment4901_168

private theorem segment5069_21 : check 5069 21 = true := by decide +kernel

private theorem segment5090_21 : check 5090 21 = true := by decide +kernel

private theorem segment5069_42 : check 5069 42 = true := 
  check_join (start := 5069) (left := 21) (right := 21)
    segment5069_21 segment5090_21

private theorem segment5111_21 : check 5111 21 = true := by decide +kernel

private theorem segment5132_21 : check 5132 21 = true := by decide +kernel

private theorem segment5111_42 : check 5111 42 = true := 
  check_join (start := 5111) (left := 21) (right := 21)
    segment5111_21 segment5132_21

private theorem segment5069_84 : check 5069 84 = true := 
  check_join (start := 5069) (left := 42) (right := 42)
    segment5069_42 segment5111_42

private theorem segment5153_21 : check 5153 21 = true := by decide +kernel

private theorem segment5174_21 : check 5174 21 = true := by decide +kernel

private theorem segment5153_42 : check 5153 42 = true := 
  check_join (start := 5153) (left := 21) (right := 21)
    segment5153_21 segment5174_21

private theorem segment5195_21 : check 5195 21 = true := by decide +kernel

private theorem segment5216_21 : check 5216 21 = true := by decide +kernel

private theorem segment5195_42 : check 5195 42 = true := 
  check_join (start := 5195) (left := 21) (right := 21)
    segment5195_21 segment5216_21

private theorem segment5153_84 : check 5153 84 = true := 
  check_join (start := 5153) (left := 42) (right := 42)
    segment5153_42 segment5195_42

private theorem segment5069_168 : check 5069 168 = true := 
  check_join (start := 5069) (left := 84) (right := 84)
    segment5069_84 segment5153_84

private theorem segment5237_21 : check 5237 21 = true := by decide +kernel

private theorem segment5258_21 : check 5258 21 = true := by decide +kernel

private theorem segment5237_42 : check 5237 42 = true := 
  check_join (start := 5237) (left := 21) (right := 21)
    segment5237_21 segment5258_21

private theorem segment5279_21 : check 5279 21 = true := by decide +kernel

private theorem segment5300_21 : check 5300 21 = true := by decide +kernel

private theorem segment5279_42 : check 5279 42 = true := 
  check_join (start := 5279) (left := 21) (right := 21)
    segment5279_21 segment5300_21

private theorem segment5237_84 : check 5237 84 = true := 
  check_join (start := 5237) (left := 42) (right := 42)
    segment5237_42 segment5279_42

private theorem segment5321_21 : check 5321 21 = true := by decide +kernel

private theorem segment5342_21 : check 5342 21 = true := by decide +kernel

private theorem segment5321_42 : check 5321 42 = true := 
  check_join (start := 5321) (left := 21) (right := 21)
    segment5321_21 segment5342_21

private theorem segment5363_21 : check 5363 21 = true := by decide +kernel

private theorem segment5384_21 : check 5384 21 = true := by decide +kernel

private theorem segment5363_42 : check 5363 42 = true := 
  check_join (start := 5363) (left := 21) (right := 21)
    segment5363_21 segment5384_21

private theorem segment5321_84 : check 5321 84 = true := 
  check_join (start := 5321) (left := 42) (right := 42)
    segment5321_42 segment5363_42

private theorem segment5237_168 : check 5237 168 = true := 
  check_join (start := 5237) (left := 84) (right := 84)
    segment5237_84 segment5321_84

private theorem segment5069_336 : check 5069 336 = true := 
  check_join (start := 5069) (left := 168) (right := 168)
    segment5069_168 segment5237_168

private theorem segment4734_671 : check 4734 671 = true := 
  check_join (start := 4734) (left := 335) (right := 336)
    segment4734_335 segment5069_336

private theorem segment5405_21 : check 5405 21 = true := by decide +kernel

private theorem segment5426_21 : check 5426 21 = true := by decide +kernel

private theorem segment5405_42 : check 5405 42 = true := 
  check_join (start := 5405) (left := 21) (right := 21)
    segment5405_21 segment5426_21

private theorem segment5447_21 : check 5447 21 = true := by decide +kernel

private theorem segment5468_21 : check 5468 21 = true := by decide +kernel

private theorem segment5447_42 : check 5447 42 = true := 
  check_join (start := 5447) (left := 21) (right := 21)
    segment5447_21 segment5468_21

private theorem segment5405_84 : check 5405 84 = true := 
  check_join (start := 5405) (left := 42) (right := 42)
    segment5405_42 segment5447_42

private theorem segment5489_21 : check 5489 21 = true := by decide +kernel

private theorem segment5510_21 : check 5510 21 = true := by decide +kernel

private theorem segment5489_42 : check 5489 42 = true := 
  check_join (start := 5489) (left := 21) (right := 21)
    segment5489_21 segment5510_21

private theorem segment5531_21 : check 5531 21 = true := by decide +kernel

private theorem segment5552_21 : check 5552 21 = true := by decide +kernel

private theorem segment5531_42 : check 5531 42 = true := 
  check_join (start := 5531) (left := 21) (right := 21)
    segment5531_21 segment5552_21

private theorem segment5489_84 : check 5489 84 = true := 
  check_join (start := 5489) (left := 42) (right := 42)
    segment5489_42 segment5531_42

private theorem segment5405_168 : check 5405 168 = true := 
  check_join (start := 5405) (left := 84) (right := 84)
    segment5405_84 segment5489_84

private theorem segment5573_21 : check 5573 21 = true := by decide +kernel

private theorem segment5594_21 : check 5594 21 = true := by decide +kernel

private theorem segment5573_42 : check 5573 42 = true := 
  check_join (start := 5573) (left := 21) (right := 21)
    segment5573_21 segment5594_21

private theorem segment5615_21 : check 5615 21 = true := by decide +kernel

private theorem segment5636_21 : check 5636 21 = true := by decide +kernel

private theorem segment5615_42 : check 5615 42 = true := 
  check_join (start := 5615) (left := 21) (right := 21)
    segment5615_21 segment5636_21

private theorem segment5573_84 : check 5573 84 = true := 
  check_join (start := 5573) (left := 42) (right := 42)
    segment5573_42 segment5615_42

private theorem segment5657_21 : check 5657 21 = true := by decide +kernel

private theorem segment5678_21 : check 5678 21 = true := by decide +kernel

private theorem segment5657_42 : check 5657 42 = true := 
  check_join (start := 5657) (left := 21) (right := 21)
    segment5657_21 segment5678_21

private theorem segment5699_21 : check 5699 21 = true := by decide +kernel

private theorem segment5720_21 : check 5720 21 = true := by decide +kernel

private theorem segment5699_42 : check 5699 42 = true := 
  check_join (start := 5699) (left := 21) (right := 21)
    segment5699_21 segment5720_21

private theorem segment5657_84 : check 5657 84 = true := 
  check_join (start := 5657) (left := 42) (right := 42)
    segment5657_42 segment5699_42

private theorem segment5573_168 : check 5573 168 = true := 
  check_join (start := 5573) (left := 84) (right := 84)
    segment5573_84 segment5657_84

private theorem segment5405_336 : check 5405 336 = true := 
  check_join (start := 5405) (left := 168) (right := 168)
    segment5405_168 segment5573_168

private theorem segment5741_21 : check 5741 21 = true := by decide +kernel

private theorem segment5762_21 : check 5762 21 = true := by decide +kernel

private theorem segment5741_42 : check 5741 42 = true := 
  check_join (start := 5741) (left := 21) (right := 21)
    segment5741_21 segment5762_21

private theorem segment5783_21 : check 5783 21 = true := by decide +kernel

private theorem segment5804_21 : check 5804 21 = true := by decide +kernel

private theorem segment5783_42 : check 5783 42 = true := 
  check_join (start := 5783) (left := 21) (right := 21)
    segment5783_21 segment5804_21

private theorem segment5741_84 : check 5741 84 = true := 
  check_join (start := 5741) (left := 42) (right := 42)
    segment5741_42 segment5783_42

private theorem segment5825_21 : check 5825 21 = true := by decide +kernel

private theorem segment5846_21 : check 5846 21 = true := by decide +kernel

private theorem segment5825_42 : check 5825 42 = true := 
  check_join (start := 5825) (left := 21) (right := 21)
    segment5825_21 segment5846_21

private theorem segment5867_21 : check 5867 21 = true := by decide +kernel

private theorem segment5888_21 : check 5888 21 = true := by decide +kernel

private theorem segment5867_42 : check 5867 42 = true := 
  check_join (start := 5867) (left := 21) (right := 21)
    segment5867_21 segment5888_21

private theorem segment5825_84 : check 5825 84 = true := 
  check_join (start := 5825) (left := 42) (right := 42)
    segment5825_42 segment5867_42

private theorem segment5741_168 : check 5741 168 = true := 
  check_join (start := 5741) (left := 84) (right := 84)
    segment5741_84 segment5825_84

private theorem segment5909_21 : check 5909 21 = true := by decide +kernel

private theorem segment5930_21 : check 5930 21 = true := by decide +kernel

private theorem segment5909_42 : check 5909 42 = true := 
  check_join (start := 5909) (left := 21) (right := 21)
    segment5909_21 segment5930_21

private theorem segment5951_21 : check 5951 21 = true := by decide +kernel

private theorem segment5972_21 : check 5972 21 = true := by decide +kernel

private theorem segment5951_42 : check 5951 42 = true := 
  check_join (start := 5951) (left := 21) (right := 21)
    segment5951_21 segment5972_21

private theorem segment5909_84 : check 5909 84 = true := 
  check_join (start := 5909) (left := 42) (right := 42)
    segment5909_42 segment5951_42

private theorem segment5993_21 : check 5993 21 = true := by decide +kernel

private theorem segment6014_21 : check 6014 21 = true := by decide +kernel

private theorem segment5993_42 : check 5993 42 = true := 
  check_join (start := 5993) (left := 21) (right := 21)
    segment5993_21 segment6014_21

private theorem segment6035_21 : check 6035 21 = true := by decide +kernel

private theorem segment6056_21 : check 6056 21 = true := by decide +kernel

private theorem segment6035_42 : check 6035 42 = true := 
  check_join (start := 6035) (left := 21) (right := 21)
    segment6035_21 segment6056_21

private theorem segment5993_84 : check 5993 84 = true := 
  check_join (start := 5993) (left := 42) (right := 42)
    segment5993_42 segment6035_42

private theorem segment5909_168 : check 5909 168 = true := 
  check_join (start := 5909) (left := 84) (right := 84)
    segment5909_84 segment5993_84

private theorem segment5741_336 : check 5741 336 = true := 
  check_join (start := 5741) (left := 168) (right := 168)
    segment5741_168 segment5909_168

private theorem segment5405_672 : check 5405 672 = true := 
  check_join (start := 5405) (left := 336) (right := 336)
    segment5405_336 segment5741_336

private theorem segment4734_1343 : check 4734 1343 = true := 
  check_join (start := 4734) (left := 671) (right := 672)
    segment4734_671 segment5405_672

private theorem segment6077_20 : check 6077 20 = true := by decide +kernel

private theorem segment6097_21 : check 6097 21 = true := by decide +kernel

private theorem segment6077_41 : check 6077 41 = true := 
  check_join (start := 6077) (left := 20) (right := 21)
    segment6077_20 segment6097_21

private theorem segment6118_21 : check 6118 21 = true := by decide +kernel

private theorem segment6139_21 : check 6139 21 = true := by decide +kernel

private theorem segment6118_42 : check 6118 42 = true := 
  check_join (start := 6118) (left := 21) (right := 21)
    segment6118_21 segment6139_21

private theorem segment6077_83 : check 6077 83 = true := 
  check_join (start := 6077) (left := 41) (right := 42)
    segment6077_41 segment6118_42

private theorem segment6160_21 : check 6160 21 = true := by decide +kernel

private theorem segment6181_21 : check 6181 21 = true := by decide +kernel

private theorem segment6160_42 : check 6160 42 = true := 
  check_join (start := 6160) (left := 21) (right := 21)
    segment6160_21 segment6181_21

private theorem segment6202_21 : check 6202 21 = true := by decide +kernel

private theorem segment6223_21 : check 6223 21 = true := by decide +kernel

private theorem segment6202_42 : check 6202 42 = true := 
  check_join (start := 6202) (left := 21) (right := 21)
    segment6202_21 segment6223_21

private theorem segment6160_84 : check 6160 84 = true := 
  check_join (start := 6160) (left := 42) (right := 42)
    segment6160_42 segment6202_42

private theorem segment6077_167 : check 6077 167 = true := 
  check_join (start := 6077) (left := 83) (right := 84)
    segment6077_83 segment6160_84

private theorem segment6244_21 : check 6244 21 = true := by decide +kernel

private theorem segment6265_21 : check 6265 21 = true := by decide +kernel

private theorem segment6244_42 : check 6244 42 = true := 
  check_join (start := 6244) (left := 21) (right := 21)
    segment6244_21 segment6265_21

private theorem segment6286_21 : check 6286 21 = true := by decide +kernel

private theorem segment6307_21 : check 6307 21 = true := by decide +kernel

private theorem segment6286_42 : check 6286 42 = true := 
  check_join (start := 6286) (left := 21) (right := 21)
    segment6286_21 segment6307_21

private theorem segment6244_84 : check 6244 84 = true := 
  check_join (start := 6244) (left := 42) (right := 42)
    segment6244_42 segment6286_42

private theorem segment6328_21 : check 6328 21 = true := by decide +kernel

private theorem segment6349_21 : check 6349 21 = true := by decide +kernel

private theorem segment6328_42 : check 6328 42 = true := 
  check_join (start := 6328) (left := 21) (right := 21)
    segment6328_21 segment6349_21

private theorem segment6370_21 : check 6370 21 = true := by decide +kernel

private theorem segment6391_21 : check 6391 21 = true := by decide +kernel

private theorem segment6370_42 : check 6370 42 = true := 
  check_join (start := 6370) (left := 21) (right := 21)
    segment6370_21 segment6391_21

private theorem segment6328_84 : check 6328 84 = true := 
  check_join (start := 6328) (left := 42) (right := 42)
    segment6328_42 segment6370_42

private theorem segment6244_168 : check 6244 168 = true := 
  check_join (start := 6244) (left := 84) (right := 84)
    segment6244_84 segment6328_84

private theorem segment6077_335 : check 6077 335 = true := 
  check_join (start := 6077) (left := 167) (right := 168)
    segment6077_167 segment6244_168

private theorem segment6412_21 : check 6412 21 = true := by decide +kernel

private theorem segment6433_21 : check 6433 21 = true := by decide +kernel

private theorem segment6412_42 : check 6412 42 = true := 
  check_join (start := 6412) (left := 21) (right := 21)
    segment6412_21 segment6433_21

private theorem segment6454_21 : check 6454 21 = true := by decide +kernel

private theorem segment6475_21 : check 6475 21 = true := by decide +kernel

private theorem segment6454_42 : check 6454 42 = true := 
  check_join (start := 6454) (left := 21) (right := 21)
    segment6454_21 segment6475_21

private theorem segment6412_84 : check 6412 84 = true := 
  check_join (start := 6412) (left := 42) (right := 42)
    segment6412_42 segment6454_42

private theorem segment6496_21 : check 6496 21 = true := by decide +kernel

private theorem segment6517_21 : check 6517 21 = true := by decide +kernel

private theorem segment6496_42 : check 6496 42 = true := 
  check_join (start := 6496) (left := 21) (right := 21)
    segment6496_21 segment6517_21

private theorem segment6538_21 : check 6538 21 = true := by decide +kernel

private theorem segment6559_21 : check 6559 21 = true := by decide +kernel

private theorem segment6538_42 : check 6538 42 = true := 
  check_join (start := 6538) (left := 21) (right := 21)
    segment6538_21 segment6559_21

private theorem segment6496_84 : check 6496 84 = true := 
  check_join (start := 6496) (left := 42) (right := 42)
    segment6496_42 segment6538_42

private theorem segment6412_168 : check 6412 168 = true := 
  check_join (start := 6412) (left := 84) (right := 84)
    segment6412_84 segment6496_84

private theorem segment6580_21 : check 6580 21 = true := by decide +kernel

private theorem segment6601_21 : check 6601 21 = true := by decide +kernel

private theorem segment6580_42 : check 6580 42 = true := 
  check_join (start := 6580) (left := 21) (right := 21)
    segment6580_21 segment6601_21

private theorem segment6622_21 : check 6622 21 = true := by decide +kernel

private theorem segment6643_21 : check 6643 21 = true := by decide +kernel

private theorem segment6622_42 : check 6622 42 = true := 
  check_join (start := 6622) (left := 21) (right := 21)
    segment6622_21 segment6643_21

private theorem segment6580_84 : check 6580 84 = true := 
  check_join (start := 6580) (left := 42) (right := 42)
    segment6580_42 segment6622_42

private theorem segment6664_21 : check 6664 21 = true := by decide +kernel

private theorem segment6685_21 : check 6685 21 = true := by decide +kernel

private theorem segment6664_42 : check 6664 42 = true := 
  check_join (start := 6664) (left := 21) (right := 21)
    segment6664_21 segment6685_21

private theorem segment6706_21 : check 6706 21 = true := by decide +kernel

private theorem segment6727_21 : check 6727 21 = true := by decide +kernel

private theorem segment6706_42 : check 6706 42 = true := 
  check_join (start := 6706) (left := 21) (right := 21)
    segment6706_21 segment6727_21

private theorem segment6664_84 : check 6664 84 = true := 
  check_join (start := 6664) (left := 42) (right := 42)
    segment6664_42 segment6706_42

private theorem segment6580_168 : check 6580 168 = true := 
  check_join (start := 6580) (left := 84) (right := 84)
    segment6580_84 segment6664_84

private theorem segment6412_336 : check 6412 336 = true := 
  check_join (start := 6412) (left := 168) (right := 168)
    segment6412_168 segment6580_168

private theorem segment6077_671 : check 6077 671 = true := 
  check_join (start := 6077) (left := 335) (right := 336)
    segment6077_335 segment6412_336

private theorem segment6748_21 : check 6748 21 = true := by decide +kernel

private theorem segment6769_21 : check 6769 21 = true := by decide +kernel

private theorem segment6748_42 : check 6748 42 = true := 
  check_join (start := 6748) (left := 21) (right := 21)
    segment6748_21 segment6769_21

private theorem segment6790_21 : check 6790 21 = true := by decide +kernel

private theorem segment6811_21 : check 6811 21 = true := by decide +kernel

private theorem segment6790_42 : check 6790 42 = true := 
  check_join (start := 6790) (left := 21) (right := 21)
    segment6790_21 segment6811_21

private theorem segment6748_84 : check 6748 84 = true := 
  check_join (start := 6748) (left := 42) (right := 42)
    segment6748_42 segment6790_42

private theorem segment6832_21 : check 6832 21 = true := by decide +kernel

private theorem segment6853_21 : check 6853 21 = true := by decide +kernel

private theorem segment6832_42 : check 6832 42 = true := 
  check_join (start := 6832) (left := 21) (right := 21)
    segment6832_21 segment6853_21

private theorem segment6874_21 : check 6874 21 = true := by decide +kernel

private theorem segment6895_21 : check 6895 21 = true := by decide +kernel

private theorem segment6874_42 : check 6874 42 = true := 
  check_join (start := 6874) (left := 21) (right := 21)
    segment6874_21 segment6895_21

private theorem segment6832_84 : check 6832 84 = true := 
  check_join (start := 6832) (left := 42) (right := 42)
    segment6832_42 segment6874_42

private theorem segment6748_168 : check 6748 168 = true := 
  check_join (start := 6748) (left := 84) (right := 84)
    segment6748_84 segment6832_84

private theorem segment6916_21 : check 6916 21 = true := by decide +kernel

private theorem segment6937_21 : check 6937 21 = true := by decide +kernel

private theorem segment6916_42 : check 6916 42 = true := 
  check_join (start := 6916) (left := 21) (right := 21)
    segment6916_21 segment6937_21

private theorem segment6958_21 : check 6958 21 = true := by decide +kernel

private theorem segment6979_21 : check 6979 21 = true := by decide +kernel

private theorem segment6958_42 : check 6958 42 = true := 
  check_join (start := 6958) (left := 21) (right := 21)
    segment6958_21 segment6979_21

private theorem segment6916_84 : check 6916 84 = true := 
  check_join (start := 6916) (left := 42) (right := 42)
    segment6916_42 segment6958_42

private theorem segment7000_21 : check 7000 21 = true := by decide +kernel

private theorem segment7021_21 : check 7021 21 = true := by decide +kernel

private theorem segment7000_42 : check 7000 42 = true := 
  check_join (start := 7000) (left := 21) (right := 21)
    segment7000_21 segment7021_21

private theorem segment7042_21 : check 7042 21 = true := by decide +kernel

private theorem segment7063_21 : check 7063 21 = true := by decide +kernel

private theorem segment7042_42 : check 7042 42 = true := 
  check_join (start := 7042) (left := 21) (right := 21)
    segment7042_21 segment7063_21

private theorem segment7000_84 : check 7000 84 = true := 
  check_join (start := 7000) (left := 42) (right := 42)
    segment7000_42 segment7042_42

private theorem segment6916_168 : check 6916 168 = true := 
  check_join (start := 6916) (left := 84) (right := 84)
    segment6916_84 segment7000_84

private theorem segment6748_336 : check 6748 336 = true := 
  check_join (start := 6748) (left := 168) (right := 168)
    segment6748_168 segment6916_168

private theorem segment7084_21 : check 7084 21 = true := by decide +kernel

private theorem segment7105_21 : check 7105 21 = true := by decide +kernel

private theorem segment7084_42 : check 7084 42 = true := 
  check_join (start := 7084) (left := 21) (right := 21)
    segment7084_21 segment7105_21

private theorem segment7126_21 : check 7126 21 = true := by decide +kernel

private theorem segment7147_21 : check 7147 21 = true := by decide +kernel

private theorem segment7126_42 : check 7126 42 = true := 
  check_join (start := 7126) (left := 21) (right := 21)
    segment7126_21 segment7147_21

private theorem segment7084_84 : check 7084 84 = true := 
  check_join (start := 7084) (left := 42) (right := 42)
    segment7084_42 segment7126_42

private theorem segment7168_21 : check 7168 21 = true := by decide +kernel

private theorem segment7189_21 : check 7189 21 = true := by decide +kernel

private theorem segment7168_42 : check 7168 42 = true := 
  check_join (start := 7168) (left := 21) (right := 21)
    segment7168_21 segment7189_21

private theorem segment7210_21 : check 7210 21 = true := by decide +kernel

private theorem segment7231_21 : check 7231 21 = true := by decide +kernel

private theorem segment7210_42 : check 7210 42 = true := 
  check_join (start := 7210) (left := 21) (right := 21)
    segment7210_21 segment7231_21

private theorem segment7168_84 : check 7168 84 = true := 
  check_join (start := 7168) (left := 42) (right := 42)
    segment7168_42 segment7210_42

private theorem segment7084_168 : check 7084 168 = true := 
  check_join (start := 7084) (left := 84) (right := 84)
    segment7084_84 segment7168_84

private theorem segment7252_21 : check 7252 21 = true := by decide +kernel

private theorem segment7273_21 : check 7273 21 = true := by decide +kernel

private theorem segment7252_42 : check 7252 42 = true := 
  check_join (start := 7252) (left := 21) (right := 21)
    segment7252_21 segment7273_21

private theorem segment7294_21 : check 7294 21 = true := by decide +kernel

private theorem segment7315_21 : check 7315 21 = true := by decide +kernel

private theorem segment7294_42 : check 7294 42 = true := 
  check_join (start := 7294) (left := 21) (right := 21)
    segment7294_21 segment7315_21

private theorem segment7252_84 : check 7252 84 = true := 
  check_join (start := 7252) (left := 42) (right := 42)
    segment7252_42 segment7294_42

private theorem segment7336_21 : check 7336 21 = true := by decide +kernel

private theorem segment7357_21 : check 7357 21 = true := by decide +kernel

private theorem segment7336_42 : check 7336 42 = true := 
  check_join (start := 7336) (left := 21) (right := 21)
    segment7336_21 segment7357_21

private theorem segment7378_21 : check 7378 21 = true := by decide +kernel

private theorem segment7399_21 : check 7399 21 = true := by decide +kernel

private theorem segment7378_42 : check 7378 42 = true := 
  check_join (start := 7378) (left := 21) (right := 21)
    segment7378_21 segment7399_21

private theorem segment7336_84 : check 7336 84 = true := 
  check_join (start := 7336) (left := 42) (right := 42)
    segment7336_42 segment7378_42

private theorem segment7252_168 : check 7252 168 = true := 
  check_join (start := 7252) (left := 84) (right := 84)
    segment7252_84 segment7336_84

private theorem segment7084_336 : check 7084 336 = true := 
  check_join (start := 7084) (left := 168) (right := 168)
    segment7084_168 segment7252_168

private theorem segment6748_672 : check 6748 672 = true := 
  check_join (start := 6748) (left := 336) (right := 336)
    segment6748_336 segment7084_336

private theorem segment6077_1343 : check 6077 1343 = true := 
  check_join (start := 6077) (left := 671) (right := 672)
    segment6077_671 segment6748_672

private theorem segment4734_2686 : check 4734 2686 = true := 
  check_join (start := 4734) (left := 1343) (right := 1343)
    segment4734_1343 segment6077_1343

private theorem segment2048_5372 : check 2048 5372 = true := 
  check_join (start := 2048) (left := 2686) (right := 2686)
    segment2048_2686 segment4734_2686

private theorem segment7420_20 : check 7420 20 = true := by decide +kernel

private theorem segment7440_21 : check 7440 21 = true := by decide +kernel

private theorem segment7420_41 : check 7420 41 = true := 
  check_join (start := 7420) (left := 20) (right := 21)
    segment7420_20 segment7440_21

private theorem segment7461_21 : check 7461 21 = true := by decide +kernel

private theorem segment7482_21 : check 7482 21 = true := by decide +kernel

private theorem segment7461_42 : check 7461 42 = true := 
  check_join (start := 7461) (left := 21) (right := 21)
    segment7461_21 segment7482_21

private theorem segment7420_83 : check 7420 83 = true := 
  check_join (start := 7420) (left := 41) (right := 42)
    segment7420_41 segment7461_42

private theorem segment7503_21 : check 7503 21 = true := by decide +kernel

private theorem segment7524_21 : check 7524 21 = true := by decide +kernel

private theorem segment7503_42 : check 7503 42 = true := 
  check_join (start := 7503) (left := 21) (right := 21)
    segment7503_21 segment7524_21

private theorem segment7545_21 : check 7545 21 = true := by decide +kernel

private theorem segment7566_21 : check 7566 21 = true := by decide +kernel

private theorem segment7545_42 : check 7545 42 = true := 
  check_join (start := 7545) (left := 21) (right := 21)
    segment7545_21 segment7566_21

private theorem segment7503_84 : check 7503 84 = true := 
  check_join (start := 7503) (left := 42) (right := 42)
    segment7503_42 segment7545_42

private theorem segment7420_167 : check 7420 167 = true := 
  check_join (start := 7420) (left := 83) (right := 84)
    segment7420_83 segment7503_84

private theorem segment7587_21 : check 7587 21 = true := by decide +kernel

private theorem segment7608_21 : check 7608 21 = true := by decide +kernel

private theorem segment7587_42 : check 7587 42 = true := 
  check_join (start := 7587) (left := 21) (right := 21)
    segment7587_21 segment7608_21

private theorem segment7629_21 : check 7629 21 = true := by decide +kernel

private theorem segment7650_21 : check 7650 21 = true := by decide +kernel

private theorem segment7629_42 : check 7629 42 = true := 
  check_join (start := 7629) (left := 21) (right := 21)
    segment7629_21 segment7650_21

private theorem segment7587_84 : check 7587 84 = true := 
  check_join (start := 7587) (left := 42) (right := 42)
    segment7587_42 segment7629_42

private theorem segment7671_21 : check 7671 21 = true := by decide +kernel

private theorem segment7692_21 : check 7692 21 = true := by decide +kernel

private theorem segment7671_42 : check 7671 42 = true := 
  check_join (start := 7671) (left := 21) (right := 21)
    segment7671_21 segment7692_21

private theorem segment7713_21 : check 7713 21 = true := by decide +kernel

private theorem segment7734_21 : check 7734 21 = true := by decide +kernel

private theorem segment7713_42 : check 7713 42 = true := 
  check_join (start := 7713) (left := 21) (right := 21)
    segment7713_21 segment7734_21

private theorem segment7671_84 : check 7671 84 = true := 
  check_join (start := 7671) (left := 42) (right := 42)
    segment7671_42 segment7713_42

private theorem segment7587_168 : check 7587 168 = true := 
  check_join (start := 7587) (left := 84) (right := 84)
    segment7587_84 segment7671_84

private theorem segment7420_335 : check 7420 335 = true := 
  check_join (start := 7420) (left := 167) (right := 168)
    segment7420_167 segment7587_168

private theorem segment7755_21 : check 7755 21 = true := by decide +kernel

private theorem segment7776_21 : check 7776 21 = true := by decide +kernel

private theorem segment7755_42 : check 7755 42 = true := 
  check_join (start := 7755) (left := 21) (right := 21)
    segment7755_21 segment7776_21

private theorem segment7797_21 : check 7797 21 = true := by decide +kernel

private theorem segment7818_21 : check 7818 21 = true := by decide +kernel

private theorem segment7797_42 : check 7797 42 = true := 
  check_join (start := 7797) (left := 21) (right := 21)
    segment7797_21 segment7818_21

private theorem segment7755_84 : check 7755 84 = true := 
  check_join (start := 7755) (left := 42) (right := 42)
    segment7755_42 segment7797_42

private theorem segment7839_21 : check 7839 21 = true := by decide +kernel

private theorem segment7860_21 : check 7860 21 = true := by decide +kernel

private theorem segment7839_42 : check 7839 42 = true := 
  check_join (start := 7839) (left := 21) (right := 21)
    segment7839_21 segment7860_21

private theorem segment7881_21 : check 7881 21 = true := by decide +kernel

private theorem segment7902_21 : check 7902 21 = true := by decide +kernel

private theorem segment7881_42 : check 7881 42 = true := 
  check_join (start := 7881) (left := 21) (right := 21)
    segment7881_21 segment7902_21

private theorem segment7839_84 : check 7839 84 = true := 
  check_join (start := 7839) (left := 42) (right := 42)
    segment7839_42 segment7881_42

private theorem segment7755_168 : check 7755 168 = true := 
  check_join (start := 7755) (left := 84) (right := 84)
    segment7755_84 segment7839_84

private theorem segment7923_21 : check 7923 21 = true := by decide +kernel

private theorem segment7944_21 : check 7944 21 = true := by decide +kernel

private theorem segment7923_42 : check 7923 42 = true := 
  check_join (start := 7923) (left := 21) (right := 21)
    segment7923_21 segment7944_21

private theorem segment7965_21 : check 7965 21 = true := by decide +kernel

private theorem segment7986_21 : check 7986 21 = true := by decide +kernel

private theorem segment7965_42 : check 7965 42 = true := 
  check_join (start := 7965) (left := 21) (right := 21)
    segment7965_21 segment7986_21

private theorem segment7923_84 : check 7923 84 = true := 
  check_join (start := 7923) (left := 42) (right := 42)
    segment7923_42 segment7965_42

private theorem segment8007_21 : check 8007 21 = true := by decide +kernel

private theorem segment8028_21 : check 8028 21 = true := by decide +kernel

private theorem segment8007_42 : check 8007 42 = true := 
  check_join (start := 8007) (left := 21) (right := 21)
    segment8007_21 segment8028_21

private theorem segment8049_21 : check 8049 21 = true := by decide +kernel

private theorem segment8070_21 : check 8070 21 = true := by decide +kernel

private theorem segment8049_42 : check 8049 42 = true := 
  check_join (start := 8049) (left := 21) (right := 21)
    segment8049_21 segment8070_21

private theorem segment8007_84 : check 8007 84 = true := 
  check_join (start := 8007) (left := 42) (right := 42)
    segment8007_42 segment8049_42

private theorem segment7923_168 : check 7923 168 = true := 
  check_join (start := 7923) (left := 84) (right := 84)
    segment7923_84 segment8007_84

private theorem segment7755_336 : check 7755 336 = true := 
  check_join (start := 7755) (left := 168) (right := 168)
    segment7755_168 segment7923_168

private theorem segment7420_671 : check 7420 671 = true := 
  check_join (start := 7420) (left := 335) (right := 336)
    segment7420_335 segment7755_336

private theorem segment8091_21 : check 8091 21 = true := by decide +kernel

private theorem segment8112_21 : check 8112 21 = true := by decide +kernel

private theorem segment8091_42 : check 8091 42 = true := 
  check_join (start := 8091) (left := 21) (right := 21)
    segment8091_21 segment8112_21

private theorem segment8133_21 : check 8133 21 = true := by decide +kernel

private theorem segment8154_21 : check 8154 21 = true := by decide +kernel

private theorem segment8133_42 : check 8133 42 = true := 
  check_join (start := 8133) (left := 21) (right := 21)
    segment8133_21 segment8154_21

private theorem segment8091_84 : check 8091 84 = true := 
  check_join (start := 8091) (left := 42) (right := 42)
    segment8091_42 segment8133_42

private theorem segment8175_21 : check 8175 21 = true := by decide +kernel

private theorem segment8196_21 : check 8196 21 = true := by decide +kernel

private theorem segment8175_42 : check 8175 42 = true := 
  check_join (start := 8175) (left := 21) (right := 21)
    segment8175_21 segment8196_21

private theorem segment8217_21 : check 8217 21 = true := by decide +kernel

private theorem segment8238_21 : check 8238 21 = true := by decide +kernel

private theorem segment8217_42 : check 8217 42 = true := 
  check_join (start := 8217) (left := 21) (right := 21)
    segment8217_21 segment8238_21

private theorem segment8175_84 : check 8175 84 = true := 
  check_join (start := 8175) (left := 42) (right := 42)
    segment8175_42 segment8217_42

private theorem segment8091_168 : check 8091 168 = true := 
  check_join (start := 8091) (left := 84) (right := 84)
    segment8091_84 segment8175_84

private theorem segment8259_21 : check 8259 21 = true := by decide +kernel

private theorem segment8280_21 : check 8280 21 = true := by decide +kernel

private theorem segment8259_42 : check 8259 42 = true := 
  check_join (start := 8259) (left := 21) (right := 21)
    segment8259_21 segment8280_21

private theorem segment8301_21 : check 8301 21 = true := by decide +kernel

private theorem segment8322_21 : check 8322 21 = true := by decide +kernel

private theorem segment8301_42 : check 8301 42 = true := 
  check_join (start := 8301) (left := 21) (right := 21)
    segment8301_21 segment8322_21

private theorem segment8259_84 : check 8259 84 = true := 
  check_join (start := 8259) (left := 42) (right := 42)
    segment8259_42 segment8301_42

private theorem segment8343_21 : check 8343 21 = true := by decide +kernel

private theorem segment8364_21 : check 8364 21 = true := by decide +kernel

private theorem segment8343_42 : check 8343 42 = true := 
  check_join (start := 8343) (left := 21) (right := 21)
    segment8343_21 segment8364_21

private theorem segment8385_21 : check 8385 21 = true := by decide +kernel

private theorem segment8406_21 : check 8406 21 = true := by decide +kernel

private theorem segment8385_42 : check 8385 42 = true := 
  check_join (start := 8385) (left := 21) (right := 21)
    segment8385_21 segment8406_21

private theorem segment8343_84 : check 8343 84 = true := 
  check_join (start := 8343) (left := 42) (right := 42)
    segment8343_42 segment8385_42

private theorem segment8259_168 : check 8259 168 = true := 
  check_join (start := 8259) (left := 84) (right := 84)
    segment8259_84 segment8343_84

private theorem segment8091_336 : check 8091 336 = true := 
  check_join (start := 8091) (left := 168) (right := 168)
    segment8091_168 segment8259_168

private theorem segment8427_21 : check 8427 21 = true := by decide +kernel

private theorem segment8448_21 : check 8448 21 = true := by decide +kernel

private theorem segment8427_42 : check 8427 42 = true := 
  check_join (start := 8427) (left := 21) (right := 21)
    segment8427_21 segment8448_21

private theorem segment8469_21 : check 8469 21 = true := by decide +kernel

private theorem segment8490_21 : check 8490 21 = true := by decide +kernel

private theorem segment8469_42 : check 8469 42 = true := 
  check_join (start := 8469) (left := 21) (right := 21)
    segment8469_21 segment8490_21

private theorem segment8427_84 : check 8427 84 = true := 
  check_join (start := 8427) (left := 42) (right := 42)
    segment8427_42 segment8469_42

private theorem segment8511_21 : check 8511 21 = true := by decide +kernel

private theorem segment8532_21 : check 8532 21 = true := by decide +kernel

private theorem segment8511_42 : check 8511 42 = true := 
  check_join (start := 8511) (left := 21) (right := 21)
    segment8511_21 segment8532_21

private theorem segment8553_21 : check 8553 21 = true := by decide +kernel

private theorem segment8574_21 : check 8574 21 = true := by decide +kernel

private theorem segment8553_42 : check 8553 42 = true := 
  check_join (start := 8553) (left := 21) (right := 21)
    segment8553_21 segment8574_21

private theorem segment8511_84 : check 8511 84 = true := 
  check_join (start := 8511) (left := 42) (right := 42)
    segment8511_42 segment8553_42

private theorem segment8427_168 : check 8427 168 = true := 
  check_join (start := 8427) (left := 84) (right := 84)
    segment8427_84 segment8511_84

private theorem segment8595_21 : check 8595 21 = true := by decide +kernel

private theorem segment8616_21 : check 8616 21 = true := by decide +kernel

private theorem segment8595_42 : check 8595 42 = true := 
  check_join (start := 8595) (left := 21) (right := 21)
    segment8595_21 segment8616_21

private theorem segment8637_21 : check 8637 21 = true := by decide +kernel

private theorem segment8658_21 : check 8658 21 = true := by decide +kernel

private theorem segment8637_42 : check 8637 42 = true := 
  check_join (start := 8637) (left := 21) (right := 21)
    segment8637_21 segment8658_21

private theorem segment8595_84 : check 8595 84 = true := 
  check_join (start := 8595) (left := 42) (right := 42)
    segment8595_42 segment8637_42

private theorem segment8679_21 : check 8679 21 = true := by decide +kernel

private theorem segment8700_21 : check 8700 21 = true := by decide +kernel

private theorem segment8679_42 : check 8679 42 = true := 
  check_join (start := 8679) (left := 21) (right := 21)
    segment8679_21 segment8700_21

private theorem segment8721_21 : check 8721 21 = true := by decide +kernel

private theorem segment8742_21 : check 8742 21 = true := by decide +kernel

private theorem segment8721_42 : check 8721 42 = true := 
  check_join (start := 8721) (left := 21) (right := 21)
    segment8721_21 segment8742_21

private theorem segment8679_84 : check 8679 84 = true := 
  check_join (start := 8679) (left := 42) (right := 42)
    segment8679_42 segment8721_42

private theorem segment8595_168 : check 8595 168 = true := 
  check_join (start := 8595) (left := 84) (right := 84)
    segment8595_84 segment8679_84

private theorem segment8427_336 : check 8427 336 = true := 
  check_join (start := 8427) (left := 168) (right := 168)
    segment8427_168 segment8595_168

private theorem segment8091_672 : check 8091 672 = true := 
  check_join (start := 8091) (left := 336) (right := 336)
    segment8091_336 segment8427_336

private theorem segment7420_1343 : check 7420 1343 = true := 
  check_join (start := 7420) (left := 671) (right := 672)
    segment7420_671 segment8091_672

private theorem segment8763_20 : check 8763 20 = true := by decide +kernel

private theorem segment8783_21 : check 8783 21 = true := by decide +kernel

private theorem segment8763_41 : check 8763 41 = true := 
  check_join (start := 8763) (left := 20) (right := 21)
    segment8763_20 segment8783_21

private theorem segment8804_21 : check 8804 21 = true := by decide +kernel

private theorem segment8825_21 : check 8825 21 = true := by decide +kernel

private theorem segment8804_42 : check 8804 42 = true := 
  check_join (start := 8804) (left := 21) (right := 21)
    segment8804_21 segment8825_21

private theorem segment8763_83 : check 8763 83 = true := 
  check_join (start := 8763) (left := 41) (right := 42)
    segment8763_41 segment8804_42

private theorem segment8846_21 : check 8846 21 = true := by decide +kernel

private theorem segment8867_21 : check 8867 21 = true := by decide +kernel

private theorem segment8846_42 : check 8846 42 = true := 
  check_join (start := 8846) (left := 21) (right := 21)
    segment8846_21 segment8867_21

private theorem segment8888_21 : check 8888 21 = true := by decide +kernel

private theorem segment8909_21 : check 8909 21 = true := by decide +kernel

private theorem segment8888_42 : check 8888 42 = true := 
  check_join (start := 8888) (left := 21) (right := 21)
    segment8888_21 segment8909_21

private theorem segment8846_84 : check 8846 84 = true := 
  check_join (start := 8846) (left := 42) (right := 42)
    segment8846_42 segment8888_42

private theorem segment8763_167 : check 8763 167 = true := 
  check_join (start := 8763) (left := 83) (right := 84)
    segment8763_83 segment8846_84

private theorem segment8930_21 : check 8930 21 = true := by decide +kernel

private theorem segment8951_21 : check 8951 21 = true := by decide +kernel

private theorem segment8930_42 : check 8930 42 = true := 
  check_join (start := 8930) (left := 21) (right := 21)
    segment8930_21 segment8951_21

private theorem segment8972_21 : check 8972 21 = true := by decide +kernel

private theorem segment8993_21 : check 8993 21 = true := by decide +kernel

private theorem segment8972_42 : check 8972 42 = true := 
  check_join (start := 8972) (left := 21) (right := 21)
    segment8972_21 segment8993_21

private theorem segment8930_84 : check 8930 84 = true := 
  check_join (start := 8930) (left := 42) (right := 42)
    segment8930_42 segment8972_42

private theorem segment9014_21 : check 9014 21 = true := by decide +kernel

private theorem segment9035_21 : check 9035 21 = true := by decide +kernel

private theorem segment9014_42 : check 9014 42 = true := 
  check_join (start := 9014) (left := 21) (right := 21)
    segment9014_21 segment9035_21

private theorem segment9056_21 : check 9056 21 = true := by decide +kernel

private theorem segment9077_21 : check 9077 21 = true := by decide +kernel

private theorem segment9056_42 : check 9056 42 = true := 
  check_join (start := 9056) (left := 21) (right := 21)
    segment9056_21 segment9077_21

private theorem segment9014_84 : check 9014 84 = true := 
  check_join (start := 9014) (left := 42) (right := 42)
    segment9014_42 segment9056_42

private theorem segment8930_168 : check 8930 168 = true := 
  check_join (start := 8930) (left := 84) (right := 84)
    segment8930_84 segment9014_84

private theorem segment8763_335 : check 8763 335 = true := 
  check_join (start := 8763) (left := 167) (right := 168)
    segment8763_167 segment8930_168

private theorem segment9098_21 : check 9098 21 = true := by decide +kernel

private theorem segment9119_21 : check 9119 21 = true := by decide +kernel

private theorem segment9098_42 : check 9098 42 = true := 
  check_join (start := 9098) (left := 21) (right := 21)
    segment9098_21 segment9119_21

private theorem segment9140_21 : check 9140 21 = true := by decide +kernel

private theorem segment9161_21 : check 9161 21 = true := by decide +kernel

private theorem segment9140_42 : check 9140 42 = true := 
  check_join (start := 9140) (left := 21) (right := 21)
    segment9140_21 segment9161_21

private theorem segment9098_84 : check 9098 84 = true := 
  check_join (start := 9098) (left := 42) (right := 42)
    segment9098_42 segment9140_42

private theorem segment9182_21 : check 9182 21 = true := by decide +kernel

private theorem segment9203_21 : check 9203 21 = true := by decide +kernel

private theorem segment9182_42 : check 9182 42 = true := 
  check_join (start := 9182) (left := 21) (right := 21)
    segment9182_21 segment9203_21

private theorem segment9224_21 : check 9224 21 = true := by decide +kernel

private theorem segment9245_21 : check 9245 21 = true := by decide +kernel

private theorem segment9224_42 : check 9224 42 = true := 
  check_join (start := 9224) (left := 21) (right := 21)
    segment9224_21 segment9245_21

private theorem segment9182_84 : check 9182 84 = true := 
  check_join (start := 9182) (left := 42) (right := 42)
    segment9182_42 segment9224_42

private theorem segment9098_168 : check 9098 168 = true := 
  check_join (start := 9098) (left := 84) (right := 84)
    segment9098_84 segment9182_84

private theorem segment9266_21 : check 9266 21 = true := by decide +kernel

private theorem segment9287_21 : check 9287 21 = true := by decide +kernel

private theorem segment9266_42 : check 9266 42 = true := 
  check_join (start := 9266) (left := 21) (right := 21)
    segment9266_21 segment9287_21

private theorem segment9308_21 : check 9308 21 = true := by decide +kernel

private theorem segment9329_21 : check 9329 21 = true := by decide +kernel

private theorem segment9308_42 : check 9308 42 = true := 
  check_join (start := 9308) (left := 21) (right := 21)
    segment9308_21 segment9329_21

private theorem segment9266_84 : check 9266 84 = true := 
  check_join (start := 9266) (left := 42) (right := 42)
    segment9266_42 segment9308_42

private theorem segment9350_21 : check 9350 21 = true := by decide +kernel

private theorem segment9371_21 : check 9371 21 = true := by decide +kernel

private theorem segment9350_42 : check 9350 42 = true := 
  check_join (start := 9350) (left := 21) (right := 21)
    segment9350_21 segment9371_21

private theorem segment9392_21 : check 9392 21 = true := by decide +kernel

private theorem segment9413_21 : check 9413 21 = true := by decide +kernel

private theorem segment9392_42 : check 9392 42 = true := 
  check_join (start := 9392) (left := 21) (right := 21)
    segment9392_21 segment9413_21

private theorem segment9350_84 : check 9350 84 = true := 
  check_join (start := 9350) (left := 42) (right := 42)
    segment9350_42 segment9392_42

private theorem segment9266_168 : check 9266 168 = true := 
  check_join (start := 9266) (left := 84) (right := 84)
    segment9266_84 segment9350_84

private theorem segment9098_336 : check 9098 336 = true := 
  check_join (start := 9098) (left := 168) (right := 168)
    segment9098_168 segment9266_168

private theorem segment8763_671 : check 8763 671 = true := 
  check_join (start := 8763) (left := 335) (right := 336)
    segment8763_335 segment9098_336

private theorem segment9434_21 : check 9434 21 = true := by decide +kernel

private theorem segment9455_21 : check 9455 21 = true := by decide +kernel

private theorem segment9434_42 : check 9434 42 = true := 
  check_join (start := 9434) (left := 21) (right := 21)
    segment9434_21 segment9455_21

private theorem segment9476_21 : check 9476 21 = true := by decide +kernel

private theorem segment9497_21 : check 9497 21 = true := by decide +kernel

private theorem segment9476_42 : check 9476 42 = true := 
  check_join (start := 9476) (left := 21) (right := 21)
    segment9476_21 segment9497_21

private theorem segment9434_84 : check 9434 84 = true := 
  check_join (start := 9434) (left := 42) (right := 42)
    segment9434_42 segment9476_42

private theorem segment9518_21 : check 9518 21 = true := by decide +kernel

private theorem segment9539_21 : check 9539 21 = true := by decide +kernel

private theorem segment9518_42 : check 9518 42 = true := 
  check_join (start := 9518) (left := 21) (right := 21)
    segment9518_21 segment9539_21

private theorem segment9560_21 : check 9560 21 = true := by decide +kernel

private theorem segment9581_21 : check 9581 21 = true := by decide +kernel

private theorem segment9560_42 : check 9560 42 = true := 
  check_join (start := 9560) (left := 21) (right := 21)
    segment9560_21 segment9581_21

private theorem segment9518_84 : check 9518 84 = true := 
  check_join (start := 9518) (left := 42) (right := 42)
    segment9518_42 segment9560_42

private theorem segment9434_168 : check 9434 168 = true := 
  check_join (start := 9434) (left := 84) (right := 84)
    segment9434_84 segment9518_84

private theorem segment9602_21 : check 9602 21 = true := by decide +kernel

private theorem segment9623_21 : check 9623 21 = true := by decide +kernel

private theorem segment9602_42 : check 9602 42 = true := 
  check_join (start := 9602) (left := 21) (right := 21)
    segment9602_21 segment9623_21

private theorem segment9644_21 : check 9644 21 = true := by decide +kernel

private theorem segment9665_21 : check 9665 21 = true := by decide +kernel

private theorem segment9644_42 : check 9644 42 = true := 
  check_join (start := 9644) (left := 21) (right := 21)
    segment9644_21 segment9665_21

private theorem segment9602_84 : check 9602 84 = true := 
  check_join (start := 9602) (left := 42) (right := 42)
    segment9602_42 segment9644_42

private theorem segment9686_21 : check 9686 21 = true := by decide +kernel

private theorem segment9707_21 : check 9707 21 = true := by decide +kernel

private theorem segment9686_42 : check 9686 42 = true := 
  check_join (start := 9686) (left := 21) (right := 21)
    segment9686_21 segment9707_21

private theorem segment9728_21 : check 9728 21 = true := by decide +kernel

private theorem segment9749_21 : check 9749 21 = true := by decide +kernel

private theorem segment9728_42 : check 9728 42 = true := 
  check_join (start := 9728) (left := 21) (right := 21)
    segment9728_21 segment9749_21

private theorem segment9686_84 : check 9686 84 = true := 
  check_join (start := 9686) (left := 42) (right := 42)
    segment9686_42 segment9728_42

private theorem segment9602_168 : check 9602 168 = true := 
  check_join (start := 9602) (left := 84) (right := 84)
    segment9602_84 segment9686_84

private theorem segment9434_336 : check 9434 336 = true := 
  check_join (start := 9434) (left := 168) (right := 168)
    segment9434_168 segment9602_168

private theorem segment9770_21 : check 9770 21 = true := by decide +kernel

private theorem segment9791_21 : check 9791 21 = true := by decide +kernel

private theorem segment9770_42 : check 9770 42 = true := 
  check_join (start := 9770) (left := 21) (right := 21)
    segment9770_21 segment9791_21

private theorem segment9812_21 : check 9812 21 = true := by decide +kernel

private theorem segment9833_21 : check 9833 21 = true := by decide +kernel

private theorem segment9812_42 : check 9812 42 = true := 
  check_join (start := 9812) (left := 21) (right := 21)
    segment9812_21 segment9833_21

private theorem segment9770_84 : check 9770 84 = true := 
  check_join (start := 9770) (left := 42) (right := 42)
    segment9770_42 segment9812_42

private theorem segment9854_21 : check 9854 21 = true := by decide +kernel

private theorem segment9875_21 : check 9875 21 = true := by decide +kernel

private theorem segment9854_42 : check 9854 42 = true := 
  check_join (start := 9854) (left := 21) (right := 21)
    segment9854_21 segment9875_21

private theorem segment9896_21 : check 9896 21 = true := by decide +kernel

private theorem segment9917_21 : check 9917 21 = true := by decide +kernel

private theorem segment9896_42 : check 9896 42 = true := 
  check_join (start := 9896) (left := 21) (right := 21)
    segment9896_21 segment9917_21

private theorem segment9854_84 : check 9854 84 = true := 
  check_join (start := 9854) (left := 42) (right := 42)
    segment9854_42 segment9896_42

private theorem segment9770_168 : check 9770 168 = true := 
  check_join (start := 9770) (left := 84) (right := 84)
    segment9770_84 segment9854_84

private theorem segment9938_21 : check 9938 21 = true := by decide +kernel

private theorem segment9959_21 : check 9959 21 = true := by decide +kernel

private theorem segment9938_42 : check 9938 42 = true := 
  check_join (start := 9938) (left := 21) (right := 21)
    segment9938_21 segment9959_21

private theorem segment9980_21 : check 9980 21 = true := by decide +kernel

private theorem segment10001_21 : check 10001 21 = true := by decide +kernel

private theorem segment9980_42 : check 9980 42 = true := 
  check_join (start := 9980) (left := 21) (right := 21)
    segment9980_21 segment10001_21

private theorem segment9938_84 : check 9938 84 = true := 
  check_join (start := 9938) (left := 42) (right := 42)
    segment9938_42 segment9980_42

private theorem segment10022_21 : check 10022 21 = true := by decide +kernel

private theorem segment10043_21 : check 10043 21 = true := by decide +kernel

private theorem segment10022_42 : check 10022 42 = true := 
  check_join (start := 10022) (left := 21) (right := 21)
    segment10022_21 segment10043_21

private theorem segment10064_21 : check 10064 21 = true := by decide +kernel

private theorem segment10085_21 : check 10085 21 = true := by decide +kernel

private theorem segment10064_42 : check 10064 42 = true := 
  check_join (start := 10064) (left := 21) (right := 21)
    segment10064_21 segment10085_21

private theorem segment10022_84 : check 10022 84 = true := 
  check_join (start := 10022) (left := 42) (right := 42)
    segment10022_42 segment10064_42

private theorem segment9938_168 : check 9938 168 = true := 
  check_join (start := 9938) (left := 84) (right := 84)
    segment9938_84 segment10022_84

private theorem segment9770_336 : check 9770 336 = true := 
  check_join (start := 9770) (left := 168) (right := 168)
    segment9770_168 segment9938_168

private theorem segment9434_672 : check 9434 672 = true := 
  check_join (start := 9434) (left := 336) (right := 336)
    segment9434_336 segment9770_336

private theorem segment8763_1343 : check 8763 1343 = true := 
  check_join (start := 8763) (left := 671) (right := 672)
    segment8763_671 segment9434_672

private theorem segment7420_2686 : check 7420 2686 = true := 
  check_join (start := 7420) (left := 1343) (right := 1343)
    segment7420_1343 segment8763_1343

private theorem segment10106_20 : check 10106 20 = true := by decide +kernel

private theorem segment10126_21 : check 10126 21 = true := by decide +kernel

private theorem segment10106_41 : check 10106 41 = true := 
  check_join (start := 10106) (left := 20) (right := 21)
    segment10106_20 segment10126_21

private theorem segment10147_21 : check 10147 21 = true := by decide +kernel

private theorem segment10168_21 : check 10168 21 = true := by decide +kernel

private theorem segment10147_42 : check 10147 42 = true := 
  check_join (start := 10147) (left := 21) (right := 21)
    segment10147_21 segment10168_21

private theorem segment10106_83 : check 10106 83 = true := 
  check_join (start := 10106) (left := 41) (right := 42)
    segment10106_41 segment10147_42

private theorem segment10189_21 : check 10189 21 = true := by decide +kernel

private theorem segment10210_21 : check 10210 21 = true := by decide +kernel

private theorem segment10189_42 : check 10189 42 = true := 
  check_join (start := 10189) (left := 21) (right := 21)
    segment10189_21 segment10210_21

private theorem segment10231_21 : check 10231 21 = true := by decide +kernel

private theorem segment10252_21 : check 10252 21 = true := by decide +kernel

private theorem segment10231_42 : check 10231 42 = true := 
  check_join (start := 10231) (left := 21) (right := 21)
    segment10231_21 segment10252_21

private theorem segment10189_84 : check 10189 84 = true := 
  check_join (start := 10189) (left := 42) (right := 42)
    segment10189_42 segment10231_42

private theorem segment10106_167 : check 10106 167 = true := 
  check_join (start := 10106) (left := 83) (right := 84)
    segment10106_83 segment10189_84

private theorem segment10273_21 : check 10273 21 = true := by decide +kernel

private theorem segment10294_21 : check 10294 21 = true := by decide +kernel

private theorem segment10273_42 : check 10273 42 = true := 
  check_join (start := 10273) (left := 21) (right := 21)
    segment10273_21 segment10294_21

private theorem segment10315_21 : check 10315 21 = true := by decide +kernel

private theorem segment10336_21 : check 10336 21 = true := by decide +kernel

private theorem segment10315_42 : check 10315 42 = true := 
  check_join (start := 10315) (left := 21) (right := 21)
    segment10315_21 segment10336_21

private theorem segment10273_84 : check 10273 84 = true := 
  check_join (start := 10273) (left := 42) (right := 42)
    segment10273_42 segment10315_42

private theorem segment10357_21 : check 10357 21 = true := by decide +kernel

private theorem segment10378_21 : check 10378 21 = true := by decide +kernel

private theorem segment10357_42 : check 10357 42 = true := 
  check_join (start := 10357) (left := 21) (right := 21)
    segment10357_21 segment10378_21

private theorem segment10399_21 : check 10399 21 = true := by decide +kernel

private theorem segment10420_21 : check 10420 21 = true := by decide +kernel

private theorem segment10399_42 : check 10399 42 = true := 
  check_join (start := 10399) (left := 21) (right := 21)
    segment10399_21 segment10420_21

private theorem segment10357_84 : check 10357 84 = true := 
  check_join (start := 10357) (left := 42) (right := 42)
    segment10357_42 segment10399_42

private theorem segment10273_168 : check 10273 168 = true := 
  check_join (start := 10273) (left := 84) (right := 84)
    segment10273_84 segment10357_84

private theorem segment10106_335 : check 10106 335 = true := 
  check_join (start := 10106) (left := 167) (right := 168)
    segment10106_167 segment10273_168

private theorem segment10441_21 : check 10441 21 = true := by decide +kernel

private theorem segment10462_21 : check 10462 21 = true := by decide +kernel

private theorem segment10441_42 : check 10441 42 = true := 
  check_join (start := 10441) (left := 21) (right := 21)
    segment10441_21 segment10462_21

private theorem segment10483_21 : check 10483 21 = true := by decide +kernel

private theorem segment10504_21 : check 10504 21 = true := by decide +kernel

private theorem segment10483_42 : check 10483 42 = true := 
  check_join (start := 10483) (left := 21) (right := 21)
    segment10483_21 segment10504_21

private theorem segment10441_84 : check 10441 84 = true := 
  check_join (start := 10441) (left := 42) (right := 42)
    segment10441_42 segment10483_42

private theorem segment10525_21 : check 10525 21 = true := by decide +kernel

private theorem segment10546_21 : check 10546 21 = true := by decide +kernel

private theorem segment10525_42 : check 10525 42 = true := 
  check_join (start := 10525) (left := 21) (right := 21)
    segment10525_21 segment10546_21

private theorem segment10567_21 : check 10567 21 = true := by decide +kernel

private theorem segment10588_21 : check 10588 21 = true := by decide +kernel

private theorem segment10567_42 : check 10567 42 = true := 
  check_join (start := 10567) (left := 21) (right := 21)
    segment10567_21 segment10588_21

private theorem segment10525_84 : check 10525 84 = true := 
  check_join (start := 10525) (left := 42) (right := 42)
    segment10525_42 segment10567_42

private theorem segment10441_168 : check 10441 168 = true := 
  check_join (start := 10441) (left := 84) (right := 84)
    segment10441_84 segment10525_84

private theorem segment10609_21 : check 10609 21 = true := by decide +kernel

private theorem segment10630_21 : check 10630 21 = true := by decide +kernel

private theorem segment10609_42 : check 10609 42 = true := 
  check_join (start := 10609) (left := 21) (right := 21)
    segment10609_21 segment10630_21

private theorem segment10651_21 : check 10651 21 = true := by decide +kernel

private theorem segment10672_21 : check 10672 21 = true := by decide +kernel

private theorem segment10651_42 : check 10651 42 = true := 
  check_join (start := 10651) (left := 21) (right := 21)
    segment10651_21 segment10672_21

private theorem segment10609_84 : check 10609 84 = true := 
  check_join (start := 10609) (left := 42) (right := 42)
    segment10609_42 segment10651_42

private theorem segment10693_21 : check 10693 21 = true := by decide +kernel

private theorem segment10714_21 : check 10714 21 = true := by decide +kernel

private theorem segment10693_42 : check 10693 42 = true := 
  check_join (start := 10693) (left := 21) (right := 21)
    segment10693_21 segment10714_21

private theorem segment10735_21 : check 10735 21 = true := by decide +kernel

private theorem segment10756_21 : check 10756 21 = true := by decide +kernel

private theorem segment10735_42 : check 10735 42 = true := 
  check_join (start := 10735) (left := 21) (right := 21)
    segment10735_21 segment10756_21

private theorem segment10693_84 : check 10693 84 = true := 
  check_join (start := 10693) (left := 42) (right := 42)
    segment10693_42 segment10735_42

private theorem segment10609_168 : check 10609 168 = true := 
  check_join (start := 10609) (left := 84) (right := 84)
    segment10609_84 segment10693_84

private theorem segment10441_336 : check 10441 336 = true := 
  check_join (start := 10441) (left := 168) (right := 168)
    segment10441_168 segment10609_168

private theorem segment10106_671 : check 10106 671 = true := 
  check_join (start := 10106) (left := 335) (right := 336)
    segment10106_335 segment10441_336

private theorem segment10777_21 : check 10777 21 = true := by decide +kernel

private theorem segment10798_21 : check 10798 21 = true := by decide +kernel

private theorem segment10777_42 : check 10777 42 = true := 
  check_join (start := 10777) (left := 21) (right := 21)
    segment10777_21 segment10798_21

private theorem segment10819_21 : check 10819 21 = true := by decide +kernel

private theorem segment10840_21 : check 10840 21 = true := by decide +kernel

private theorem segment10819_42 : check 10819 42 = true := 
  check_join (start := 10819) (left := 21) (right := 21)
    segment10819_21 segment10840_21

private theorem segment10777_84 : check 10777 84 = true := 
  check_join (start := 10777) (left := 42) (right := 42)
    segment10777_42 segment10819_42

private theorem segment10861_21 : check 10861 21 = true := by decide +kernel

private theorem segment10882_21 : check 10882 21 = true := by decide +kernel

private theorem segment10861_42 : check 10861 42 = true := 
  check_join (start := 10861) (left := 21) (right := 21)
    segment10861_21 segment10882_21

private theorem segment10903_21 : check 10903 21 = true := by decide +kernel

private theorem segment10924_21 : check 10924 21 = true := by decide +kernel

private theorem segment10903_42 : check 10903 42 = true := 
  check_join (start := 10903) (left := 21) (right := 21)
    segment10903_21 segment10924_21

private theorem segment10861_84 : check 10861 84 = true := 
  check_join (start := 10861) (left := 42) (right := 42)
    segment10861_42 segment10903_42

private theorem segment10777_168 : check 10777 168 = true := 
  check_join (start := 10777) (left := 84) (right := 84)
    segment10777_84 segment10861_84

private theorem segment10945_21 : check 10945 21 = true := by decide +kernel

private theorem segment10966_21 : check 10966 21 = true := by decide +kernel

private theorem segment10945_42 : check 10945 42 = true := 
  check_join (start := 10945) (left := 21) (right := 21)
    segment10945_21 segment10966_21

private theorem segment10987_21 : check 10987 21 = true := by decide +kernel

private theorem segment11008_21 : check 11008 21 = true := by decide +kernel

private theorem segment10987_42 : check 10987 42 = true := 
  check_join (start := 10987) (left := 21) (right := 21)
    segment10987_21 segment11008_21

private theorem segment10945_84 : check 10945 84 = true := 
  check_join (start := 10945) (left := 42) (right := 42)
    segment10945_42 segment10987_42

private theorem segment11029_21 : check 11029 21 = true := by decide +kernel

private theorem segment11050_21 : check 11050 21 = true := by decide +kernel

private theorem segment11029_42 : check 11029 42 = true := 
  check_join (start := 11029) (left := 21) (right := 21)
    segment11029_21 segment11050_21

private theorem segment11071_21 : check 11071 21 = true := by decide +kernel

private theorem segment11092_21 : check 11092 21 = true := by decide +kernel

private theorem segment11071_42 : check 11071 42 = true := 
  check_join (start := 11071) (left := 21) (right := 21)
    segment11071_21 segment11092_21

private theorem segment11029_84 : check 11029 84 = true := 
  check_join (start := 11029) (left := 42) (right := 42)
    segment11029_42 segment11071_42

private theorem segment10945_168 : check 10945 168 = true := 
  check_join (start := 10945) (left := 84) (right := 84)
    segment10945_84 segment11029_84

private theorem segment10777_336 : check 10777 336 = true := 
  check_join (start := 10777) (left := 168) (right := 168)
    segment10777_168 segment10945_168

private theorem segment11113_21 : check 11113 21 = true := by decide +kernel

private theorem segment11134_21 : check 11134 21 = true := by decide +kernel

private theorem segment11113_42 : check 11113 42 = true := 
  check_join (start := 11113) (left := 21) (right := 21)
    segment11113_21 segment11134_21

private theorem segment11155_21 : check 11155 21 = true := by decide +kernel

private theorem segment11176_21 : check 11176 21 = true := by decide +kernel

private theorem segment11155_42 : check 11155 42 = true := 
  check_join (start := 11155) (left := 21) (right := 21)
    segment11155_21 segment11176_21

private theorem segment11113_84 : check 11113 84 = true := 
  check_join (start := 11113) (left := 42) (right := 42)
    segment11113_42 segment11155_42

private theorem segment11197_21 : check 11197 21 = true := by decide +kernel

private theorem segment11218_21 : check 11218 21 = true := by decide +kernel

private theorem segment11197_42 : check 11197 42 = true := 
  check_join (start := 11197) (left := 21) (right := 21)
    segment11197_21 segment11218_21

private theorem segment11239_21 : check 11239 21 = true := by decide +kernel

private theorem segment11260_21 : check 11260 21 = true := by decide +kernel

private theorem segment11239_42 : check 11239 42 = true := 
  check_join (start := 11239) (left := 21) (right := 21)
    segment11239_21 segment11260_21

private theorem segment11197_84 : check 11197 84 = true := 
  check_join (start := 11197) (left := 42) (right := 42)
    segment11197_42 segment11239_42

private theorem segment11113_168 : check 11113 168 = true := 
  check_join (start := 11113) (left := 84) (right := 84)
    segment11113_84 segment11197_84

private theorem segment11281_21 : check 11281 21 = true := by decide +kernel

private theorem segment11302_21 : check 11302 21 = true := by decide +kernel

private theorem segment11281_42 : check 11281 42 = true := 
  check_join (start := 11281) (left := 21) (right := 21)
    segment11281_21 segment11302_21

private theorem segment11323_21 : check 11323 21 = true := by decide +kernel

private theorem segment11344_21 : check 11344 21 = true := by decide +kernel

private theorem segment11323_42 : check 11323 42 = true := 
  check_join (start := 11323) (left := 21) (right := 21)
    segment11323_21 segment11344_21

private theorem segment11281_84 : check 11281 84 = true := 
  check_join (start := 11281) (left := 42) (right := 42)
    segment11281_42 segment11323_42

private theorem segment11365_21 : check 11365 21 = true := by decide +kernel

private theorem segment11386_21 : check 11386 21 = true := by decide +kernel

private theorem segment11365_42 : check 11365 42 = true := 
  check_join (start := 11365) (left := 21) (right := 21)
    segment11365_21 segment11386_21

private theorem segment11407_21 : check 11407 21 = true := by decide +kernel

private theorem segment11428_21 : check 11428 21 = true := by decide +kernel

private theorem segment11407_42 : check 11407 42 = true := 
  check_join (start := 11407) (left := 21) (right := 21)
    segment11407_21 segment11428_21

private theorem segment11365_84 : check 11365 84 = true := 
  check_join (start := 11365) (left := 42) (right := 42)
    segment11365_42 segment11407_42

private theorem segment11281_168 : check 11281 168 = true := 
  check_join (start := 11281) (left := 84) (right := 84)
    segment11281_84 segment11365_84

private theorem segment11113_336 : check 11113 336 = true := 
  check_join (start := 11113) (left := 168) (right := 168)
    segment11113_168 segment11281_168

private theorem segment10777_672 : check 10777 672 = true := 
  check_join (start := 10777) (left := 336) (right := 336)
    segment10777_336 segment11113_336

private theorem segment10106_1343 : check 10106 1343 = true := 
  check_join (start := 10106) (left := 671) (right := 672)
    segment10106_671 segment10777_672

private theorem segment11449_20 : check 11449 20 = true := by decide +kernel

private theorem segment11469_21 : check 11469 21 = true := by decide +kernel

private theorem segment11449_41 : check 11449 41 = true := 
  check_join (start := 11449) (left := 20) (right := 21)
    segment11449_20 segment11469_21

private theorem segment11490_21 : check 11490 21 = true := by decide +kernel

private theorem segment11511_21 : check 11511 21 = true := by decide +kernel

private theorem segment11490_42 : check 11490 42 = true := 
  check_join (start := 11490) (left := 21) (right := 21)
    segment11490_21 segment11511_21

private theorem segment11449_83 : check 11449 83 = true := 
  check_join (start := 11449) (left := 41) (right := 42)
    segment11449_41 segment11490_42

private theorem segment11532_21 : check 11532 21 = true := by decide +kernel

private theorem segment11553_21 : check 11553 21 = true := by decide +kernel

private theorem segment11532_42 : check 11532 42 = true := 
  check_join (start := 11532) (left := 21) (right := 21)
    segment11532_21 segment11553_21

private theorem segment11574_21 : check 11574 21 = true := by decide +kernel

private theorem segment11595_21 : check 11595 21 = true := by decide +kernel

private theorem segment11574_42 : check 11574 42 = true := 
  check_join (start := 11574) (left := 21) (right := 21)
    segment11574_21 segment11595_21

private theorem segment11532_84 : check 11532 84 = true := 
  check_join (start := 11532) (left := 42) (right := 42)
    segment11532_42 segment11574_42

private theorem segment11449_167 : check 11449 167 = true := 
  check_join (start := 11449) (left := 83) (right := 84)
    segment11449_83 segment11532_84

private theorem segment11616_21 : check 11616 21 = true := by decide +kernel

private theorem segment11637_21 : check 11637 21 = true := by decide +kernel

private theorem segment11616_42 : check 11616 42 = true := 
  check_join (start := 11616) (left := 21) (right := 21)
    segment11616_21 segment11637_21

private theorem segment11658_21 : check 11658 21 = true := by decide +kernel

private theorem segment11679_21 : check 11679 21 = true := by decide +kernel

private theorem segment11658_42 : check 11658 42 = true := 
  check_join (start := 11658) (left := 21) (right := 21)
    segment11658_21 segment11679_21

private theorem segment11616_84 : check 11616 84 = true := 
  check_join (start := 11616) (left := 42) (right := 42)
    segment11616_42 segment11658_42

private theorem segment11700_21 : check 11700 21 = true := by decide +kernel

private theorem segment11721_21 : check 11721 21 = true := by decide +kernel

private theorem segment11700_42 : check 11700 42 = true := 
  check_join (start := 11700) (left := 21) (right := 21)
    segment11700_21 segment11721_21

private theorem segment11742_21 : check 11742 21 = true := by decide +kernel

private theorem segment11763_21 : check 11763 21 = true := by decide +kernel

private theorem segment11742_42 : check 11742 42 = true := 
  check_join (start := 11742) (left := 21) (right := 21)
    segment11742_21 segment11763_21

private theorem segment11700_84 : check 11700 84 = true := 
  check_join (start := 11700) (left := 42) (right := 42)
    segment11700_42 segment11742_42

private theorem segment11616_168 : check 11616 168 = true := 
  check_join (start := 11616) (left := 84) (right := 84)
    segment11616_84 segment11700_84

private theorem segment11449_335 : check 11449 335 = true := 
  check_join (start := 11449) (left := 167) (right := 168)
    segment11449_167 segment11616_168

private theorem segment11784_21 : check 11784 21 = true := by decide +kernel

private theorem segment11805_21 : check 11805 21 = true := by decide +kernel

private theorem segment11784_42 : check 11784 42 = true := 
  check_join (start := 11784) (left := 21) (right := 21)
    segment11784_21 segment11805_21

private theorem segment11826_21 : check 11826 21 = true := by decide +kernel

private theorem segment11847_21 : check 11847 21 = true := by decide +kernel

private theorem segment11826_42 : check 11826 42 = true := 
  check_join (start := 11826) (left := 21) (right := 21)
    segment11826_21 segment11847_21

private theorem segment11784_84 : check 11784 84 = true := 
  check_join (start := 11784) (left := 42) (right := 42)
    segment11784_42 segment11826_42

private theorem segment11868_21 : check 11868 21 = true := by decide +kernel

private theorem segment11889_21 : check 11889 21 = true := by decide +kernel

private theorem segment11868_42 : check 11868 42 = true := 
  check_join (start := 11868) (left := 21) (right := 21)
    segment11868_21 segment11889_21

private theorem segment11910_21 : check 11910 21 = true := by decide +kernel

private theorem segment11931_21 : check 11931 21 = true := by decide +kernel

private theorem segment11910_42 : check 11910 42 = true := 
  check_join (start := 11910) (left := 21) (right := 21)
    segment11910_21 segment11931_21

private theorem segment11868_84 : check 11868 84 = true := 
  check_join (start := 11868) (left := 42) (right := 42)
    segment11868_42 segment11910_42

private theorem segment11784_168 : check 11784 168 = true := 
  check_join (start := 11784) (left := 84) (right := 84)
    segment11784_84 segment11868_84

private theorem segment11952_21 : check 11952 21 = true := by decide +kernel

private theorem segment11973_21 : check 11973 21 = true := by decide +kernel

private theorem segment11952_42 : check 11952 42 = true := 
  check_join (start := 11952) (left := 21) (right := 21)
    segment11952_21 segment11973_21

private theorem segment11994_21 : check 11994 21 = true := by decide +kernel

private theorem segment12015_21 : check 12015 21 = true := by decide +kernel

private theorem segment11994_42 : check 11994 42 = true := 
  check_join (start := 11994) (left := 21) (right := 21)
    segment11994_21 segment12015_21

private theorem segment11952_84 : check 11952 84 = true := 
  check_join (start := 11952) (left := 42) (right := 42)
    segment11952_42 segment11994_42

private theorem segment12036_21 : check 12036 21 = true := by decide +kernel

private theorem segment12057_21 : check 12057 21 = true := by decide +kernel

private theorem segment12036_42 : check 12036 42 = true := 
  check_join (start := 12036) (left := 21) (right := 21)
    segment12036_21 segment12057_21

private theorem segment12078_21 : check 12078 21 = true := by decide +kernel

private theorem segment12099_21 : check 12099 21 = true := by decide +kernel

private theorem segment12078_42 : check 12078 42 = true := 
  check_join (start := 12078) (left := 21) (right := 21)
    segment12078_21 segment12099_21

private theorem segment12036_84 : check 12036 84 = true := 
  check_join (start := 12036) (left := 42) (right := 42)
    segment12036_42 segment12078_42

private theorem segment11952_168 : check 11952 168 = true := 
  check_join (start := 11952) (left := 84) (right := 84)
    segment11952_84 segment12036_84

private theorem segment11784_336 : check 11784 336 = true := 
  check_join (start := 11784) (left := 168) (right := 168)
    segment11784_168 segment11952_168

private theorem segment11449_671 : check 11449 671 = true := 
  check_join (start := 11449) (left := 335) (right := 336)
    segment11449_335 segment11784_336

private theorem segment12120_21 : check 12120 21 = true := by decide +kernel

private theorem segment12141_21 : check 12141 21 = true := by decide +kernel

private theorem segment12120_42 : check 12120 42 = true := 
  check_join (start := 12120) (left := 21) (right := 21)
    segment12120_21 segment12141_21

private theorem segment12162_21 : check 12162 21 = true := by decide +kernel

private theorem segment12183_21 : check 12183 21 = true := by decide +kernel

private theorem segment12162_42 : check 12162 42 = true := 
  check_join (start := 12162) (left := 21) (right := 21)
    segment12162_21 segment12183_21

private theorem segment12120_84 : check 12120 84 = true := 
  check_join (start := 12120) (left := 42) (right := 42)
    segment12120_42 segment12162_42

private theorem segment12204_21 : check 12204 21 = true := by decide +kernel

private theorem segment12225_21 : check 12225 21 = true := by decide +kernel

private theorem segment12204_42 : check 12204 42 = true := 
  check_join (start := 12204) (left := 21) (right := 21)
    segment12204_21 segment12225_21

private theorem segment12246_21 : check 12246 21 = true := by decide +kernel

private theorem segment12267_21 : check 12267 21 = true := by decide +kernel

private theorem segment12246_42 : check 12246 42 = true := 
  check_join (start := 12246) (left := 21) (right := 21)
    segment12246_21 segment12267_21

private theorem segment12204_84 : check 12204 84 = true := 
  check_join (start := 12204) (left := 42) (right := 42)
    segment12204_42 segment12246_42

private theorem segment12120_168 : check 12120 168 = true := 
  check_join (start := 12120) (left := 84) (right := 84)
    segment12120_84 segment12204_84

private theorem segment12288_21 : check 12288 21 = true := by decide +kernel

private theorem segment12309_21 : check 12309 21 = true := by decide +kernel

private theorem segment12288_42 : check 12288 42 = true := 
  check_join (start := 12288) (left := 21) (right := 21)
    segment12288_21 segment12309_21

private theorem segment12330_21 : check 12330 21 = true := by decide +kernel

private theorem segment12351_21 : check 12351 21 = true := by decide +kernel

private theorem segment12330_42 : check 12330 42 = true := 
  check_join (start := 12330) (left := 21) (right := 21)
    segment12330_21 segment12351_21

private theorem segment12288_84 : check 12288 84 = true := 
  check_join (start := 12288) (left := 42) (right := 42)
    segment12288_42 segment12330_42

private theorem segment12372_21 : check 12372 21 = true := by decide +kernel

private theorem segment12393_21 : check 12393 21 = true := by decide +kernel

private theorem segment12372_42 : check 12372 42 = true := 
  check_join (start := 12372) (left := 21) (right := 21)
    segment12372_21 segment12393_21

private theorem segment12414_21 : check 12414 21 = true := by decide +kernel

private theorem segment12435_21 : check 12435 21 = true := by decide +kernel

private theorem segment12414_42 : check 12414 42 = true := 
  check_join (start := 12414) (left := 21) (right := 21)
    segment12414_21 segment12435_21

private theorem segment12372_84 : check 12372 84 = true := 
  check_join (start := 12372) (left := 42) (right := 42)
    segment12372_42 segment12414_42

private theorem segment12288_168 : check 12288 168 = true := 
  check_join (start := 12288) (left := 84) (right := 84)
    segment12288_84 segment12372_84

private theorem segment12120_336 : check 12120 336 = true := 
  check_join (start := 12120) (left := 168) (right := 168)
    segment12120_168 segment12288_168

private theorem segment12456_21 : check 12456 21 = true := by decide +kernel

private theorem segment12477_21 : check 12477 21 = true := by decide +kernel

private theorem segment12456_42 : check 12456 42 = true := 
  check_join (start := 12456) (left := 21) (right := 21)
    segment12456_21 segment12477_21

private theorem segment12498_21 : check 12498 21 = true := by decide +kernel

private theorem segment12519_21 : check 12519 21 = true := by decide +kernel

private theorem segment12498_42 : check 12498 42 = true := 
  check_join (start := 12498) (left := 21) (right := 21)
    segment12498_21 segment12519_21

private theorem segment12456_84 : check 12456 84 = true := 
  check_join (start := 12456) (left := 42) (right := 42)
    segment12456_42 segment12498_42

private theorem segment12540_21 : check 12540 21 = true := by decide +kernel

private theorem segment12561_21 : check 12561 21 = true := by decide +kernel

private theorem segment12540_42 : check 12540 42 = true := 
  check_join (start := 12540) (left := 21) (right := 21)
    segment12540_21 segment12561_21

private theorem segment12582_21 : check 12582 21 = true := by decide +kernel

private theorem segment12603_21 : check 12603 21 = true := by decide +kernel

private theorem segment12582_42 : check 12582 42 = true := 
  check_join (start := 12582) (left := 21) (right := 21)
    segment12582_21 segment12603_21

private theorem segment12540_84 : check 12540 84 = true := 
  check_join (start := 12540) (left := 42) (right := 42)
    segment12540_42 segment12582_42

private theorem segment12456_168 : check 12456 168 = true := 
  check_join (start := 12456) (left := 84) (right := 84)
    segment12456_84 segment12540_84

private theorem segment12624_21 : check 12624 21 = true := by decide +kernel

private theorem segment12645_21 : check 12645 21 = true := by decide +kernel

private theorem segment12624_42 : check 12624 42 = true := 
  check_join (start := 12624) (left := 21) (right := 21)
    segment12624_21 segment12645_21

private theorem segment12666_21 : check 12666 21 = true := by decide +kernel

private theorem segment12687_21 : check 12687 21 = true := by decide +kernel

private theorem segment12666_42 : check 12666 42 = true := 
  check_join (start := 12666) (left := 21) (right := 21)
    segment12666_21 segment12687_21

private theorem segment12624_84 : check 12624 84 = true := 
  check_join (start := 12624) (left := 42) (right := 42)
    segment12624_42 segment12666_42

private theorem segment12708_21 : check 12708 21 = true := by decide +kernel

private theorem segment12729_21 : check 12729 21 = true := by decide +kernel

private theorem segment12708_42 : check 12708 42 = true := 
  check_join (start := 12708) (left := 21) (right := 21)
    segment12708_21 segment12729_21

private theorem segment12750_21 : check 12750 21 = true := by decide +kernel

private theorem segment12771_21 : check 12771 21 = true := by decide +kernel

private theorem segment12750_42 : check 12750 42 = true := 
  check_join (start := 12750) (left := 21) (right := 21)
    segment12750_21 segment12771_21

private theorem segment12708_84 : check 12708 84 = true := 
  check_join (start := 12708) (left := 42) (right := 42)
    segment12708_42 segment12750_42

private theorem segment12624_168 : check 12624 168 = true := 
  check_join (start := 12624) (left := 84) (right := 84)
    segment12624_84 segment12708_84

private theorem segment12456_336 : check 12456 336 = true := 
  check_join (start := 12456) (left := 168) (right := 168)
    segment12456_168 segment12624_168

private theorem segment12120_672 : check 12120 672 = true := 
  check_join (start := 12120) (left := 336) (right := 336)
    segment12120_336 segment12456_336

private theorem segment11449_1343 : check 11449 1343 = true := 
  check_join (start := 11449) (left := 671) (right := 672)
    segment11449_671 segment12120_672

private theorem segment10106_2686 : check 10106 2686 = true := 
  check_join (start := 10106) (left := 1343) (right := 1343)
    segment10106_1343 segment11449_1343

private theorem segment7420_5372 : check 7420 5372 = true := 
  check_join (start := 7420) (left := 2686) (right := 2686)
    segment7420_2686 segment10106_2686

private theorem segment2048_10744 : check 2048 10744 = true := 
  check_join (start := 2048) (left := 5372) (right := 5372)
    segment2048_5372 segment7420_5372

theorem checked_2048_10744 : check 2048 10744 = true := segment2048_10744

end OppermannP2.HalfJoint.FirstClamped.RefinedQuotes
