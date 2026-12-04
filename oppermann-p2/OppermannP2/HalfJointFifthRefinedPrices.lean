import OppermannP2.HalfJointRefinedFamilyPrices

namespace OppermannP2.HalfJoint.FifthRefined

open RefinedFamily LegendreP2.FiniteSieve.BuchstabRead

set_option Elab.async false
set_option maxRecDepth 50000
set_option maxHeartbeats 0

def geometry : Geometry := ⟨3054,by decide⟩

def picked (k : ℕ) : ℕ :=
  if k < 2728 then
    if k < 2388 then
      if k < 2216 then
        if k < 2132 then
          if k < 2088 then
            if k < 2068 then
              if k < 2056 then
                if k < 2052 then
                  0
                else
                  1
              else
                if k < 2060 then
                  2
                else
                  if k < 2064 then
                    3
                  else
                    4
            else
              if k < 2076 then
                if k < 2072 then
                  5
                else
                  6
              else
                if k < 2080 then
                  7
                else
                  if k < 2084 then
                    8
                  else
                    9
          else
            if k < 2108 then
              if k < 2096 then
                if k < 2092 then
                  10
                else
                  11
              else
                if k < 2100 then
                  12
                else
                  if k < 2104 then
                    13
                  else
                    14
            else
              if k < 2120 then
                if k < 2112 then
                  15
                else
                  if k < 2116 then
                    16
                  else
                    17
              else
                if k < 2124 then
                  18
                else
                  if k < 2128 then
                    19
                  else
                    20
        else
          if k < 2172 then
            if k < 2152 then
              if k < 2140 then
                if k < 2136 then
                  21
                else
                  22
              else
                if k < 2144 then
                  23
                else
                  if k < 2148 then
                    24
                  else
                    25
            else
              if k < 2160 then
                if k < 2156 then
                  26
                else
                  27
              else
                if k < 2164 then
                  28
                else
                  if k < 2168 then
                    29
                  else
                    30
          else
            if k < 2192 then
              if k < 2180 then
                if k < 2176 then
                  31
                else
                  32
              else
                if k < 2184 then
                  33
                else
                  if k < 2188 then
                    34
                  else
                    35
            else
              if k < 2204 then
                if k < 2196 then
                  36
                else
                  if k < 2200 then
                    37
                  else
                    38
              else
                if k < 2208 then
                  39
                else
                  if k < 2212 then
                    40
                  else
                    41
      else
        if k < 2300 then
          if k < 2256 then
            if k < 2236 then
              if k < 2224 then
                if k < 2220 then
                  42
                else
                  43
              else
                if k < 2228 then
                  44
                else
                  if k < 2232 then
                    45
                  else
                    46
            else
              if k < 2244 then
                if k < 2240 then
                  47
                else
                  48
              else
                if k < 2248 then
                  49
                else
                  if k < 2252 then
                    50
                  else
                    51
          else
            if k < 2276 then
              if k < 2264 then
                if k < 2260 then
                  52
                else
                  53
              else
                if k < 2268 then
                  54
                else
                  if k < 2272 then
                    55
                  else
                    56
            else
              if k < 2288 then
                if k < 2280 then
                  57
                else
                  if k < 2284 then
                    58
                  else
                    59
              else
                if k < 2292 then
                  60
                else
                  if k < 2296 then
                    61
                  else
                    62
        else
          if k < 2344 then
            if k < 2320 then
              if k < 2308 then
                if k < 2304 then
                  63
                else
                  64
              else
                if k < 2312 then
                  65
                else
                  if k < 2316 then
                    66
                  else
                    67
            else
              if k < 2332 then
                if k < 2324 then
                  68
                else
                  if k < 2328 then
                    69
                  else
                    70
              else
                if k < 2336 then
                  71
                else
                  if k < 2340 then
                    72
                  else
                    73
          else
            if k < 2364 then
              if k < 2352 then
                if k < 2348 then
                  74
                else
                  75
              else
                if k < 2356 then
                  76
                else
                  if k < 2360 then
                    77
                  else
                    78
            else
              if k < 2376 then
                if k < 2368 then
                  79
                else
                  if k < 2372 then
                    80
                  else
                    81
              else
                if k < 2380 then
                  82
                else
                  if k < 2384 then
                    83
                  else
                    84
    else
      if k < 2556 then
        if k < 2472 then
          if k < 2428 then
            if k < 2408 then
              if k < 2396 then
                if k < 2392 then
                  85
                else
                  86
              else
                if k < 2400 then
                  87
                else
                  if k < 2404 then
                    88
                  else
                    89
            else
              if k < 2416 then
                if k < 2412 then
                  90
                else
                  91
              else
                if k < 2420 then
                  92
                else
                  if k < 2424 then
                    93
                  else
                    94
          else
            if k < 2448 then
              if k < 2436 then
                if k < 2432 then
                  95
                else
                  96
              else
                if k < 2440 then
                  97
                else
                  if k < 2444 then
                    98
                  else
                    99
            else
              if k < 2460 then
                if k < 2452 then
                  100
                else
                  if k < 2456 then
                    101
                  else
                    102
              else
                if k < 2464 then
                  103
                else
                  if k < 2468 then
                    104
                  else
                    105
        else
          if k < 2512 then
            if k < 2492 then
              if k < 2480 then
                if k < 2476 then
                  106
                else
                  107
              else
                if k < 2484 then
                  108
                else
                  if k < 2488 then
                    109
                  else
                    110
            else
              if k < 2500 then
                if k < 2496 then
                  111
                else
                  112
              else
                if k < 2504 then
                  113
                else
                  if k < 2508 then
                    114
                  else
                    115
          else
            if k < 2532 then
              if k < 2520 then
                if k < 2516 then
                  116
                else
                  117
              else
                if k < 2524 then
                  118
                else
                  if k < 2528 then
                    119
                  else
                    120
            else
              if k < 2544 then
                if k < 2536 then
                  121
                else
                  if k < 2540 then
                    122
                  else
                    123
              else
                if k < 2548 then
                  124
                else
                  if k < 2552 then
                    125
                  else
                    126
      else
        if k < 2640 then
          if k < 2596 then
            if k < 2576 then
              if k < 2564 then
                if k < 2560 then
                  127
                else
                  128
              else
                if k < 2568 then
                  129
                else
                  if k < 2572 then
                    130
                  else
                    131
            else
              if k < 2584 then
                if k < 2580 then
                  132
                else
                  133
              else
                if k < 2588 then
                  134
                else
                  if k < 2592 then
                    135
                  else
                    136
          else
            if k < 2616 then
              if k < 2604 then
                if k < 2600 then
                  137
                else
                  138
              else
                if k < 2608 then
                  139
                else
                  if k < 2612 then
                    140
                  else
                    141
            else
              if k < 2628 then
                if k < 2620 then
                  142
                else
                  if k < 2624 then
                    143
                  else
                    144
              else
                if k < 2632 then
                  145
                else
                  if k < 2636 then
                    146
                  else
                    147
        else
          if k < 2684 then
            if k < 2660 then
              if k < 2648 then
                if k < 2644 then
                  148
                else
                  149
              else
                if k < 2652 then
                  150
                else
                  if k < 2656 then
                    151
                  else
                    152
            else
              if k < 2672 then
                if k < 2664 then
                  153
                else
                  if k < 2668 then
                    154
                  else
                    155
              else
                if k < 2676 then
                  156
                else
                  if k < 2680 then
                    157
                  else
                    158
          else
            if k < 2704 then
              if k < 2692 then
                if k < 2688 then
                  159
                else
                  160
              else
                if k < 2696 then
                  161
                else
                  if k < 2700 then
                    162
                  else
                    163
            else
              if k < 2716 then
                if k < 2708 then
                  164
                else
                  if k < 2712 then
                    165
                  else
                    166
              else
                if k < 2720 then
                  167
                else
                  if k < 2724 then
                    168
                  else
                    169
  else
    if k < 3068 then
      if k < 2896 then
        if k < 2812 then
          if k < 2768 then
            if k < 2748 then
              if k < 2736 then
                if k < 2732 then
                  170
                else
                  171
              else
                if k < 2740 then
                  172
                else
                  if k < 2744 then
                    173
                  else
                    174
            else
              if k < 2756 then
                if k < 2752 then
                  175
                else
                  176
              else
                if k < 2760 then
                  177
                else
                  if k < 2764 then
                    178
                  else
                    179
          else
            if k < 2788 then
              if k < 2776 then
                if k < 2772 then
                  180
                else
                  181
              else
                if k < 2780 then
                  182
                else
                  if k < 2784 then
                    183
                  else
                    184
            else
              if k < 2800 then
                if k < 2792 then
                  185
                else
                  if k < 2796 then
                    186
                  else
                    187
              else
                if k < 2804 then
                  188
                else
                  if k < 2808 then
                    189
                  else
                    190
        else
          if k < 2852 then
            if k < 2832 then
              if k < 2820 then
                if k < 2816 then
                  191
                else
                  192
              else
                if k < 2824 then
                  193
                else
                  if k < 2828 then
                    194
                  else
                    195
            else
              if k < 2840 then
                if k < 2836 then
                  196
                else
                  197
              else
                if k < 2844 then
                  198
                else
                  if k < 2848 then
                    199
                  else
                    200
          else
            if k < 2872 then
              if k < 2860 then
                if k < 2856 then
                  201
                else
                  202
              else
                if k < 2864 then
                  203
                else
                  if k < 2868 then
                    204
                  else
                    205
            else
              if k < 2884 then
                if k < 2876 then
                  206
                else
                  if k < 2880 then
                    207
                  else
                    208
              else
                if k < 2888 then
                  209
                else
                  if k < 2892 then
                    210
                  else
                    211
      else
        if k < 2980 then
          if k < 2936 then
            if k < 2916 then
              if k < 2904 then
                if k < 2900 then
                  212
                else
                  213
              else
                if k < 2908 then
                  214
                else
                  if k < 2912 then
                    215
                  else
                    216
            else
              if k < 2924 then
                if k < 2920 then
                  217
                else
                  218
              else
                if k < 2928 then
                  219
                else
                  if k < 2932 then
                    220
                  else
                    221
          else
            if k < 2956 then
              if k < 2944 then
                if k < 2940 then
                  222
                else
                  223
              else
                if k < 2948 then
                  224
                else
                  if k < 2952 then
                    225
                  else
                    226
            else
              if k < 2968 then
                if k < 2960 then
                  227
                else
                  if k < 2964 then
                    228
                  else
                    229
              else
                if k < 2972 then
                  230
                else
                  if k < 2976 then
                    231
                  else
                    232
        else
          if k < 3024 then
            if k < 3000 then
              if k < 2988 then
                if k < 2984 then
                  233
                else
                  234
              else
                if k < 2992 then
                  235
                else
                  if k < 2996 then
                    236
                  else
                    237
            else
              if k < 3012 then
                if k < 3004 then
                  238
                else
                  if k < 3008 then
                    239
                  else
                    240
              else
                if k < 3016 then
                  241
                else
                  if k < 3020 then
                    242
                  else
                    243
          else
            if k < 3044 then
              if k < 3032 then
                if k < 3028 then
                  244
                else
                  245
              else
                if k < 3036 then
                  246
                else
                  if k < 3040 then
                    247
                  else
                    248
            else
              if k < 3056 then
                if k < 3048 then
                  249
                else
                  if k < 3052 then
                    250
                  else
                    251
              else
                if k < 3060 then
                  252
                else
                  if k < 3064 then
                    253
                  else
                    254
    else
      if k < 3240 then
        if k < 3152 then
          if k < 3108 then
            if k < 3088 then
              if k < 3076 then
                if k < 3072 then
                  255
                else
                  256
              else
                if k < 3080 then
                  257
                else
                  if k < 3084 then
                    258
                  else
                    259
            else
              if k < 3096 then
                if k < 3092 then
                  260
                else
                  261
              else
                if k < 3100 then
                  262
                else
                  if k < 3104 then
                    263
                  else
                    264
          else
            if k < 3128 then
              if k < 3116 then
                if k < 3112 then
                  265
                else
                  266
              else
                if k < 3120 then
                  267
                else
                  if k < 3124 then
                    268
                  else
                    269
            else
              if k < 3140 then
                if k < 3132 then
                  270
                else
                  if k < 3136 then
                    271
                  else
                    272
              else
                if k < 3144 then
                  273
                else
                  if k < 3148 then
                    274
                  else
                    275
        else
          if k < 3196 then
            if k < 3172 then
              if k < 3160 then
                if k < 3156 then
                  276
                else
                  277
              else
                if k < 3164 then
                  278
                else
                  if k < 3168 then
                    279
                  else
                    280
            else
              if k < 3184 then
                if k < 3176 then
                  281
                else
                  if k < 3180 then
                    282
                  else
                    283
              else
                if k < 3188 then
                  284
                else
                  if k < 3192 then
                    285
                  else
                    286
          else
            if k < 3216 then
              if k < 3204 then
                if k < 3200 then
                  287
                else
                  288
              else
                if k < 3208 then
                  289
                else
                  if k < 3212 then
                    290
                  else
                    291
            else
              if k < 3228 then
                if k < 3220 then
                  292
                else
                  if k < 3224 then
                    293
                  else
                    294
              else
                if k < 3232 then
                  295
                else
                  if k < 3236 then
                    296
                  else
                    297
      else
        if k < 3324 then
          if k < 3280 then
            if k < 3260 then
              if k < 3248 then
                if k < 3244 then
                  298
                else
                  299
              else
                if k < 3252 then
                  300
                else
                  if k < 3256 then
                    301
                  else
                    302
            else
              if k < 3268 then
                if k < 3264 then
                  303
                else
                  304
              else
                if k < 3272 then
                  305
                else
                  if k < 3276 then
                    306
                  else
                    307
          else
            if k < 3300 then
              if k < 3288 then
                if k < 3284 then
                  308
                else
                  309
              else
                if k < 3292 then
                  310
                else
                  if k < 3296 then
                    311
                  else
                    312
            else
              if k < 3312 then
                if k < 3304 then
                  313
                else
                  if k < 3308 then
                    314
                  else
                    315
              else
                if k < 3316 then
                  316
                else
                  if k < 3320 then
                    317
                  else
                    318
        else
          if k < 4188 then
            if k < 3584 then
              if k < 3392 then
                if k < 3328 then
                  319
                else
                  320
              else
                if k < 3456 then
                  321
                else
                  if k < 3520 then
                    322
                  else
                    323
            else
              if k < 3776 then
                if k < 3648 then
                  324
                else
                  if k < 3712 then
                    325
                  else
                    326
              else
                if k < 3804 then
                  327
                else
                  if k < 3996 then
                    326
                  else
                    325
          else
            if k < 5148 then
              if k < 4572 then
                if k < 4380 then
                  324
                else
                  323
              else
                if k < 4764 then
                  322
                else
                  if k < 4956 then
                    321
                  else
                    320
            else
              if k < 6052 then
                if k < 5312 then
                  319
                else
                  if k < 5776 then
                    351
                  else
                    264
              else
                if k < 6580 then
                  351
                else
                  if k < 11036 then
                    176
                  else
                    0

def quotes : Words := refinedFeeQuotes% "joint-13512-refined-fees.bin",11256

def price (k : ℕ) : ℕ := quotes.cell (k-2048)

noncomputable abbrev feeCheck := check geometry 13640 picked price

end OppermannP2.HalfJoint.FifthRefined
