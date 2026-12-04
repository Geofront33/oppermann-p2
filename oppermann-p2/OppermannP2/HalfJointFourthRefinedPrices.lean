import OppermannP2.HalfJointRefinedFamilyPrices

namespace OppermannP2.HalfJoint.FourthRefined

open RefinedFamily LegendreP2.FiniteSieve.BuchstabRead

set_option Elab.async false
set_option maxRecDepth 50000
set_option maxHeartbeats 0

def geometry : Geometry := ⟨3086,by decide⟩

def picked (k : ℕ) : ℕ :=
  if k < 2724 then
    if k < 2384 then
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
          if k < 2340 then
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
              if k < 2328 then
                if k < 2324 then
                  68
                else
                  69
              else
                if k < 2332 then
                  70
                else
                  if k < 2336 then
                    71
                  else
                    72
          else
            if k < 2360 then
              if k < 2348 then
                if k < 2344 then
                  73
                else
                  74
              else
                if k < 2352 then
                  75
                else
                  if k < 2356 then
                    76
                  else
                    77
            else
              if k < 2372 then
                if k < 2364 then
                  78
                else
                  if k < 2368 then
                    79
                  else
                    80
              else
                if k < 2376 then
                  81
                else
                  if k < 2380 then
                    82
                  else
                    83
    else
      if k < 2552 then
        if k < 2468 then
          if k < 2424 then
            if k < 2404 then
              if k < 2392 then
                if k < 2388 then
                  84
                else
                  85
              else
                if k < 2396 then
                  86
                else
                  if k < 2400 then
                    87
                  else
                    88
            else
              if k < 2412 then
                if k < 2408 then
                  89
                else
                  90
              else
                if k < 2416 then
                  91
                else
                  if k < 2420 then
                    92
                  else
                    93
          else
            if k < 2444 then
              if k < 2432 then
                if k < 2428 then
                  94
                else
                  95
              else
                if k < 2436 then
                  96
                else
                  if k < 2440 then
                    97
                  else
                    98
            else
              if k < 2456 then
                if k < 2448 then
                  99
                else
                  if k < 2452 then
                    100
                  else
                    101
              else
                if k < 2460 then
                  102
                else
                  if k < 2464 then
                    103
                  else
                    104
        else
          if k < 2508 then
            if k < 2488 then
              if k < 2476 then
                if k < 2472 then
                  105
                else
                  106
              else
                if k < 2480 then
                  107
                else
                  if k < 2484 then
                    108
                  else
                    109
            else
              if k < 2496 then
                if k < 2492 then
                  110
                else
                  111
              else
                if k < 2500 then
                  112
                else
                  if k < 2504 then
                    113
                  else
                    114
          else
            if k < 2528 then
              if k < 2516 then
                if k < 2512 then
                  115
                else
                  116
              else
                if k < 2520 then
                  117
                else
                  if k < 2524 then
                    118
                  else
                    119
            else
              if k < 2540 then
                if k < 2532 then
                  120
                else
                  if k < 2536 then
                    121
                  else
                    122
              else
                if k < 2544 then
                  123
                else
                  if k < 2548 then
                    124
                  else
                    125
      else
        if k < 2636 then
          if k < 2592 then
            if k < 2572 then
              if k < 2560 then
                if k < 2556 then
                  126
                else
                  127
              else
                if k < 2564 then
                  128
                else
                  if k < 2568 then
                    129
                  else
                    130
            else
              if k < 2580 then
                if k < 2576 then
                  131
                else
                  132
              else
                if k < 2584 then
                  133
                else
                  if k < 2588 then
                    134
                  else
                    135
          else
            if k < 2612 then
              if k < 2600 then
                if k < 2596 then
                  136
                else
                  137
              else
                if k < 2604 then
                  138
                else
                  if k < 2608 then
                    139
                  else
                    140
            else
              if k < 2624 then
                if k < 2616 then
                  141
                else
                  if k < 2620 then
                    142
                  else
                    143
              else
                if k < 2628 then
                  144
                else
                  if k < 2632 then
                    145
                  else
                    146
        else
          if k < 2680 then
            if k < 2656 then
              if k < 2644 then
                if k < 2640 then
                  147
                else
                  148
              else
                if k < 2648 then
                  149
                else
                  if k < 2652 then
                    150
                  else
                    151
            else
              if k < 2668 then
                if k < 2660 then
                  152
                else
                  if k < 2664 then
                    153
                  else
                    154
              else
                if k < 2672 then
                  155
                else
                  if k < 2676 then
                    156
                  else
                    157
          else
            if k < 2700 then
              if k < 2688 then
                if k < 2684 then
                  158
                else
                  159
              else
                if k < 2692 then
                  160
                else
                  if k < 2696 then
                    161
                  else
                    162
            else
              if k < 2712 then
                if k < 2704 then
                  163
                else
                  if k < 2708 then
                    164
                  else
                    165
              else
                if k < 2716 then
                  166
                else
                  if k < 2720 then
                    167
                  else
                    168
  else
    if k < 3064 then
      if k < 2892 then
        if k < 2808 then
          if k < 2764 then
            if k < 2744 then
              if k < 2732 then
                if k < 2728 then
                  169
                else
                  170
              else
                if k < 2736 then
                  171
                else
                  if k < 2740 then
                    172
                  else
                    173
            else
              if k < 2752 then
                if k < 2748 then
                  174
                else
                  175
              else
                if k < 2756 then
                  176
                else
                  if k < 2760 then
                    177
                  else
                    178
          else
            if k < 2784 then
              if k < 2772 then
                if k < 2768 then
                  179
                else
                  180
              else
                if k < 2776 then
                  181
                else
                  if k < 2780 then
                    182
                  else
                    183
            else
              if k < 2796 then
                if k < 2788 then
                  184
                else
                  if k < 2792 then
                    185
                  else
                    186
              else
                if k < 2800 then
                  187
                else
                  if k < 2804 then
                    188
                  else
                    189
        else
          if k < 2848 then
            if k < 2828 then
              if k < 2816 then
                if k < 2812 then
                  190
                else
                  191
              else
                if k < 2820 then
                  192
                else
                  if k < 2824 then
                    193
                  else
                    194
            else
              if k < 2836 then
                if k < 2832 then
                  195
                else
                  196
              else
                if k < 2840 then
                  197
                else
                  if k < 2844 then
                    198
                  else
                    199
          else
            if k < 2868 then
              if k < 2856 then
                if k < 2852 then
                  200
                else
                  201
              else
                if k < 2860 then
                  202
                else
                  if k < 2864 then
                    203
                  else
                    204
            else
              if k < 2880 then
                if k < 2872 then
                  205
                else
                  if k < 2876 then
                    206
                  else
                    207
              else
                if k < 2884 then
                  208
                else
                  if k < 2888 then
                    209
                  else
                    210
      else
        if k < 2976 then
          if k < 2932 then
            if k < 2912 then
              if k < 2900 then
                if k < 2896 then
                  211
                else
                  212
              else
                if k < 2904 then
                  213
                else
                  if k < 2908 then
                    214
                  else
                    215
            else
              if k < 2920 then
                if k < 2916 then
                  216
                else
                  217
              else
                if k < 2924 then
                  218
                else
                  if k < 2928 then
                    219
                  else
                    220
          else
            if k < 2952 then
              if k < 2940 then
                if k < 2936 then
                  221
                else
                  222
              else
                if k < 2944 then
                  223
                else
                  if k < 2948 then
                    224
                  else
                    225
            else
              if k < 2964 then
                if k < 2956 then
                  226
                else
                  if k < 2960 then
                    227
                  else
                    228
              else
                if k < 2968 then
                  229
                else
                  if k < 2972 then
                    230
                  else
                    231
        else
          if k < 3020 then
            if k < 2996 then
              if k < 2984 then
                if k < 2980 then
                  232
                else
                  233
              else
                if k < 2988 then
                  234
                else
                  if k < 2992 then
                    235
                  else
                    236
            else
              if k < 3008 then
                if k < 3000 then
                  237
                else
                  if k < 3004 then
                    238
                  else
                    239
              else
                if k < 3012 then
                  240
                else
                  if k < 3016 then
                    241
                  else
                    242
          else
            if k < 3040 then
              if k < 3028 then
                if k < 3024 then
                  243
                else
                  244
              else
                if k < 3032 then
                  245
                else
                  if k < 3036 then
                    246
                  else
                    247
            else
              if k < 3052 then
                if k < 3044 then
                  248
                else
                  if k < 3048 then
                    249
                  else
                    250
              else
                if k < 3056 then
                  251
                else
                  if k < 3060 then
                    252
                  else
                    253
    else
      if k < 3232 then
        if k < 3148 then
          if k < 3104 then
            if k < 3084 then
              if k < 3072 then
                if k < 3068 then
                  254
                else
                  255
              else
                if k < 3076 then
                  256
                else
                  if k < 3080 then
                    257
                  else
                    258
            else
              if k < 3092 then
                if k < 3088 then
                  259
                else
                  260
              else
                if k < 3096 then
                  261
                else
                  if k < 3100 then
                    262
                  else
                    263
          else
            if k < 3124 then
              if k < 3112 then
                if k < 3108 then
                  264
                else
                  265
              else
                if k < 3116 then
                  266
                else
                  if k < 3120 then
                    267
                  else
                    268
            else
              if k < 3136 then
                if k < 3128 then
                  269
                else
                  if k < 3132 then
                    270
                  else
                    271
              else
                if k < 3140 then
                  272
                else
                  if k < 3144 then
                    273
                  else
                    274
        else
          if k < 3188 then
            if k < 3168 then
              if k < 3156 then
                if k < 3152 then
                  275
                else
                  276
              else
                if k < 3160 then
                  277
                else
                  if k < 3164 then
                    278
                  else
                    279
            else
              if k < 3176 then
                if k < 3172 then
                  280
                else
                  281
              else
                if k < 3180 then
                  282
                else
                  if k < 3184 then
                    283
                  else
                    284
          else
            if k < 3208 then
              if k < 3196 then
                if k < 3192 then
                  285
                else
                  286
              else
                if k < 3200 then
                  287
                else
                  if k < 3204 then
                    288
                  else
                    289
            else
              if k < 3220 then
                if k < 3212 then
                  290
                else
                  if k < 3216 then
                    291
                  else
                    292
              else
                if k < 3224 then
                  293
                else
                  if k < 3228 then
                    294
                  else
                    295
      else
        if k < 3316 then
          if k < 3272 then
            if k < 3252 then
              if k < 3240 then
                if k < 3236 then
                  296
                else
                  297
              else
                if k < 3244 then
                  298
                else
                  if k < 3248 then
                    299
                  else
                    300
            else
              if k < 3260 then
                if k < 3256 then
                  301
                else
                  302
              else
                if k < 3264 then
                  303
                else
                  if k < 3268 then
                    304
                  else
                    305
          else
            if k < 3292 then
              if k < 3280 then
                if k < 3276 then
                  306
                else
                  307
              else
                if k < 3284 then
                  308
                else
                  if k < 3288 then
                    309
                  else
                    310
            else
              if k < 3304 then
                if k < 3296 then
                  311
                else
                  if k < 3300 then
                    312
                  else
                    313
              else
                if k < 3308 then
                  314
                else
                  if k < 3312 then
                    315
                  else
                    316
        else
          if k < 4060 then
            if k < 3456 then
              if k < 3324 then
                if k < 3320 then
                  317
                else
                  318
              else
                if k < 3328 then
                  319
                else
                  if k < 3392 then
                    320
                  else
                    321
            else
              if k < 3648 then
                if k < 3520 then
                  322
                else
                  if k < 3584 then
                    323
                  else
                    324
              else
                if k < 3712 then
                  325
                else
                  if k < 3868 then
                    326
                  else
                    325
          else
            if k < 5020 then
              if k < 4444 then
                if k < 4252 then
                  324
                else
                  323
              else
                if k < 4636 then
                  322
                else
                  if k < 4828 then
                    321
                  else
                    320
            else
              if k < 5924 then
                if k < 5312 then
                  319
                else
                  if k < 5648 then
                    351
                  else
                    264
              else
                if k < 6452 then
                  351
                else
                  if k < 10908 then
                    176
                  else
                    0

def quotes : Words := refinedFeeQuotes% "joint-13384-refined-fees.bin",11128

def price (k : ℕ) : ℕ := quotes.cell (k-2048)

noncomputable abbrev feeCheck := check geometry 13512 picked price

end OppermannP2.HalfJoint.FourthRefined
