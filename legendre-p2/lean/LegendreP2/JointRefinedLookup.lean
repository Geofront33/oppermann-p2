module

public import LegendreP2.JointRefinedColumns00
public import LegendreP2.JointRefinedColumns01
public import LegendreP2.JointRefinedColumns02
public import LegendreP2.JointRefinedColumns03
public import LegendreP2.JointRefinedColumns04
public import LegendreP2.JointRefinedColumns05
public import LegendreP2.JointRefinedColumns06
public import LegendreP2.JointRefinedColumns07
public import LegendreP2.JointRefinedColumns08
public import LegendreP2.JointRefinedColumns09
public import LegendreP2.JointRefinedColumns10
public import LegendreP2.JointRefinedColumns11
public import LegendreP2.JointRefinedColumns12
public import LegendreP2.JointRefinedColumns13
public import LegendreP2.JointRefinedColumns14
public import LegendreP2.JointRefinedColumns15
public import LegendreP2.JointRefinedColumns16
public import LegendreP2.JointRefinedColumns17
public import LegendreP2.JointRefinedColumns18
public import LegendreP2.JointRefinedColumns19
public import LegendreP2.JointRefinedColumns20
public import LegendreP2.JointRefinedColumns21
public import LegendreP2.JointRefinedColumns22
public import LegendreP2.JointRefinedColumns23
public import LegendreP2.JointRefinedColumns24

@[expose] public section

namespace LegendreP2.Joint.Packed.Refined
open FiniteSieve
open BuchstabRead (Words)
set_option maxRecDepth 50000
set_option maxHeartbeats 0
set_option exponentiation.threshold 100000
noncomputable section
noncomputable def snapshotPart0 : ℕ→State
  | 0=>anchor0
  | 1=>S0.output
  | 2=>S1.output
  | 3=>S2.output
  | 4=>S3.output
  | 5=>S4.output
  | 6=>S5.output
  | 7=>S6.output
  | 8=>S7.output
  | 9=>S8.output
  | 10=>S9.output
  | 11=>S10.output
  | 12=>S11.output
  | 13=>S12.output
  | 14=>S13.output
  | _=>S14.output
noncomputable def snapshotPart1 : ℕ→State
  | 0=>anchor16
  | 1=>S16.output
  | 2=>S17.output
  | 3=>S18.output
  | 4=>S19.output
  | 5=>S20.output
  | 6=>S21.output
  | 7=>S22.output
  | 8=>S23.output
  | 9=>S24.output
  | 10=>S25.output
  | 11=>S26.output
  | 12=>S27.output
  | 13=>S28.output
  | 14=>S29.output
  | _=>S30.output
noncomputable def snapshotPart2 : ℕ→State
  | 0=>anchor32
  | 1=>S32.output
  | 2=>S33.output
  | 3=>S34.output
  | 4=>S35.output
  | 5=>S36.output
  | 6=>S37.output
  | 7=>S38.output
  | 8=>S39.output
  | 9=>S40.output
  | 10=>S41.output
  | 11=>S42.output
  | 12=>S43.output
  | 13=>S44.output
  | 14=>S45.output
  | _=>S46.output
noncomputable def snapshotPart3 : ℕ→State
  | 0=>anchor48
  | 1=>S48.output
  | 2=>S49.output
  | 3=>S50.output
  | 4=>S51.output
  | 5=>S52.output
  | 6=>S53.output
  | 7=>S54.output
  | 8=>S55.output
  | 9=>S56.output
  | 10=>S57.output
  | 11=>S58.output
  | 12=>S59.output
  | 13=>S60.output
  | 14=>S61.output
  | _=>S62.output
noncomputable def snapshotPart4 : ℕ→State
  | 0=>anchor64
  | 1=>S64.output
  | 2=>S65.output
  | 3=>S66.output
  | 4=>S67.output
  | 5=>S68.output
  | 6=>S69.output
  | 7=>S70.output
  | 8=>S71.output
  | 9=>S72.output
  | 10=>S73.output
  | 11=>S74.output
  | 12=>S75.output
  | 13=>S76.output
  | 14=>S77.output
  | _=>S78.output
noncomputable def snapshotPart5 : ℕ→State
  | 0=>anchor80
  | 1=>S80.output
  | 2=>S81.output
  | 3=>S82.output
  | 4=>S83.output
  | 5=>S84.output
  | 6=>S85.output
  | 7=>S86.output
  | 8=>S87.output
  | 9=>S88.output
  | 10=>S89.output
  | 11=>S90.output
  | 12=>S91.output
  | 13=>S92.output
  | 14=>S93.output
  | _=>S94.output
noncomputable def snapshotPart6 : ℕ→State
  | 0=>anchor96
  | 1=>S96.output
  | 2=>S97.output
  | 3=>S98.output
  | 4=>S99.output
  | 5=>S100.output
  | 6=>S101.output
  | 7=>S102.output
  | 8=>S103.output
  | 9=>S104.output
  | 10=>S105.output
  | 11=>S106.output
  | 12=>S107.output
  | 13=>S108.output
  | 14=>S109.output
  | _=>S110.output
noncomputable def snapshotPart7 : ℕ→State
  | 0=>anchor112
  | 1=>S112.output
  | 2=>S113.output
  | 3=>S114.output
  | 4=>S115.output
  | 5=>S116.output
  | 6=>S117.output
  | 7=>S118.output
  | 8=>S119.output
  | 9=>S120.output
  | 10=>S121.output
  | 11=>S122.output
  | 12=>S123.output
  | 13=>S124.output
  | 14=>S125.output
  | _=>S126.output
noncomputable def snapshotPart8 : ℕ→State
  | 0=>anchor128
  | 1=>S128.output
  | 2=>S129.output
  | 3=>S130.output
  | 4=>S131.output
  | 5=>S132.output
  | 6=>S133.output
  | 7=>S134.output
  | 8=>S135.output
  | 9=>S136.output
  | 10=>S137.output
  | 11=>S138.output
  | 12=>S139.output
  | 13=>S140.output
  | 14=>S141.output
  | _=>S142.output
noncomputable def snapshotPart9 : ℕ→State
  | 0=>anchor144
  | 1=>S144.output
  | 2=>S145.output
  | 3=>S146.output
  | 4=>S147.output
  | 5=>S148.output
  | 6=>S149.output
  | 7=>S150.output
  | 8=>S151.output
  | 9=>S152.output
  | 10=>S153.output
  | 11=>S154.output
  | 12=>S155.output
  | 13=>S156.output
  | 14=>S157.output
  | _=>S158.output
noncomputable def snapshotPart10 : ℕ→State
  | 0=>anchor160
  | 1=>S160.output
  | 2=>S161.output
  | 3=>S162.output
  | 4=>S163.output
  | 5=>S164.output
  | 6=>S165.output
  | 7=>S166.output
  | 8=>S167.output
  | 9=>S168.output
  | 10=>S169.output
  | 11=>S170.output
  | 12=>S171.output
  | 13=>S172.output
  | 14=>S173.output
  | _=>S174.output
noncomputable def snapshotPart11 : ℕ→State
  | 0=>anchor176
  | 1=>S176.output
  | 2=>S177.output
  | 3=>S178.output
  | 4=>S179.output
  | 5=>S180.output
  | 6=>S181.output
  | 7=>S182.output
  | 8=>S183.output
  | 9=>S184.output
  | 10=>S185.output
  | 11=>S186.output
  | 12=>S187.output
  | 13=>S188.output
  | 14=>S189.output
  | _=>S190.output
noncomputable def snapshotPart12 : ℕ→State
  | 0=>anchor192
  | 1=>S192.output
  | 2=>S193.output
  | 3=>S194.output
  | 4=>S195.output
  | 5=>S196.output
  | 6=>S197.output
  | 7=>S198.output
  | 8=>S199.output
  | 9=>S200.output
  | 10=>S201.output
  | 11=>S202.output
  | 12=>S203.output
  | 13=>S204.output
  | 14=>S205.output
  | _=>S206.output
noncomputable def snapshotPart13 : ℕ→State
  | 0=>anchor208
  | 1=>S208.output
  | 2=>S209.output
  | 3=>S210.output
  | 4=>S211.output
  | 5=>S212.output
  | 6=>S213.output
  | 7=>S214.output
  | 8=>S215.output
  | 9=>S216.output
  | 10=>S217.output
  | 11=>S218.output
  | 12=>S219.output
  | 13=>S220.output
  | 14=>S221.output
  | _=>S222.output
noncomputable def snapshotPart14 : ℕ→State
  | 0=>anchor224
  | 1=>S224.output
  | 2=>S225.output
  | 3=>S226.output
  | 4=>S227.output
  | 5=>S228.output
  | 6=>S229.output
  | 7=>S230.output
  | 8=>S231.output
  | 9=>S232.output
  | 10=>S233.output
  | 11=>S234.output
  | 12=>S235.output
  | 13=>S236.output
  | 14=>S237.output
  | _=>S238.output
noncomputable def snapshotPart15 : ℕ→State
  | 0=>anchor240
  | 1=>S240.output
  | 2=>S241.output
  | 3=>S242.output
  | 4=>S243.output
  | 5=>S244.output
  | 6=>S245.output
  | 7=>S246.output
  | 8=>S247.output
  | 9=>S248.output
  | 10=>S249.output
  | 11=>S250.output
  | 12=>S251.output
  | 13=>S252.output
  | 14=>S253.output
  | _=>S254.output
noncomputable def snapshotPart16 : ℕ→State
  | 0=>anchor256
  | 1=>S256.output
  | 2=>S257.output
  | 3=>S258.output
  | 4=>S259.output
  | 5=>S260.output
  | 6=>S261.output
  | 7=>S262.output
  | 8=>S263.output
  | 9=>S264.output
  | 10=>S265.output
  | 11=>S266.output
  | 12=>S267.output
  | 13=>S268.output
  | 14=>S269.output
  | _=>S270.output
noncomputable def snapshotPart17 : ℕ→State
  | 0=>anchor272
  | 1=>S272.output
  | 2=>S273.output
  | 3=>S274.output
  | 4=>S275.output
  | 5=>S276.output
  | 6=>S277.output
  | 7=>S278.output
  | 8=>S279.output
  | 9=>S280.output
  | 10=>S281.output
  | 11=>S282.output
  | 12=>S283.output
  | 13=>S284.output
  | 14=>S285.output
  | _=>S286.output
noncomputable def snapshotPart18 : ℕ→State
  | 0=>anchor288
  | 1=>S288.output
  | 2=>S289.output
  | 3=>S290.output
  | 4=>S291.output
  | 5=>S292.output
  | 6=>S293.output
  | 7=>S294.output
  | 8=>S295.output
  | 9=>S296.output
  | 10=>S297.output
  | 11=>S298.output
  | 12=>S299.output
  | 13=>S300.output
  | 14=>S301.output
  | _=>S302.output
noncomputable def snapshotPart19 : ℕ→State
  | 0=>anchor304
  | 1=>S304.output
  | 2=>S305.output
  | 3=>S306.output
  | 4=>S307.output
  | 5=>S308.output
  | 6=>S309.output
  | 7=>S310.output
  | 8=>S311.output
  | 9=>S312.output
  | 10=>S313.output
  | 11=>S314.output
  | 12=>S315.output
  | 13=>S316.output
  | 14=>S317.output
  | _=>S318.output
noncomputable def snapshotPart20 : ℕ→State
  | 0=>anchor320
  | 1=>S320.output
  | 2=>S321.output
  | 3=>S322.output
  | 4=>S323.output
  | 5=>S324.output
  | 6=>S325.output
  | 7=>S326.output
  | 8=>S327.output
  | 9=>S328.output
  | 10=>S329.output
  | 11=>S330.output
  | 12=>S331.output
  | 13=>S332.output
  | 14=>S333.output
  | _=>S334.output
noncomputable def snapshotPart21 : ℕ→State
  | 0=>anchor336
  | 1=>S336.output
  | 2=>S337.output
  | 3=>S338.output
  | 4=>S339.output
  | 5=>S340.output
  | 6=>S341.output
  | 7=>S342.output
  | 8=>S343.output
  | 9=>S344.output
  | 10=>S345.output
  | 11=>S346.output
  | 12=>S347.output
  | 13=>S348.output
  | 14=>S349.output
  | _=>S350.output
noncomputable def snapshotPart22 : ℕ→State
  | 0=>anchor352
  | 1=>S352.output
  | 2=>S353.output
  | 3=>S354.output
  | 4=>S355.output
  | 5=>S356.output
  | 6=>S357.output
  | 7=>S358.output
  | 8=>S359.output
  | 9=>S360.output
  | 10=>S361.output
  | 11=>S362.output
  | 12=>S363.output
  | 13=>S364.output
  | 14=>S365.output
  | _=>S366.output
noncomputable def snapshotPart23 : ℕ→State
  | 0=>anchor368
  | 1=>S368.output
  | 2=>S369.output
  | 3=>S370.output
  | 4=>S371.output
  | 5=>S372.output
  | 6=>S373.output
  | 7=>S374.output
  | 8=>S375.output
  | 9=>S376.output
  | 10=>S377.output
  | 11=>S378.output
  | 12=>S379.output
  | 13=>S380.output
  | 14=>S381.output
  | _=>S382.output
noncomputable def snapshotPart24 : ℕ→State
  | 0=>anchor384
  | 1=>S384.output
  | _=>S385.output
noncomputable def snapshot (i : ℕ) : State :=
  if i/16<12 then
    if i/16<6 then
      if i/16<3 then
        if i/16<1 then
          snapshotPart0 (i%16)
        else
          if i/16<2 then
            snapshotPart1 (i%16)
          else
            snapshotPart2 (i%16)
      else
        if i/16<4 then
          snapshotPart3 (i%16)
        else
          if i/16<5 then
            snapshotPart4 (i%16)
          else
            snapshotPart5 (i%16)
    else
      if i/16<9 then
        if i/16<7 then
          snapshotPart6 (i%16)
        else
          if i/16<8 then
            snapshotPart7 (i%16)
          else
            snapshotPart8 (i%16)
      else
        if i/16<10 then
          snapshotPart9 (i%16)
        else
          if i/16<11 then
            snapshotPart10 (i%16)
          else
            snapshotPart11 (i%16)
  else
    if i/16<18 then
      if i/16<15 then
        if i/16<13 then
          snapshotPart12 (i%16)
        else
          if i/16<14 then
            snapshotPart13 (i%16)
          else
            snapshotPart14 (i%16)
      else
        if i/16<16 then
          snapshotPart15 (i%16)
        else
          if i/16<17 then
            snapshotPart16 (i%16)
          else
            snapshotPart17 (i%16)
    else
      if i/16<21 then
        if i/16<19 then
          snapshotPart18 (i%16)
        else
          if i/16<20 then
            snapshotPart19 (i%16)
          else
            snapshotPart20 (i%16)
      else
        if i/16<23 then
          if i/16<22 then
            snapshotPart21 (i%16)
          else
            snapshotPart22 (i%16)
        else
          if i/16<24 then
            snapshotPart23 (i%16)
          else
            snapshotPart24 (i%16)

noncomputable def columnsPart0 : ℕ→Columns
  | 0=>cols0
  | 1=>cols1
  | 2=>cols2
  | 3=>cols3
  | 4=>cols4
  | 5=>cols5
  | 6=>cols6
  | 7=>cols7
  | 8=>cols8
  | 9=>cols9
  | 10=>cols10
  | 11=>cols11
  | 12=>cols12
  | 13=>cols13
  | 14=>cols14
  | _=>cols15
noncomputable def columnsPart1 : ℕ→Columns
  | 0=>cols16
  | 1=>cols17
  | 2=>cols18
  | 3=>cols19
  | 4=>cols20
  | 5=>cols21
  | 6=>cols22
  | 7=>cols23
  | 8=>cols24
  | 9=>cols25
  | 10=>cols26
  | 11=>cols27
  | 12=>cols28
  | 13=>cols29
  | 14=>cols30
  | _=>cols31
noncomputable def columnsPart2 : ℕ→Columns
  | 0=>cols32
  | 1=>cols33
  | 2=>cols34
  | 3=>cols35
  | 4=>cols36
  | 5=>cols37
  | 6=>cols38
  | 7=>cols39
  | 8=>cols40
  | 9=>cols41
  | 10=>cols42
  | 11=>cols43
  | 12=>cols44
  | 13=>cols45
  | 14=>cols46
  | _=>cols47
noncomputable def columnsPart3 : ℕ→Columns
  | 0=>cols48
  | 1=>cols49
  | 2=>cols50
  | 3=>cols51
  | 4=>cols52
  | 5=>cols53
  | 6=>cols54
  | 7=>cols55
  | 8=>cols56
  | 9=>cols57
  | 10=>cols58
  | 11=>cols59
  | 12=>cols60
  | 13=>cols61
  | 14=>cols62
  | _=>cols63
noncomputable def columnsPart4 : ℕ→Columns
  | 0=>cols64
  | 1=>cols65
  | 2=>cols66
  | 3=>cols67
  | 4=>cols68
  | 5=>cols69
  | 6=>cols70
  | 7=>cols71
  | 8=>cols72
  | 9=>cols73
  | 10=>cols74
  | 11=>cols75
  | 12=>cols76
  | 13=>cols77
  | 14=>cols78
  | _=>cols79
noncomputable def columnsPart5 : ℕ→Columns
  | 0=>cols80
  | 1=>cols81
  | 2=>cols82
  | 3=>cols83
  | 4=>cols84
  | 5=>cols85
  | 6=>cols86
  | 7=>cols87
  | 8=>cols88
  | 9=>cols89
  | 10=>cols90
  | 11=>cols91
  | 12=>cols92
  | 13=>cols93
  | 14=>cols94
  | _=>cols95
noncomputable def columnsPart6 : ℕ→Columns
  | 0=>cols96
  | 1=>cols97
  | 2=>cols98
  | 3=>cols99
  | 4=>cols100
  | 5=>cols101
  | 6=>cols102
  | 7=>cols103
  | 8=>cols104
  | 9=>cols105
  | 10=>cols106
  | 11=>cols107
  | 12=>cols108
  | 13=>cols109
  | 14=>cols110
  | _=>cols111
noncomputable def columnsPart7 : ℕ→Columns
  | 0=>cols112
  | 1=>cols113
  | 2=>cols114
  | 3=>cols115
  | 4=>cols116
  | 5=>cols117
  | 6=>cols118
  | 7=>cols119
  | 8=>cols120
  | 9=>cols121
  | 10=>cols122
  | 11=>cols123
  | 12=>cols124
  | 13=>cols125
  | 14=>cols126
  | _=>cols127
noncomputable def columnsPart8 : ℕ→Columns
  | 0=>cols128
  | 1=>cols129
  | 2=>cols130
  | 3=>cols131
  | 4=>cols132
  | 5=>cols133
  | 6=>cols134
  | 7=>cols135
  | 8=>cols136
  | 9=>cols137
  | 10=>cols138
  | 11=>cols139
  | 12=>cols140
  | 13=>cols141
  | 14=>cols142
  | _=>cols143
noncomputable def columnsPart9 : ℕ→Columns
  | 0=>cols144
  | 1=>cols145
  | 2=>cols146
  | 3=>cols147
  | 4=>cols148
  | 5=>cols149
  | 6=>cols150
  | 7=>cols151
  | 8=>cols152
  | 9=>cols153
  | 10=>cols154
  | 11=>cols155
  | 12=>cols156
  | 13=>cols157
  | 14=>cols158
  | _=>cols159
noncomputable def columnsPart10 : ℕ→Columns
  | 0=>cols160
  | 1=>cols161
  | 2=>cols162
  | 3=>cols163
  | 4=>cols164
  | 5=>cols165
  | 6=>cols166
  | 7=>cols167
  | 8=>cols168
  | 9=>cols169
  | 10=>cols170
  | 11=>cols171
  | 12=>cols172
  | 13=>cols173
  | 14=>cols174
  | _=>cols175
noncomputable def columnsPart11 : ℕ→Columns
  | 0=>cols176
  | 1=>cols177
  | 2=>cols178
  | 3=>cols179
  | 4=>cols180
  | 5=>cols181
  | 6=>cols182
  | 7=>cols183
  | 8=>cols184
  | 9=>cols185
  | 10=>cols186
  | 11=>cols187
  | 12=>cols188
  | 13=>cols189
  | 14=>cols190
  | _=>cols191
noncomputable def columnsPart12 : ℕ→Columns
  | 0=>cols192
  | 1=>cols193
  | 2=>cols194
  | 3=>cols195
  | 4=>cols196
  | 5=>cols197
  | 6=>cols198
  | 7=>cols199
  | 8=>cols200
  | 9=>cols201
  | 10=>cols202
  | 11=>cols203
  | 12=>cols204
  | 13=>cols205
  | 14=>cols206
  | _=>cols207
noncomputable def columnsPart13 : ℕ→Columns
  | 0=>cols208
  | 1=>cols209
  | 2=>cols210
  | 3=>cols211
  | 4=>cols212
  | 5=>cols213
  | 6=>cols214
  | 7=>cols215
  | 8=>cols216
  | 9=>cols217
  | 10=>cols218
  | 11=>cols219
  | 12=>cols220
  | 13=>cols221
  | 14=>cols222
  | _=>cols223
noncomputable def columnsPart14 : ℕ→Columns
  | 0=>cols224
  | 1=>cols225
  | 2=>cols226
  | 3=>cols227
  | 4=>cols228
  | 5=>cols229
  | 6=>cols230
  | 7=>cols231
  | 8=>cols232
  | 9=>cols233
  | 10=>cols234
  | 11=>cols235
  | 12=>cols236
  | 13=>cols237
  | 14=>cols238
  | _=>cols239
noncomputable def columnsPart15 : ℕ→Columns
  | 0=>cols240
  | 1=>cols241
  | 2=>cols242
  | 3=>cols243
  | 4=>cols244
  | 5=>cols245
  | 6=>cols246
  | 7=>cols247
  | 8=>cols248
  | 9=>cols249
  | 10=>cols250
  | 11=>cols251
  | 12=>cols252
  | 13=>cols253
  | 14=>cols254
  | _=>cols255
noncomputable def columnsPart16 : ℕ→Columns
  | 0=>cols256
  | 1=>cols257
  | 2=>cols258
  | 3=>cols259
  | 4=>cols260
  | 5=>cols261
  | 6=>cols262
  | 7=>cols263
  | 8=>cols264
  | 9=>cols265
  | 10=>cols266
  | 11=>cols267
  | 12=>cols268
  | 13=>cols269
  | 14=>cols270
  | _=>cols271
noncomputable def columnsPart17 : ℕ→Columns
  | 0=>cols272
  | 1=>cols273
  | 2=>cols274
  | 3=>cols275
  | 4=>cols276
  | 5=>cols277
  | 6=>cols278
  | 7=>cols279
  | 8=>cols280
  | 9=>cols281
  | 10=>cols282
  | 11=>cols283
  | 12=>cols284
  | 13=>cols285
  | 14=>cols286
  | _=>cols287
noncomputable def columnsPart18 : ℕ→Columns
  | 0=>cols288
  | 1=>cols289
  | 2=>cols290
  | 3=>cols291
  | 4=>cols292
  | 5=>cols293
  | 6=>cols294
  | 7=>cols295
  | 8=>cols296
  | 9=>cols297
  | 10=>cols298
  | 11=>cols299
  | 12=>cols300
  | 13=>cols301
  | 14=>cols302
  | _=>cols303
noncomputable def columnsPart19 : ℕ→Columns
  | 0=>cols304
  | 1=>cols305
  | 2=>cols306
  | 3=>cols307
  | 4=>cols308
  | 5=>cols309
  | 6=>cols310
  | 7=>cols311
  | 8=>cols312
  | 9=>cols313
  | 10=>cols314
  | 11=>cols315
  | 12=>cols316
  | 13=>cols317
  | 14=>cols318
  | _=>cols319
noncomputable def columnsPart20 : ℕ→Columns
  | 0=>cols320
  | 1=>cols321
  | 2=>cols322
  | 3=>cols323
  | 4=>cols324
  | 5=>cols325
  | 6=>cols326
  | 7=>cols327
  | 8=>cols328
  | 9=>cols329
  | 10=>cols330
  | 11=>cols331
  | 12=>cols332
  | 13=>cols333
  | 14=>cols334
  | _=>cols335
noncomputable def columnsPart21 : ℕ→Columns
  | 0=>cols336
  | 1=>cols337
  | 2=>cols338
  | 3=>cols339
  | 4=>cols340
  | 5=>cols341
  | 6=>cols342
  | 7=>cols343
  | 8=>cols344
  | 9=>cols345
  | 10=>cols346
  | 11=>cols347
  | 12=>cols348
  | 13=>cols349
  | 14=>cols350
  | _=>cols351
noncomputable def columnsPart22 : ℕ→Columns
  | 0=>cols352
  | 1=>cols353
  | 2=>cols354
  | 3=>cols355
  | 4=>cols356
  | 5=>cols357
  | 6=>cols358
  | 7=>cols359
  | 8=>cols360
  | 9=>cols361
  | 10=>cols362
  | 11=>cols363
  | 12=>cols364
  | 13=>cols365
  | 14=>cols366
  | _=>cols367
noncomputable def columnsPart23 : ℕ→Columns
  | 0=>cols368
  | 1=>cols369
  | 2=>cols370
  | 3=>cols371
  | 4=>cols372
  | 5=>cols373
  | 6=>cols374
  | 7=>cols375
  | 8=>cols376
  | 9=>cols377
  | 10=>cols378
  | 11=>cols379
  | 12=>cols380
  | 13=>cols381
  | 14=>cols382
  | _=>cols383
noncomputable def columnsPart24 : ℕ→Columns
  | 0=>cols384
  | 1=>cols385
  | _=>cols386
noncomputable def columns (i : ℕ) : Columns :=
  if i/16<12 then
    if i/16<6 then
      if i/16<3 then
        if i/16<1 then
          columnsPart0 (i%16)
        else
          if i/16<2 then
            columnsPart1 (i%16)
          else
            columnsPart2 (i%16)
      else
        if i/16<4 then
          columnsPart3 (i%16)
        else
          if i/16<5 then
            columnsPart4 (i%16)
          else
            columnsPart5 (i%16)
    else
      if i/16<9 then
        if i/16<7 then
          columnsPart6 (i%16)
        else
          if i/16<8 then
            columnsPart7 (i%16)
          else
            columnsPart8 (i%16)
      else
        if i/16<10 then
          columnsPart9 (i%16)
        else
          if i/16<11 then
            columnsPart10 (i%16)
          else
            columnsPart11 (i%16)
  else
    if i/16<18 then
      if i/16<15 then
        if i/16<13 then
          columnsPart12 (i%16)
        else
          if i/16<14 then
            columnsPart13 (i%16)
          else
            columnsPart14 (i%16)
      else
        if i/16<16 then
          columnsPart15 (i%16)
        else
          if i/16<17 then
            columnsPart16 (i%16)
          else
            columnsPart17 (i%16)
    else
      if i/16<21 then
        if i/16<19 then
          columnsPart18 (i%16)
        else
          if i/16<20 then
            columnsPart19 (i%16)
          else
            columnsPart20 (i%16)
      else
        if i/16<23 then
          if i/16<22 then
            columnsPart21 (i%16)
          else
            columnsPart22 (i%16)
        else
          if i/16<24 then
            columnsPart23 (i%16)
          else
            columnsPart24 (i%16)

theorem next : ∀i<386, update Greaves.JointWheel.Hard6.output (snapshot i) (group i)=some (snapshot (i+1))
  | 0,_=>S0.transition
  | 1,_=>S1.transition
  | 2,_=>S2.transition
  | 3,_=>S3.transition
  | 4,_=>S4.transition
  | 5,_=>S5.transition
  | 6,_=>S6.transition
  | 7,_=>S7.transition
  | 8,_=>S8.transition
  | 9,_=>S9.transition
  | 10,_=>S10.transition
  | 11,_=>S11.transition
  | 12,_=>S12.transition
  | 13,_=>S13.transition
  | 14,_=>S14.transition
  | 15,_=> (S15.transition.trans (congrArg some end16))
  | 16,_=>S16.transition
  | 17,_=>S17.transition
  | 18,_=>S18.transition
  | 19,_=>S19.transition
  | 20,_=>S20.transition
  | 21,_=>S21.transition
  | 22,_=>S22.transition
  | 23,_=>S23.transition
  | 24,_=>S24.transition
  | 25,_=>S25.transition
  | 26,_=>S26.transition
  | 27,_=>S27.transition
  | 28,_=>S28.transition
  | 29,_=>S29.transition
  | 30,_=>S30.transition
  | 31,_=> (S31.transition.trans (congrArg some end32))
  | 32,_=>S32.transition
  | 33,_=>S33.transition
  | 34,_=>S34.transition
  | 35,_=>S35.transition
  | 36,_=>S36.transition
  | 37,_=>S37.transition
  | 38,_=>S38.transition
  | 39,_=>S39.transition
  | 40,_=>S40.transition
  | 41,_=>S41.transition
  | 42,_=>S42.transition
  | 43,_=>S43.transition
  | 44,_=>S44.transition
  | 45,_=>S45.transition
  | 46,_=>S46.transition
  | 47,_=> (S47.transition.trans (congrArg some end48))
  | 48,_=>S48.transition
  | 49,_=>S49.transition
  | 50,_=>S50.transition
  | 51,_=>S51.transition
  | 52,_=>S52.transition
  | 53,_=>S53.transition
  | 54,_=>S54.transition
  | 55,_=>S55.transition
  | 56,_=>S56.transition
  | 57,_=>S57.transition
  | 58,_=>S58.transition
  | 59,_=>S59.transition
  | 60,_=>S60.transition
  | 61,_=>S61.transition
  | 62,_=>S62.transition
  | 63,_=> (S63.transition.trans (congrArg some end64))
  | 64,_=>S64.transition
  | 65,_=>S65.transition
  | 66,_=>S66.transition
  | 67,_=>S67.transition
  | 68,_=>S68.transition
  | 69,_=>S69.transition
  | 70,_=>S70.transition
  | 71,_=>S71.transition
  | 72,_=>S72.transition
  | 73,_=>S73.transition
  | 74,_=>S74.transition
  | 75,_=>S75.transition
  | 76,_=>S76.transition
  | 77,_=>S77.transition
  | 78,_=>S78.transition
  | 79,_=> (S79.transition.trans (congrArg some end80))
  | 80,_=>S80.transition
  | 81,_=>S81.transition
  | 82,_=>S82.transition
  | 83,_=>S83.transition
  | 84,_=>S84.transition
  | 85,_=>S85.transition
  | 86,_=>S86.transition
  | 87,_=>S87.transition
  | 88,_=>S88.transition
  | 89,_=>S89.transition
  | 90,_=>S90.transition
  | 91,_=>S91.transition
  | 92,_=>S92.transition
  | 93,_=>S93.transition
  | 94,_=>S94.transition
  | 95,_=> (S95.transition.trans (congrArg some end96))
  | 96,_=>S96.transition
  | 97,_=>S97.transition
  | 98,_=>S98.transition
  | 99,_=>S99.transition
  | 100,_=>S100.transition
  | 101,_=>S101.transition
  | 102,_=>S102.transition
  | 103,_=>S103.transition
  | 104,_=>S104.transition
  | 105,_=>S105.transition
  | 106,_=>S106.transition
  | 107,_=>S107.transition
  | 108,_=>S108.transition
  | 109,_=>S109.transition
  | 110,_=>S110.transition
  | 111,_=> (S111.transition.trans (congrArg some end112))
  | 112,_=>S112.transition
  | 113,_=>S113.transition
  | 114,_=>S114.transition
  | 115,_=>S115.transition
  | 116,_=>S116.transition
  | 117,_=>S117.transition
  | 118,_=>S118.transition
  | 119,_=>S119.transition
  | 120,_=>S120.transition
  | 121,_=>S121.transition
  | 122,_=>S122.transition
  | 123,_=>S123.transition
  | 124,_=>S124.transition
  | 125,_=>S125.transition
  | 126,_=>S126.transition
  | 127,_=> (S127.transition.trans (congrArg some end128))
  | 128,_=>S128.transition
  | 129,_=>S129.transition
  | 130,_=>S130.transition
  | 131,_=>S131.transition
  | 132,_=>S132.transition
  | 133,_=>S133.transition
  | 134,_=>S134.transition
  | 135,_=>S135.transition
  | 136,_=>S136.transition
  | 137,_=>S137.transition
  | 138,_=>S138.transition
  | 139,_=>S139.transition
  | 140,_=>S140.transition
  | 141,_=>S141.transition
  | 142,_=>S142.transition
  | 143,_=> (S143.transition.trans (congrArg some end144))
  | 144,_=>S144.transition
  | 145,_=>S145.transition
  | 146,_=>S146.transition
  | 147,_=>S147.transition
  | 148,_=>S148.transition
  | 149,_=>S149.transition
  | 150,_=>S150.transition
  | 151,_=>S151.transition
  | 152,_=>S152.transition
  | 153,_=>S153.transition
  | 154,_=>S154.transition
  | 155,_=>S155.transition
  | 156,_=>S156.transition
  | 157,_=>S157.transition
  | 158,_=>S158.transition
  | 159,_=> (S159.transition.trans (congrArg some end160))
  | 160,_=>S160.transition
  | 161,_=>S161.transition
  | 162,_=>S162.transition
  | 163,_=>S163.transition
  | 164,_=>S164.transition
  | 165,_=>S165.transition
  | 166,_=>S166.transition
  | 167,_=>S167.transition
  | 168,_=>S168.transition
  | 169,_=>S169.transition
  | 170,_=>S170.transition
  | 171,_=>S171.transition
  | 172,_=>S172.transition
  | 173,_=>S173.transition
  | 174,_=>S174.transition
  | 175,_=> (S175.transition.trans (congrArg some end176))
  | 176,_=>S176.transition
  | 177,_=>S177.transition
  | 178,_=>S178.transition
  | 179,_=>S179.transition
  | 180,_=>S180.transition
  | 181,_=>S181.transition
  | 182,_=>S182.transition
  | 183,_=>S183.transition
  | 184,_=>S184.transition
  | 185,_=>S185.transition
  | 186,_=>S186.transition
  | 187,_=>S187.transition
  | 188,_=>S188.transition
  | 189,_=>S189.transition
  | 190,_=>S190.transition
  | 191,_=> (S191.transition.trans (congrArg some end192))
  | 192,_=>S192.transition
  | 193,_=>S193.transition
  | 194,_=>S194.transition
  | 195,_=>S195.transition
  | 196,_=>S196.transition
  | 197,_=>S197.transition
  | 198,_=>S198.transition
  | 199,_=>S199.transition
  | 200,_=>S200.transition
  | 201,_=>S201.transition
  | 202,_=>S202.transition
  | 203,_=>S203.transition
  | 204,_=>S204.transition
  | 205,_=>S205.transition
  | 206,_=>S206.transition
  | 207,_=> (S207.transition.trans (congrArg some end208))
  | 208,_=>S208.transition
  | 209,_=>S209.transition
  | 210,_=>S210.transition
  | 211,_=>S211.transition
  | 212,_=>S212.transition
  | 213,_=>S213.transition
  | 214,_=>S214.transition
  | 215,_=>S215.transition
  | 216,_=>S216.transition
  | 217,_=>S217.transition
  | 218,_=>S218.transition
  | 219,_=>S219.transition
  | 220,_=>S220.transition
  | 221,_=>S221.transition
  | 222,_=>S222.transition
  | 223,_=> (S223.transition.trans (congrArg some end224))
  | 224,_=>S224.transition
  | 225,_=>S225.transition
  | 226,_=>S226.transition
  | 227,_=>S227.transition
  | 228,_=>S228.transition
  | 229,_=>S229.transition
  | 230,_=>S230.transition
  | 231,_=>S231.transition
  | 232,_=>S232.transition
  | 233,_=>S233.transition
  | 234,_=>S234.transition
  | 235,_=>S235.transition
  | 236,_=>S236.transition
  | 237,_=>S237.transition
  | 238,_=>S238.transition
  | 239,_=> (S239.transition.trans (congrArg some end240))
  | 240,_=>S240.transition
  | 241,_=>S241.transition
  | 242,_=>S242.transition
  | 243,_=>S243.transition
  | 244,_=>S244.transition
  | 245,_=>S245.transition
  | 246,_=>S246.transition
  | 247,_=>S247.transition
  | 248,_=>S248.transition
  | 249,_=>S249.transition
  | 250,_=>S250.transition
  | 251,_=>S251.transition
  | 252,_=>S252.transition
  | 253,_=>S253.transition
  | 254,_=>S254.transition
  | 255,_=> (S255.transition.trans (congrArg some end256))
  | 256,_=>S256.transition
  | 257,_=>S257.transition
  | 258,_=>S258.transition
  | 259,_=>S259.transition
  | 260,_=>S260.transition
  | 261,_=>S261.transition
  | 262,_=>S262.transition
  | 263,_=>S263.transition
  | 264,_=>S264.transition
  | 265,_=>S265.transition
  | 266,_=>S266.transition
  | 267,_=>S267.transition
  | 268,_=>S268.transition
  | 269,_=>S269.transition
  | 270,_=>S270.transition
  | 271,_=> (S271.transition.trans (congrArg some end272))
  | 272,_=>S272.transition
  | 273,_=>S273.transition
  | 274,_=>S274.transition
  | 275,_=>S275.transition
  | 276,_=>S276.transition
  | 277,_=>S277.transition
  | 278,_=>S278.transition
  | 279,_=>S279.transition
  | 280,_=>S280.transition
  | 281,_=>S281.transition
  | 282,_=>S282.transition
  | 283,_=>S283.transition
  | 284,_=>S284.transition
  | 285,_=>S285.transition
  | 286,_=>S286.transition
  | 287,_=> (S287.transition.trans (congrArg some end288))
  | 288,_=>S288.transition
  | 289,_=>S289.transition
  | 290,_=>S290.transition
  | 291,_=>S291.transition
  | 292,_=>S292.transition
  | 293,_=>S293.transition
  | 294,_=>S294.transition
  | 295,_=>S295.transition
  | 296,_=>S296.transition
  | 297,_=>S297.transition
  | 298,_=>S298.transition
  | 299,_=>S299.transition
  | 300,_=>S300.transition
  | 301,_=>S301.transition
  | 302,_=>S302.transition
  | 303,_=> (S303.transition.trans (congrArg some end304))
  | 304,_=>S304.transition
  | 305,_=>S305.transition
  | 306,_=>S306.transition
  | 307,_=>S307.transition
  | 308,_=>S308.transition
  | 309,_=>S309.transition
  | 310,_=>S310.transition
  | 311,_=>S311.transition
  | 312,_=>S312.transition
  | 313,_=>S313.transition
  | 314,_=>S314.transition
  | 315,_=>S315.transition
  | 316,_=>S316.transition
  | 317,_=>S317.transition
  | 318,_=>S318.transition
  | 319,_=> (S319.transition.trans (congrArg some end320))
  | 320,_=>S320.transition
  | 321,_=>S321.transition
  | 322,_=>S322.transition
  | 323,_=>S323.transition
  | 324,_=>S324.transition
  | 325,_=>S325.transition
  | 326,_=>S326.transition
  | 327,_=>S327.transition
  | 328,_=>S328.transition
  | 329,_=>S329.transition
  | 330,_=>S330.transition
  | 331,_=>S331.transition
  | 332,_=>S332.transition
  | 333,_=>S333.transition
  | 334,_=>S334.transition
  | 335,_=> (S335.transition.trans (congrArg some end336))
  | 336,_=>S336.transition
  | 337,_=>S337.transition
  | 338,_=>S338.transition
  | 339,_=>S339.transition
  | 340,_=>S340.transition
  | 341,_=>S341.transition
  | 342,_=>S342.transition
  | 343,_=>S343.transition
  | 344,_=>S344.transition
  | 345,_=>S345.transition
  | 346,_=>S346.transition
  | 347,_=>S347.transition
  | 348,_=>S348.transition
  | 349,_=>S349.transition
  | 350,_=>S350.transition
  | 351,_=> (S351.transition.trans (congrArg some end352))
  | 352,_=>S352.transition
  | 353,_=>S353.transition
  | 354,_=>S354.transition
  | 355,_=>S355.transition
  | 356,_=>S356.transition
  | 357,_=>S357.transition
  | 358,_=>S358.transition
  | 359,_=>S359.transition
  | 360,_=>S360.transition
  | 361,_=>S361.transition
  | 362,_=>S362.transition
  | 363,_=>S363.transition
  | 364,_=>S364.transition
  | 365,_=>S365.transition
  | 366,_=>S366.transition
  | 367,_=> (S367.transition.trans (congrArg some end368))
  | 368,_=>S368.transition
  | 369,_=>S369.transition
  | 370,_=>S370.transition
  | 371,_=>S371.transition
  | 372,_=>S372.transition
  | 373,_=>S373.transition
  | 374,_=>S374.transition
  | 375,_=>S375.transition
  | 376,_=>S376.transition
  | 377,_=>S377.transition
  | 378,_=>S378.transition
  | 379,_=>S379.transition
  | 380,_=>S380.transition
  | 381,_=>S381.transition
  | 382,_=>S382.transition
  | 383,_=> (S383.transition.trans (congrArg some end384))
  | 384,_=>S384.transition
  | 385,_=>S385.transition
  | n+386,h=>by omega

theorem represented : ∀i, i≤386 → Represents (columns i) (snapshot i)
  | 0,_=>cols0_ok
  | 1,_=>cols1_ok
  | 2,_=>cols2_ok
  | 3,_=>cols3_ok
  | 4,_=>cols4_ok
  | 5,_=>cols5_ok
  | 6,_=>cols6_ok
  | 7,_=>cols7_ok
  | 8,_=>cols8_ok
  | 9,_=>cols9_ok
  | 10,_=>cols10_ok
  | 11,_=>cols11_ok
  | 12,_=>cols12_ok
  | 13,_=>cols13_ok
  | 14,_=>cols14_ok
  | 15,_=>cols15_ok
  | 16,_=>cols16_ok
  | 17,_=>cols17_ok
  | 18,_=>cols18_ok
  | 19,_=>cols19_ok
  | 20,_=>cols20_ok
  | 21,_=>cols21_ok
  | 22,_=>cols22_ok
  | 23,_=>cols23_ok
  | 24,_=>cols24_ok
  | 25,_=>cols25_ok
  | 26,_=>cols26_ok
  | 27,_=>cols27_ok
  | 28,_=>cols28_ok
  | 29,_=>cols29_ok
  | 30,_=>cols30_ok
  | 31,_=>cols31_ok
  | 32,_=>cols32_ok
  | 33,_=>cols33_ok
  | 34,_=>cols34_ok
  | 35,_=>cols35_ok
  | 36,_=>cols36_ok
  | 37,_=>cols37_ok
  | 38,_=>cols38_ok
  | 39,_=>cols39_ok
  | 40,_=>cols40_ok
  | 41,_=>cols41_ok
  | 42,_=>cols42_ok
  | 43,_=>cols43_ok
  | 44,_=>cols44_ok
  | 45,_=>cols45_ok
  | 46,_=>cols46_ok
  | 47,_=>cols47_ok
  | 48,_=>cols48_ok
  | 49,_=>cols49_ok
  | 50,_=>cols50_ok
  | 51,_=>cols51_ok
  | 52,_=>cols52_ok
  | 53,_=>cols53_ok
  | 54,_=>cols54_ok
  | 55,_=>cols55_ok
  | 56,_=>cols56_ok
  | 57,_=>cols57_ok
  | 58,_=>cols58_ok
  | 59,_=>cols59_ok
  | 60,_=>cols60_ok
  | 61,_=>cols61_ok
  | 62,_=>cols62_ok
  | 63,_=>cols63_ok
  | 64,_=>cols64_ok
  | 65,_=>cols65_ok
  | 66,_=>cols66_ok
  | 67,_=>cols67_ok
  | 68,_=>cols68_ok
  | 69,_=>cols69_ok
  | 70,_=>cols70_ok
  | 71,_=>cols71_ok
  | 72,_=>cols72_ok
  | 73,_=>cols73_ok
  | 74,_=>cols74_ok
  | 75,_=>cols75_ok
  | 76,_=>cols76_ok
  | 77,_=>cols77_ok
  | 78,_=>cols78_ok
  | 79,_=>cols79_ok
  | 80,_=>cols80_ok
  | 81,_=>cols81_ok
  | 82,_=>cols82_ok
  | 83,_=>cols83_ok
  | 84,_=>cols84_ok
  | 85,_=>cols85_ok
  | 86,_=>cols86_ok
  | 87,_=>cols87_ok
  | 88,_=>cols88_ok
  | 89,_=>cols89_ok
  | 90,_=>cols90_ok
  | 91,_=>cols91_ok
  | 92,_=>cols92_ok
  | 93,_=>cols93_ok
  | 94,_=>cols94_ok
  | 95,_=>cols95_ok
  | 96,_=>cols96_ok
  | 97,_=>cols97_ok
  | 98,_=>cols98_ok
  | 99,_=>cols99_ok
  | 100,_=>cols100_ok
  | 101,_=>cols101_ok
  | 102,_=>cols102_ok
  | 103,_=>cols103_ok
  | 104,_=>cols104_ok
  | 105,_=>cols105_ok
  | 106,_=>cols106_ok
  | 107,_=>cols107_ok
  | 108,_=>cols108_ok
  | 109,_=>cols109_ok
  | 110,_=>cols110_ok
  | 111,_=>cols111_ok
  | 112,_=>cols112_ok
  | 113,_=>cols113_ok
  | 114,_=>cols114_ok
  | 115,_=>cols115_ok
  | 116,_=>cols116_ok
  | 117,_=>cols117_ok
  | 118,_=>cols118_ok
  | 119,_=>cols119_ok
  | 120,_=>cols120_ok
  | 121,_=>cols121_ok
  | 122,_=>cols122_ok
  | 123,_=>cols123_ok
  | 124,_=>cols124_ok
  | 125,_=>cols125_ok
  | 126,_=>cols126_ok
  | 127,_=>cols127_ok
  | 128,_=>cols128_ok
  | 129,_=>cols129_ok
  | 130,_=>cols130_ok
  | 131,_=>cols131_ok
  | 132,_=>cols132_ok
  | 133,_=>cols133_ok
  | 134,_=>cols134_ok
  | 135,_=>cols135_ok
  | 136,_=>cols136_ok
  | 137,_=>cols137_ok
  | 138,_=>cols138_ok
  | 139,_=>cols139_ok
  | 140,_=>cols140_ok
  | 141,_=>cols141_ok
  | 142,_=>cols142_ok
  | 143,_=>cols143_ok
  | 144,_=>cols144_ok
  | 145,_=>cols145_ok
  | 146,_=>cols146_ok
  | 147,_=>cols147_ok
  | 148,_=>cols148_ok
  | 149,_=>cols149_ok
  | 150,_=>cols150_ok
  | 151,_=>cols151_ok
  | 152,_=>cols152_ok
  | 153,_=>cols153_ok
  | 154,_=>cols154_ok
  | 155,_=>cols155_ok
  | 156,_=>cols156_ok
  | 157,_=>cols157_ok
  | 158,_=>cols158_ok
  | 159,_=>cols159_ok
  | 160,_=>cols160_ok
  | 161,_=>cols161_ok
  | 162,_=>cols162_ok
  | 163,_=>cols163_ok
  | 164,_=>cols164_ok
  | 165,_=>cols165_ok
  | 166,_=>cols166_ok
  | 167,_=>cols167_ok
  | 168,_=>cols168_ok
  | 169,_=>cols169_ok
  | 170,_=>cols170_ok
  | 171,_=>cols171_ok
  | 172,_=>cols172_ok
  | 173,_=>cols173_ok
  | 174,_=>cols174_ok
  | 175,_=>cols175_ok
  | 176,_=>cols176_ok
  | 177,_=>cols177_ok
  | 178,_=>cols178_ok
  | 179,_=>cols179_ok
  | 180,_=>cols180_ok
  | 181,_=>cols181_ok
  | 182,_=>cols182_ok
  | 183,_=>cols183_ok
  | 184,_=>cols184_ok
  | 185,_=>cols185_ok
  | 186,_=>cols186_ok
  | 187,_=>cols187_ok
  | 188,_=>cols188_ok
  | 189,_=>cols189_ok
  | 190,_=>cols190_ok
  | 191,_=>cols191_ok
  | 192,_=>cols192_ok
  | 193,_=>cols193_ok
  | 194,_=>cols194_ok
  | 195,_=>cols195_ok
  | 196,_=>cols196_ok
  | 197,_=>cols197_ok
  | 198,_=>cols198_ok
  | 199,_=>cols199_ok
  | 200,_=>cols200_ok
  | 201,_=>cols201_ok
  | 202,_=>cols202_ok
  | 203,_=>cols203_ok
  | 204,_=>cols204_ok
  | 205,_=>cols205_ok
  | 206,_=>cols206_ok
  | 207,_=>cols207_ok
  | 208,_=>cols208_ok
  | 209,_=>cols209_ok
  | 210,_=>cols210_ok
  | 211,_=>cols211_ok
  | 212,_=>cols212_ok
  | 213,_=>cols213_ok
  | 214,_=>cols214_ok
  | 215,_=>cols215_ok
  | 216,_=>cols216_ok
  | 217,_=>cols217_ok
  | 218,_=>cols218_ok
  | 219,_=>cols219_ok
  | 220,_=>cols220_ok
  | 221,_=>cols221_ok
  | 222,_=>cols222_ok
  | 223,_=>cols223_ok
  | 224,_=>cols224_ok
  | 225,_=>cols225_ok
  | 226,_=>cols226_ok
  | 227,_=>cols227_ok
  | 228,_=>cols228_ok
  | 229,_=>cols229_ok
  | 230,_=>cols230_ok
  | 231,_=>cols231_ok
  | 232,_=>cols232_ok
  | 233,_=>cols233_ok
  | 234,_=>cols234_ok
  | 235,_=>cols235_ok
  | 236,_=>cols236_ok
  | 237,_=>cols237_ok
  | 238,_=>cols238_ok
  | 239,_=>cols239_ok
  | 240,_=>cols240_ok
  | 241,_=>cols241_ok
  | 242,_=>cols242_ok
  | 243,_=>cols243_ok
  | 244,_=>cols244_ok
  | 245,_=>cols245_ok
  | 246,_=>cols246_ok
  | 247,_=>cols247_ok
  | 248,_=>cols248_ok
  | 249,_=>cols249_ok
  | 250,_=>cols250_ok
  | 251,_=>cols251_ok
  | 252,_=>cols252_ok
  | 253,_=>cols253_ok
  | 254,_=>cols254_ok
  | 255,_=>cols255_ok
  | 256,_=>cols256_ok
  | 257,_=>cols257_ok
  | 258,_=>cols258_ok
  | 259,_=>cols259_ok
  | 260,_=>cols260_ok
  | 261,_=>cols261_ok
  | 262,_=>cols262_ok
  | 263,_=>cols263_ok
  | 264,_=>cols264_ok
  | 265,_=>cols265_ok
  | 266,_=>cols266_ok
  | 267,_=>cols267_ok
  | 268,_=>cols268_ok
  | 269,_=>cols269_ok
  | 270,_=>cols270_ok
  | 271,_=>cols271_ok
  | 272,_=>cols272_ok
  | 273,_=>cols273_ok
  | 274,_=>cols274_ok
  | 275,_=>cols275_ok
  | 276,_=>cols276_ok
  | 277,_=>cols277_ok
  | 278,_=>cols278_ok
  | 279,_=>cols279_ok
  | 280,_=>cols280_ok
  | 281,_=>cols281_ok
  | 282,_=>cols282_ok
  | 283,_=>cols283_ok
  | 284,_=>cols284_ok
  | 285,_=>cols285_ok
  | 286,_=>cols286_ok
  | 287,_=>cols287_ok
  | 288,_=>cols288_ok
  | 289,_=>cols289_ok
  | 290,_=>cols290_ok
  | 291,_=>cols291_ok
  | 292,_=>cols292_ok
  | 293,_=>cols293_ok
  | 294,_=>cols294_ok
  | 295,_=>cols295_ok
  | 296,_=>cols296_ok
  | 297,_=>cols297_ok
  | 298,_=>cols298_ok
  | 299,_=>cols299_ok
  | 300,_=>cols300_ok
  | 301,_=>cols301_ok
  | 302,_=>cols302_ok
  | 303,_=>cols303_ok
  | 304,_=>cols304_ok
  | 305,_=>cols305_ok
  | 306,_=>cols306_ok
  | 307,_=>cols307_ok
  | 308,_=>cols308_ok
  | 309,_=>cols309_ok
  | 310,_=>cols310_ok
  | 311,_=>cols311_ok
  | 312,_=>cols312_ok
  | 313,_=>cols313_ok
  | 314,_=>cols314_ok
  | 315,_=>cols315_ok
  | 316,_=>cols316_ok
  | 317,_=>cols317_ok
  | 318,_=>cols318_ok
  | 319,_=>cols319_ok
  | 320,_=>cols320_ok
  | 321,_=>cols321_ok
  | 322,_=>cols322_ok
  | 323,_=>cols323_ok
  | 324,_=>cols324_ok
  | 325,_=>cols325_ok
  | 326,_=>cols326_ok
  | 327,_=>cols327_ok
  | 328,_=>cols328_ok
  | 329,_=>cols329_ok
  | 330,_=>cols330_ok
  | 331,_=>cols331_ok
  | 332,_=>cols332_ok
  | 333,_=>cols333_ok
  | 334,_=>cols334_ok
  | 335,_=>cols335_ok
  | 336,_=>cols336_ok
  | 337,_=>cols337_ok
  | 338,_=>cols338_ok
  | 339,_=>cols339_ok
  | 340,_=>cols340_ok
  | 341,_=>cols341_ok
  | 342,_=>cols342_ok
  | 343,_=>cols343_ok
  | 344,_=>cols344_ok
  | 345,_=>cols345_ok
  | 346,_=>cols346_ok
  | 347,_=>cols347_ok
  | 348,_=>cols348_ok
  | 349,_=>cols349_ok
  | 350,_=>cols350_ok
  | 351,_=>cols351_ok
  | 352,_=>cols352_ok
  | 353,_=>cols353_ok
  | 354,_=>cols354_ok
  | 355,_=>cols355_ok
  | 356,_=>cols356_ok
  | 357,_=>cols357_ok
  | 358,_=>cols358_ok
  | 359,_=>cols359_ok
  | 360,_=>cols360_ok
  | 361,_=>cols361_ok
  | 362,_=>cols362_ok
  | 363,_=>cols363_ok
  | 364,_=>cols364_ok
  | 365,_=>cols365_ok
  | 366,_=>cols366_ok
  | 367,_=>cols367_ok
  | 368,_=>cols368_ok
  | 369,_=>cols369_ok
  | 370,_=>cols370_ok
  | 371,_=>cols371_ok
  | 372,_=>cols372_ok
  | 373,_=>cols373_ok
  | 374,_=>cols374_ok
  | 375,_=>cols375_ok
  | 376,_=>cols376_ok
  | 377,_=>cols377_ok
  | 378,_=>cols378_ok
  | 379,_=>cols379_ok
  | 380,_=>cols380_ok
  | 381,_=>cols381_ok
  | 382,_=>cols382_ok
  | 383,_=>cols383_ok
  | 384,_=>cols384_ok
  | 385,_=>cols385_ok
  | 386,_=>cols386_ok
  | n+387,h=>by omega

end
end LegendreP2.Joint.Packed.Refined
