import Mathlib.Data.Nat.Basic

namespace OppermannP2.HalfJoint.FirstClamped.Refined

/-- A proposed stage at each score, using the first aligned address. -/
def pickedStage (k : ℕ) : ℕ :=
  if k < 3520 then
    if k < 2624 then
      if k < 2240 then
        if k < 2112 then
          if k < 2080 then
            0
          else
            8
        else
          if k < 2144 then
            16
          else
            if k < 2176 then
              24
            else
              32
      else
        if k < 2432 then
          if k < 2304 then
            48
          else
            if k < 2368 then
              64
            else
              80
        else
          if k < 2496 then
            96
          else
            if k < 2560 then
              112
            else
              128
    else
      if k < 3008 then
        if k < 2816 then
          if k < 2688 then
            144
          else
            if k < 2752 then
              160
            else
              176
        else
          if k < 2880 then
            192
          else
            if k < 2944 then
              208
            else
              224
      else
        if k < 3200 then
          if k < 3072 then
            240
          else
            if k < 3136 then
              256
            else
              272
        else
          if k < 3264 then
            288
          else
            if k < 3328 then
              304
            else
              320
  else
    if k < 6068 then
      if k < 5192 then
        if k < 4444 then
          if k < 4352 then
            323
          else
            336
        else
          if k < 4816 then
            320
          else
            if k < 5008 then
              304
            else
              288
      else
        if k < 5632 then
          if k < 5340 then
            272
          else
            if k < 5484 then
              256
            else
              240
        else
          if k < 5776 then
            224
          else
            if k < 5924 then
              208
            else
              192
    else
      if k < 6932 then
        if k < 6500 then
          if k < 6212 then
            176
          else
            if k < 6356 then
              160
            else
              144
        else
          if k < 6644 then
            128
          else
            if k < 6788 then
              112
            else
              96
      else
        if k < 7356 then
          if k < 7072 then
            80
          else
            if k < 7212 then
              64
            else
              48
        else
          if k < 7496 then
            32
          else
            if k < 7636 then
              16
            else
              0

end OppermannP2.HalfJoint.FirstClamped.Refined
