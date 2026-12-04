import OppermannP2.HalfGreavesMixedRow49High0

namespace OppermannP2.HalfGreaves.MixedFamily.MixedRow49

set_option Elab.async false
set_option maxRecDepth 50000
set_option maxHeartbeats 0
set_option exponentiation.threshold 100000

open Reduced (lowPart joinLow highAcc joinHigh)

set_option maxHeartbeats 0 in
private theorem high6784 : highAcc rowCost 6784 128 (200280254294, 43329771105) = (201891969532, 45994115436) := 
  MixedPhysical.highAccWidth8_readout (r:=row) (bounds:=bounds) (a:=848) (n:=16)
    (state:=(200280254294, 43329771105)) (result:=(201891969532, 45994115436)) (by decide) (by decide +kernel)

theorem throughHigh6784 : highAcc rowCost 6784 3200 (0,0) = (201891969532, 45994115436) :=
  @joinHigh rowCost 6784 128 3072 (0,0) (200280254294, 43329771105) (201891969532, 45994115436) throughHigh6912 high6784

set_option maxHeartbeats 0 in
private theorem high6656 : highAcc rowCost 6656 128 (201891969532, 45994115436) = (203435062036, 48715353778) := 
  MixedPhysical.highAccWidth8_readout (r:=row) (bounds:=bounds) (a:=832) (n:=16)
    (state:=(201891969532, 45994115436)) (result:=(203435062036, 48715353778)) (by decide) (by decide +kernel)

theorem throughHigh6656 : highAcc rowCost 6656 3328 (0,0) = (203435062036, 48715353778) :=
  @joinHigh rowCost 6656 128 3200 (0,0) (201891969532, 45994115436) (203435062036, 48715353778) throughHigh6784 high6656

set_option maxHeartbeats 0 in
private theorem high6528 : highAcc rowCost 6528 128 (203435062036, 48715353778) = (204896231693, 51494014818) := 
  MixedPhysical.highAccWidth8_readout (r:=row) (bounds:=bounds) (a:=816) (n:=16)
    (state:=(203435062036, 48715353778)) (result:=(204896231693, 51494014818)) (by decide) (by decide +kernel)

theorem throughHigh6528 : highAcc rowCost 6528 3456 (0,0) = (204896231693, 51494014818) :=
  @joinHigh rowCost 6528 128 3328 (0,0) (203435062036, 48715353778) (204896231693, 51494014818) throughHigh6656 high6528

set_option maxHeartbeats 0 in
private theorem high6400 : highAcc rowCost 6400 128 (204896231693, 51494014818) = (206295411272, 54330721681) := 
  MixedPhysical.highAccWidth8_readout (r:=row) (bounds:=bounds) (a:=800) (n:=16)
    (state:=(204896231693, 51494014818)) (result:=(206295411272, 54330721681)) (by decide) (by decide +kernel)

theorem throughHigh6400 : highAcc rowCost 6400 3584 (0,0) = (206295411272, 54330721681) :=
  @joinHigh rowCost 6400 128 3456 (0,0) (204896231693, 51494014818) (206295411272, 54330721681) throughHigh6528 high6400

set_option maxHeartbeats 0 in
private theorem high6272 : highAcc rowCost 6272 128 (206295411272, 54330721681) = (207628573829, 57226181254) := 
  MixedPhysical.highAccWidth8_readout (r:=row) (bounds:=bounds) (a:=784) (n:=16)
    (state:=(206295411272, 54330721681)) (result:=(207628573829, 57226181254)) (by decide) (by decide +kernel)

theorem throughHigh6272 : highAcc rowCost 6272 3712 (0,0) = (207628573829, 57226181254) :=
  @joinHigh rowCost 6272 128 3584 (0,0) (206295411272, 54330721681) (207628573829, 57226181254) throughHigh6400 high6272

set_option maxHeartbeats 0 in
private theorem high6144 : highAcc rowCost 6144 128 (207628573829, 57226181254) = (208899173895, 60181168475) := 
  MixedPhysical.highAccWidth8_readout (r:=row) (bounds:=bounds) (a:=768) (n:=16)
    (state:=(207628573829, 57226181254)) (result:=(208899173895, 60181168475)) (by decide) (by decide +kernel)

theorem throughHigh6144 : highAcc rowCost 6144 3840 (0,0) = (208899173895, 60181168475) :=
  @joinHigh rowCost 6144 128 3712 (0,0) (207628573829, 57226181254) (208899173895, 60181168475) throughHigh6272 high6144

set_option maxHeartbeats 0 in
private theorem high6016 : highAcc rowCost 6016 128 (208899173895, 60181168475) = (210250868691, 63197450855) := 
  MixedPhysical.highAccWidth8_readout (r:=row) (bounds:=bounds) (a:=752) (n:=16)
    (state:=(208899173895, 60181168475)) (result:=(210250868691, 63197450855)) (by decide) (by decide +kernel)

theorem throughHigh6016 : highAcc rowCost 6016 3968 (0,0) = (210250868691, 63197450855) :=
  @joinHigh rowCost 6016 128 3840 (0,0) (208899173895, 60181168475) (210250868691, 63197450855) throughHigh6144 high6016

set_option maxHeartbeats 0 in
private theorem high5888 : highAcc rowCost 5888 128 (210250868691, 63197450855) = (211615483023, 66277520468) := 
  MixedPhysical.highAccWidth8_readout (r:=row) (bounds:=bounds) (a:=736) (n:=16)
    (state:=(210250868691, 63197450855)) (result:=(211615483023, 66277520468)) (by decide) (by decide +kernel)

theorem throughHigh5888 : highAcc rowCost 5888 4096 (0,0) = (211615483023, 66277520468) :=
  @joinHigh rowCost 5888 128 3968 (0,0) (210250868691, 63197450855) (211615483023, 66277520468) throughHigh6016 high5888

set_option maxHeartbeats 0 in
private theorem high5760 : highAcc rowCost 5760 128 (211615483023, 66277520468) = (212976148281, 69423535255) := 
  MixedPhysical.highAccWidth8_readout (r:=row) (bounds:=bounds) (a:=720) (n:=16)
    (state:=(211615483023, 66277520468)) (result:=(212976148281, 69423535255)) (by decide) (by decide +kernel)

theorem throughHigh5760 : highAcc rowCost 5760 4224 (0,0) = (212976148281, 69423535255) :=
  @joinHigh rowCost 5760 128 4096 (0,0) (211615483023, 66277520468) (212976148281, 69423535255) throughHigh5888 high5760

set_option maxHeartbeats 0 in
private theorem high5632 : highAcc rowCost 5632 128 (212976148281, 69423535255) = (214345837497, 72637478428) := 
  MixedPhysical.highAccWidth8_readout (r:=row) (bounds:=bounds) (a:=704) (n:=16)
    (state:=(212976148281, 69423535255)) (result:=(214345837497, 72637478428)) (by decide) (by decide +kernel)

theorem throughHigh5632 : highAcc rowCost 5632 4352 (0,0) = (214345837497, 72637478428) :=
  @joinHigh rowCost 5632 128 4224 (0,0) (212976148281, 69423535255) (214345837497, 72637478428) throughHigh5760 high5632

set_option maxHeartbeats 0 in
private theorem high5504 : highAcc rowCost 5504 128 (214345837497, 72637478428) = (215713827029, 75921202102) := 
  MixedPhysical.highAccWidth8_readout (r:=row) (bounds:=bounds) (a:=688) (n:=16)
    (state:=(214345837497, 72637478428)) (result:=(215713827029, 75921202102)) (by decide) (by decide +kernel)

theorem throughHigh5504 : highAcc rowCost 5504 4480 (0,0) = (215713827029, 75921202102) :=
  @joinHigh rowCost 5504 128 4352 (0,0) (214345837497, 72637478428) (215713827029, 75921202102) throughHigh5632 high5504

set_option maxHeartbeats 0 in
private theorem high5376 : highAcc rowCost 5376 128 (215713827029, 75921202102) = (217026656574, 79276599963) := 
  MixedPhysical.highAccWidth8_readout (r:=row) (bounds:=bounds) (a:=672) (n:=16)
    (state:=(215713827029, 75921202102)) (result:=(217026656574, 79276599963)) (by decide) (by decide +kernel)

theorem throughHigh5376 : highAcc rowCost 5376 4608 (0,0) = (217026656574, 79276599963) :=
  @joinHigh rowCost 5376 128 4480 (0,0) (215713827029, 75921202102) (217026656574, 79276599963) throughHigh5504 high5376

set_option maxHeartbeats 0 in
private theorem high5248 : highAcc rowCost 5248 128 (217026656574, 79276599963) = (218332127809, 82705613909) := 
  MixedPhysical.highAccWidth8_readout (r:=row) (bounds:=bounds) (a:=656) (n:=16)
    (state:=(217026656574, 79276599963)) (result:=(218332127809, 82705613909)) (by decide) (by decide +kernel)

theorem throughHigh5248 : highAcc rowCost 5248 4736 (0,0) = (218332127809, 82705613909) :=
  @joinHigh rowCost 5248 128 4608 (0,0) (217026656574, 79276599963) (218332127809, 82705613909) throughHigh5376 high5248

set_option maxHeartbeats 0 in
private theorem high5120 : highAcc rowCost 5120 128 (218332127809, 82705613909) = (219627072801, 86210151914) := 
  MixedPhysical.highAccWidth8_readout (r:=row) (bounds:=bounds) (a:=640) (n:=16)
    (state:=(218332127809, 82705613909)) (result:=(219627072801, 86210151914)) (by decide) (by decide +kernel)

theorem throughHigh5120 : highAcc rowCost 5120 4864 (0,0) = (219627072801, 86210151914) :=
  @joinHigh rowCost 5120 128 4736 (0,0) (218332127809, 82705613909) (219627072801, 86210151914) throughHigh5248 high5120

set_option maxHeartbeats 0 in
private theorem high4992 : highAcc rowCost 4992 128 (219627072801, 86210151914) = (220867491433, 89792223087) := 
  MixedPhysical.highAccWidth8_readout (r:=row) (bounds:=bounds) (a:=624) (n:=16)
    (state:=(219627072801, 86210151914)) (result:=(220867491433, 89792223087)) (by decide) (by decide +kernel)

theorem throughHigh4992 : highAcc rowCost 4992 4992 (0,0) = (220867491433, 89792223087) :=
  @joinHigh rowCost 4992 128 4864 (0,0) (219627072801, 86210151914) (220867491433, 89792223087) throughHigh5120 high4992

set_option maxHeartbeats 0 in
private theorem high4864 : highAcc rowCost 4864 128 (220867491433, 89792223087) = (222090608467, 93453989315) := 
  MixedPhysical.highAccWidth8_readout (r:=row) (bounds:=bounds) (a:=608) (n:=16)
    (state:=(220867491433, 89792223087)) (result:=(222090608467, 93453989315)) (by decide) (by decide +kernel)

theorem throughHigh4864 : highAcc rowCost 4864 5120 (0,0) = (222090608467, 93453989315) :=
  @joinHigh rowCost 4864 128 4992 (0,0) (220867491433, 89792223087) (222090608467, 93453989315) throughHigh4992 high4864

set_option maxHeartbeats 0 in
private theorem high4736 : highAcc rowCost 4736 128 (222090608467, 93453989315) = (223300233840, 97197596509) := 
  MixedPhysical.highAccWidth8_readout (r:=row) (bounds:=bounds) (a:=592) (n:=16)
    (state:=(222090608467, 93453989315)) (result:=(223300233840, 97197596509)) (by decide) (by decide +kernel)

theorem throughHigh4736 : highAcc rowCost 4736 5248 (0,0) = (223300233840, 97197596509) :=
  @joinHigh rowCost 4736 128 5120 (0,0) (222090608467, 93453989315) (223300233840, 97197596509) throughHigh4864 high4736

set_option maxHeartbeats 0 in
private theorem high4608 : highAcc rowCost 4608 128 (223300233840, 97197596509) = (224455394342, 101025360355) := 
  MixedPhysical.highAccWidth8_readout (r:=row) (bounds:=bounds) (a:=576) (n:=16)
    (state:=(223300233840, 97197596509)) (result:=(224455394342, 101025360355)) (by decide) (by decide +kernel)

theorem throughHigh4608 : highAcc rowCost 4608 5376 (0,0) = (224455394342, 101025360355) :=
  @joinHigh rowCost 4608 128 5248 (0,0) (223300233840, 97197596509) (224455394342, 101025360355) throughHigh4736 high4608

set_option maxHeartbeats 0 in
private theorem high4480 : highAcc rowCost 4480 128 (224455394342, 101025360355) = (225594627388, 104939760369) := 
  MixedPhysical.highAccWidth8_readout (r:=row) (bounds:=bounds) (a:=560) (n:=16)
    (state:=(224455394342, 101025360355)) (result:=(225594627388, 104939760369)) (by decide) (by decide +kernel)

theorem throughHigh4480 : highAcc rowCost 4480 5504 (0,0) = (225594627388, 104939760369) :=
  @joinHigh rowCost 4480 128 5376 (0,0) (224455394342, 101025360355) (225594627388, 104939760369) throughHigh4608 high4480

set_option maxHeartbeats 0 in
private theorem high4352 : highAcc rowCost 4352 128 (225594627388, 104939760369) = (226716995780, 108943314889) := 
  MixedPhysical.highAccWidth8_readout (r:=row) (bounds:=bounds) (a:=544) (n:=16)
    (state:=(225594627388, 104939760369)) (result:=(226716995780, 108943314889)) (by decide) (by decide +kernel)

theorem throughHigh4352 : highAcc rowCost 4352 5632 (0,0) = (226716995780, 108943314889) :=
  @joinHigh rowCost 4352 128 5504 (0,0) (225594627388, 104939760369) (226716995780, 108943314889) throughHigh4480 high4352

set_option maxHeartbeats 0 in
private theorem high4224 : highAcc rowCost 4224 128 (226716995780, 108943314889) = (227789957652, 113038767645) := 
  MixedPhysical.highAccWidth8_readout (r:=row) (bounds:=bounds) (a:=528) (n:=16)
    (state:=(226716995780, 108943314889)) (result:=(227789957652, 113038767645)) (by decide) (by decide +kernel)

theorem throughHigh4224 : highAcc rowCost 4224 5760 (0,0) = (227789957652, 113038767645) :=
  @joinHigh rowCost 4224 128 5632 (0,0) (226716995780, 108943314889) (227789957652, 113038767645) throughHigh4352 high4224

set_option maxHeartbeats 0 in
private theorem high4096 : highAcc rowCost 4096 128 (227789957652, 113038767645) = (228850539889, 117229021862) := 
  MixedPhysical.highAccWidth8_readout (r:=row) (bounds:=bounds) (a:=512) (n:=16)
    (state:=(227789957652, 113038767645)) (result:=(228850539889, 117229021862)) (by decide) (by decide +kernel)

theorem throughHigh4096 : highAcc rowCost 4096 5888 (0,0) = (228850539889, 117229021862) :=
  @joinHigh rowCost 4096 128 5760 (0,0) (227789957652, 113038767645) (228850539889, 117229021862) throughHigh4224 high4096

set_option maxHeartbeats 0 in
private theorem high3968 : highAcc rowCost 3968 128 (228850539889, 117229021862) = (229885473589, 121517066582) := 
  MixedPhysical.highAccWidth8_readout (r:=row) (bounds:=bounds) (a:=496) (n:=16)
    (state:=(228850539889, 117229021862)) (result:=(229885473589, 121517066582)) (by decide) (by decide +kernel)

theorem throughHigh3968 : highAcc rowCost 3968 6016 (0,0) = (229885473589, 121517066582) :=
  @joinHigh rowCost 3968 128 5888 (0,0) (228850539889, 117229021862) (229885473589, 121517066582) throughHigh4096 high3968

set_option maxHeartbeats 0 in
private theorem high3840 : highAcc rowCost 3840 128 (229885473589, 121517066582) = (230884020130, 125906185506) := 
  MixedPhysical.highAccWidth8_readout (r:=row) (bounds:=bounds) (a:=480) (n:=16)
    (state:=(229885473589, 121517066582)) (result:=(230884020130, 125906185506)) (by decide) (by decide +kernel)

theorem throughHigh3840 : highAcc rowCost 3840 6144 (0,0) = (230884020130, 125906185506) :=
  @joinHigh rowCost 3840 128 6016 (0,0) (229885473589, 121517066582) (230884020130, 125906185506) throughHigh3968 high3840

end OppermannP2.HalfGreaves.MixedFamily.MixedRow49
