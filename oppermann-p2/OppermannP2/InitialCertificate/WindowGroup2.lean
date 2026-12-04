import LegendreP2.InitialFactorials

namespace OppermannP2.InitialCertificate

open LegendreP2.FiniteCheck LegendreP2.Initial

set_option Elab.async false
set_option maxRecDepth 65536
set_option maxHeartbeats 0

private noncomputable def anchors10 := primeGapTree% (include_str ".."/".."/"initial-data"/"half-10.cert")
private noncomputable def inverse10 := primeGapInverse% (include_str ".."/".."/"initial-data"/"half-10.cert")

theorem localWindow10 : PrimeWindow 4670865000 4691955008 360 :=
  verify_window_factor _ _ _ 17 (factorValue% 17) anchors10 inverse10
    (factorIdentity% 17) (by decide)
    (Nat.le_of_lt_succ (Nat.sqrt_lt'.mpr (by decide +kernel)))
    (by decide +kernel) (by decide +kernel)

private noncomputable def anchors11 := primeGapTree% (include_str ".."/".."/"initial-data"/"half-11.cert")
private noncomputable def inverse11 := primeGapInverse% (include_str ".."/".."/"initial-data"/"half-11.cert")

theorem localWindow11 : PrimeWindow 7006296960 7027355271 360 :=
  verify_window_factor _ _ _ 17 (factorValue% 17) anchors11 inverse11
    (factorIdentity% 17) (by decide)
    (Nat.le_of_lt_succ (Nat.sqrt_lt'.mpr (by decide +kernel)))
    (by decide +kernel) (by decide +kernel)

private noncomputable def anchors12 := primeGapTree% (include_str ".."/".."/"initial-data"/"half-12.cert")
private noncomputable def inverse12 := primeGapInverse% (include_str ".."/".."/"initial-data"/"half-12.cert")

theorem localWindow12 : PrimeWindow 11677160800 11703138468 400 :=
  verify_window_factor _ _ _ 17 (factorValue% 17) anchors12 inverse12
    (factorIdentity% 17) (by decide)
    (Nat.le_of_lt_succ (Nat.sqrt_lt'.mpr (by decide +kernel)))
    (by decide +kernel) (by decide +kernel)

private noncomputable def anchors13 := primeGapTree% (include_str ".."/".."/"initial-data"/"half-13.cert")
private noncomputable def inverse13 := primeGapInverse% (include_str ".."/".."/"initial-data"/"half-13.cert")

theorem localWindow13 : PrimeWindow 17515740400 17541698817 400 :=
  verify_window_factor _ _ _ 18 (factorValue% 18) anchors13 inverse13
    (factorIdentity% 18) (by decide)
    (Nat.le_of_lt_succ (Nat.sqrt_lt'.mpr (by decide +kernel)))
    (by decide +kernel) (by decide +kernel)

private noncomputable def anchors14 := primeGapTree% (include_str ".."/".."/"initial-data"/"half-14.cert")
private noncomputable def inverse14 := primeGapInverse% (include_str ".."/".."/"initial-data"/"half-14.cert")

theorem localWindow14 : PrimeWindow 31138514288 31174964445 464 :=
  verify_window_factor _ _ _ 18 (factorValue% 18) anchors14 inverse14
    (factorIdentity% 18) (by decide)
    (Nat.le_of_lt_succ (Nat.sqrt_lt'.mpr (by decide +kernel)))
    (by decide +kernel) (by decide +kernel)

end OppermannP2.InitialCertificate
