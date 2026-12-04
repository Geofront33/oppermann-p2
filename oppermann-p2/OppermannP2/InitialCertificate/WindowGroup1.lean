import LegendreP2.InitialFactorials

namespace OppermannP2.InitialCertificate

open LegendreP2.FiniteCheck LegendreP2.Initial

set_option Elab.async false
set_option maxRecDepth 65536
set_option maxHeartbeats 0

private noncomputable def anchors5 := primeGapTree% (include_str ".."/".."/"initial-data"/"half-5.cert")
private noncomputable def inverse5 := primeGapInverse% (include_str ".."/".."/"initial-data"/"half-5.cert")

theorem localWindow5 : PrimeWindow 512578800 524175398 300 :=
  verify_window_factor _ _ _ 15 (factorValue% 15) anchors5 inverse5
    (factorIdentity% 15) (by decide)
    (Nat.le_of_lt_succ (Nat.sqrt_lt'.mpr (by decide +kernel)))
    (by decide +kernel) (by decide +kernel)

private noncomputable def anchors6 := primeGapTree% (include_str ".."/".."/"initial-data"/"half-6.cert")
private noncomputable def inverse6 := primeGapInverse% (include_str ".."/".."/"initial-data"/"half-6.cert")

theorem localWindow6 : PrimeWindow 768867600 780377380 300 :=
  verify_window_factor _ _ _ 15 (factorValue% 15) anchors6 inverse6
    (factorIdentity% 15) (by decide)
    (Nat.le_of_lt_succ (Nat.sqrt_lt'.mpr (by decide +kernel)))
    (by decide +kernel) (by decide +kernel)

private noncomputable def anchors7 := primeGapTree% (include_str ".."/".."/"initial-data"/"half-7.cert")
private noncomputable def inverse7 := primeGapInverse% (include_str ".."/".."/"initial-data"/"half-7.cert")

theorem localWindow7 : PrimeWindow 1153300800 1164753425 300 :=
  verify_window_factor _ _ _ 16 (factorValue% 16) anchors7 inverse7
    (factorIdentity% 16) (by decide)
    (Nat.le_of_lt_succ (Nat.sqrt_lt'.mpr (by decide +kernel)))
    (by decide +kernel) (by decide +kernel)

private noncomputable def anchors8 := primeGapTree% (include_str ".."/".."/"initial-data"/"half-8.cert")
private noncomputable def inverse8 := primeGapInverse% (include_str ".."/".."/"initial-data"/"half-8.cert")

theorem localWindow8 : PrimeWindow 1729950600 1744654538 300 :=
  verify_window_factor _ _ _ 16 (factorValue% 16) anchors8 inverse8
    (factorIdentity% 16) (by decide)
    (Nat.le_of_lt_succ (Nat.sqrt_lt'.mpr (by decide +kernel)))
    (by decide +kernel) (by decide +kernel)

private noncomputable def anchors9 := primeGapTree% (include_str ".."/".."/"initial-data"/"half-9.cert")
private noncomputable def inverse9 := primeGapInverse% (include_str ".."/".."/"initial-data"/"half-9.cert")

theorem localWindow9 : PrimeWindow 3113910360 3135048092 360 :=
  verify_window_factor _ _ _ 16 (factorValue% 16) anchors9 inverse9
    (factorIdentity% 16) (by decide)
    (Nat.le_of_lt_succ (Nat.sqrt_lt'.mpr (by decide +kernel)))
    (by decide +kernel) (by decide +kernel)

end OppermannP2.InitialCertificate
