import LegendreP2.InitialFactorials

namespace OppermannP2.InitialCertificate

open LegendreP2.FiniteCheck LegendreP2.Initial

set_option Elab.async false
set_option maxRecDepth 65536
set_option maxHeartbeats 0

private noncomputable def anchors0 := primeGapTree% (include_str ".."/".."/"initial-data"/"half-0.cert")
private noncomputable def inverse0 := primeGapInverse% (include_str ".."/".."/"initial-data"/"half-0.cert")

theorem localWindow0 : PrimeWindow 50400672 57629858 224 :=
  verify_window_factor _ _ _ 13 (factorValue% 13) anchors0 inverse0
    (factorIdentity% 13) (by decide)
    (Nat.le_of_lt_succ (Nat.sqrt_lt'.mpr (by decide +kernel)))
    (by decide +kernel) (by decide +kernel)

private noncomputable def anchors1 := primeGapTree% (include_str ".."/".."/"initial-data"/"half-1.cert")
private noncomputable def inverse1 := primeGapInverse% (include_str ".."/".."/"initial-data"/"half-1.cert")

theorem localWindow1 : PrimeWindow 75600672 82499928 224 :=
  verify_window_factor _ _ _ 14 (factorValue% 14) anchors1 inverse1
    (factorIdentity% 14) (by decide)
    (Nat.le_of_lt_succ (Nat.sqrt_lt'.mpr (by decide +kernel)))
    (by decide +kernel) (by decide +kernel)

private noncomputable def anchors2 := primeGapTree% (include_str ".."/".."/"initial-data"/"half-2.cert")
private noncomputable def inverse2 := primeGapInverse% (include_str ".."/".."/"initial-data"/"half-2.cert")

theorem localWindow2 : PrimeWindow 129600768 138420350 256 :=
  verify_window_factor _ _ _ 14 (factorValue% 14) anchors2 inverse2
    (factorIdentity% 14) (by decide)
    (Nat.le_of_lt_succ (Nat.sqrt_lt'.mpr (by decide +kernel)))
    (by decide +kernel) (by decide +kernel)

private noncomputable def anchors3 := primeGapTree% (include_str ".."/".."/"initial-data"/"half-3.cert")
private noncomputable def inverse3 := primeGapInverse% (include_str ".."/".."/"initial-data"/"half-3.cert")

theorem localWindow3 : PrimeWindow 194400768 203024690 256 :=
  verify_window_factor _ _ _ 14 (factorValue% 14) anchors3 inverse3
    (factorIdentity% 14) (by decide)
    (Nat.le_of_lt_succ (Nat.sqrt_lt'.mpr (by decide +kernel)))
    (by decide +kernel) (by decide +kernel)

private noncomputable def anchors4 := primeGapTree% (include_str ".."/".."/"initial-data"/"half-4.cert")
private noncomputable def inverse4 := primeGapInverse% (include_str ".."/".."/"initial-data"/"half-4.cert")

theorem localWindow4 : PrimeWindow 291600640 300098866 256 :=
  verify_window_factor _ _ _ 15 (factorValue% 15) anchors4 inverse4
    (factorIdentity% 15) (by decide)
    (Nat.le_of_lt_succ (Nat.sqrt_lt'.mpr (by decide +kernel)))
    (by decide +kernel) (by decide +kernel)

end OppermannP2.InitialCertificate
