import OppermannP2.HalfTerminalQuadraticStock64PrefixPrincipalBlock
import OppermannP2.HalfTerminalQuadraticStock64PrefixPrincipalFastScan

/-! Generated page receipts for all weighted scores in the shared stock prefix. -/

namespace OppermannP2.HalfTerminalQuadratic.ExtendedCover.Stock64

open OrdinaryPackedRuns

set_option Elab.async false
set_option maxRecDepth 65000
set_option maxHeartbeats 0
set_option exponentiation.threshold 10000000

private theorem hard18 :
    fastScanPrincipal true 2304 128 = (principalPageWords[18]!).1 :=
  lateStockEq% "Prefix principal H 2304"

private theorem intercept18 :
    fastScanPrincipal false 2304 128 = (principalPageWords[18]!).2 :=
  lateStockEq% "Prefix principal B 2304"

private def page18 : PrincipalBlock 2304 128 where
  hard := (principalPageWords[18]!).1
  intercept := (principalPageWords[18]!).2
  hard_checked := (fastScanPrincipal_eq _ _ _).symm.trans hard18
  intercept_checked := (fastScanPrincipal_eq _ _ _).symm.trans intercept18
  low_positive := by intro j lower _ small; omega

private theorem hard19 :
    fastScanPrincipal true 2432 128 = (principalPageWords[19]!).1 :=
  lateStockEq% "Prefix principal H 2432"

private theorem intercept19 :
    fastScanPrincipal false 2432 128 = (principalPageWords[19]!).2 :=
  lateStockEq% "Prefix principal B 2432"

private def page19 : PrincipalBlock 2432 128 where
  hard := (principalPageWords[19]!).1
  intercept := (principalPageWords[19]!).2
  hard_checked := (fastScanPrincipal_eq _ _ _).symm.trans hard19
  intercept_checked := (fastScanPrincipal_eq _ _ _).symm.trans intercept19
  low_positive := by intro j lower _ small; omega

private theorem hard20 :
    fastScanPrincipal true 2560 128 = (principalPageWords[20]!).1 :=
  lateStockEq% "Prefix principal H 2560"

private theorem intercept20 :
    fastScanPrincipal false 2560 128 = (principalPageWords[20]!).2 :=
  lateStockEq% "Prefix principal B 2560"

private def page20 : PrincipalBlock 2560 128 where
  hard := (principalPageWords[20]!).1
  intercept := (principalPageWords[20]!).2
  hard_checked := (fastScanPrincipal_eq _ _ _).symm.trans hard20
  intercept_checked := (fastScanPrincipal_eq _ _ _).symm.trans intercept20
  low_positive := by intro j lower _ small; omega

private theorem hard21 :
    fastScanPrincipal true 2688 128 = (principalPageWords[21]!).1 :=
  lateStockEq% "Prefix principal H 2688"

private theorem intercept21 :
    fastScanPrincipal false 2688 128 = (principalPageWords[21]!).2 :=
  lateStockEq% "Prefix principal B 2688"

private def page21 : PrincipalBlock 2688 128 where
  hard := (principalPageWords[21]!).1
  intercept := (principalPageWords[21]!).2
  hard_checked := (fastScanPrincipal_eq _ _ _).symm.trans hard21
  intercept_checked := (fastScanPrincipal_eq _ _ _).symm.trans intercept21
  low_positive := by intro j lower _ small; omega

private theorem hard22 :
    fastScanPrincipal true 2816 128 = (principalPageWords[22]!).1 :=
  lateStockEq% "Prefix principal H 2816"

private theorem intercept22 :
    fastScanPrincipal false 2816 128 = (principalPageWords[22]!).2 :=
  lateStockEq% "Prefix principal B 2816"

private def page22 : PrincipalBlock 2816 128 where
  hard := (principalPageWords[22]!).1
  intercept := (principalPageWords[22]!).2
  hard_checked := (fastScanPrincipal_eq _ _ _).symm.trans hard22
  intercept_checked := (fastScanPrincipal_eq _ _ _).symm.trans intercept22
  low_positive := by intro j lower _ small; omega

private theorem hard23 :
    fastScanPrincipal true 2944 128 = (principalPageWords[23]!).1 :=
  lateStockEq% "Prefix principal H 2944"

private theorem intercept23 :
    fastScanPrincipal false 2944 128 = (principalPageWords[23]!).2 :=
  lateStockEq% "Prefix principal B 2944"

private def page23 : PrincipalBlock 2944 128 where
  hard := (principalPageWords[23]!).1
  intercept := (principalPageWords[23]!).2
  hard_checked := (fastScanPrincipal_eq _ _ _).symm.trans hard23
  intercept_checked := (fastScanPrincipal_eq _ _ _).symm.trans intercept23
  low_positive := by intro j lower _ small; omega

def principalPages3 : PrincipalBlock 2304 768 :=
  page18
    |>.append page19
    |>.append page20
    |>.append page21
    |>.append page22
    |>.append page23

end OppermannP2.HalfTerminalQuadratic.ExtendedCover.Stock64
