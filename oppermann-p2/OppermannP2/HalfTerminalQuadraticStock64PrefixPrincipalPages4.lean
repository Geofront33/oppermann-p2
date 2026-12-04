import OppermannP2.HalfTerminalQuadraticStock64PrefixPrincipalBlock
import OppermannP2.HalfTerminalQuadraticStock64PrefixPrincipalFastScan

/-! Generated page receipts for all weighted scores in the shared stock prefix. -/

namespace OppermannP2.HalfTerminalQuadratic.ExtendedCover.Stock64

open OrdinaryPackedRuns

set_option Elab.async false
set_option maxRecDepth 65000
set_option maxHeartbeats 0
set_option exponentiation.threshold 10000000

private theorem hard24 :
    fastScanPrincipal true 3072 128 = (principalPageWords[24]!).1 :=
  lateStockEq% "Prefix principal H 3072"

private theorem intercept24 :
    fastScanPrincipal false 3072 128 = (principalPageWords[24]!).2 :=
  lateStockEq% "Prefix principal B 3072"

private def page24 : PrincipalBlock 3072 128 where
  hard := (principalPageWords[24]!).1
  intercept := (principalPageWords[24]!).2
  hard_checked := (fastScanPrincipal_eq _ _ _).symm.trans hard24
  intercept_checked := (fastScanPrincipal_eq _ _ _).symm.trans intercept24
  low_positive := by intro j lower _ small; omega

private theorem hard25 :
    fastScanPrincipal true 3200 128 = (principalPageWords[25]!).1 :=
  lateStockEq% "Prefix principal H 3200"

private theorem intercept25 :
    fastScanPrincipal false 3200 128 = (principalPageWords[25]!).2 :=
  lateStockEq% "Prefix principal B 3200"

private def page25 : PrincipalBlock 3200 128 where
  hard := (principalPageWords[25]!).1
  intercept := (principalPageWords[25]!).2
  hard_checked := (fastScanPrincipal_eq _ _ _).symm.trans hard25
  intercept_checked := (fastScanPrincipal_eq _ _ _).symm.trans intercept25
  low_positive := by intro j lower _ small; omega

private theorem hard26 :
    fastScanPrincipal true 3328 128 = (principalPageWords[26]!).1 :=
  lateStockEq% "Prefix principal H 3328"

private theorem intercept26 :
    fastScanPrincipal false 3328 128 = (principalPageWords[26]!).2 :=
  lateStockEq% "Prefix principal B 3328"

private def page26 : PrincipalBlock 3328 128 where
  hard := (principalPageWords[26]!).1
  intercept := (principalPageWords[26]!).2
  hard_checked := (fastScanPrincipal_eq _ _ _).symm.trans hard26
  intercept_checked := (fastScanPrincipal_eq _ _ _).symm.trans intercept26
  low_positive := by intro j lower _ small; omega

private theorem hard27 :
    fastScanPrincipal true 3456 128 = (principalPageWords[27]!).1 :=
  lateStockEq% "Prefix principal H 3456"

private theorem intercept27 :
    fastScanPrincipal false 3456 128 = (principalPageWords[27]!).2 :=
  lateStockEq% "Prefix principal B 3456"

private def page27 : PrincipalBlock 3456 128 where
  hard := (principalPageWords[27]!).1
  intercept := (principalPageWords[27]!).2
  hard_checked := (fastScanPrincipal_eq _ _ _).symm.trans hard27
  intercept_checked := (fastScanPrincipal_eq _ _ _).symm.trans intercept27
  low_positive := by intro j lower _ small; omega

private theorem hard28 :
    fastScanPrincipal true 3584 128 = (principalPageWords[28]!).1 :=
  lateStockEq% "Prefix principal H 3584"

private theorem intercept28 :
    fastScanPrincipal false 3584 128 = (principalPageWords[28]!).2 :=
  lateStockEq% "Prefix principal B 3584"

private def page28 : PrincipalBlock 3584 128 where
  hard := (principalPageWords[28]!).1
  intercept := (principalPageWords[28]!).2
  hard_checked := (fastScanPrincipal_eq _ _ _).symm.trans hard28
  intercept_checked := (fastScanPrincipal_eq _ _ _).symm.trans intercept28
  low_positive := by intro j lower _ small; omega

private theorem hard29 :
    fastScanPrincipal true 3712 33 = (principalPageWords[29]!).1 :=
  lateStockEq% "Prefix principal H 3712"

private theorem intercept29 :
    fastScanPrincipal false 3712 33 = (principalPageWords[29]!).2 :=
  lateStockEq% "Prefix principal B 3712"

private def page29 : PrincipalBlock 3712 33 where
  hard := (principalPageWords[29]!).1
  intercept := (principalPageWords[29]!).2
  hard_checked := (fastScanPrincipal_eq _ _ _).symm.trans hard29
  intercept_checked := (fastScanPrincipal_eq _ _ _).symm.trans intercept29
  low_positive := by intro j lower _ small; omega

def principalPages4 : PrincipalBlock 3072 673 :=
  page24
    |>.append page25
    |>.append page26
    |>.append page27
    |>.append page28
    |>.append page29

end OppermannP2.HalfTerminalQuadratic.ExtendedCover.Stock64
