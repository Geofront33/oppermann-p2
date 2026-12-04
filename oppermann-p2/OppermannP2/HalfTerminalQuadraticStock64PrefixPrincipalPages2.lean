import OppermannP2.HalfTerminalQuadraticStock64PrefixPrincipalBlock
import OppermannP2.HalfTerminalQuadraticStock64PrefixPrincipalFastScan

/-! Generated page receipts for all weighted scores in the shared stock prefix. -/

namespace OppermannP2.HalfTerminalQuadratic.ExtendedCover.Stock64

open OrdinaryPackedRuns

set_option Elab.async false
set_option maxRecDepth 65000
set_option maxHeartbeats 0
set_option exponentiation.threshold 10000000

private theorem hard12 :
    fastScanPrincipal true 1536 128 = (principalPageWords[12]!).1 :=
  lateStockEq% "Prefix principal H 1536"

private theorem intercept12 :
    fastScanPrincipal false 1536 128 = (principalPageWords[12]!).2 :=
  lateStockEq% "Prefix principal B 1536"

private def page12 : PrincipalBlock 1536 128 where
  hard := (principalPageWords[12]!).1
  intercept := (principalPageWords[12]!).2
  hard_checked := (fastScanPrincipal_eq _ _ _).symm.trans hard12
  intercept_checked := (fastScanPrincipal_eq _ _ _).symm.trans intercept12
  low_positive := by intro j lower _ small; omega

private theorem hard13 :
    fastScanPrincipal true 1664 128 = (principalPageWords[13]!).1 :=
  lateStockEq% "Prefix principal H 1664"

private theorem intercept13 :
    fastScanPrincipal false 1664 128 = (principalPageWords[13]!).2 :=
  lateStockEq% "Prefix principal B 1664"

private def page13 : PrincipalBlock 1664 128 where
  hard := (principalPageWords[13]!).1
  intercept := (principalPageWords[13]!).2
  hard_checked := (fastScanPrincipal_eq _ _ _).symm.trans hard13
  intercept_checked := (fastScanPrincipal_eq _ _ _).symm.trans intercept13
  low_positive := by intro j lower _ small; omega

private theorem hard14 :
    fastScanPrincipal true 1792 128 = (principalPageWords[14]!).1 :=
  lateStockEq% "Prefix principal H 1792"

private theorem intercept14 :
    fastScanPrincipal false 1792 128 = (principalPageWords[14]!).2 :=
  lateStockEq% "Prefix principal B 1792"

private def page14 : PrincipalBlock 1792 128 where
  hard := (principalPageWords[14]!).1
  intercept := (principalPageWords[14]!).2
  hard_checked := (fastScanPrincipal_eq _ _ _).symm.trans hard14
  intercept_checked := (fastScanPrincipal_eq _ _ _).symm.trans intercept14
  low_positive := by intro j lower _ small; omega

private theorem hard15 :
    fastScanPrincipal true 1920 128 = (principalPageWords[15]!).1 :=
  lateStockEq% "Prefix principal H 1920"

private theorem intercept15 :
    fastScanPrincipal false 1920 128 = (principalPageWords[15]!).2 :=
  lateStockEq% "Prefix principal B 1920"

private def page15 : PrincipalBlock 1920 128 where
  hard := (principalPageWords[15]!).1
  intercept := (principalPageWords[15]!).2
  hard_checked := (fastScanPrincipal_eq _ _ _).symm.trans hard15
  intercept_checked := (fastScanPrincipal_eq _ _ _).symm.trans intercept15
  low_positive := by intro j lower _ small; omega

private theorem hard16 :
    fastScanPrincipal true 2048 128 = (principalPageWords[16]!).1 :=
  lateStockEq% "Prefix principal H 2048"

private theorem intercept16 :
    fastScanPrincipal false 2048 128 = (principalPageWords[16]!).2 :=
  lateStockEq% "Prefix principal B 2048"

private def page16 : PrincipalBlock 2048 128 where
  hard := (principalPageWords[16]!).1
  intercept := (principalPageWords[16]!).2
  hard_checked := (fastScanPrincipal_eq _ _ _).symm.trans hard16
  intercept_checked := (fastScanPrincipal_eq _ _ _).symm.trans intercept16
  low_positive := by intro j lower _ small; omega

private theorem hard17 :
    fastScanPrincipal true 2176 128 = (principalPageWords[17]!).1 :=
  lateStockEq% "Prefix principal H 2176"

private theorem intercept17 :
    fastScanPrincipal false 2176 128 = (principalPageWords[17]!).2 :=
  lateStockEq% "Prefix principal B 2176"

private def page17 : PrincipalBlock 2176 128 where
  hard := (principalPageWords[17]!).1
  intercept := (principalPageWords[17]!).2
  hard_checked := (fastScanPrincipal_eq _ _ _).symm.trans hard17
  intercept_checked := (fastScanPrincipal_eq _ _ _).symm.trans intercept17
  low_positive := by intro j lower _ small; omega

def principalPages2 : PrincipalBlock 1536 768 :=
  page12
    |>.append page13
    |>.append page14
    |>.append page15
    |>.append page16
    |>.append page17

end OppermannP2.HalfTerminalQuadratic.ExtendedCover.Stock64
