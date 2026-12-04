import OppermannP2.HalfTerminalQuadraticStock64PrefixPrincipalBlock
import OppermannP2.HalfTerminalQuadraticStock64PrefixPrincipalFastScan

/-! Generated page receipts for all weighted scores in the shared stock prefix. -/

namespace OppermannP2.HalfTerminalQuadratic.ExtendedCover.Stock64

open OrdinaryPackedRuns

set_option Elab.async false
set_option maxRecDepth 65000
set_option maxHeartbeats 0
set_option exponentiation.threshold 10000000

private theorem hard6 :
    fastScanPrincipal true 768 128 = (principalPageWords[6]!).1 :=
  lateStockEq% "Prefix principal H 768"

private theorem intercept6 :
    fastScanPrincipal false 768 128 = (principalPageWords[6]!).2 :=
  lateStockEq% "Prefix principal B 768"

private theorem positive6 :
    (List.range' 768 128).all (fun j => prefixPositive (principalScore j)) = true :=
  lateStockEq% "Prefix low numerator signs 768"

private def page6 : PrincipalBlock 768 128 where
  hard := (principalPageWords[6]!).1
  intercept := (principalPageWords[6]!).2
  hard_checked := (fastScanPrincipal_eq _ _ _).symm.trans hard6
  intercept_checked := (fastScanPrincipal_eq _ _ _).symm.trans intercept6
  low_positive := low_positive_of_page (first:=768) (count:=128) positive6

private theorem hard7 :
    fastScanPrincipal true 896 128 = (principalPageWords[7]!).1 :=
  lateStockEq% "Prefix principal H 896"

private theorem intercept7 :
    fastScanPrincipal false 896 128 = (principalPageWords[7]!).2 :=
  lateStockEq% "Prefix principal B 896"

private theorem positive7 :
    (List.range' 896 128).all (fun j => prefixPositive (principalScore j)) = true :=
  lateStockEq% "Prefix low numerator signs 896"

private def page7 : PrincipalBlock 896 128 where
  hard := (principalPageWords[7]!).1
  intercept := (principalPageWords[7]!).2
  hard_checked := (fastScanPrincipal_eq _ _ _).symm.trans hard7
  intercept_checked := (fastScanPrincipal_eq _ _ _).symm.trans intercept7
  low_positive := low_positive_of_page (first:=896) (count:=128) positive7

private theorem hard8 :
    fastScanPrincipal true 1024 128 = (principalPageWords[8]!).1 :=
  lateStockEq% "Prefix principal H 1024"

private theorem intercept8 :
    fastScanPrincipal false 1024 128 = (principalPageWords[8]!).2 :=
  lateStockEq% "Prefix principal B 1024"

private theorem positive8 :
    (List.range' 1024 128).all (fun j => prefixPositive (principalScore j)) = true :=
  lateStockEq% "Prefix low numerator signs 1024"

private def page8 : PrincipalBlock 1024 128 where
  hard := (principalPageWords[8]!).1
  intercept := (principalPageWords[8]!).2
  hard_checked := (fastScanPrincipal_eq _ _ _).symm.trans hard8
  intercept_checked := (fastScanPrincipal_eq _ _ _).symm.trans intercept8
  low_positive := low_positive_of_page (first:=1024) (count:=128) positive8

private theorem hard9 :
    fastScanPrincipal true 1152 128 = (principalPageWords[9]!).1 :=
  lateStockEq% "Prefix principal H 1152"

private theorem intercept9 :
    fastScanPrincipal false 1152 128 = (principalPageWords[9]!).2 :=
  lateStockEq% "Prefix principal B 1152"

private theorem positive9 :
    (List.range' 1152 64).all (fun j => prefixPositive (principalScore j)) = true :=
  lateStockEq% "Prefix low numerator signs 1152"

private def page9 : PrincipalBlock 1152 128 where
  hard := (principalPageWords[9]!).1
  intercept := (principalPageWords[9]!).2
  hard_checked := (fastScanPrincipal_eq _ _ _).symm.trans hard9
  intercept_checked := (fastScanPrincipal_eq _ _ _).symm.trans intercept9
  low_positive := low_positive_of_page (first:=1152) (count:=128) positive9

private theorem hard10 :
    fastScanPrincipal true 1280 128 = (principalPageWords[10]!).1 :=
  lateStockEq% "Prefix principal H 1280"

private theorem intercept10 :
    fastScanPrincipal false 1280 128 = (principalPageWords[10]!).2 :=
  lateStockEq% "Prefix principal B 1280"

private def page10 : PrincipalBlock 1280 128 where
  hard := (principalPageWords[10]!).1
  intercept := (principalPageWords[10]!).2
  hard_checked := (fastScanPrincipal_eq _ _ _).symm.trans hard10
  intercept_checked := (fastScanPrincipal_eq _ _ _).symm.trans intercept10
  low_positive := by intro j lower _ small; omega

private theorem hard11 :
    fastScanPrincipal true 1408 128 = (principalPageWords[11]!).1 :=
  lateStockEq% "Prefix principal H 1408"

private theorem intercept11 :
    fastScanPrincipal false 1408 128 = (principalPageWords[11]!).2 :=
  lateStockEq% "Prefix principal B 1408"

private def page11 : PrincipalBlock 1408 128 where
  hard := (principalPageWords[11]!).1
  intercept := (principalPageWords[11]!).2
  hard_checked := (fastScanPrincipal_eq _ _ _).symm.trans hard11
  intercept_checked := (fastScanPrincipal_eq _ _ _).symm.trans intercept11
  low_positive := by intro j lower _ small; omega

def principalPages1 : PrincipalBlock 768 768 :=
  page6
    |>.append page7
    |>.append page8
    |>.append page9
    |>.append page10
    |>.append page11

end OppermannP2.HalfTerminalQuadratic.ExtendedCover.Stock64
