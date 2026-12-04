import OppermannP2.HalfTerminalQuadraticStock64PrefixPrincipalBlock
import OppermannP2.HalfTerminalQuadraticStock64PrefixPrincipalFastScan

/-! Generated page receipts for all weighted scores in the shared stock prefix. -/

namespace OppermannP2.HalfTerminalQuadratic.ExtendedCover.Stock64

open OrdinaryPackedRuns

set_option Elab.async false
set_option maxRecDepth 65000
set_option maxHeartbeats 0
set_option exponentiation.threshold 10000000

private theorem hard0 :
    fastScanPrincipal true 0 128 = (principalPageWords[0]!).1 :=
  lateStockEq% "Prefix principal H 0"

private theorem intercept0 :
    fastScanPrincipal false 0 128 = (principalPageWords[0]!).2 :=
  lateStockEq% "Prefix principal B 0"

private theorem positive0 :
    (List.range' 0 128).all (fun j => prefixPositive (principalScore j)) = true :=
  lateStockEq% "Prefix low numerator signs 0"

private def page0 : PrincipalBlock 0 128 where
  hard := (principalPageWords[0]!).1
  intercept := (principalPageWords[0]!).2
  hard_checked := (fastScanPrincipal_eq _ _ _).symm.trans hard0
  intercept_checked := (fastScanPrincipal_eq _ _ _).symm.trans intercept0
  low_positive := low_positive_of_page (first:=0) (count:=128) positive0

private theorem hard1 :
    fastScanPrincipal true 128 128 = (principalPageWords[1]!).1 :=
  lateStockEq% "Prefix principal H 128"

private theorem intercept1 :
    fastScanPrincipal false 128 128 = (principalPageWords[1]!).2 :=
  lateStockEq% "Prefix principal B 128"

private theorem positive1 :
    (List.range' 128 128).all (fun j => prefixPositive (principalScore j)) = true :=
  lateStockEq% "Prefix low numerator signs 128"

private def page1 : PrincipalBlock 128 128 where
  hard := (principalPageWords[1]!).1
  intercept := (principalPageWords[1]!).2
  hard_checked := (fastScanPrincipal_eq _ _ _).symm.trans hard1
  intercept_checked := (fastScanPrincipal_eq _ _ _).symm.trans intercept1
  low_positive := low_positive_of_page (first:=128) (count:=128) positive1

private theorem hard2 :
    fastScanPrincipal true 256 128 = (principalPageWords[2]!).1 :=
  lateStockEq% "Prefix principal H 256"

private theorem intercept2 :
    fastScanPrincipal false 256 128 = (principalPageWords[2]!).2 :=
  lateStockEq% "Prefix principal B 256"

private theorem positive2 :
    (List.range' 256 128).all (fun j => prefixPositive (principalScore j)) = true :=
  lateStockEq% "Prefix low numerator signs 256"

private def page2 : PrincipalBlock 256 128 where
  hard := (principalPageWords[2]!).1
  intercept := (principalPageWords[2]!).2
  hard_checked := (fastScanPrincipal_eq _ _ _).symm.trans hard2
  intercept_checked := (fastScanPrincipal_eq _ _ _).symm.trans intercept2
  low_positive := low_positive_of_page (first:=256) (count:=128) positive2

private theorem hard3 :
    fastScanPrincipal true 384 128 = (principalPageWords[3]!).1 :=
  lateStockEq% "Prefix principal H 384"

private theorem intercept3 :
    fastScanPrincipal false 384 128 = (principalPageWords[3]!).2 :=
  lateStockEq% "Prefix principal B 384"

private theorem positive3 :
    (List.range' 384 128).all (fun j => prefixPositive (principalScore j)) = true :=
  lateStockEq% "Prefix low numerator signs 384"

private def page3 : PrincipalBlock 384 128 where
  hard := (principalPageWords[3]!).1
  intercept := (principalPageWords[3]!).2
  hard_checked := (fastScanPrincipal_eq _ _ _).symm.trans hard3
  intercept_checked := (fastScanPrincipal_eq _ _ _).symm.trans intercept3
  low_positive := low_positive_of_page (first:=384) (count:=128) positive3

private theorem hard4 :
    fastScanPrincipal true 512 128 = (principalPageWords[4]!).1 :=
  lateStockEq% "Prefix principal H 512"

private theorem intercept4 :
    fastScanPrincipal false 512 128 = (principalPageWords[4]!).2 :=
  lateStockEq% "Prefix principal B 512"

private theorem positive4 :
    (List.range' 512 128).all (fun j => prefixPositive (principalScore j)) = true :=
  lateStockEq% "Prefix low numerator signs 512"

private def page4 : PrincipalBlock 512 128 where
  hard := (principalPageWords[4]!).1
  intercept := (principalPageWords[4]!).2
  hard_checked := (fastScanPrincipal_eq _ _ _).symm.trans hard4
  intercept_checked := (fastScanPrincipal_eq _ _ _).symm.trans intercept4
  low_positive := low_positive_of_page (first:=512) (count:=128) positive4

private theorem hard5 :
    fastScanPrincipal true 640 128 = (principalPageWords[5]!).1 :=
  lateStockEq% "Prefix principal H 640"

private theorem intercept5 :
    fastScanPrincipal false 640 128 = (principalPageWords[5]!).2 :=
  lateStockEq% "Prefix principal B 640"

private theorem positive5 :
    (List.range' 640 128).all (fun j => prefixPositive (principalScore j)) = true :=
  lateStockEq% "Prefix low numerator signs 640"

private def page5 : PrincipalBlock 640 128 where
  hard := (principalPageWords[5]!).1
  intercept := (principalPageWords[5]!).2
  hard_checked := (fastScanPrincipal_eq _ _ _).symm.trans hard5
  intercept_checked := (fastScanPrincipal_eq _ _ _).symm.trans intercept5
  low_positive := low_positive_of_page (first:=640) (count:=128) positive5

def principalPages0 : PrincipalBlock 0 768 :=
  page0
    |>.append page1
    |>.append page2
    |>.append page3
    |>.append page4
    |>.append page5

end OppermannP2.HalfTerminalQuadratic.ExtendedCover.Stock64
