import FiveObservedThrough2246
import ObservedAt2246
import FiveReceiptThrough2066At1664Count1024
import FiveReceiptThrough2066At2688Count1024
import FiveReceiptThrough2066At3712Count1024
import FiveReceiptThrough2066At4736Count1024
import FiveReceiptThrough2066At5760Count512
import FiveReceiptThrough2066At6272Count128
import FiveReceiptThrough2066At9472Count128
import FiveReceiptThrough2066At9600Count256
import FiveReceiptThrough2066At9856Count1024
import FiveReceiptThrough2066At10880Count1024
import FiveReceiptThrough2066At11904Count1024
import FiveReceiptThrough2066At12928Count1024
import FiveReceiptThrough2066At13952Count1024
import FiveReceiptThrough2066At14976Count1024
import FiveReceiptThrough2066At16000Count1024
import FiveReceiptThrough2066At17024Count1024
import FiveReceiptThrough2066At18048Count1024
import FiveReceiptThrough2066At19072Count1024
import FiveReceiptThrough2066At20096Count1024
import FiveReceiptThrough2066At21120Count1024
import FiveReceiptThrough2066At22144Count1024
import FiveReceiptThrough2066At23168Count1024
import FiveReceiptThrough2066At24192Count1024
import FiveReceiptThrough2066At25216Count976

open OppermannP2 OppermannP2.HalfTerminalFive

set_option Elab.async false
set_option maxRecDepth 100000
set_option maxHeartbeats 0
set_option exponentiation.threshold 200000000

namespace FiveObservedRow38

noncomputable def limits : ℕ → Limits :=
  splitLimits 2246 FiveObservedThrough2246.limits (fun _ => FivePackedReplay.ObservedAt2246.caps)

private theorem limits_eq (i : ℕ) (early : i < 2066) :
    FiveObservedThrough2066.limits i = limits i := by
  have live : i < 2246 := by omega
  rw [limits, splitLimits, ite_eq_left live, FiveObservedThrough2246.prefix_limits_eq i early]


private theorem checked1664 : Receipt38.checkLimits limits 1664 1024 = true :=
  Receipt38.checkLimits_congr_stage FiveReceiptThrough2066At1664Count1024.bounded limits_eq FiveReceiptThrough2066At1664Count1024.checked

private theorem checked2688 : Receipt38.checkLimits limits 2688 1024 = true :=
  Receipt38.checkLimits_congr_stage FiveReceiptThrough2066At2688Count1024.bounded limits_eq FiveReceiptThrough2066At2688Count1024.checked

private theorem checked3712 : Receipt38.checkLimits limits 3712 1024 = true :=
  Receipt38.checkLimits_congr_stage FiveReceiptThrough2066At3712Count1024.bounded limits_eq FiveReceiptThrough2066At3712Count1024.checked

private theorem checked2688Through4736 :
    Receipt38.checkLimits limits 2688 2048 = true :=
  Receipt38.checkLimits_append (by decide) checked2688 checked3712

private theorem checked1664Through4736 :
    Receipt38.checkLimits limits 1664 3072 = true :=
  Receipt38.checkLimits_append (by decide) checked1664 checked2688Through4736

private theorem checked4736 : Receipt38.checkLimits limits 4736 1024 = true :=
  Receipt38.checkLimits_congr_stage FiveReceiptThrough2066At4736Count1024.bounded limits_eq FiveReceiptThrough2066At4736Count1024.checked

private theorem checked5760 : Receipt38.checkLimits limits 5760 512 = true :=
  Receipt38.checkLimits_congr_stage FiveReceiptThrough2066At5760Count512.bounded limits_eq FiveReceiptThrough2066At5760Count512.checked

private theorem checked6272 : Receipt38.checkLimits limits 6272 128 = true :=
  Receipt38.checkLimits_congr_stage FiveReceiptThrough2066At6272Count128.bounded limits_eq FiveReceiptThrough2066At6272Count128.checked

private theorem checked6400 : Receipt38.checkLimits limits 6400 128 = true :=
  fiveReceiptTrue%

private theorem checked6272Through6528 :
    Receipt38.checkLimits limits 6272 256 = true :=
  Receipt38.checkLimits_append (by decide) checked6272 checked6400

private theorem checked6528 : Receipt38.checkLimits limits 6528 256 = true :=
  fiveReceiptTrue%

private theorem checked6272Through6784 :
    Receipt38.checkLimits limits 6272 512 = true :=
  Receipt38.checkLimits_append (by decide) checked6272Through6528 checked6528

private theorem checked5760Through6784 :
    Receipt38.checkLimits limits 5760 1024 = true :=
  Receipt38.checkLimits_append (by decide) checked5760 checked6272Through6784

private theorem checked6784 : Receipt38.checkLimits limits 6784 1024 = true :=
  fiveReceiptTrue%

private theorem checked5760Through7808 :
    Receipt38.checkLimits limits 5760 2048 = true :=
  Receipt38.checkLimits_append (by decide) checked5760Through6784 checked6784

private theorem checked4736Through7808 :
    Receipt38.checkLimits limits 4736 3072 = true :=
  Receipt38.checkLimits_append (by decide) checked4736 checked5760Through7808

private theorem checked1664Through7808 :
    Receipt38.checkLimits limits 1664 6144 = true :=
  Receipt38.checkLimits_append (by decide) checked1664Through4736 checked4736Through7808

private theorem checked7808 : Receipt38.checkLimits limits 7808 1024 = true :=
  fiveReceiptTrue%

private theorem checked8832 : Receipt38.checkLimits limits 8832 512 = true :=
  fiveReceiptTrue%

private theorem checked9344 : Receipt38.checkLimits limits 9344 128 = true :=
  fiveReceiptTrue%

private theorem checked9472 : Receipt38.checkLimits limits 9472 128 = true :=
  Receipt38.checkLimits_congr_stage FiveReceiptThrough2066At9472Count128.bounded limits_eq FiveReceiptThrough2066At9472Count128.checked

private theorem checked9344Through9600 :
    Receipt38.checkLimits limits 9344 256 = true :=
  Receipt38.checkLimits_append (by decide) checked9344 checked9472

private theorem checked9600 : Receipt38.checkLimits limits 9600 256 = true :=
  Receipt38.checkLimits_congr_stage FiveReceiptThrough2066At9600Count256.bounded limits_eq FiveReceiptThrough2066At9600Count256.checked

private theorem checked9344Through9856 :
    Receipt38.checkLimits limits 9344 512 = true :=
  Receipt38.checkLimits_append (by decide) checked9344Through9600 checked9600

private theorem checked8832Through9856 :
    Receipt38.checkLimits limits 8832 1024 = true :=
  Receipt38.checkLimits_append (by decide) checked8832 checked9344Through9856

private theorem checked9856 : Receipt38.checkLimits limits 9856 1024 = true :=
  Receipt38.checkLimits_congr_stage FiveReceiptThrough2066At9856Count1024.bounded limits_eq FiveReceiptThrough2066At9856Count1024.checked

private theorem checked8832Through10880 :
    Receipt38.checkLimits limits 8832 2048 = true :=
  Receipt38.checkLimits_append (by decide) checked8832Through9856 checked9856

private theorem checked7808Through10880 :
    Receipt38.checkLimits limits 7808 3072 = true :=
  Receipt38.checkLimits_append (by decide) checked7808 checked8832Through10880

private theorem checked10880 : Receipt38.checkLimits limits 10880 1024 = true :=
  Receipt38.checkLimits_congr_stage FiveReceiptThrough2066At10880Count1024.bounded limits_eq FiveReceiptThrough2066At10880Count1024.checked

private theorem checked11904 : Receipt38.checkLimits limits 11904 1024 = true :=
  Receipt38.checkLimits_congr_stage FiveReceiptThrough2066At11904Count1024.bounded limits_eq FiveReceiptThrough2066At11904Count1024.checked

private theorem checked12928 : Receipt38.checkLimits limits 12928 1024 = true :=
  Receipt38.checkLimits_congr_stage FiveReceiptThrough2066At12928Count1024.bounded limits_eq FiveReceiptThrough2066At12928Count1024.checked

private theorem checked11904Through13952 :
    Receipt38.checkLimits limits 11904 2048 = true :=
  Receipt38.checkLimits_append (by decide) checked11904 checked12928

private theorem checked10880Through13952 :
    Receipt38.checkLimits limits 10880 3072 = true :=
  Receipt38.checkLimits_append (by decide) checked10880 checked11904Through13952

private theorem checked7808Through13952 :
    Receipt38.checkLimits limits 7808 6144 = true :=
  Receipt38.checkLimits_append (by decide) checked7808Through10880 checked10880Through13952

private theorem checked1664Through13952 :
    Receipt38.checkLimits limits 1664 12288 = true :=
  Receipt38.checkLimits_append (by decide) checked1664Through7808 checked7808Through13952

private theorem checked13952 : Receipt38.checkLimits limits 13952 1024 = true :=
  Receipt38.checkLimits_congr_stage FiveReceiptThrough2066At13952Count1024.bounded limits_eq FiveReceiptThrough2066At13952Count1024.checked

private theorem checked14976 : Receipt38.checkLimits limits 14976 1024 = true :=
  Receipt38.checkLimits_congr_stage FiveReceiptThrough2066At14976Count1024.bounded limits_eq FiveReceiptThrough2066At14976Count1024.checked

private theorem checked16000 : Receipt38.checkLimits limits 16000 1024 = true :=
  Receipt38.checkLimits_congr_stage FiveReceiptThrough2066At16000Count1024.bounded limits_eq FiveReceiptThrough2066At16000Count1024.checked

private theorem checked14976Through17024 :
    Receipt38.checkLimits limits 14976 2048 = true :=
  Receipt38.checkLimits_append (by decide) checked14976 checked16000

private theorem checked13952Through17024 :
    Receipt38.checkLimits limits 13952 3072 = true :=
  Receipt38.checkLimits_append (by decide) checked13952 checked14976Through17024

private theorem checked17024 : Receipt38.checkLimits limits 17024 1024 = true :=
  Receipt38.checkLimits_congr_stage FiveReceiptThrough2066At17024Count1024.bounded limits_eq FiveReceiptThrough2066At17024Count1024.checked

private theorem checked18048 : Receipt38.checkLimits limits 18048 1024 = true :=
  Receipt38.checkLimits_congr_stage FiveReceiptThrough2066At18048Count1024.bounded limits_eq FiveReceiptThrough2066At18048Count1024.checked

private theorem checked19072 : Receipt38.checkLimits limits 19072 1024 = true :=
  Receipt38.checkLimits_congr_stage FiveReceiptThrough2066At19072Count1024.bounded limits_eq FiveReceiptThrough2066At19072Count1024.checked

private theorem checked18048Through20096 :
    Receipt38.checkLimits limits 18048 2048 = true :=
  Receipt38.checkLimits_append (by decide) checked18048 checked19072

private theorem checked17024Through20096 :
    Receipt38.checkLimits limits 17024 3072 = true :=
  Receipt38.checkLimits_append (by decide) checked17024 checked18048Through20096

private theorem checked13952Through20096 :
    Receipt38.checkLimits limits 13952 6144 = true :=
  Receipt38.checkLimits_append (by decide) checked13952Through17024 checked17024Through20096

private theorem checked20096 : Receipt38.checkLimits limits 20096 1024 = true :=
  Receipt38.checkLimits_congr_stage FiveReceiptThrough2066At20096Count1024.bounded limits_eq FiveReceiptThrough2066At20096Count1024.checked

private theorem checked21120 : Receipt38.checkLimits limits 21120 1024 = true :=
  Receipt38.checkLimits_congr_stage FiveReceiptThrough2066At21120Count1024.bounded limits_eq FiveReceiptThrough2066At21120Count1024.checked

private theorem checked22144 : Receipt38.checkLimits limits 22144 1024 = true :=
  Receipt38.checkLimits_congr_stage FiveReceiptThrough2066At22144Count1024.bounded limits_eq FiveReceiptThrough2066At22144Count1024.checked

private theorem checked21120Through23168 :
    Receipt38.checkLimits limits 21120 2048 = true :=
  Receipt38.checkLimits_append (by decide) checked21120 checked22144

private theorem checked20096Through23168 :
    Receipt38.checkLimits limits 20096 3072 = true :=
  Receipt38.checkLimits_append (by decide) checked20096 checked21120Through23168

private theorem checked23168 : Receipt38.checkLimits limits 23168 1024 = true :=
  Receipt38.checkLimits_congr_stage FiveReceiptThrough2066At23168Count1024.bounded limits_eq FiveReceiptThrough2066At23168Count1024.checked

private theorem checked24192 : Receipt38.checkLimits limits 24192 1024 = true :=
  Receipt38.checkLimits_congr_stage FiveReceiptThrough2066At24192Count1024.bounded limits_eq FiveReceiptThrough2066At24192Count1024.checked

private theorem checked25216 : Receipt38.checkLimits limits 25216 976 = true :=
  Receipt38.checkLimits_congr_stage FiveReceiptThrough2066At25216Count976.bounded limits_eq FiveReceiptThrough2066At25216Count976.checked

private theorem checked24192Through26192 :
    Receipt38.checkLimits limits 24192 2000 = true :=
  Receipt38.checkLimits_append (by decide) checked24192 checked25216

private theorem checked23168Through26192 :
    Receipt38.checkLimits limits 23168 3024 = true :=
  Receipt38.checkLimits_append (by decide) checked23168 checked24192Through26192

private theorem checked20096Through26192 :
    Receipt38.checkLimits limits 20096 6096 = true :=
  Receipt38.checkLimits_append (by decide) checked20096Through23168 checked23168Through26192

private theorem checked13952Through26192 :
    Receipt38.checkLimits limits 13952 12240 = true :=
  Receipt38.checkLimits_append (by decide) checked13952Through20096 checked20096Through26192

private theorem checked1664Through26192 :
    Receipt38.checkLimits limits 1664 24528 = true :=
  Receipt38.checkLimits_append (by decide) checked1664Through13952 checked13952Through26192


theorem holdsAt {n : ℕ} (band : InFiniteScore 26592 26608 n) : HoldsAt n := by
  apply row38_of_observed band (Receipt38.checked_of_checkLimits checked1664Through26192)
  intro A _
  exact ObservedSegment.through_last_with_caps FiveObservedThrough2246.segment FivePackedReplay.Through8.seed
    (row38_large band) (by decide) band FivePackedReplay.ObservedAt2246.checked

#print axioms holdsAt

end FiveObservedRow38
