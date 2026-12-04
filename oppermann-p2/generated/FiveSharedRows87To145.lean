import FiveSharedRows87To145Rows87To92
import FiveSharedRows87To145Rows93To98
import FiveSharedRows87To145Rows99To104
import FiveSharedRows87To145Rows105To110
import FiveSharedRows87To145Rows111To116
import FiveSharedRows87To145Rows117To122
import FiveSharedRows87To145Rows123To128
import FiveSharedRows87To145Rows129To134
import FiveSharedRows87To145Rows135To140
import FiveSharedRows87To145Rows141To145
import OppermannP2.HalfTerminalFiveHorizonVerified
import FiveArchiveThrough2428

open OppermannP2 OppermannP2.HalfTerminalFive
open OppermannP2.HalfTerminalFive.SharedBatch
open Finset
open LegendreP2.Elementary (up)
open HalfTerminalQuadratic (centeredFee lowWord lowWordFromBank lowWord_eq_bank middleWord)
open private receiptWord from OppermannP2.HalfTerminalFiveMomentBudget

set_option Elab.async false
set_option maxRecDepth 90000
set_option maxHeartbeats 0
set_option exponentiation.threshold 200000000

namespace FiveSharedRows87To145

open private large from OppermannP2.HalfTerminalFiveHorizonVerified

theorem holdsAt {n : ℕ} (band : InFiniteScore 27376 28320 n) : HoldsAt n := by
  by_cases before87 : (n+1)^128≤2^27392
  · have inside : InFiniteScore 27376 27392 n := ⟨band.1, before87⟩
    exact Row87.holds inside (fun _ _ => FiveArchiveThrough2428.observed
      (large (i:=87) (by decide) inside) (by decide) inside)
  by_cases before88 : (n+1)^128≤2^27408
  · have inside : InFiniteScore 27392 27408 n := ⟨(lt_of_not_ge before87).le, before88⟩
    exact Row88.holds inside (fun _ _ => FiveArchiveThrough2428.observed
      (large (i:=88) (by decide) inside) (by decide) inside)
  by_cases before89 : (n+1)^128≤2^27424
  · have inside : InFiniteScore 27408 27424 n := ⟨(lt_of_not_ge before88).le, before89⟩
    exact Row89.holds inside (fun _ _ => FiveArchiveThrough2428.observed
      (large (i:=89) (by decide) inside) (by decide) inside)
  by_cases before90 : (n+1)^128≤2^27440
  · have inside : InFiniteScore 27424 27440 n := ⟨(lt_of_not_ge before89).le, before90⟩
    exact Row90.holds inside (fun _ _ => FiveArchiveThrough2428.observed
      (large (i:=90) (by decide) inside) (by decide) inside)
  by_cases before91 : (n+1)^128≤2^27456
  · have inside : InFiniteScore 27440 27456 n := ⟨(lt_of_not_ge before90).le, before91⟩
    exact Row91.holds inside (fun _ _ => FiveArchiveThrough2428.observed
      (large (i:=91) (by decide) inside) (by decide) inside)
  by_cases before92 : (n+1)^128≤2^27472
  · have inside : InFiniteScore 27456 27472 n := ⟨(lt_of_not_ge before91).le, before92⟩
    exact Row92.holds inside (fun _ _ => FiveArchiveThrough2428.observed
      (large (i:=92) (by decide) inside) (by decide) inside)
  by_cases before93 : (n+1)^128≤2^27488
  · have inside : InFiniteScore 27472 27488 n := ⟨(lt_of_not_ge before92).le, before93⟩
    exact Row93.holds inside (fun _ _ => FiveArchiveThrough2428.observed
      (large (i:=93) (by decide) inside) (by decide) inside)
  by_cases before94 : (n+1)^128≤2^27504
  · have inside : InFiniteScore 27488 27504 n := ⟨(lt_of_not_ge before93).le, before94⟩
    exact Row94.holds inside (fun _ _ => FiveArchiveThrough2428.observed
      (large (i:=94) (by decide) inside) (by decide) inside)
  by_cases before95 : (n+1)^128≤2^27520
  · have inside : InFiniteScore 27504 27520 n := ⟨(lt_of_not_ge before94).le, before95⟩
    exact Row95.holds inside (fun _ _ => FiveArchiveThrough2428.observed
      (large (i:=95) (by decide) inside) (by decide) inside)
  by_cases before96 : (n+1)^128≤2^27536
  · have inside : InFiniteScore 27520 27536 n := ⟨(lt_of_not_ge before95).le, before96⟩
    exact Row96.holds inside (fun _ _ => FiveArchiveThrough2428.observed
      (large (i:=96) (by decide) inside) (by decide) inside)
  by_cases before97 : (n+1)^128≤2^27552
  · have inside : InFiniteScore 27536 27552 n := ⟨(lt_of_not_ge before96).le, before97⟩
    exact Row97.holds inside (fun _ _ => FiveArchiveThrough2428.observed
      (large (i:=97) (by decide) inside) (by decide) inside)
  by_cases before98 : (n+1)^128≤2^27568
  · have inside : InFiniteScore 27552 27568 n := ⟨(lt_of_not_ge before97).le, before98⟩
    exact Row98.holds inside (fun _ _ => FiveArchiveThrough2428.observed
      (large (i:=98) (by decide) inside) (by decide) inside)
  by_cases before99 : (n+1)^128≤2^27584
  · have inside : InFiniteScore 27568 27584 n := ⟨(lt_of_not_ge before98).le, before99⟩
    exact Row99.holds inside (fun _ _ => FiveArchiveThrough2428.observed
      (large (i:=99) (by decide) inside) (by decide) inside)
  by_cases before100 : (n+1)^128≤2^27600
  · have inside : InFiniteScore 27584 27600 n := ⟨(lt_of_not_ge before99).le, before100⟩
    exact Row100.holds inside (fun _ _ => FiveArchiveThrough2428.observed
      (large (i:=100) (by decide) inside) (by decide) inside)
  by_cases before101 : (n+1)^128≤2^27616
  · have inside : InFiniteScore 27600 27616 n := ⟨(lt_of_not_ge before100).le, before101⟩
    exact Row101.holds inside (fun _ _ => FiveArchiveThrough2428.observed
      (large (i:=101) (by decide) inside) (by decide) inside)
  by_cases before102 : (n+1)^128≤2^27632
  · have inside : InFiniteScore 27616 27632 n := ⟨(lt_of_not_ge before101).le, before102⟩
    exact Row102.holds inside (fun _ _ => FiveArchiveThrough2428.observed
      (large (i:=102) (by decide) inside) (by decide) inside)
  by_cases before103 : (n+1)^128≤2^27648
  · have inside : InFiniteScore 27632 27648 n := ⟨(lt_of_not_ge before102).le, before103⟩
    exact Row103.holds inside (fun _ _ => FiveArchiveThrough2428.observed
      (large (i:=103) (by decide) inside) (by decide) inside)
  by_cases before104 : (n+1)^128≤2^27664
  · have inside : InFiniteScore 27648 27664 n := ⟨(lt_of_not_ge before103).le, before104⟩
    exact Row104.holds inside (fun _ _ => FiveArchiveThrough2428.observed
      (large (i:=104) (by decide) inside) (by decide) inside)
  by_cases before105 : (n+1)^128≤2^27680
  · have inside : InFiniteScore 27664 27680 n := ⟨(lt_of_not_ge before104).le, before105⟩
    exact Row105.holds inside (fun _ _ => FiveArchiveThrough2428.observed
      (large (i:=105) (by decide) inside) (by decide) inside)
  by_cases before106 : (n+1)^128≤2^27696
  · have inside : InFiniteScore 27680 27696 n := ⟨(lt_of_not_ge before105).le, before106⟩
    exact Row106.holds inside (fun _ _ => FiveArchiveThrough2428.observed
      (large (i:=106) (by decide) inside) (by decide) inside)
  by_cases before107 : (n+1)^128≤2^27712
  · have inside : InFiniteScore 27696 27712 n := ⟨(lt_of_not_ge before106).le, before107⟩
    exact Row107.holds inside (fun _ _ => FiveArchiveThrough2428.observed
      (large (i:=107) (by decide) inside) (by decide) inside)
  by_cases before108 : (n+1)^128≤2^27728
  · have inside : InFiniteScore 27712 27728 n := ⟨(lt_of_not_ge before107).le, before108⟩
    exact Row108.holds inside (fun _ _ => FiveArchiveThrough2428.observed
      (large (i:=108) (by decide) inside) (by decide) inside)
  by_cases before109 : (n+1)^128≤2^27744
  · have inside : InFiniteScore 27728 27744 n := ⟨(lt_of_not_ge before108).le, before109⟩
    exact Row109.holds inside (fun _ _ => FiveArchiveThrough2428.observed
      (large (i:=109) (by decide) inside) (by decide) inside)
  by_cases before110 : (n+1)^128≤2^27760
  · have inside : InFiniteScore 27744 27760 n := ⟨(lt_of_not_ge before109).le, before110⟩
    exact Row110.holds inside (fun _ _ => FiveArchiveThrough2428.observed
      (large (i:=110) (by decide) inside) (by decide) inside)
  by_cases before111 : (n+1)^128≤2^27776
  · have inside : InFiniteScore 27760 27776 n := ⟨(lt_of_not_ge before110).le, before111⟩
    exact Row111.holds inside (fun _ _ => FiveArchiveThrough2428.observed
      (large (i:=111) (by decide) inside) (by decide) inside)
  by_cases before112 : (n+1)^128≤2^27792
  · have inside : InFiniteScore 27776 27792 n := ⟨(lt_of_not_ge before111).le, before112⟩
    exact Row112.holds inside (fun _ _ => FiveArchiveThrough2428.observed
      (large (i:=112) (by decide) inside) (by decide) inside)
  by_cases before113 : (n+1)^128≤2^27808
  · have inside : InFiniteScore 27792 27808 n := ⟨(lt_of_not_ge before112).le, before113⟩
    exact Row113.holds inside (fun _ _ => FiveArchiveThrough2428.observed
      (large (i:=113) (by decide) inside) (by decide) inside)
  by_cases before114 : (n+1)^128≤2^27824
  · have inside : InFiniteScore 27808 27824 n := ⟨(lt_of_not_ge before113).le, before114⟩
    exact Row114.holds inside (fun _ _ => FiveArchiveThrough2428.observed
      (large (i:=114) (by decide) inside) (by decide) inside)
  by_cases before115 : (n+1)^128≤2^27840
  · have inside : InFiniteScore 27824 27840 n := ⟨(lt_of_not_ge before114).le, before115⟩
    exact Row115.holds inside (fun _ _ => FiveArchiveThrough2428.observed
      (large (i:=115) (by decide) inside) (by decide) inside)
  by_cases before116 : (n+1)^128≤2^27856
  · have inside : InFiniteScore 27840 27856 n := ⟨(lt_of_not_ge before115).le, before116⟩
    exact Row116.holds inside (fun _ _ => FiveArchiveThrough2428.observed
      (large (i:=116) (by decide) inside) (by decide) inside)
  by_cases before117 : (n+1)^128≤2^27872
  · have inside : InFiniteScore 27856 27872 n := ⟨(lt_of_not_ge before116).le, before117⟩
    exact Row117.holds inside (fun _ _ => FiveArchiveThrough2428.observed
      (large (i:=117) (by decide) inside) (by decide) inside)
  by_cases before118 : (n+1)^128≤2^27888
  · have inside : InFiniteScore 27872 27888 n := ⟨(lt_of_not_ge before117).le, before118⟩
    exact Row118.holds inside (fun _ _ => FiveArchiveThrough2428.observed
      (large (i:=118) (by decide) inside) (by decide) inside)
  by_cases before119 : (n+1)^128≤2^27904
  · have inside : InFiniteScore 27888 27904 n := ⟨(lt_of_not_ge before118).le, before119⟩
    exact Row119.holds inside (fun _ _ => FiveArchiveThrough2428.observed
      (large (i:=119) (by decide) inside) (by decide) inside)
  by_cases before120 : (n+1)^128≤2^27920
  · have inside : InFiniteScore 27904 27920 n := ⟨(lt_of_not_ge before119).le, before120⟩
    exact Row120.holds inside (fun _ _ => FiveArchiveThrough2428.observed
      (large (i:=120) (by decide) inside) (by decide) inside)
  by_cases before121 : (n+1)^128≤2^27936
  · have inside : InFiniteScore 27920 27936 n := ⟨(lt_of_not_ge before120).le, before121⟩
    exact Row121.holds inside (fun _ _ => FiveArchiveThrough2428.observed
      (large (i:=121) (by decide) inside) (by decide) inside)
  by_cases before122 : (n+1)^128≤2^27952
  · have inside : InFiniteScore 27936 27952 n := ⟨(lt_of_not_ge before121).le, before122⟩
    exact Row122.holds inside (fun _ _ => FiveArchiveThrough2428.observed
      (large (i:=122) (by decide) inside) (by decide) inside)
  by_cases before123 : (n+1)^128≤2^27968
  · have inside : InFiniteScore 27952 27968 n := ⟨(lt_of_not_ge before122).le, before123⟩
    exact Row123.holds inside (fun _ _ => FiveArchiveThrough2428.observed
      (large (i:=123) (by decide) inside) (by decide) inside)
  by_cases before124 : (n+1)^128≤2^27984
  · have inside : InFiniteScore 27968 27984 n := ⟨(lt_of_not_ge before123).le, before124⟩
    exact Row124.holds inside (fun _ _ => FiveArchiveThrough2428.observed
      (large (i:=124) (by decide) inside) (by decide) inside)
  by_cases before125 : (n+1)^128≤2^28000
  · have inside : InFiniteScore 27984 28000 n := ⟨(lt_of_not_ge before124).le, before125⟩
    exact Row125.holds inside (fun _ _ => FiveArchiveThrough2428.observed
      (large (i:=125) (by decide) inside) (by decide) inside)
  by_cases before126 : (n+1)^128≤2^28016
  · have inside : InFiniteScore 28000 28016 n := ⟨(lt_of_not_ge before125).le, before126⟩
    exact Row126.holds inside (fun _ _ => FiveArchiveThrough2428.observed
      (large (i:=126) (by decide) inside) (by decide) inside)
  by_cases before127 : (n+1)^128≤2^28032
  · have inside : InFiniteScore 28016 28032 n := ⟨(lt_of_not_ge before126).le, before127⟩
    exact Row127.holds inside (fun _ _ => FiveArchiveThrough2428.observed
      (large (i:=127) (by decide) inside) (by decide) inside)
  by_cases before128 : (n+1)^128≤2^28048
  · have inside : InFiniteScore 28032 28048 n := ⟨(lt_of_not_ge before127).le, before128⟩
    exact Row128.holds inside (fun _ _ => FiveArchiveThrough2428.observed
      (large (i:=128) (by decide) inside) (by decide) inside)
  by_cases before129 : (n+1)^128≤2^28064
  · have inside : InFiniteScore 28048 28064 n := ⟨(lt_of_not_ge before128).le, before129⟩
    exact Row129.holds inside (fun _ _ => FiveArchiveThrough2428.observed
      (large (i:=129) (by decide) inside) (by decide) inside)
  by_cases before130 : (n+1)^128≤2^28080
  · have inside : InFiniteScore 28064 28080 n := ⟨(lt_of_not_ge before129).le, before130⟩
    exact Row130.holds inside (fun _ _ => FiveArchiveThrough2428.observed
      (large (i:=130) (by decide) inside) (by decide) inside)
  by_cases before131 : (n+1)^128≤2^28096
  · have inside : InFiniteScore 28080 28096 n := ⟨(lt_of_not_ge before130).le, before131⟩
    exact Row131.holds inside (fun _ _ => FiveArchiveThrough2428.observed
      (large (i:=131) (by decide) inside) (by decide) inside)
  by_cases before132 : (n+1)^128≤2^28112
  · have inside : InFiniteScore 28096 28112 n := ⟨(lt_of_not_ge before131).le, before132⟩
    exact Row132.holds inside (fun _ _ => FiveArchiveThrough2428.observed
      (large (i:=132) (by decide) inside) (by decide) inside)
  by_cases before133 : (n+1)^128≤2^28128
  · have inside : InFiniteScore 28112 28128 n := ⟨(lt_of_not_ge before132).le, before133⟩
    exact Row133.holds inside (fun _ _ => FiveArchiveThrough2428.observed
      (large (i:=133) (by decide) inside) (by decide) inside)
  by_cases before134 : (n+1)^128≤2^28144
  · have inside : InFiniteScore 28128 28144 n := ⟨(lt_of_not_ge before133).le, before134⟩
    exact Row134.holds inside (fun _ _ => FiveArchiveThrough2428.observed
      (large (i:=134) (by decide) inside) (by decide) inside)
  by_cases before135 : (n+1)^128≤2^28160
  · have inside : InFiniteScore 28144 28160 n := ⟨(lt_of_not_ge before134).le, before135⟩
    exact Row135.holds inside (fun _ _ => FiveArchiveThrough2428.observed
      (large (i:=135) (by decide) inside) (by decide) inside)
  by_cases before136 : (n+1)^128≤2^28176
  · have inside : InFiniteScore 28160 28176 n := ⟨(lt_of_not_ge before135).le, before136⟩
    exact Row136.holds inside (fun _ _ => FiveArchiveThrough2428.observed
      (large (i:=136) (by decide) inside) (by decide) inside)
  by_cases before137 : (n+1)^128≤2^28192
  · have inside : InFiniteScore 28176 28192 n := ⟨(lt_of_not_ge before136).le, before137⟩
    exact Row137.holds inside (fun _ _ => FiveArchiveThrough2428.observed
      (large (i:=137) (by decide) inside) (by decide) inside)
  by_cases before138 : (n+1)^128≤2^28208
  · have inside : InFiniteScore 28192 28208 n := ⟨(lt_of_not_ge before137).le, before138⟩
    exact Row138.holds inside (fun _ _ => FiveArchiveThrough2428.observed
      (large (i:=138) (by decide) inside) (by decide) inside)
  by_cases before139 : (n+1)^128≤2^28224
  · have inside : InFiniteScore 28208 28224 n := ⟨(lt_of_not_ge before138).le, before139⟩
    exact Row139.holds inside (fun _ _ => FiveArchiveThrough2428.observed
      (large (i:=139) (by decide) inside) (by decide) inside)
  by_cases before140 : (n+1)^128≤2^28240
  · have inside : InFiniteScore 28224 28240 n := ⟨(lt_of_not_ge before139).le, before140⟩
    exact Row140.holds inside (fun _ _ => FiveArchiveThrough2428.observed
      (large (i:=140) (by decide) inside) (by decide) inside)
  by_cases before141 : (n+1)^128≤2^28256
  · have inside : InFiniteScore 28240 28256 n := ⟨(lt_of_not_ge before140).le, before141⟩
    exact Row141.holds inside (fun _ _ => FiveArchiveThrough2428.observed
      (large (i:=141) (by decide) inside) (by decide) inside)
  by_cases before142 : (n+1)^128≤2^28272
  · have inside : InFiniteScore 28256 28272 n := ⟨(lt_of_not_ge before141).le, before142⟩
    exact Row142.holds inside (fun _ _ => FiveArchiveThrough2428.observed
      (large (i:=142) (by decide) inside) (by decide) inside)
  by_cases before143 : (n+1)^128≤2^28288
  · have inside : InFiniteScore 28272 28288 n := ⟨(lt_of_not_ge before142).le, before143⟩
    exact Row143.holds inside (fun _ _ => FiveArchiveThrough2428.observed
      (large (i:=143) (by decide) inside) (by decide) inside)
  by_cases before144 : (n+1)^128≤2^28304
  · have inside : InFiniteScore 28288 28304 n := ⟨(lt_of_not_ge before143).le, before144⟩
    exact Row144.holds inside (fun _ _ => FiveArchiveThrough2428.observed
      (large (i:=144) (by decide) inside) (by decide) inside)
  have inside : InFiniteScore 28304 28320 n := ⟨(lt_of_not_ge before144).le, band.2⟩
  exact Row145.holds inside (fun _ _ => FiveArchiveThrough2428.observed
    (large (i:=145) (by decide) inside) (by decide) inside)

#print axioms holdsAt

end FiveSharedRows87To145

/- Middle receipt SHA-256 7625e9a8cbde28a27b915704ad6a57617d28de7ecb7ffe3bcc169b21f0e20dca
   Head receipt SHA-256 523b4737e733678ab765f9acf3f5f014fc330fe5cb4922a3b2815967b31eaa5d -/
