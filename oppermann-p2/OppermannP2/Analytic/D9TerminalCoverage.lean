import OppermannP2.Analytic.D9TerminalFirstVerified
import OppermannP2.Analytic.D9TerminalVerified1821
import OppermannP2.Analytic.D9TerminalVerified1825
import OppermannP2.Analytic.D9TerminalVerified1860
import OppermannP2.Analytic.D9TerminalVerified1883
import OppermannP2.Analytic.D9TerminalVerified1907
import OppermannP2.Analytic.D9TerminalVerified1931
import OppermannP2.Analytic.D9TerminalVerified1956
import OppermannP2.Analytic.D9TerminalVerified1982
import OppermannP2.Analytic.D9TerminalVerified2009
import OppermannP2.Analytic.D9TerminalVerified1772
import OppermannP2.Analytic.D9TerminalVerified1794
import OppermannP2.Analytic.D9TerminalVerified1799
import OppermannP2.Analytic.D9TerminalVerified2036
import OppermannP2.Analytic.D9TerminalVerified2064
import OppermannP2.Analytic.D9TerminalVerified2093
import OppermannP2.Analytic.D9TerminalVerified2123
import OppermannP2.Analytic.D9TerminalVerified1716
import OppermannP2.Analytic.D9TerminalVerified1721
import OppermannP2.Analytic.D9TerminalVerified1742
import OppermannP2.Analytic.D9TerminalVerified1746
import OppermannP2.Analytic.D9TerminalVerified1767
import OppermannP2.Analytic.D9TerminalVerified2153
import OppermannP2.Analytic.D9TerminalVerified2184
import OppermannP2.Analytic.D9TerminalVerified2216
import OppermannP2.Analytic.D9TerminalVerified2249
import OppermannP2.Analytic.D9TerminalVerified2283
import OppermannP2.Analytic.D9TerminalVerified2318
import OppermannP2.Analytic.D9TerminalVerified1692
import OppermannP2.Analytic.D9TerminalVerified1696
import OppermannP2.Analytic.D9TerminalVerified2354
import OppermannP2.Analytic.D9TerminalVerified2391
import OppermannP2.Analytic.D9TerminalVerified1648
import OppermannP2.Analytic.D9TerminalVerified1668
import OppermannP2.Analytic.D9TerminalVerified1672
import OppermannP2.Analytic.D9TerminalVerified2429
import OppermannP2.Analytic.D9TerminalVerified2467
import OppermannP2.Analytic.D9TerminalVerified2507
import OppermannP2.Analytic.D9TerminalVerified1625
import OppermannP2.Analytic.D9TerminalVerified1642
import OppermannP2.Analytic.D9TerminalVerified2548
import OppermannP2.Analytic.D9TerminalVerified2590
import OppermannP2.Analytic.D9TerminalVerified1602
import OppermannP2.Analytic.D9TerminalVerified1618
import OppermannP2.Analytic.D9TerminalVerified2633
import OppermannP2.Analytic.D9TerminalVerified1558
import OppermannP2.Analytic.D9TerminalVerified1573
import OppermannP2.Analytic.D9TerminalVerified1580
import OppermannP2.Analytic.D9TerminalVerified1595
import OppermannP2.Analytic.D9TerminalVerified2677
import OppermannP2.Analytic.D9TerminalVerified2722
import OppermannP2.Analytic.D9TerminalVerified2768
import OppermannP2.Analytic.D9TerminalVerified1494
import OppermannP2.Analytic.D9TerminalVerified1508
import OppermannP2.Analytic.D9TerminalVerified1515
import OppermannP2.Analytic.D9TerminalVerified1528
import OppermannP2.Analytic.D9TerminalVerified1536
import OppermannP2.Analytic.D9TerminalVerified1550
import OppermannP2.Analytic.D9TerminalVerified2816
import OppermannP2.Analytic.D9TerminalVerified2865
import OppermannP2.Analytic.D9TerminalVerified2915
import OppermannP2.Analytic.D9TerminalVerified2966
import OppermannP2.Analytic.D9TerminalVerified1278
import OppermannP2.Analytic.D9TerminalVerified1285
import OppermannP2.Analytic.D9TerminalVerified1290
import OppermannP2.Analytic.D9TerminalVerified1296
import OppermannP2.Analytic.D9TerminalVerified1297
import OppermannP2.Analytic.D9TerminalVerified1301
import OppermannP2.Analytic.D9TerminalVerified1307
import OppermannP2.Analytic.D9TerminalVerified1313
import OppermannP2.Analytic.D9TerminalVerified1318
import OppermannP2.Analytic.D9TerminalVerified1324
import OppermannP2.Analytic.D9TerminalVerified3019
import OppermannP2.Analytic.D9TerminalVerified3073
import OppermannP2.Analytic.D9TerminalVerified3128

/-! Consecutive terminal D9 bands with checked arithmetic and geometry. -/

namespace OppermannP2.D9Terminal

set_option exponentiation.threshold 12000

theorem verified_1837_through1907 {n : ℕ} (lo : 2^1837 ≤ (n+1)^2-1)
    (hi : (n+1)^2-1 < 2^1907) : HoldsAt n := by
  by_cases earliest : (n+1)^2-1 < 2^1860
  · exact D9TerminalFirst.verified lo earliest
  by_cases middle : (n+1)^2-1 < 2^1883
  · exact H1860.verified (le_of_not_gt earliest) middle
  exact H1883.verified (le_of_not_gt middle) hi

theorem verified_integer_1837_through1907 {n : ℕ} (lo : Nat.sqrt (2^1837) ≤ n)
    (hi : n < Nat.sqrt (2^1907)) : HoldsAt n := by
  obtain ⟨lower,upper⟩ := (binary_height_iff n 1837 1907).mpr ⟨lo,hi⟩
  exact verified_1837_through1907 lower upper

theorem verified_1825_through1956 {n : ℕ} (lo : 2^1825 ≤ (n+1)^2-1)
    (hi : (n+1)^2-1 < 2^1956) : HoldsAt n := by
  by_cases coarse : (n+1)^2-1 < 2^1837
  · exact H1825.verified lo coarse
  by_cases first : (n+1)^2-1 < 2^1907
  · exact verified_1837_through1907 (le_of_not_gt coarse) first
  by_cases next : (n+1)^2-1 < 2^1931
  · exact H1907.verified (le_of_not_gt first) next
  exact H1931.verified (le_of_not_gt next) hi

theorem verified_integer_1825_through1956 {n : ℕ} (lo : Nat.sqrt (2^1825) ≤ n)
    (hi : n < Nat.sqrt (2^1956)) : HoldsAt n := by
  obtain ⟨lower,upper⟩ := (binary_height_iff n 1825 1956).mpr ⟨lo,hi⟩
  exact verified_1825_through1956 lower upper

theorem verified_1825_through1982 {n : ℕ} (lo : 2^1825 ≤ (n+1)^2-1)
    (hi : (n+1)^2-1 < 2^1982) : HoldsAt n := by
  by_cases middle : (n+1)^2-1 < 2^1956
  · exact verified_1825_through1956 lo middle
  exact H1956.verified (le_of_not_gt middle) hi

theorem verified_integer_1825_through1982 {n : ℕ} (lo : Nat.sqrt (2^1825) ≤ n)
    (hi : n < Nat.sqrt (2^1982)) : HoldsAt n := by
  obtain ⟨lower,upper⟩ := (binary_height_iff n 1825 1982).mpr ⟨lo,hi⟩
  exact verified_1825_through1982 lower upper

theorem verified_1821_through2036 {n : ℕ} (lo : 2^1821 ≤ (n+1)^2-1)
    (hi : (n+1)^2-1 < 2^2036) : HoldsAt n := by
  by_cases coarse : (n+1)^2-1 < 2^1825
  · exact H1821.verified lo coarse
  by_cases earlier : (n+1)^2-1 < 2^1982
  · exact verified_1825_through1982 (le_of_not_gt coarse) earlier
  by_cases near : (n+1)^2-1 < 2^2009
  · exact H1982.verified (le_of_not_gt earlier) near
  exact H2009.verified (le_of_not_gt near) hi

theorem verified_integer_1821_through2036 {n : ℕ} (lo : Nat.sqrt (2^1821) ≤ n)
    (hi : n < Nat.sqrt (2^2036)) : HoldsAt n := by
  obtain ⟨lower,upper⟩ := (binary_height_iff n 1821 2036).mpr ⟨lo,hi⟩
  exact verified_1821_through2036 lower upper

theorem verified_1772_through2153 {n : ℕ} (lo : 2^1772 ≤ (n+1)^2-1)
    (hi : (n+1)^2-1 < 2^2153) : HoldsAt n := by
  by_cases before1794 : (n+1)^2-1 < 2^1794
  · exact H1772.verified lo before1794
  by_cases before1799 : (n+1)^2-1 < 2^1799
  · exact H1794.verified (le_of_not_gt before1794) before1799
  by_cases before1821 : (n+1)^2-1 < 2^1821
  · exact H1799.verified (le_of_not_gt before1799) before1821
  by_cases before2036 : (n+1)^2-1 < 2^2036
  · exact verified_1821_through2036 (le_of_not_gt before1821) before2036
  by_cases before2064 : (n+1)^2-1 < 2^2064
  · exact H2036.verified (le_of_not_gt before2036) before2064
  by_cases before2093 : (n+1)^2-1 < 2^2093
  · exact H2064.verified (le_of_not_gt before2064) before2093
  by_cases before2123 : (n+1)^2-1 < 2^2123
  · exact H2093.verified (le_of_not_gt before2093) before2123
  exact H2123.verified (le_of_not_gt before2123) hi

theorem verified_integer_1772_through2153 {n : ℕ} (lo : Nat.sqrt (2^1772) ≤ n)
    (hi : n < Nat.sqrt (2^2153)) : HoldsAt n := by
  obtain ⟨lower,upper⟩ := (binary_height_iff n 1772 2153).mpr ⟨lo,hi⟩
  exact verified_1772_through2153 lower upper

theorem verified_1716_through2354 {n : ℕ} (lo : 2^1716 ≤ (n+1)^2-1)
    (hi : (n+1)^2-1 < 2^2354) : HoldsAt n := by
  by_cases before1721 : (n+1)^2-1 < 2^1721
  · exact H1716.verified lo before1721
  by_cases before1742 : (n+1)^2-1 < 2^1742
  · exact H1721.verified (le_of_not_gt before1721) before1742
  by_cases before1746 : (n+1)^2-1 < 2^1746
  · exact H1742.verified (le_of_not_gt before1742) before1746
  by_cases before1767 : (n+1)^2-1 < 2^1767
  · exact H1746.verified (le_of_not_gt before1746) before1767
  by_cases before1772 : (n+1)^2-1 < 2^1772
  · exact H1767.verified (le_of_not_gt before1767) before1772
  by_cases before2153 : (n+1)^2-1 < 2^2153
  · exact verified_1772_through2153 (le_of_not_gt before1772) before2153
  by_cases before2184 : (n+1)^2-1 < 2^2184
  · exact H2153.verified (le_of_not_gt before2153) before2184
  by_cases before2216 : (n+1)^2-1 < 2^2216
  · exact H2184.verified (le_of_not_gt before2184) before2216
  by_cases before2249 : (n+1)^2-1 < 2^2249
  · exact H2216.verified (le_of_not_gt before2216) before2249
  by_cases before2283 : (n+1)^2-1 < 2^2283
  · exact H2249.verified (le_of_not_gt before2249) before2283
  by_cases before2318 : (n+1)^2-1 < 2^2318
  · exact H2283.verified (le_of_not_gt before2283) before2318
  exact H2318.verified (le_of_not_gt before2318) hi

theorem verified_integer_1716_through2354 {n : ℕ} (lo : Nat.sqrt (2^1716) ≤ n)
    (hi : n < Nat.sqrt (2^2354)) : HoldsAt n := by
  obtain ⟨lower,upper⟩ := (binary_height_iff n 1716 2354).mpr ⟨lo,hi⟩
  exact verified_1716_through2354 lower upper

theorem verified_1692_through2429 {n : ℕ} (lo : 2^1692 ≤ (n+1)^2-1)
    (hi : (n+1)^2-1 < 2^2429) : HoldsAt n := by
  by_cases before1696 : (n+1)^2-1 < 2^1696
  · exact H1692.verified lo before1696
  by_cases before1716 : (n+1)^2-1 < 2^1716
  · exact H1696.verified (le_of_not_gt before1696) before1716
  by_cases before2354 : (n+1)^2-1 < 2^2354
  · exact verified_1716_through2354 (le_of_not_gt before1716) before2354
  by_cases before2391 : (n+1)^2-1 < 2^2391
  · exact H2354.verified (le_of_not_gt before2354) before2391
  exact H2391.verified (le_of_not_gt before2391) hi

theorem verified_integer_1692_through2429 {n : ℕ} (lo : Nat.sqrt (2^1692) ≤ n)
    (hi : n < Nat.sqrt (2^2429)) : HoldsAt n := by
  obtain ⟨lower,upper⟩ := (binary_height_iff n 1692 2429).mpr ⟨lo,hi⟩
  exact verified_1692_through2429 lower upper

theorem verified_1648_through2548 {n : ℕ} (lo : 2^1648 ≤ (n+1)^2-1)
    (hi : (n+1)^2-1 < 2^2548) : HoldsAt n := by
  by_cases before1668 : (n+1)^2-1 < 2^1668
  · exact H1648.verified lo before1668
  by_cases before1672 : (n+1)^2-1 < 2^1672
  · exact H1668.verified (le_of_not_gt before1668) before1672
  by_cases before1692 : (n+1)^2-1 < 2^1692
  · exact H1672.verified (le_of_not_gt before1672) before1692
  by_cases before2429 : (n+1)^2-1 < 2^2429
  · exact verified_1692_through2429 (le_of_not_gt before1692) before2429
  by_cases before2467 : (n+1)^2-1 < 2^2467
  · exact H2429.verified (le_of_not_gt before2429) before2467
  by_cases before2507 : (n+1)^2-1 < 2^2507
  · exact H2467.verified (le_of_not_gt before2467) before2507
  exact H2507.verified (le_of_not_gt before2507) hi

theorem verified_integer_1648_through2548 {n : ℕ} (lo : Nat.sqrt (2^1648) ≤ n)
    (hi : n < Nat.sqrt (2^2548)) : HoldsAt n := by
  obtain ⟨lower,upper⟩ := (binary_height_iff n 1648 2548).mpr ⟨lo,hi⟩
  exact verified_1648_through2548 lower upper

theorem verified_1625_through2633 {n : ℕ} (lo : 2^1625 ≤ (n+1)^2-1)
    (hi : (n+1)^2-1 < 2^2633) : HoldsAt n := by
  by_cases before1642 : (n+1)^2-1 < 2^1642
  · exact H1625.verified lo before1642
  by_cases before1648 : (n+1)^2-1 < 2^1648
  · exact H1642.verified (le_of_not_gt before1642) before1648
  by_cases before2548 : (n+1)^2-1 < 2^2548
  · exact verified_1648_through2548 (le_of_not_gt before1648) before2548
  by_cases before2590 : (n+1)^2-1 < 2^2590
  · exact H2548.verified (le_of_not_gt before2548) before2590
  exact H2590.verified (le_of_not_gt before2590) hi

theorem verified_integer_1625_through2633 {n : ℕ} (lo : Nat.sqrt (2^1625) ≤ n)
    (hi : n < Nat.sqrt (2^2633)) : HoldsAt n := by
  obtain ⟨lower,upper⟩ := (binary_height_iff n 1625 2633).mpr ⟨lo,hi⟩
  exact verified_1625_through2633 lower upper

theorem verified_1602_through2677 {n : ℕ} (lo : 2^1602 ≤ (n+1)^2-1)
    (hi : (n+1)^2-1 < 2^2677) : HoldsAt n := by
  by_cases before1618 : (n+1)^2-1 < 2^1618
  · exact H1602.verified lo before1618
  by_cases before1625 : (n+1)^2-1 < 2^1625
  · exact H1618.verified (le_of_not_gt before1618) before1625
  by_cases before2633 : (n+1)^2-1 < 2^2633
  · exact verified_1625_through2633 (le_of_not_gt before1625) before2633
  exact H2633.verified (le_of_not_gt before2633) hi

theorem verified_integer_1602_through2677 {n : ℕ} (lo : Nat.sqrt (2^1602) ≤ n)
    (hi : n < Nat.sqrt (2^2677)) : HoldsAt n := by
  obtain ⟨lower,upper⟩ := (binary_height_iff n 1602 2677).mpr ⟨lo,hi⟩
  exact verified_1602_through2677 lower upper

theorem verified_1558_through2816 {n : ℕ} (lo : 2^1558 ≤ (n+1)^2-1)
    (hi : (n+1)^2-1 < 2^2816) : HoldsAt n := by
  by_cases before1573 : (n+1)^2-1 < 2^1573
  · exact H1558.verified lo before1573
  by_cases before1580 : (n+1)^2-1 < 2^1580
  · exact H1573.verified (le_of_not_gt before1573) before1580
  by_cases before1595 : (n+1)^2-1 < 2^1595
  · exact H1580.verified (le_of_not_gt before1580) before1595
  by_cases before1602 : (n+1)^2-1 < 2^1602
  · exact H1595.verified (le_of_not_gt before1595) before1602
  by_cases before2677 : (n+1)^2-1 < 2^2677
  · exact verified_1602_through2677 (le_of_not_gt before1602) before2677
  by_cases before2722 : (n+1)^2-1 < 2^2722
  · exact H2677.verified (le_of_not_gt before2677) before2722
  by_cases before2768 : (n+1)^2-1 < 2^2768
  · exact H2722.verified (le_of_not_gt before2722) before2768
  exact H2768.verified (le_of_not_gt before2768) hi

theorem verified_integer_1558_through2816 {n : ℕ} (lo : Nat.sqrt (2^1558) ≤ n)
    (hi : n < Nat.sqrt (2^2816)) : HoldsAt n := by
  obtain ⟨lower,upper⟩ := (binary_height_iff n 1558 2816).mpr ⟨lo,hi⟩
  exact verified_1558_through2816 lower upper

theorem verified_1494_through3019 {n : ℕ} (lo : 2^1494 ≤ (n+1)^2-1)
    (hi : (n+1)^2-1 < 2^3019) : HoldsAt n := by
  by_cases before1508 : (n+1)^2-1 < 2^1508
  · exact H1494.verified lo before1508
  by_cases before1515 : (n+1)^2-1 < 2^1515
  · exact H1508.verified (le_of_not_gt before1508) before1515
  by_cases before1528 : (n+1)^2-1 < 2^1528
  · exact H1515.verified (le_of_not_gt before1515) before1528
  by_cases before1536 : (n+1)^2-1 < 2^1536
  · exact H1528.verified (le_of_not_gt before1528) before1536
  by_cases before1550 : (n+1)^2-1 < 2^1550
  · exact H1536.verified (le_of_not_gt before1536) before1550
  by_cases before1558 : (n+1)^2-1 < 2^1558
  · exact H1550.verified (le_of_not_gt before1550) before1558
  by_cases before2816 : (n+1)^2-1 < 2^2816
  · exact verified_1558_through2816 (le_of_not_gt before1558) before2816
  by_cases before2865 : (n+1)^2-1 < 2^2865
  · exact H2816.verified (le_of_not_gt before2816) before2865
  by_cases before2915 : (n+1)^2-1 < 2^2915
  · exact H2865.verified (le_of_not_gt before2865) before2915
  by_cases before2966 : (n+1)^2-1 < 2^2966
  · exact H2915.verified (le_of_not_gt before2915) before2966
  exact H2966.verified (le_of_not_gt before2966) hi

theorem verified_integer_1494_through3019 {n : ℕ} (lo : Nat.sqrt (2^1494) ≤ n)
    (hi : n < Nat.sqrt (2^3019)) : HoldsAt n := by
  obtain ⟨lower,upper⟩ := (binary_height_iff n 1494 3019).mpr ⟨lo,hi⟩
  exact verified_1494_through3019 lower upper

theorem verified_1278_through1329 {n : ℕ} (lo : 2^1278 ≤ (n+1)^2-1)
    (hi : (n+1)^2-1 < 2^1329) : HoldsAt n := by
  by_cases before1285 : (n+1)^2-1 < 2^1285
  · exact H1278.verified lo before1285
  by_cases before1290 : (n+1)^2-1 < 2^1290
  · exact H1285.verified (le_of_not_gt before1285) before1290
  by_cases before1296 : (n+1)^2-1 < 2^1296
  · exact H1290.verified (le_of_not_gt before1290) before1296
  by_cases before1297 : (n+1)^2-1 < 2^1297
  · exact H1296.verified (le_of_not_gt before1296) before1297
  by_cases before1301 : (n+1)^2-1 < 2^1301
  · exact H1297.verified (le_of_not_gt before1297) before1301
  by_cases before1307 : (n+1)^2-1 < 2^1307
  · exact H1301.verified (le_of_not_gt before1301) before1307
  by_cases before1313 : (n+1)^2-1 < 2^1313
  · exact H1307.verified (le_of_not_gt before1307) before1313
  by_cases before1318 : (n+1)^2-1 < 2^1318
  · exact H1313.verified (le_of_not_gt before1313) before1318
  by_cases before1324 : (n+1)^2-1 < 2^1324
  · exact H1318.verified (le_of_not_gt before1318) before1324
  exact H1324.verified (le_of_not_gt before1324) hi

theorem verified_integer_1278_through1329 {n : ℕ} (lo : Nat.sqrt (2^1278) ≤ n)
    (hi : n < Nat.sqrt (2^1329)) : HoldsAt n := by
  obtain ⟨lower,upper⟩ := (binary_height_iff n 1278 1329).mpr ⟨lo,hi⟩
  exact verified_1278_through1329 lower upper

theorem verified_3019_through3185 {n : ℕ} (lo : 2^3019 ≤ (n+1)^2-1)
    (hi : (n+1)^2-1 < 2^3185) : HoldsAt n := by
  by_cases before3073 : (n+1)^2-1 < 2^3073
  · exact H3019.verified lo before3073
  by_cases before3128 : (n+1)^2-1 < 2^3128
  · exact H3073.verified (le_of_not_gt before3073) before3128
  exact H3128.verified (le_of_not_gt before3128) hi

theorem verified_integer_3019_through3185 {n : ℕ} (lo : Nat.sqrt (2^3019) ≤ n)
    (hi : n < Nat.sqrt (2^3185)) : HoldsAt n := by
  obtain ⟨lower,upper⟩ := (binary_height_iff n 3019 3185).mpr ⟨lo,hi⟩
  exact verified_3019_through3185 lower upper

#print axioms verified_1837_through1907
#print axioms verified_integer_1837_through1907
#print axioms verified_1825_through1956
#print axioms verified_integer_1825_through1956
#print axioms verified_1825_through1982
#print axioms verified_integer_1825_through1982
#print axioms verified_1821_through2036
#print axioms verified_integer_1821_through2036
#print axioms verified_1772_through2153
#print axioms verified_integer_1772_through2153
#print axioms verified_1716_through2354
#print axioms verified_integer_1716_through2354
#print axioms verified_1692_through2429
#print axioms verified_integer_1692_through2429
#print axioms verified_1648_through2548
#print axioms verified_integer_1648_through2548
#print axioms verified_1625_through2633
#print axioms verified_integer_1625_through2633
#print axioms verified_1602_through2677
#print axioms verified_integer_1602_through2677
#print axioms verified_1558_through2816
#print axioms verified_integer_1558_through2816

#print axioms verified_1494_through3019
#print axioms verified_integer_1494_through3019

#print axioms verified_1278_through1329
#print axioms verified_integer_1278_through1329
#print axioms verified_3019_through3185
#print axioms verified_integer_3019_through3185

end OppermannP2.D9Terminal
