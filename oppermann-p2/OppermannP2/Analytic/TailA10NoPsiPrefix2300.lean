import NoPsiA8Replay.Batch2288_2300
import NoPsiA8Replay.Join2048
import OppermannP2.Analytic.TailA10NoPsiPrefix1975

/-! The complete integrated A10 slabs through score 2300. -/

namespace OppermannP2.TailA8Repriced.NoFinitePsi

open Real
open private TailA10Upstream.cutoff_fits TailA10Upstream.encloses from
  OppermannP2.Analytic.TailA10Upstream
open private covered_later from OppermannP2.Analytic.TailA10NoPsiPrefix1975

set_option maxRecDepth 8192
set_option exponentiation.threshold 8192

private theorem covered_through_2300 {score : ℕ} (lower : 1788 ≤ score) (upper : score ≤ 2300) :
    ∃ lo hi : ℕ, lo ≤ score ∧ score ≤ hi ∧ Certified lo hi := by
  by_cases earlier : score ≤ 1975
  · exact covered_later lower earlier
  by_cases h0 : score ≤ 1986
  · exact ⟨1976,1986,by omega,h0,Block1792.row18 joined1792⟩
  by_cases h1 : score ≤ 1997
  · exact ⟨1987,1997,by omega,h1,Block1792.row19 joined1792⟩
  by_cases h2 : score ≤ 2008
  · exact ⟨1998,2008,by omega,h2,Block1792.row20 joined1792⟩
  by_cases h3 : score ≤ 2019
  · exact ⟨2009,2019,by omega,h3,Block1792.row21 joined1792⟩
  by_cases h4 : score ≤ 2030
  · exact ⟨2020,2030,by omega,h4,Block1792.row22 joined1792⟩
  by_cases h5 : score ≤ 2041
  · exact ⟨2031,2041,by omega,h5,Block1792.row23 joined1792⟩
  by_cases h6 : score ≤ 2052
  · exact ⟨2042,2052,by omega,h6,Block2048.row24 joined2048⟩
  by_cases h7 : score ≤ 2063
  · exact ⟨2053,2063,by omega,h7,Block2048.row25 joined2048⟩
  by_cases h8 : score ≤ 2074
  · exact ⟨2064,2074,by omega,h8,Block2048.row26 joined2048⟩
  by_cases h9 : score ≤ 2085
  · exact ⟨2075,2085,by omega,h9,Block2048.row27 joined2048⟩
  by_cases h10 : score ≤ 2096
  · exact ⟨2086,2096,by omega,h10,Block2048.row28 joined2048⟩
  by_cases h11 : score ≤ 2108
  · exact ⟨2097,2108,by omega,h11,Block2048.row29 joined2048⟩
  by_cases h12 : score ≤ 2120
  · exact ⟨2109,2120,by omega,h12,Block2048.row30 joined2048⟩
  by_cases h13 : score ≤ 2132
  · exact ⟨2121,2132,by omega,h13,Block2048.row31 joined2048⟩
  by_cases h14 : score ≤ 2144
  · exact ⟨2133,2144,by omega,h14,Block2048.row32 joined2048⟩
  by_cases h15 : score ≤ 2156
  · exact ⟨2145,2156,by omega,h15,Block2048.row33 joined2048⟩
  by_cases h16 : score ≤ 2168
  · exact ⟨2157,2168,by omega,h16,Block2048.row34 joined2048⟩
  by_cases h17 : score ≤ 2180
  · exact ⟨2169,2180,by omega,h17,Block2048.row35 joined2048⟩
  by_cases h18 : score ≤ 2192
  · exact ⟨2181,2192,by omega,h18,Block2048.row36 joined2048⟩
  by_cases h19 : score ≤ 2204
  · exact ⟨2193,2204,by omega,h19,Block2048.row37 joined2048⟩
  by_cases h20 : score ≤ 2216
  · exact ⟨2205,2216,by omega,h20,Block2048.row38 joined2048⟩
  by_cases h21 : score ≤ 2228
  · exact ⟨2217,2228,by omega,h21,Block2048.row39 joined2048⟩
  by_cases h22 : score ≤ 2240
  · exact ⟨2229,2240,by omega,h22,Block2048.row40 joined2048⟩
  by_cases h23 : score ≤ 2252
  · exact ⟨2241,2252,by omega,h23,Block2048.row41 joined2048⟩
  by_cases h24 : score ≤ 2264
  · exact ⟨2253,2264,by omega,h24,Block2048.row42 joined2048⟩
  by_cases h25 : score ≤ 2276
  · exact ⟨2265,2276,by omega,h25,Block2048.row43 joined2048⟩
  by_cases h26 : score ≤ 2288
  · exact ⟨2277,2288,by omega,h26,Block2048.row44 joined2048⟩
  exact ⟨2289,2300,by omega,upper,Block2048.row45 joined2048⟩

theorem holdsAt_through_2300 {n : ℕ} (lower : 4952*10^537 ≤ n)
    (upper : ∀ r, TailEarlyRows.cutoffScore (log ((TailModel.ends n r).2:ℝ)) ≤ 2300) :
    HoldsAt n := by
  have theta := CompactThetaCount.theta4
  have rh := TailPrimeInputsRH.rh
  refine TailA8Repriced.through_scored_rows_of_main theta
    (fun hL lo hi => earlyMain_from_slab rh theta checked_first_slab hL lo hi)
    (cap:=2300) ?_ lower upper
  intro L height lo hi
  by_cases afterEarly : 1788 ≤ TailEarlyRows.cutoffScore L
  · obtain ⟨a,b,ascore,bscore,cert⟩ := covered_through_2300 afterEarly hi
    exact ⟨b, TailA10Upstream.cutoff_fits
      (TailA10Upstream.encloses (by linarith only [height]) ascore bscore),
      actualMain_of_certificate rh theta height ascore bscore cert⟩
  · have earlyEnd : TailEarlyRows.cutoffScore L ≤ 1787 := by omega
    exact ⟨1787, TailA10Upstream.cutoff_fits
      (TailA10Upstream.encloses (by linarith only [height]) lo earlyEnd),
      actualMain_of_certificate rh theta height lo earlyEnd checked_first_slab⟩

/-- Both half intervals throughout the checked tail prefix through `10^697`. -/
theorem holdsAt_through_10_pow_697 {n : ℕ}
    (lower : 4952*10^537 ≤ n) (upper : n ≤ 10^697) : HoldsAt n := by
  apply holdsAt_through_2300 lower
  have hn : 199 ≤ n := calc
    _ ≤ 4952*(1:ℕ) := by decide
    _ ≤ 4952*10^537 := Nat.mul_le_mul_left _ (Nat.one_le_pow _ _ (by decide))
    _ ≤ _ := lower
  exact cutoff_of_integer_upper (power:=4631) hn upper (by decide +kernel) (by decide)

#print axioms holdsAt_through_10_pow_697

end OppermannP2.TailA8Repriced.NoFinitePsi
