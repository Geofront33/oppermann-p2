import NoPsiA8Replay.Batch1964_1975
import OppermannP2.Analytic.TailA10NoPsiFirstSlab

/-! All integrated A8 blocks and A10 slabs up to score 1975. -/

namespace OppermannP2.TailA8Repriced.NoFinitePsi

open Real
open private TailA10Upstream.encloses TailA10Upstream.cutoff_fits from
  OppermannP2.Analytic.TailA10Upstream

set_option maxRecDepth 8192
set_option exponentiation.threshold 8192

private theorem covered_later {score : ℕ} (lower : 1788 ≤ score) (upper : score ≤ 1975) :
    ∃ lo hi : ℕ, lo ≤ score ∧ score ≤ hi ∧ Certified lo hi := by
  by_cases h0 : score ≤ 1797
  · exact ⟨1788,1797,by omega,h0,Block1792.row0 joined1792⟩
  by_cases h1 : score ≤ 1807
  · exact ⟨1798,1807,by omega,h1,Block1792.row1 joined1792⟩
  by_cases h2 : score ≤ 1817
  · exact ⟨1808,1817,by omega,h2,Block1792.row2 joined1792⟩
  by_cases h3 : score ≤ 1827
  · exact ⟨1818,1827,by omega,h3,Block1792.row3 joined1792⟩
  by_cases h4 : score ≤ 1837
  · exact ⟨1828,1837,by omega,h4,Block1792.row4 joined1792⟩
  by_cases h5 : score ≤ 1847
  · exact ⟨1838,1847,by omega,h5,Block1792.row5 joined1792⟩
  by_cases h6 : score ≤ 1857
  · exact ⟨1848,1857,by omega,h6,Block1792.row6 joined1792⟩
  by_cases h7 : score ≤ 1867
  · exact ⟨1858,1867,by omega,h7,Block1792.row7 joined1792⟩
  by_cases h8 : score ≤ 1877
  · exact ⟨1868,1877,by omega,h8,Block1792.row8 joined1792⟩
  by_cases h9 : score ≤ 1887
  · exact ⟨1878,1887,by omega,h9,Block1792.row9 joined1792⟩
  by_cases h10 : score ≤ 1898
  · exact ⟨1888,1898,by omega,h10,Block1792.row10 joined1792⟩
  by_cases h11 : score ≤ 1909
  · exact ⟨1899,1909,by omega,h11,Block1792.row11 joined1792⟩
  by_cases h12 : score ≤ 1920
  · exact ⟨1910,1920,by omega,h12,Block1792.row12 joined1792⟩
  by_cases h13 : score ≤ 1931
  · exact ⟨1921,1931,by omega,h13,Block1792.row13 joined1792⟩
  by_cases h14 : score ≤ 1942
  · exact ⟨1932,1942,by omega,h14,Block1792.row14 joined1792⟩
  by_cases h15 : score ≤ 1953
  · exact ⟨1943,1953,by omega,h15,Block1792.row15 joined1792⟩
  by_cases h16 : score ≤ 1964
  · exact ⟨1954,1964,by omega,h16,Block1792.row16 joined1792⟩
  exact ⟨1965,1975,by omega,upper,Block1792.row17 joined1792⟩

theorem holdsAt_through_1975 {n : ℕ} (lower : 4952*10^537 ≤ n)
    (upper : ∀ r, TailEarlyRows.cutoffScore (log ((TailModel.ends n r).2:ℝ)) ≤ 1975) :
    HoldsAt n := by
  have theta := CompactThetaCount.theta4
  have rh := TailPrimeInputsRH.rh
  refine TailA8Repriced.through_scored_rows_of_main theta
    (fun hL lo hi => earlyMain_from_slab rh theta checked_first_slab hL lo hi)
    (cap:=1975) ?_ lower upper
  intro L height lo hi
  by_cases afterEarly : 1788 ≤ TailEarlyRows.cutoffScore L
  · obtain ⟨a,b,ascore,bscore,cert⟩ := covered_later afterEarly hi
    exact ⟨b, TailA10Upstream.cutoff_fits
      (TailA10Upstream.encloses (by linarith only [height]) ascore bscore),
      actualMain_of_certificate rh theta height ascore bscore cert⟩
  · have earlyEnd : TailEarlyRows.cutoffScore L ≤ 1787 := by omega
    exact ⟨1787, TailA10Upstream.cutoff_fits
      (TailA10Upstream.encloses (by linarith only [height]) lo earlyEnd),
      actualMain_of_certificate rh theta height lo earlyEnd checked_first_slab⟩

/-- The first nineteen checked slabs give both witnesses through `10^599`. -/
theorem holdsAt_through_10_pow_599 {n : ℕ}
    (lower : 4952*10^537 ≤ n) (upper : n ≤ 10^599) : HoldsAt n := by
  apply holdsAt_through_1975 lower
  intro r
  have hn : 199 ≤ n := calc
    _ ≤ 4952*(1:ℕ) := by decide
    _ ≤ 4952*10^537 := Nat.mul_le_mul_left _ (Nat.one_le_pow _ _ (by decide))
    _ ≤ _ := lower
  have geometry : (TailModel.ends n r).2 ≤ (n+1)^2 := by
    have left : n*(n+1)=n^2+n := by ring
    have right : (n+1)^2=n^2+2*n+1 := by ring
    cases r <;> simp [TailModel.ends,left,right] <;> omega
  have exact_bound : ((10:ℕ)^599+1)^2 ≤ (2:ℕ)^3980 := by decide +kernel
  have natural : (TailModel.ends n r).2 ≤ (2:ℕ)^3980 :=
    geometry.trans ((Nat.pow_le_pow_left (Nat.add_le_add_right upper 1) 2).trans exact_bound)
  have pos : 0 < (TailModel.ends n r).2 :=
    Nat.zero_lt_of_lt (TailModel.half_geometry hn r).1
  have height : log ((TailModel.ends n r).2:ℝ) ≤ log ((2:ℝ)^3980) :=
    log_le_log (Nat.cast_pos.mpr pos) (by exact_mod_cast natural)
  have lp : 0 < log (2:ℝ) := log_pos (by norm_num)
  rw [log_pow] at height
  norm_num only [Nat.cast_ofNat] at height
  unfold TailEarlyRows.cutoffScore
  apply Nat.ceil_le.mpr
  apply (div_le_iff₀ lp).mpr
  norm_num only [Nat.cast_ofNat]
  linarith only [height,lp]


#print axioms holdsAt_through_10_pow_599

end OppermannP2.TailA8Repriced.NoFinitePsi
