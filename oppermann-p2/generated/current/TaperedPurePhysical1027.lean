import TaperedPureSupport1027
import PureMarkWindow1230
import Batteries.Tactic.OpenPrivate

/-! The physical weighted odd tent on the new pure rectangles. -/

namespace OppermannP2.TaperedPurePhysical1027

open Real Finset TentTailCount
open ScoreSievePhysicalAxes ScoreSievePhysicalPackets ScoreSievePhysical ScoreSieveDyadicBudget
open ScoreSieveShiftedMass (triangularMean shiftWidth mean_const mean_mono)
open EulerScoreLaw (law)
open LegendreP2.FullScore (Cell)
open HeadTailHighMarkRemainder (ordinaryAxis rankAt boxIndex)
open PureMarkWeightedBox1077 (capScoreBox)
open TaperedPureSupport1027 (pairs_read boxes boxes_geometry primeAxis)
open PureMarkRay1230 (eta)
open ShiftedIdentityTensor (moduli_below_center)
open private odd_box_card from ImprovedFrequencyDiagonal
open private pairs_odd from TaperedPureSupport1027
open scoped Classical

noncomputable section

/-- Physical pure prime rectangles, with their actual taper amplitude
and with the weighted diagonal. The short axes below sixteen are handled
by a separate direct discrepancy estimate. -/
theorem weighted_box_mean {spatial : ℝ} {n A B : ℕ} {terminal : ℕ → ℤ} {h : ℝ} {k : Cell}
    (theta : LegendreP2.DyadicPrimeMass.Theta4) (hn : 2 ≤ n)
    (ha : n^2 ≤ A) (hab : A ≤ B) (hb : B ≤ n^2+2*n) (wide : 2 ≤ B-A)
    (height : 988 ≤ h) (spatialLower : 0.498 ≤ spatial) (large : 3 ≤ cutoff n)
    (choices : ∀ q ∈ ordinarySet (reference n), ∃ w > 0, (terminal q,w) ∈ law q)
    (scale : logReference n=h*log 2) (hit : k ∈ boxes (AdaptiveMarkedDepth.capAtSpatial spatial (logReference n)) n terminal) (shortIndex : 4 ≤ k.2) :
    let L := logReference n
    let r := (halfRadius (B-A):ℝ)
    let w := min (1-ScoreSieveMarked.richert*(k.1:ℝ)/h) (1-ScoreSieveMarked.richert*0.4)
    let price := w*ShiftedIdentityTensor.weightedEnergyPrice (2^(k.1-1)) (2^k.2) (reference n)
      r (1/2) (eta 0.4 L ^ 2/(2^k.1:ℕ))
    |triangularMean (shiftWidth L) (fun s => capScoreBox (B-A) A L (primeAxis n k.1)
      (ordinaryAxis n k.2) HeadTailHighMarkSupport.sign (rankAt terminal) (AdaptiveMarkedDepth.capAtSpatial spatial L) s)| ≤ price := by
  intro L r w price
  have hL : 684 ≤ L := by
    change 684 ≤ logReference n
    rw [scale]
    linarith only [mul_le_mul_of_nonneg_right height (log_nonneg (by norm_num : (1:ℝ) ≤ 2)),
      log_two_gt_d9]
  have lp : 0 < L := by linarith only [hL]
  have hp : 0 < h := by linarith only [height]
  have bc : 100 ≤ (0.4:ℝ)*L := by linarith only [hL]
  let P : ℕ := 2^(k.1-1)
  let N : ℕ := 2^k.2
  let I := primeAxis n k.1
  let J := ordinaryAxis n k.2
  have marks (p : ℕ) (hp : p ∈ I) : p ∈ markedPrimes L ∧ (0.4:ℝ)*L ≤ log (p:ℝ) := by
    obtain ⟨_, mark, high⟩ := mem_filter.mp hp
    exact ⟨mark,by simpa only [show (2/5:ℝ)=0.4 by norm_num] using high.le⟩
  have pbox (p : ℕ) (hp : p ∈ I) : p ∈ Ico (2^k.1) (2*2^k.1) :=
    (mem_filter.mp (mem_filter.mp hp).1).1
  have podd (p : ℕ) (hp : p ∈ I) : Odd p := (mem_filter.mp (mem_filter.mp hp).1).2
  have pLog (p : ℕ) (pm : p ∈ I) : (k.1:ℝ)*log 2 ≤ log (p:ℝ) := by
    rw [← log_pow]
    exact log_le_log (by positivity) (by exact_mod_cast (mem_Ico.mp (pbox p pm)).1)
  have occupied : I.Nonempty := by
    obtain ⟨⟨d,p⟩, mem, eq⟩ := mem_image.mp hit
    obtain ⟨_, mark, high, _⟩ := pairs_read lp large mem
    have pod : Odd p := (pairs_odd large mem).2
    exact ⟨p, mem_filter.mpr
      ⟨mem_oddAxis.mpr ⟨congrArg Prod.fst eq, pod⟩, mark, high⟩⟩
  obtain ⟨p0, mem0⟩ := occupied
  have pPrime := (mem_markedPrimes.mp (marks p0 mem0).1).1
  have index0 : 0 < k.1 := by
    by_contra! eq
    have zero : k.1 = 0 := Nat.eq_zero_of_le_zero eq
    have fit := (mem_Ico.mp (pbox p0 mem0)).2
    rw [zero] at fit
    norm_num at fit
    have primeLower := pPrime.two_le
    omega
  have power : 2*P = (2:ℕ)^k.1 := by
    dsimp [P]
    rw [mul_comm, ← pow_succ, show k.1-1+1=k.1 by omega]
  have ppos : 0 < P := by dsimp [P]; positivity
  have npos : 0 < N := by dsimp [N]; positivity
  have size : 16 ≤ N := by
    dsimp [N]
    exact Nat.pow_le_pow_right (by decide : 0 < (2:ℕ)) shortIndex
  have even : Even N := by
    obtain ⟨j, eq⟩ := Nat.exists_eq_succ_of_ne_zero (by omega : k.2 ≠ 0)
    refine ⟨2^j, ?_⟩
    dsimp [N]
    rw [eq, pow_succ]
    omega
  have short (d : ℕ) (hd : d ∈ J) : N ≤ d ∧ d < 2*N ∧ Odd d := by
    obtain ⟨win,odd⟩ := mem_filter.mp ((mem_filter.mp hd).1)
    exact ⟨(mem_Ico.mp win).1, (mem_Ico.mp win).2, odd⟩
  have density : (J.card:ℝ) ≤ (1/2:ℝ)*N := by
    have rough := odd_box_card J npos short
    have twice : 2*J.card ≤ N+1 := by exact_mod_cast (show 2*(J.card:ℝ) ≤ (N:ℝ)+1 by linarith)
    obtain ⟨j,eq⟩ := even
    have precise : 2*J.card ≤ N := by omega
    have cast : 2*(J.card:ℝ) ≤ (N:ℝ) := by exact_mod_cast precise
    linarith only [cast]
  have markLog (p : ℕ) (pm : p ∈ I) : (k.1:ℝ)/h ≤ log (p:ℝ)/L := by
    rw [div_le_div_iff₀ hp lp, show L=h*log 2 from scale]
    simpa only [mul_assoc, mul_comm, mul_left_comm] using mul_le_mul_of_nonneg_right (pLog p pm) hp.le
  have amplitude (p : ℕ) (pm : p ∈ I) : markWeight L p ≤ w := by
    have coeff : 0 ≤ ScoreSieveMarked.richert := by norm_num
    have bound := mul_le_mul_of_nonneg_left (markLog p pm) coeff
    have cut := mul_le_mul_of_nonneg_left ((le_div_iff₀ lp).mpr (marks p pm).2) coeff
    unfold w
    refine le_min ?_ ?_
    · unfold markWeight
      convert sub_le_sub_left bound (1:ℝ) using 1 <;> ring
    · unfold markWeight
      convert sub_le_sub_left cut (1:ℝ) using 1 <;> ring
  have wp : 0 < w := ((markWeight_bounds lp (marks p0 mem0).1).1).trans_le (amplitude p0 mem0)
  have long : I ⊆ Ico (2*P) (4*P) := by
    intro p pm
    rw [show 4*P=2*(2*P) by ring, power]
    exact pbox p pm
  have area := (boxes_geometry spatialLower lp large choices scale hit).1
  obtain ⟨start, stop⟩ := PrefixRectangle.actual_window_scale hn ha hab hb (fold := 1) (by decide)
  have center : reference n/2 ≤ (A:ℝ) := by
    apply (div_le_div_iff_of_pos_right (by norm_num : (0:ℝ)<2)).mp
    simpa using start
  have cap : 4*(2*P)*N ≤ A := by
    apply moduli_below_center (X:=reference n) (by positivity) (by linarith only [hL]) (by positivity)
      npos _ center
    have logAxis (j : ℕ) : log ((2^j:ℕ):ℝ) = (j:ℝ)*log 2 := by
      simp only [Nat.cast_pow,Nat.cast_ofNat,log_pow]
    rw [power,show N=(2:ℕ)^k.2 from rfl,logAxis,logAxis]
    change _ ≤ (11/20:ℝ)*logReference n
    rw [scale, ← add_mul, ← mul_assoc]
    convert mul_le_mul_of_nonneg_right area (log_nonneg (by norm_num : (1:ℝ) ≤ 2)) using 1
  have fits (p : ℕ) (pm : p ∈ I) (d : ℕ) (dm : d ∈ J) :
      0 < p*d ∧ Odd (p*d) ∧ p*d ≤ A := by
    obtain ⟨pl, pu⟩ := mem_Ico.mp (long pm)
    obtain ⟨dl, du, od⟩ := short d dm
    refine ⟨Nat.mul_pos (by omega) (npos.trans_le dl), (podd p pm).mul od, ?_⟩
    exact (Nat.mul_le_mul pu.le du.le).trans (by
      calc (4*P)*(2*N) = 4*(2*P)*N := by ring
           _ ≤ A := cap)
  let F (s : ℕ) := capScoreBox (B-A) A L I J HeadTailHighMarkSupport.sign (rankAt terminal) (AdaptiveMarkedDepth.capAtSpatial spatial L) s
  have each (s : ℕ) : |F s| ≤ price := by
    have raw := PureMarkWeightedBox1077.cap_score_box_price theta lp bc wp (X:=reference n)
      (by positivity) wide ppos size even I J HeadTailHighMarkSupport.sign (rankAt terminal) (AdaptiveMarkedDepth.capAtSpatial spatial L) s
      (AdaptiveMarkedDepth.capAtSpatial_antitone lp)
      long podd short marks amplitude density (fun d _ => by simp [HeadTailHighMarkSupport.sign])
      fits (by convert (show (reference n/2)/2 ≤ (A:ℝ)/2 by simpa using start) using 1 <;> ring)
      (by simpa using stop)
    change |F s| ≤ w*ShiftedIdentityTensor.weightedEnergyPrice P N (reference n)
      r (1/2) (eta 0.4 L ^ 2/(2^k.1:ℕ))
    rw [← power]
    simpa only [F,r,Nat.cast_mul,Nat.cast_ofNat] using raw
  have Wpos : 0 < shiftWidth L := by simp [shiftWidth]
  change |triangularMean (shiftWidth L) F| ≤ price
  apply abs_le.mpr
  constructor
  · rw [← mean_const Wpos (-price)]
    exact mean_mono fun u _ v _ => (abs_le.mp (each (u+v))).1
  · rw [← mean_const Wpos price]
    exact mean_mono fun u _ v _ => (abs_le.mp (each (u+v))).2

#print axioms weighted_box_mean

end
end OppermannP2.TaperedPurePhysical1027
