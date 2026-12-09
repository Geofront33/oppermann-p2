import NearScalarNormalized988

/-! Sum the actual long-coordinate shells with monotone area prices.
The only input from arithmetic support is the pointwise energy bound. -/

namespace OppermannP2.NearDiagonalFromTiles988

open Finset Real TentTailCount
open LegendreP2.FullScore (Cell)
open TailHeight (height2)
open PrefixCrossedMomentsAudit (dyad)
open CompleteSincCorrelation (diagonalFactor)
open D9SplitFold (nonemptyColumns)
open D9NonemptyIdentitySplit (boxNorm)
open D9NonemptyIdentity1077 (modeColumns)
open ActualMarkedIdentityBox (guardedEnergy)
open NearEnergyShell1000 (longLoss long_loss_lt shell_long_floor)
open NearScalarQuote988
open private dyad_add dyad_pos from OppermannP2.Analytic.HeadTail.PrefixCrossedMomentsAudit
open scoped Classical

noncomputable section

def shellIndex (k : ℕ) : ℕ :=
  if k < 1 then 0 else if k < 2 then 1 else if k < 4 then 2 else
    if k < 7 then 3 else if k < 11 then 4 else 5

theorem shell_spec {k : ℕ} (hk : k < 16) :
    shellIndex k ∈ range 6 ∧ k ∈ Ico shellEnds[shellIndex k]! shellEnds[shellIndex k+1]! := by
  interval_cases k <;> decide

abbrev boundary : ℝ := 0.442

def actualDiagonal (n : ℕ) (terminal : ℕ → ℤ) (r : ℝ) (k : Cell) : ℝ :=
  boxNorm n boundary (2^k.1) (nonemptyColumns n boundary terminal k)*
    diagonalFactor (2^k.1) (2^k.2) r

def tileBound (n : ℕ) (terminal : ℕ → ℤ) (k : Cell) (s i : ℕ) : Prop :=
  let cols := nonemptyColumns n boundary terminal k
  let M : ℝ := (2^k.1 : ℕ)
  4*M*guardedEnergy n boundary (modeColumns n cols false) ≤ (plainQuote s i : ℝ) ∧
    4*M*guardedEnergy n boundary (modeColumns n cols true) ≤ (markedQuote s i : ℝ)

/-- The exact six physical shells and fifteen area strips suffice to
assemble the actual near diagonal. Only the pointwise column-energy
inequality is passed in by the arithmetic selectors. -/
theorem near_of_tiles {n : ℕ} {terminal : ℕ → ℤ} {r : ℝ} (T : Finset Cell)
    (height : 988 ≤ height2 n) (radius : 0.4949*dyad (height2 n/2) ≤ r)
    (long : ∀ k ∈ T, boundary*height2 n-16 < (k.1 : ℝ) ∧ (k.1 : ℝ) ≤ boundary*height2 n)
    (area : ∀ k ∈ T, 0.49*height2 n ≤ (k.1 : ℝ)+k.2 ∧ (k.1 : ℝ)+k.2 ≤ 0.55*height2 n)
    (tile : ∀ k ∈ T, ∀ s i : ℕ, s < 6 → i < 15 →
      longLoss (boundary*height2 n) k.1 ∈ Ico shellEnds[s]! shellEnds[s+1]! →
      (k.1 : ℝ)+k.2 ≤ (areaEnd i : ℝ)*height2 n → tileBound n terminal k s i) :
    let h := height2 n
    (∑ k ∈ T, actualDiagonal n terminal r k) ≤
      0.161*(6.27/8)*sqrt (1/2 : ℝ)*0.4949^(-(1/2) : ℝ)*dyad (-0.029*h)*
        ((h/988)^2*(shellSum : ℝ)) := by
  intro h
  let y := h/988
  let B := boundary*h
  let J (k : Cell) := MonotoneAreaSum.bucket (0.55*h) (0.004*h) 15 (k.1+k.2)
  let S (k : Cell) := shellIndex (longLoss B k.1)
  let F (s : ℕ) := T.filter (fun k => S k=s)
  let eta (k : Cell) := boxNorm n boundary (2^k.1) (nonemptyColumns n boundary terminal k)
  let C := 0.161*ShiftedIdentityMoments.diagonalFactor 0.4949 h*sqrt (1/2 : ℝ)*dyad (B/2)
  let M (s : ℕ) := 3.952*(∑ i ∈ range 15, (quote s i : ℝ))+(quote s 0 : ℝ)
  have h0 : 0 < h := by linarith only [height]
  have y1 : 1 ≤ y := by unfold y h; linarith only [height]
  have C0 : 0 ≤ C := by
    have d := (dyad_pos (-h/4)).le
    have e := (dyad_pos (B/2)).le
    unfold C ShiftedIdentityMoments.diagonalFactor
    positivity
  have shellPrice0 (s : ℕ) : 0 ≤ (shellWeight s : ℝ) := by
    unfold shellWeight
    push_cast
    exact sum_nonneg (fun _ _ => by positivity)
  have inS (k : Cell) (hk : k ∈ T) : S k ∈ range 6 ∧
      longLoss B k.1 ∈ Ico shellEnds[S k]! shellEnds[S k+1]! :=
    shell_spec (long_loss_lt (by decide) (long k hk).1)
  have li (k : Cell) (hk : k ∈ T) : 0 < k.1 := by
    have l := (long k hk).1
    unfold boundary at l
    exact_mod_cast (show (0 : ℝ) < k.1 by linarith only [l,height])
  have eta0 (k : Cell) : 0 ≤ eta k := by
    unfold eta boxNorm
    positivity
  have hArea (k : Cell) (hk : k ∈ T) : (k.1 : ℝ)+k.2 ≤ (areaEnd (J k) : ℝ)*h := by
    have j := MonotoneAreaSum.bucket_upper (bins := 15) (by positivity : 0 < 0.004*h)
      (show ((k.1+k.2 : ℕ) : ℝ) ≤ 0.55*h from by push_cast; exact (area k hk).2)
    push_cast at j ⊢
    change (k.1 : ℝ)+k.2 ≤ 0.55*h-(J k : ℝ)*(0.004*h) at j
    unfold areaEnd
    push_cast
    linarith only [j]
  have j15 (k : Cell) : J k < 15 := (min_le_right _ _).trans_lt (by decide)
  have run (s : ℕ) (hs : s ∈ range 6) :
      (∑ k ∈ F s, actualDiagonal n terminal r k) ≤ C*y^2*((shellWeight s : ℝ)*M s) := by
    let ell := (axisFloor s : ℝ)
    have sh (k : Cell) (hk : k ∈ F s) :
        longLoss B k.1 ∈ Ico shellEnds[s]! shellEnds[s+1]! := by
      obtain ⟨inside,eq⟩ := mem_filter.mp hk
      exact eq ▸ (inS k inside).2
    have low (k : Cell) (hk : k ∈ F s) : ell*h ≤ (k.1 : ℝ) := by
      have card := (mem_Ico.mp (sh k hk)).2
      have bound := shell_long_floor (by norm_num : 0 < (988 : ℝ)) height card
      unfold ell axisFloor B boundary at *
      push_cast
      exact bound
    have each (k : Cell) (hk : k ∈ F s) :
        2*eta k*WeightedAreaDiagonal.clipBound ((k.1 : ℝ)+k.2) h*
          WeightedAreaDiagonal.rootBound (ell*h) ((k.1 : ℝ)+k.2) h ≤ sqrt y*(quote s (J k) : ℝ) := by
      have inside := (mem_filter.mp hk).1
      let i : Fin 15 := ⟨J k,j15 k⟩
      let shell : Fin 6 := ⟨s,mem_range.mp hs⟩
      have u := hArea k inside
      have span : ell ≤ (areaEnd i : ℝ) := by
        have i14 : ((i : ℕ) : ℝ) ≤ 14 := by exact_mod_cast (show (i : ℕ) ≤ 14 by omega)
        unfold ell axisFloor areaEnd
        push_cast
        linarith only [i14, Nat.cast_nonneg (α := ℝ) shellEnds[s+1]!]
      obtain ⟨plain,marked⟩ := tile k inside s i (mem_range.mp hs) (j15 k) (sh k hk) u
      have norm := NearShellPricing1000.mode_norm plain marked
      have clip := NearScalarNormalized988.clip_upper i height u
      have root := NearScalarNormalized988.collision_scale height u span
      have c0 : 0 ≤ WeightedAreaDiagonal.clipBound ((k.1 : ℝ)+k.2) h := by
        unfold WeightedAreaDiagonal.clipBound
        exact le_min zero_le_one (mul_nonneg (by positivity) (dyad_pos _).le)
      have norm0 := mul_nonneg (by norm_num : (0 : ℝ) ≤ 2) (eta0 k)
      have q0 := mul_nonneg norm0 c0
      have nc := mul_le_mul norm clip c0 (norm0.trans norm)
      have bound := mul_le_mul nc root (sqrt_nonneg _) (q0.trans nc)
      have point := NearScalarNormalized988.quote_upper shell i
      refine bound.trans ?_
      have rep : (collision shell i : ℝ) =
          3.8+0.481*min (((areaEnd i : ℝ)-ell)*(988*0.6931471808))
            (2.81+max 0 ((areaEnd i : ℝ)-0.5)*(988*0.6931471808)) := by
        unfold collision ell shell
        push_cast
        norm_num
      rw [rep] at point
      convert mul_le_mul_of_nonneg_left point (sqrt_nonneg y) using 1
      dsimp [eta,ell,i,shell,y]
      ring
    have supp (k : Cell) (hk : k ∈ F s) :
        (k.1 : ℝ) ≤ B ∧ longLoss B k.1 ∈ Ico shellEnds[s]! shellEnds[s+1]! ∧
          0.55*h-(15 : ℝ)*(0.004*h) ≤ ((k.1+k.2 : ℕ) : ℝ) ∧
          ((k.1+k.2 : ℕ) : ℝ) ≤ 0.55*h := by
      have inside := (mem_filter.mp hk).1
      push_cast
      exact ⟨(long k inside).2,sh k hk,by linarith only [(area k inside).1],(area k inside).2⟩
    have calcShell := NearShellPricing1000.sum_shell_diagonal (F s)
      (by positivity : 0 < 0.004*h) (by decide : 0 < (15 : ℕ)) radius (sqrt_nonneg y) eta
      (fun k hk => li k (mem_filter.mp hk).1) (fun k _ => eta0 k) supp (ell*h) low
      (fun i => (quote s i : ℝ)) (quote_nonneg s) (quote_antitone ⟨s,mem_range.mp hs⟩) each
    have areaGrowth : (0.004*h)*(∑ i ∈ range 15,(quote s i : ℝ))+(quote s 0 : ℝ) ≤ y*M s := by
      have nonneg := quote_nonneg s 0
      unfold M y
      nlinarith only [mul_nonneg (sub_nonneg.mpr height) nonneg]
    have sqrtGrowth : sqrt y ≤ y :=
      (sqrt_le_left (by positivity)).mpr
        (by nlinarith only [mul_nonneg (zero_le_one.trans y1) (sub_nonneg.mpr y1)])
    have mass := NearScalarNormalized988.shell_weight s
    change (∑ k ∈ F s,actualDiagonal n terminal r k) ≤ _ at calcShell
    refine calcShell.trans ?_
    change C*sqrt y*((∑ u ∈ Ico shellEnds[s]! shellEnds[s+1]!,dyad (-(u : ℝ)/2))*
      ((0.004*h)*(∑ i ∈ range 15,(quote s i : ℝ))+(quote s 0 : ℝ))) ≤ _
    have term0 : 0 ≤ (0.004*h)*(∑ i ∈ range 15,(quote s i : ℝ))+(quote s 0 : ℝ) :=
      add_nonneg (mul_nonneg (by positivity) (sum_nonneg (fun i _ => quote_nonneg s i)))
        (quote_nonneg s 0)
    have growth := mul_le_mul mass areaGrowth term0 (shellPrice0 s)
    exact (mul_le_mul (mul_le_mul_of_nonneg_left sqrtGrowth C0) growth
      (mul_nonneg (sum_nonneg (fun _ _ => (dyad_pos _).le)) term0)
      (mul_nonneg C0 (by positivity))).trans_eq (by ring)
  rw [← sum_fiberwise_of_maps_to (t := range 6) (fun k hk => (inS k hk).1)]
  refine (sum_le_sum run).trans_eq ?_
  rw [← mul_sum]
  have phase : dyad (-h/4)*dyad (B/2) = dyad (-0.029*h) := by
    rw [← dyad_add]
    congr 1
    unfold B boundary
    ring
  unfold C shellSum M ShiftedIdentityMoments.diagonalFactor
  push_cast
  calc
    _ = 0.161*(6.27/8)*sqrt (1/2 : ℝ)*0.4949^(-(1/2) : ℝ)*
        (dyad (-h/4)*dyad (B/2))*(y^2*∑ s ∈ range 6, (shellWeight s : ℝ)*
          (3.952*(∑ i ∈ range 15, (quote s i : ℝ))+(quote s 0 : ℝ))) := by ring
    _ = _ := by rw [phase]

/-- The common diagonal charge with the retained-test comparison cost
and the Euler-volume normalization. -/
theorem paid_near_of_tiles_with_decay {n : ℕ} {terminal : ℕ → ℤ} {r V : ℝ} (T : Finset Cell)
    (height : 988 ≤ height2 n) (radius : 0.4949*dyad (height2 n/2) ≤ r)
    (volume : 0.56 ≤ V*((31/250 : ℝ)*logReference n))
    (long : ∀ k ∈ T, boundary*height2 n-16 < (k.1 : ℝ) ∧ (k.1 : ℝ) ≤ boundary*height2 n)
    (area : ∀ k ∈ T, 0.49*height2 n ≤ (k.1 : ℝ)+k.2 ∧ (k.1 : ℝ)+k.2 ≤ 0.55*height2 n)
    (tile : ∀ k ∈ T, ∀ s i : ℕ, s < 6 → i < 15 →
      longLoss (boundary*height2 n) k.1 ∈ Ico shellEnds[s]! shellEnds[s+1]! →
      (k.1 : ℝ)+k.2 ≤ (areaEnd i : ℝ)*height2 n → tileBound n terminal k s i) :
    let J := HeadTailBoxKernel.tailFee 1
      (ScoreSieveWordMasks.comparisonCost (ShiftedTailTransport.comparisonAddressSize n))
    J*(∑ k ∈ T, r*actualDiagonal n terminal r k) ≤
      (0.00908*NearScalarNormalized988.nearDecay (height2 n))*(r*V) := by
  intro J
  let h := height2 n
  let A := 0.161*(6.27/8)*sqrt (1/2 : ℝ)*0.4949^(-(1/2) : ℝ)*dyad (-0.029*h)
  let S := (h/988)^2*(shellSum : ℝ)
  let C := (31/250 : ℝ)*logReference n
  have Cpos : 0 < C := by
    have logpos : 0 < logReference n := by
      rw [← TailHeight.height2_log]
      exact mul_pos ((by norm_num : (0 : ℝ) < 988).trans_le height) (log_pos (by norm_num))
    unfold C
    positivity
  have r0 := (mul_nonneg (by norm_num : (0 : ℝ) ≤ 0.4949) (dyad_pos (h/2)).le).trans radius
  have J0 : 0 ≤ J := by
    have q : 0 ≤ ScoreSieveWordMasks.comparisonCost (ShiftedTailTransport.comparisonAddressSize n) := by
      unfold ScoreSieveWordMasks.comparisonCost
      have addr : 1 ≤ ShiftedTailTransport.comparisonAddressSize n :=
        (by norm_num : (1 : ℝ) ≤ 1000000).trans (le_max_right _ _)
      exact add_nonneg (by norm_num) (mul_nonneg (by norm_num) (log_nonneg addr))
    unfold J HeadTailBoxKernel.tailFee
    positivity
  have near := near_of_tiles T height radius long area tile
  have norm := NearScalarNormalized988.normalized_near_with_decay height
  change (∑ k ∈ T, actualDiagonal n terminal r k) ≤ A*S at near
  let charge := 0.00908*NearScalarNormalized988.nearDecay h
  have normal : C/0.56*J*(A*S) ≤ charge := by
    convert norm using 1
    unfold C J A S
    ring
  have Vlo : (0.56 : ℝ)/C ≤ V := (div_le_iff₀ Cpos).2 volume
  have chargeNonneg : 0 ≤ charge :=
    mul_nonneg (by norm_num) (NearScalarNormalized988.nearDecay_nonneg h)
  have raw : J*(A*S) ≤ charge*V := calc
    _ = (0.56/C)*(C/0.56*J*(A*S)) := by field_simp
    _ ≤ (0.56/C)*charge := mul_le_mul_of_nonneg_left normal (by positivity)
    _ ≤ _ := by rw [mul_comm (0.56/C)]; exact mul_le_mul_of_nonneg_left Vlo chargeNonneg
  rw [← mul_sum,← mul_assoc, mul_comm J r,mul_assoc]
  exact mul_le_mul_of_nonneg_left ((mul_le_mul_of_nonneg_left near J0).trans raw) r0 |>.trans_eq (by ring)

theorem paid_near_of_tiles {n : ℕ} {terminal : ℕ → ℤ} {r V : ℝ} (T : Finset Cell)
    (height : 988 ≤ height2 n) (radius : 0.4949*dyad (height2 n/2) ≤ r)
    (volume : 0.56 ≤ V*((31/250 : ℝ)*logReference n))
    (long : ∀ k ∈ T, boundary*height2 n-16 < (k.1 : ℝ) ∧ (k.1 : ℝ) ≤ boundary*height2 n)
    (area : ∀ k ∈ T, 0.49*height2 n ≤ (k.1 : ℝ)+k.2 ∧ (k.1 : ℝ)+k.2 ≤ 0.55*height2 n)
    (tile : ∀ k ∈ T, ∀ s i : ℕ, s < 6 → i < 15 →
      longLoss (boundary*height2 n) k.1 ∈ Ico shellEnds[s]! shellEnds[s+1]! →
      (k.1 : ℝ)+k.2 ≤ (areaEnd i : ℝ)*height2 n → tileBound n terminal k s i) :
    let J := HeadTailBoxKernel.tailFee 1
      (ScoreSieveWordMasks.comparisonCost (ShiftedTailTransport.comparisonAddressSize n))
    J*(∑ k ∈ T, r*actualDiagonal n terminal r k) ≤ 0.00908*(r*V) := by
  intro J
  have r0 := (mul_nonneg (by norm_num : (0 : ℝ) ≤ 0.4949)
    (dyad_pos ((height2 n)/2)).le).trans radius
  have Cpos : 0 < (31/250 : ℝ)*logReference n := by
    rw [←TailHeight.height2_log]
    have h0 : 0 < height2 n := (by norm_num : (0 : ℝ) < 988).trans_le height
    positivity
  have Vpos : 0 ≤ V := ((div_pos (by norm_num : (0:ℝ)<0.56) Cpos).le).trans
    ((div_le_iff₀ Cpos).mpr volume)
  exact (paid_near_of_tiles_with_decay T height radius volume long area tile).trans
    (mul_le_mul_of_nonneg_right
      (mul_le_of_le_one_right (by norm_num) (NearScalarNormalized988.nearDecay_le_one height))
      (mul_nonneg r0 Vpos))

#print axioms near_of_tiles
#print axioms paid_near_of_tiles

end
end OppermannP2.NearDiagonalFromTiles988
