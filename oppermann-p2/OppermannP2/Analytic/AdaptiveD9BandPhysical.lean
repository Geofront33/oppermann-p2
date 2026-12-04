import OppermannP2.D9Margin
import OppermannP2.FineD9PairLocal
import OppermannP2.HalfTableQuarterStride
import Mathlib.Analysis.Calculus.Deriv.ZPow
import Mathlib.Analysis.Convex.Deriv

/-! Bounds after multiplying a physical D9 ledger by its trim height. -/

namespace OppermannP2.AdaptiveD9BandPhysical

open HalfTable (scale roundProduct)
open LegendreP2 Finset

set_option Elab.async false

private theorem floor_lt (N D : ℕ) (positive : 0 < D) : N < D * (N/D+1) := by
  have remainder := Nat.mod_lt N positive
  have split := Nat.mod_add_div N D
  rw [Nat.mul_add, mul_one]
  omega

theorem reciprocal_chord {a b x : ℝ} (ha : 0 < a) (lo : a ≤ x) (hi : x ≤ b) :
    1/x ≤ (a+b-x)/(a*b) := by
  have xPos := ha.trans_le lo
  have bPos := xPos.trans_le hi
  apply (le_div_iff₀ (mul_pos ha bPos)).mpr
  rw [div_mul_eq_mul_div, one_mul]
  apply (div_le_iff₀ xPos).mpr
  nlinarith only [mul_nonneg (sub_nonneg.mpr lo) (sub_nonneg.mpr hi)]

theorem floor_cleared {N D Y : ℕ} (positive : 0 < D) (yp : 0 < Y) :
    (N:ℝ)/D ≤ (Y:ℝ)*(N/(D*Y):ℕ)+Y := by
  apply (div_le_iff₀ (by exact_mod_cast positive : (0:ℝ)<D)).mpr
  have bound := (floor_lt N (D*Y) (Nat.mul_pos positive yp)).le
  have castBound : (N:ℝ) ≤ (D:ℝ)*(Y:ℝ)*((N/(D*Y):ℕ)+1:ℝ) := by exact_mod_cast bound
  nlinarith only [castBound]

private theorem floor_cleared_le {N D Y : ℕ} (positive : 0 < D) :
    (Y:ℝ)*(N/(D*Y):ℕ) ≤ (N:ℝ)/D := by
  apply (le_div_iff₀ (by exact_mod_cast positive : (0:ℝ)<D)).mpr
  have bound : ((N/(D*Y):ℕ):ℝ)*((D*Y:ℕ):ℝ) ≤ N := by
    exact_mod_cast Nat.div_mul_le_self N (D*Y)
  push_cast at bound
  nlinarith only [bound]

/-- Keep the tile geometry and density fixed within a parity. The two paid
endpoint sums then interpolate to a lower refund with at most one floor
unit per tile after dividing by `Y`. -/
theorem refund_chord {ι : Type*} (tiles : Finset ι) (D N₀ N₁ N : ι → ℕ)
    {Y₀ Y₁ Y : ℕ} (yp : 0 < Y) {l r : ℝ} (lo : 0 ≤ l) (hi : 0 ≤ r)
    (denom : ∀ i ∈ tiles, 0 < D i)
    (affine : ∀ i ∈ tiles, l*(N₀ i:ℝ)+r*(N₁ i:ℝ) ≤ (N i:ℝ)) :
    l*((Y₀:ℝ)*∑ i ∈ tiles, ((N₀ i/(D i*Y₀):ℕ):ℝ))+
      r*((Y₁:ℝ)*∑ i ∈ tiles, ((N₁ i/(D i*Y₁):ℕ):ℝ)) ≤
    (Y:ℝ)*(∑ i ∈ tiles, ((N i/(D i*Y):ℕ):ℝ))+(tiles.card:ℝ)*Y := by
  simp only [mul_sum, ←sum_add_distrib]
  have cost : (tiles.card:ℝ)*Y=∑ _ ∈ tiles, (Y:ℝ) := by simp
  rw [cost, ←sum_add_distrib]
  apply sum_le_sum
  intro i live
  have before := mul_le_mul_of_nonneg_left (floor_cleared_le (Y:=Y₀) (N:=N₀ i) (denom i live)) lo
  have final := mul_le_mul_of_nonneg_left (floor_cleared_le (Y:=Y₁) (N:=N₁ i) (denom i live)) hi
  apply (add_le_add before final).trans
  rw [←mul_div_assoc, ←mul_div_assoc, ←add_div]
  have positive : (0:ℝ) ≤ D i := Nat.cast_nonneg _
  exact (div_le_div_of_nonneg_right (affine i live) positive).trans (floor_cleared (denom i live) yp)

theorem refund_from_initial {ι : Type*} (tiles : Finset ι) (D N₀ N : ι → ℕ)
    {Y₀ Y : ℕ} (yp : 0 < Y) (denom : ∀ i ∈ tiles, 0 < D i)
    (monotone : ∀ i ∈ tiles, N₀ i ≤ N i) :
    (Y₀:ℝ)*(∑ i∈tiles, ((N₀ i/(D i*Y₀):ℕ):ℝ)) ≤
      (Y:ℝ)*(∑ i∈tiles, ((N i/(D i*Y):ℕ):ℝ))+(tiles.card:ℝ)*Y := by
  have bound := refund_chord tiles D N₀ (fun _ => 0) N (Y₀:=Y₀) (Y₁:=0) yp
    (l:=1) (r:=0) (by norm_num) le_rfl denom (fun i live => by
      simpa only [one_mul,zero_mul,add_zero] using (Nat.cast_le.mpr (monotone i live) : (N₀ i:ℝ) ≤ N i))
  simpa only [one_mul,zero_mul,add_zero] using bound

/-- Recover a uniform part of the refund growth while reading only the first
endpoint's tile prices. The original gap is bounded above by `cap`. -/
theorem refund_with_gap_growth {ι : Type*} (tiles : Finset ι) (D density gap : ι → ℕ)
    {cap step Y₀ Y : ℕ} (cp : 0 < cap) (yp : 0 < Y) (denom : ∀ i∈tiles, 0 < D i)
    (bounded : ∀ i ∈ tiles, gap i ≤ cap) :
    (1+(step:ℝ)/cap)*((Y₀:ℝ)*∑ i∈tiles, ((density i*gap i/(D i*Y₀):ℕ):ℝ)) ≤
      (Y:ℝ)*(∑ i∈tiles, ((density i*(gap i+step)/(D i*Y):ℕ):ℝ))+(tiles.card:ℝ)*Y := by
  have capPos : (0:ℝ)<cap := by exact_mod_cast cp
  have bound := refund_chord tiles D (fun i => density i*gap i) (fun _ => 0)
    (fun i => density i*(gap i+step)) (Y₀:=Y₀) (Y₁:=0) yp
    (l:=1+(step:ℝ)/cap) (r:=0) (by positivity) le_rfl denom (fun i live => by
      simp only [zero_mul,add_zero,Nat.cast_mul,Nat.cast_add]
      have gp : (gap i:ℝ) ≤ cap := by exact_mod_cast bounded i live
      have scale : ((gap i:ℝ)/cap) ≤ 1 := (div_le_one capPos).mpr gp
      have scaled := mul_le_mul_of_nonneg_left scale (Nat.cast_nonneg (α:=ℝ) step)
      calc
        _ = (density i:ℝ)*(gap i+(step:ℝ)*((gap i:ℝ)/cap)) := by ring
        _ ≤ (density i:ℝ)*(gap i+step) := by
          apply mul_le_mul_of_nonneg_left _ (Nat.cast_nonneg _)
          simpa only [mul_one] using add_le_add le_rfl scaled)
  simpa only [zero_mul,add_zero] using bound

private theorem ceil_error (N D : ℕ) (positive : 0 < D) :
    (Elementary.up N D:ℝ) ≤ (N:ℝ)/D+1 := by
  have lower := Nat.div_mul_le_self (N+D-1) D
  have top : Elementary.up N D * D ≤ N+D := lower.trans (Nat.sub_le ..)
  have divPos : (0:ℝ)<D := by exact_mod_cast positive
  have exactTop := (le_div_iff₀ divPos).mpr (show (Elementary.up N D:ℝ)*D ≤ N+D by exact_mod_cast top)
  simpa only [add_div, div_self divPos.ne'] using exactTop

theorem gross_cleared {B J Y : ℕ} (rough : B ≤ scale) (yp : 0 < Y) :
    (B:ℝ)*(3*Y-J:ℕ) ≤ (Y:ℝ)*(B*FineD9.initialWord J Y/scale:ℕ)+2*Y := by
  have qp : (0:ℝ)<scale := by norm_num [scale]
  have y0 : (0:ℝ) ≤ Y := Nat.cast_nonneg _
  have b0 : (0:ℝ) ≤ B := Nat.cast_nonneg _
  have leQ : (B:ℝ) ≤ scale := by exact_mod_cast rough
  let I := FineD9.initialWord J Y
  let G := B*I/scale
  have first := floor_cleared (N:=scale*(3*Y-J)) (D:=1) (Y:=Y) (by decide) yp
  have first' : (scale:ℝ)*(3*Y-J:ℕ) ≤ (Y:ℝ)*I+Y := by
    simpa only [Nat.cast_mul, Nat.one_mul, Nat.cast_one, div_one, I, FineD9.initialWord] using first
  have next := (floor_lt (B*I) scale (by decide)).le
  have next' : (B:ℝ)*I ≤ (scale:ℝ)*(G+1) := by exact_mod_cast next
  apply le_of_mul_le_mul_left (a := (scale:ℝ)) _ qp
  have h1 := mul_le_mul_of_nonneg_left first' b0
  have h2 := mul_le_mul_of_nonneg_left next' y0
  have h3 := mul_le_mul_of_nonneg_right leQ y0
  change (scale:ℝ)*((B:ℝ)*(3*Y-J:ℕ)) ≤ (scale:ℝ)*((Y:ℝ)*G+2*Y)
  nlinarith only [h1,h2,h3]

theorem marked_floor_cleared (Y m N C : ℕ) (yp : 0 < Y) :
    (Y:ℝ)*roundProduct (m-N/(4*Y)) C ≤
      max 0 ((Y:ℝ)*m-(N:ℝ)/4)*(C:ℝ)/scale + (Y:ℝ)*(1+(C:ℝ)/scale) := by
  have qp : (0:ℝ)<scale := by norm_num [scale]
  have get := floor_cleared (N:=N) (D:=4) (Y:=Y) (by decide) yp
  have c0 : (0:ℝ) ≤ C := Nat.cast_nonneg _
  have y0 : (0:ℝ) ≤ Y := Nat.cast_nonneg _
  have core : (Y:ℝ)*(m-N/(4*Y):ℕ) ≤ max 0 ((Y:ℝ)*m-(N:ℝ)/4)+Y := by
    rcases le_total m (N/(4*Y)) with h | h
    · rw [Nat.sub_eq_zero_of_le h, Nat.cast_zero, mul_zero]
      exact add_nonneg (le_max_left ..) y0
    · rw [Nat.cast_sub h]
      linarith only [get,le_max_right 0 ((Y:ℝ)*m-(N:ℝ)/4)]
  have round := ceil_error ((m-N/(4*Y))*C) scale (by decide)
  rw [Nat.cast_mul] at round
  have first := mul_le_mul_of_nonneg_left round y0
  have second := mul_le_mul_of_nonneg_right core (div_nonneg c0 qp.le)
  unfold roundProduct
  calc
    (Y:ℝ)*Elementary.up ((m-N/(4*Y))*C) scale ≤
        (Y:ℝ)*(((m-N/(4*Y):ℕ):ℝ)*C/scale+1) := first
    _ = ((Y:ℝ)*(m-N/(4*Y):ℕ))*((C:ℝ)/scale)+Y := by ring
    _ ≤ (max 0 ((Y:ℝ)*m-(N:ℝ)/4)+Y)*((C:ℝ)/scale)+Y := add_le_add_left second _
    _ = max 0 ((Y:ℝ)*m-(N:ℝ)/4)*(C:ℝ)/scale+(Y:ℝ)*(1+(C:ℝ)/scale) := by ring

/-- Use the subtracted-floor part of the physical mark's minimum. -/
theorem marked_range_cleared (t : HalfTable.Table) (a b Y : ℕ) (yp : 0 < Y) :
    let m := (FinePrimeMass.massUpper scale a b).toNat
    let C := scale+t true b
    (Y:ℝ)*FineD9.markedRangeWord t 0 a b Y ≤
      max 0 ((Y:ℝ)*m-(scale:ℝ)*(b-a:ℕ)/4)*(C:ℝ)/scale+(Y:ℝ)*(1+(C:ℝ)/scale) := by
  dsimp only
  simp only [FineD9.markedRangeWord, zero_add]
  apply le_trans _ (marked_floor_cleared Y (FinePrimeMass.massUpper scale a b).toNat
    (scale*(b-a)) (scale+t true b) yp |>.trans_eq (by push_cast; rfl))
  apply mul_le_mul_of_nonneg_left _ (Nat.cast_nonneg _)
  apply Nat.cast_le.mpr
  unfold roundProduct Elementary.up FinePrimeMass.weightedUpper
  exact Nat.div_le_div_right (Nat.sub_le_sub_right (Nat.add_le_add_right
    (Nat.mul_le_mul_right _ (min_le_right ..)) _) _)

theorem reindexed_mark_address {u₀ u₁ start Y₀ Y₁ d s : ℕ}
    (first : start ≤ u₀) (second : start ≤ u₁) (d₀ : d ≤ Y₀) (d₁ : d ≤ Y₁)
    (stable : u₀+4*Y₀=u₁+4*Y₁) :
    u₀-start+(4*(Y₀-d)+s)=u₁-start+(4*(Y₁-d)+s) := by omega

theorem fixed_pair_tiles {K z J Y top p q : ℕ}
    (right : 16*(q+1) ≤ 4*Y)
    (room : 16*(p+1)+16*(q+1) < K)
    (gap : 16*(p+1)+16*(q+1) < 4*(J-Y)) :
    FineD9.localFineTiles K 0 z J Y top (p,q) =
      (Ico (max (4*z) (16*p)) (min (4*top) (16*(p+1))) ×ˢ
        Ico (max (4*z) (16*q)) (16*(q+1))).filter (fun i => i.1 ≤ i.2) := by
  ext ⟨a,b⟩
  simp only [FineD9.localFineTiles, FineD9.pairAddress, FineD9.rangePairAddress,
    zero_add, mem_filter, mem_product, mem_Ico, lt_min_iff, min_eq_right right]
  omega

theorem tailWords_le_fine (t : HalfTable.Table) {Z lo Y : ℕ} (start : Z ≤ 4*lo) :
    (∑ i∈Icc lo ((Y-1)/4), FineD9.markedBitWords t 0 Z Y i) ≤
      ∑ d∈Icc 1 (Y-4*lo), ∑ u∈range 4, FineD9.markedWord t 0 (4*(Y-d)+u) Y := by
  have grouped := Finset.sum_fiberwise_of_maps_to (s:=Ico (4*lo) Y) (t:=Icc lo ((Y-1)/4))
    (g:= fun q : ℕ => q/4) (fun q live => by
      obtain ⟨q₀,q₁⟩ := mem_Ico.mp live
      exact mem_Icc.mpr ⟨by omega,by omega⟩)
    (FineD9.markedQuarterWord t 0 Y)
  have allQuarters : (∑ i∈Icc lo ((Y-1)/4), FineD9.markedBitWords t 0 Z Y i) =
      ∑ q∈Ico (4*lo) Y, FineD9.markedQuarterWord t 0 Y q := by
    rw [←grouped]
    apply sum_congr rfl
    intro i live
    have il := (mem_Icc.mp live).1
    unfold FineD9.markedBitWords
    congr 1
    ext q
    simp only [mem_Ico,mem_filter, max_le_iff, lt_min_iff]
    omega
  rw [allQuarters]
  have mirror : (∑ q∈Ico (4*lo) Y, FineD9.markedQuarterWord t 0 Y q) =
      ∑ d∈Icc 1 (Y-4*lo), FineD9.markedQuarterWord t 0 Y (Y-d) := by
    apply sum_bij (fun q _ => Y-q)
    · intro q live
      obtain ⟨q₀,q₁⟩ := mem_Ico.mp live
      exact mem_Icc.mpr ⟨by omega,by omega⟩
    · intro q live r inside same
      have q₁ := (mem_Ico.mp live).2
      have r₁ := (mem_Ico.mp inside).2
      omega
    · intro d live
      obtain ⟨d₀,d₁⟩ := mem_Icc.mp live
      exact ⟨Y-d,mem_Ico.mpr ⟨by omega,by omega⟩,by omega⟩
    · intro q live
      have q₁ := (mem_Ico.mp live).2
      rw [show Y-(Y-q)=q by omega]
  rw [mirror]
  apply sum_le_sum
  intro d _
  unfold FineD9.markedQuarterWord
  apply (min_le_right ..).trans_eq
  rw [show 4*(Y-d+1)=4*(Y-d)+4 by omega, sum_Ico_eq_sum_range]
  simp only [Nat.add_sub_cancel_left]

/-- The reciprocal part of the normalized marked weight at a fixed distance
from the trim, after the constant `1/4` cancels from the floor branch. -/
noncomputable def markReciprocal (d x : ℝ) : ℝ :=
    (d-1/8)*x^(-1:ℤ)+(1/12-d/2)*x^(-2:ℤ)+(d/3)*x^(-3:ℤ)

theorem markReciprocal_eq {d x y : ℝ} (x0 : x ≠ 0) (normalized : y=x/4+d) :
    y*(1/x-1/(2*x^2)+1/(3*x^3))-1/4 = markReciprocal d x := by
  rw [normalized]
  norm_num [markReciprocal, zpow_neg]
  field_simp [x0]
  ring

theorem markMass_upper {Q a L : ℕ} (apos : 0 < a) (lpos : 0 < L) (logFloor : L ≤ 69*a/1600) :
    ((FinePrimeMass.massUpper Q a (a+1)).toNat:ℝ) ≤
      (Q:ℝ)*(1/(a:ℝ)-1/(2*(a:ℝ)^2)+1/(3*(a:ℝ)^3)+650/(L:ℝ)^5)+4 := by
  let log := 69*a/1600
  have a1 : (1:ℝ) ≤ a := by exact_mod_cast apos
  have lr : (0:ℝ)<L := by exact_mod_cast lpos
  have l0 : 0 < log := lpos.trans_le logFloor
  have l_le : (L:ℝ) ≤ log := by exact_mod_cast logFloor
  have a0 : (0:ℝ)<a := by linarith
  have w1 := ceil_error Q a apos
  have w2 := floor_cleared (N:=Q) (D:=2*a^2) (Y:=1) (by positivity) (by decide)
  have w3 := ceil_error Q (3*a^3) (by positivity)
  have w4 := ceil_error (650*Q) (log^5) (pow_pos l0 _)
  have tail : ((650*Q:ℕ):ℝ)/((log^5:ℕ):ℝ) ≤ ((650*Q:ℕ):ℝ)/(L:ℝ)^5 := by
    exact div_le_div_of_nonneg_left (Nat.cast_nonneg _) (pow_pos lr _) (by exact_mod_cast (pow_le_pow_left₀ lpos.le logFloor 5))
  have positive_main : 1/(2*(a:ℝ)^2) ≤ 1/(a:ℝ) := by
    apply one_div_le_one_div_of_le a0
    nlinarith only [mul_nonneg a0.le (show 0 ≤ (a:ℝ)-1 by linarith)]
  have nonneg : 0 ≤ (Q:ℝ)*(1/(a:ℝ)-1/(2*(a:ℝ)^2)+1/(3*(a:ℝ)^3)+650/(L:ℝ)^5)+4 := by
    have main := sub_nonneg.mpr positive_main
    positivity
  let m := FinePrimeMass.massUpper Q a (a+1)
  rcases le_total 0 m with pos | neg
  · have mcast : (m.toNat:ℝ) = (m:ℝ) := by exact_mod_cast Int.toNat_of_nonneg pos
    change (m.toNat:ℝ) ≤ _
    rw [mcast]
    simp only [m, FinePrimeMass.massUpper, Nat.add_sub_cancel_left, one_pow, Nat.mul_one,
      Int.cast_add,Int.cast_sub, Int.cast_natCast, ←show log=69*a/1600 by rfl]
    simp only [Nat.mul_one, Nat.cast_one, one_mul] at w2
    push_cast at w2 w3 w4 tail
    simp only [div_eq_mul_inv, mul_inv_rev, mul_add] at w1 w2 w3 w4 tail ⊢
    linarith only [w1,w2,w3,w4,tail]
  · change (m.toNat:ℝ) ≤ _
    rw [Int.toNat_of_nonpos neg, Nat.cast_zero]
    exact nonneg

private noncomputable def markSlope (d x : ℝ) : ℝ :=
    -(d-1/8)*x^(-2:ℤ)-2*(1/12-d/2)*x^(-3:ℤ)-d*x^(-4:ℤ)

private theorem mark_deriv (d : ℝ) {x : ℝ} (hx : x ≠ 0) :
    HasDerivAt (markReciprocal d) (markSlope d x) x := by
  have first := (hasDerivAt_zpow (-1) x (Or.inl hx)).const_mul (d-1/8)
  have second := (hasDerivAt_zpow (-2) x (Or.inl hx)).const_mul (1/12-d/2)
  have third := (hasDerivAt_zpow (-3) x (Or.inl hx)).const_mul (d/3)
  convert (first.add second).add third using 1
  · rfl
  · norm_num [markSlope]
    ring

private theorem slope_deriv (d : ℝ) {x : ℝ} (hx : x ≠ 0) :
    HasDerivAt (markSlope d)
      (2*(d-1/8)*x^(-3:ℤ)+6*(1/12-d/2)*x^(-4:ℤ)+4*d*x^(-5:ℤ)) x := by
  have first := (hasDerivAt_zpow (-2) x (Or.inl hx)).const_mul (-(d-1/8))
  have second := (hasDerivAt_zpow (-3) x (Or.inl hx)).const_mul (2*(1/12-d/2))
  have third := (hasDerivAt_zpow (-4) x (Or.inl hx)).const_mul d
  convert (first.sub second).sub third using 1
  · ext y
    simp only [markSlope, Pi.sub_apply]
  · norm_num
    ring

private theorem mark_diff (d : ℝ) : DifferentiableOn ℝ (markReciprocal d) (Set.Ici 4) := by
  intro x hx
  exact (mark_deriv d (by linarith only [Set.mem_Ici.mp hx])).differentiableAt.differentiableWithinAt

private theorem slope_eq (d : ℝ) : Set.EqOn (deriv (markReciprocal d)) (markSlope d) (Set.Ioi 0) := by
  intro x hx
  exact (mark_deriv d (Set.mem_Ioi.mp hx).ne').deriv

/-- The common tail is bounded by its endpoint chord in each parity. -/
theorem markReciprocal_convex {d : ℝ} (dmin : 1/4 ≤ d) :
    ConvexOn ℝ (Set.Ici 4) (markReciprocal d) := by
  apply convexOn_of_deriv2_nonneg' (convex_Ici _) (mark_diff d)
  · intro x hx
    have positive : 0 < x := by linarith only [Set.mem_Ici.mp hx]
    exact ((slope_deriv d positive.ne').differentiableAt.congr_of_eventuallyEq
      (Filter.mem_of_superset (Ioi_mem_nhds positive) (slope_eq d))).differentiableWithinAt
  · intro x hx
    have h : 4 ≤ x := hx
    have positive : 0 < x := by linarith
    have second := (slope_deriv d positive.ne').congr_of_eventuallyEq
      (Filter.mem_of_superset (Ioi_mem_nhds positive) (slope_eq d))
    rw [Function.iterate_succ_apply', Function.iterate_one, second.deriv]
    have formula : 2*(d-1/8)*x^(-3:ℤ)+6*(1/12-d/2)*x^(-4:ℤ)+4*d*x^(-5:ℤ) =
        (d*x*(x-3)+(d-1/4)*x^2+x/2+4*d)/x^5 := by
      norm_num [zpow_neg]
      field_simp [positive.ne']
      ring
    rw [formula]
    have d0 : 0 ≤ d := by linarith
    have d_shift : 0 ≤ d-1/4 := sub_nonneg.mpr dmin
    have x_shift : 0 ≤ x-3 := by linarith
    exact div_nonneg (by positivity) (by positivity)

/-- A mark entering the tail later is largest at its first possible index. -/
theorem markReciprocal_antitone {d : ℝ} (dmin : 1/4 ≤ d) :
    AntitoneOn (markReciprocal d) (Set.Ici 4) := by
  apply antitoneOn_of_deriv_nonpos (convex_Ici _) (mark_diff d).continuousOn
    ((mark_diff d).mono interior_subset)
  intro x hx
  have h : 4 ≤ x := interior_subset hx
  have positive : 0 < x := by linarith
  rw [(mark_deriv d positive.ne').deriv]
  have formula : markSlope d x =
      -(d*x*(x/2-1)+(d/2-1/8)*x^2+x/6+d)/x^4 := by
    norm_num [markSlope, zpow_neg]
    field_simp [positive.ne']
    ring
  rw [formula]
  have d0 : 0 ≤ d := by linarith
  have d_shift : 0 ≤ d/2-1/8 := by linarith
  have x_shift : 0 ≤ x/2-1 := by linarith
  exact div_nonpos_of_nonpos_of_nonneg (neg_nonpos.mpr (by positivity)) (by positivity)

/-- A rounded physical mark envelope on a fixed D3 address. `H` bounds the
trim throughout the band and `L` is a common lower word for its logarithm. -/
noncomputable def markEnvelope (d H L C x : ℝ) : ℝ :=
  max 0 ((scale:ℝ)*markReciprocal d x+H*(650*(scale:ℝ)/L^5+4))*(C/scale)+
    H*(1+C/scale)

theorem markEnvelope_replay (t : HalfTable.Table) {a Y H L : ℕ} {d : ℝ}
    (apos : 0 < a) (yp : 0 < Y) (bound : Y ≤ H) (lpos : 0 < L) (logFloor : L ≤ 69*a/1600)
    (normalized : (Y:ℝ)=(a:ℝ)/4+d) :
    (Y:ℝ)*FineD9.markedRangeWord t 0 a (a+1) Y ≤ markEnvelope d H L (scale+t true (a+1):ℕ) a := by
  have floor := marked_range_cleared t a (a+1) Y yp
  simp only [Nat.add_sub_cancel_left,Nat.cast_one,mul_one] at floor
  refine floor.trans ?_
  have a0 : (a:ℝ) ≠ 0 := by exact_mod_cast apos.ne'
  have y0 : (0:ℝ) ≤ Y := Nat.cast_nonneg _
  have h : (Y:ℝ) ≤ H := by exact_mod_cast bound
  have q0 : (0:ℝ) ≤ scale := Nat.cast_nonneg _
  have tail : 0 ≤ 650*(scale:ℝ)/(L:ℝ)^5+4 := by positivity
  have recap := markReciprocal_eq a0 normalized
  have mass := mul_le_mul_of_nonneg_left (markMass_upper (Q:=scale) apos lpos logFloor) y0
  have grow := mul_le_mul_of_nonneg_right h tail
  have core : (Y:ℝ)*(FinePrimeMass.massUpper scale a (a+1)).toNat-(scale:ℝ)/4 ≤
      (scale:ℝ)*markReciprocal d a+(H:ℝ)*(650*(scale:ℝ)/(L:ℝ)^5+4) := by
    calc
      _ ≤ (scale:ℝ)*markReciprocal d a+(Y:ℝ)*(650*(scale:ℝ)/(L:ℝ)^5+4) := by
        rw [←recap]
        convert sub_le_sub_right mass ((scale:ℝ)/4) using 1
        ring
      _ ≤ _ := add_le_add_right grow _
  unfold markEnvelope
  rw [mul_div_assoc]
  exact add_le_add (mul_le_mul_of_nonneg_right (max_le_max le_rfl core) (by positivity))
    (mul_le_mul_of_nonneg_right h (by positivity))

theorem markEnvelope_convex (H L C : ℝ) {d : ℝ} (dmin : 1/4 ≤ d) (c0 : 0 ≤ C) :
    ConvexOn ℝ (Set.Ici 4) (markEnvelope d H L C) := by
  have scaled := (markReciprocal_convex dmin).smul (Nat.cast_nonneg (α:=ℝ) scale)
  have shifted := scaled.add_const (H*(650*(scale:ℝ)/L^5+4))
  have positive := (convexOn_const (c:=0) (convex_Ici (4:ℝ))).sup shifted
  have factor : 0 ≤ C/(scale:ℝ) := div_nonneg c0 (Nat.cast_nonneg _)
  have result := (positive.smul factor).add_const (H*(1+C/scale))
  apply result.congr
  intro x _
  simp only [markEnvelope, Pi.sup_apply, Pi.add_apply, smul_eq_mul, mul_comm (C/(scale:ℝ))]

theorem markEnvelope_antitone (H L C : ℝ) {d : ℝ} (dmin : 1/4 ≤ d) (c0 : 0 ≤ C) :
    AntitoneOn (markEnvelope d H L C) (Set.Ici 4) := by
  intro x hx y hy xy
  unfold markEnvelope
  have core := mul_le_mul_of_nonneg_left (markReciprocal_antitone dmin hx hy xy) (Nat.cast_nonneg (α:=ℝ) scale)
  exact add_le_add_left (mul_le_mul_of_nonneg_right (max_le_max le_rfl (add_le_add_left core _))
    (div_nonneg c0 (Nat.cast_nonneg _))) _

/-- Physical fine-bin readouts on one parity keep their packed D3 digit
while the normalized marker weight is repriced. -/
theorem shifted_markEnvelope (w : HalfTable.Packed.Rows) {shift lastShift Y H d u L : ℕ}
    (yp : 0 < Y) (hy : Y ≤ H) (hd : d ≤ Y) (fine : u < 4) (aligned : lastShift%4=0)
    (parity : shift+4*Y=lastShift+4*H)
    (apos : 0 < 4*(Y-d)+u) (lpos : 0 < L) (logFloor : L ≤ 69*(4*(Y-d)+u)/1600) :
    (Y:ℝ)*FineD9.markedWord (fun b s => HalfTable.Packed.expandQuarter w b (shift+s)) 0 (4*(Y-d)+u) Y ≤
      markEnvelope ((d:ℝ)-(u:ℝ)/4) H L
        (scale+HalfTable.Packed.read w true (lastShift/4+H-d+1):ℕ) (↑(4*(Y-d)+u:ℕ):ℝ) := by
  let a := 4*(Y-d)+u
  have norm : (Y:ℝ)=(a:ℝ)/4+((d:ℝ)-(u:ℝ)/4) := by
    simp only [a,Nat.cast_add,Nat.cast_mul,Nat.cast_ofNat,Nat.cast_sub hd]
    ring
  have digit : (shift+(a+1)+3)/4=lastShift/4+H-d+1 := by
    have div := Nat.mod_add_div lastShift 4
    unfold a
    omega
  unfold FineD9.markedWord
  have replay := markEnvelope_replay (fun b s => HalfTable.Packed.expandQuarter w b (shift+s))
    apos yp hy lpos logFloor norm
  exact (show _ ≤ _ by simpa only [HalfTable.Packed.expandQuarter,a,←show (4*(Y-d)+u)=a by rfl,digit] using replay)

theorem markEnvelope_chord {ι : Type*} (terms : Finset ι) (d H L C a₀ a₁ a : ι → ℝ)
    {l r : ℝ} (lo : 0 ≤ l) (hi : 0 ≤ r) (split : l+r=1)
    (valid : ∀ i∈terms, 1/4 ≤ d i ∧ 0 ≤ C i ∧ 4 ≤ a₀ i ∧ 4 ≤ a₁ i)
    (interpolate : ∀ i∈terms, a i=l*a₀ i+r*a₁ i) :
    (∑ i∈terms, markEnvelope (d i) (H i) (L i) (C i) (a i)) ≤
      l*(∑ i∈terms, markEnvelope (d i) (H i) (L i) (C i) (a₀ i))+
      r*(∑ i∈terms, markEnvelope (d i) (H i) (L i) (C i) (a₁ i)) := by
  simp only [mul_sum,←sum_add_distrib]
  apply sum_le_sum
  intro i live
  rcases valid i live with ⟨distance,cofactor,first,last⟩
  have convex := markEnvelope_convex (H i) (L i) (C i) distance cofactor
  simpa only [smul_eq_mul,←interpolate i live] using convex.2 first last lo hi split

private def markPolynomial (v a : ℕ) : ℤ :=
  3*(2*(v:ℤ)-1)*a^2+(2-3*(v:ℤ))*a+2*v

private def clearedMarkMass (v a H L : ℕ) : ℤ :=
  (scale:ℤ)*markPolynomial v a*L^5+(H:ℤ)*(650*scale+4*(L:ℤ)^5)*(24*(a:ℤ)^3)

/-- Evaluate one fixed-address marker envelope with one outward integer division. -/
def markEnvelopeWord (v a H L C : ℕ) : ℕ :=
  let D := 24*a^3*L^5
  Elementary.up ((clearedMarkMass v a H L).toNat*C+H*(scale+C)*D) (D*scale)

theorem markEnvelope_le_word (v a H L C : ℕ) (apos : 0 < a) (lpos : 0 < L) :
    markEnvelope ((v:ℝ)/4) H L C a ≤ markEnvelopeWord v a H L C := by
  let D : ℕ := 24*a^3*L^5
  let M := clearedMarkMass v a H L
  let N := M.toNat*C+H*(scale+C)*D
  have dp : 0 < D := by unfold D; positivity
  have qp : 0 < scale := by decide
  have dpos : (0:ℝ)<D := by exact_mod_cast dp
  have qpos : (0:ℝ)<scale := by exact_mod_cast qp
  have an : (a:ℝ) ≠ 0 := by exact_mod_cast apos.ne'
  have ln : (L:ℝ) ≠ 0 := by exact_mod_cast lpos.ne'
  have exactMass : (M:ℝ)/(D:ℝ) = (scale:ℝ)*markReciprocal ((v:ℝ)/4) a+
      (H:ℝ)*(650*(scale:ℝ)/(L:ℝ)^5+4) := by
    unfold M D clearedMarkMass markPolynomial markReciprocal
    push_cast
    norm_num [zpow_neg]
    field_simp [an,ln]
    ring
  have nonnegative : (M.toNat:ℝ) = max 0 (M:ℝ) := by
    rcases le_total 0 M with pos | neg
    · have real_pos : (0:ℝ) ≤ M := by exact_mod_cast pos
      rw [max_eq_right real_pos]
      exact_mod_cast Int.toNat_of_nonneg pos
    · have real_neg : (M:ℝ) ≤ 0 := by exact_mod_cast neg
      simp only [Int.toNat_of_nonpos neg, Nat.cast_zero, max_eq_left real_neg]
  have exactWord : markEnvelope ((v:ℝ)/4) H L C a = (N:ℝ)/(D*scale) := by
    unfold markEnvelope N
    rw [←exactMass,←zero_div (D:ℝ),max_div_div_right dpos.le,←nonnegative]
    push_cast
    field_simp [dpos.ne',qpos.ne']
  change _ ≤ (Elementary.up N (D*scale):ℝ)
  rw [exactWord]
  apply (div_le_iff₀ (mul_pos dpos qpos)).mpr
  have rounded := (ceilDiv_le_iff_le_mul (Nat.mul_pos dp qp)).mp
    (le_refl (Elementary.up N (D*scale)))
  rw [Nat.mul_comm] at rounded
  exact_mod_cast rounded

#print axioms reciprocal_chord
#print axioms floor_cleared
#print axioms refund_chord
#print axioms refund_from_initial
#print axioms refund_with_gap_growth
#print axioms gross_cleared
#print axioms marked_floor_cleared
#print axioms marked_range_cleared
#print axioms reindexed_mark_address
#print axioms fixed_pair_tiles
#print axioms tailWords_le_fine
#print axioms markReciprocal_convex
#print axioms markReciprocal_antitone
#print axioms markReciprocal_eq
#print axioms markMass_upper
#print axioms markEnvelope_replay
#print axioms markEnvelope_convex
#print axioms markEnvelope_antitone
#print axioms shifted_markEnvelope
#print axioms markEnvelope_chord
#print axioms markEnvelope_le_word

end OppermannP2.AdaptiveD9BandPhysical
