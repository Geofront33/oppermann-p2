import OppermannP2.Analytic.TailEarlyA6

/-! An explicit hard-window band below binary log-height 3592.3.
Its sieve is chosen at a nearby reference height while all divisor
counts and both witnesses use the actual half-interval endpoints. -/

namespace OppermannP2.TailEarlyReference

open Finset Real LegendreP2 TailEarlyActual
open scoped Classical

noncomputable section

private theorem endpoints {n : ℕ} (hn : 2 ≤ n) (r : Bool) :
    let A := (TailModel.ends n r).1
    let B := (TailModel.ends n r).2
    n^2 ≤ A ∧ A < B ∧ B < (n+1)^2 ∧ n-1 ≤ B-A := by
  have lp : n*(n+1)=n^2+n := by ring
  have rp : (n+1)^2=n^2+2*n+1 := by ring
  cases r <;> simp only [TailModel.ends,lp,rp,Bool.false_eq_true,ite_false,ite_true] <;> omega

private theorem exp_tail {x : ℝ} (hx : 300 ≤ x) : (20000000000:ℝ) ≤ exp x := by
  have power := pow_le_pow_left₀ (by norm_num : (0:ℝ) ≤ 300) hx 5
  have t := pow_div_factorial_le_exp x (by linarith) 5
  norm_num [Nat.factorial_succ] at t
  linarith only [power,t]

private theorem scalar_loss {L : ℝ} (lo : 2490 ≤ L) (hi : L ≤ 2497) :
    L/4*(1/(zCut L-1)+(200/99)*exp (-L/6)) < 0.0000002 := by
  have a := exp_tail (show 300 ≤ (31/250:ℝ)*L by linarith only [lo])
  have b := exp_tail (show 300 ≤ L/6 by linarith only [lo])
  have zp : 0 < zCut L-1 := by change 0 < exp ((31/250:ℝ)*L)-1;linarith only [a]
  have invZ : 1/(zCut L-1) ≤ 1/10000000000 := by
    apply div_le_div_of_nonneg_left (by norm_num) (by norm_num)
    change (10000000000:ℝ) ≤ exp ((31/250:ℝ)*L)-1
    linarith only [a]
  have invB : exp (-L/6) ≤ 1/10000000000 := by
    rw [show -L/6 = -(L/6) by ring,exp_neg,←one_div]
    exact div_le_div_of_nonneg_left (by norm_num) (by norm_num) ((by norm_num : (10000000000:ℝ) ≤ 20000000000).trans b)
  have n : (0:ℝ) ≤ L/4 := by linarith only [lo]
  have up : L/4 ≤ 625 := by linarith only [hi]
  calc
    _ ≤ (L/4)*(1/10000000000+(200/99)*(1/10000000000)) :=
      mul_le_mul_of_nonneg_left (add_le_add invZ (mul_le_mul_of_nonneg_left invB (by norm_num))) n
    _ ≤ (625:ℝ)*(1/10000000000+(200/99)*(1/10000000000)) :=
      mul_le_mul_of_nonneg_right up (by norm_num)
    _ < _ := by norm_num

private theorem loss_at_reference {n X : ℕ} (hn : 2 ≤ n) (r : Bool)
    (hu : n^2+2*n ≤ X) (lo : 2490 ≤ log (X:ℝ)) (hi : log (X:ℝ) ≤ 2497)
    (length : (99/100:ℝ)*sqrt (X:ℝ) ≤ (((TailModel.ends n r).2-(TailModel.ends n r).1:ℕ):ℝ))
    (theta : DyadicPrimeMass.Theta4) :
    let L := log (X:ℝ)
    let z := zCut L
    let A := (TailModel.ends n r).1
    let B := (TailModel.ends n r).2
    let V := Volume.sieveVolume z
    (((TailModel.hardSupport A B z).filter fun m => ¬Squarefree m).card:ℝ)/((B-A:ℕ):ℝ)/V < 0.0000002 := by
  let L := log (X:ℝ)
  let z := zCut L
  let A := (TailModel.ends n r).1
  let B := (TailModel.ends n r).2
  let H := B-A
  let V := Volume.sieveVolume z
  let bad := (TailModel.hardSupport A B z).filter fun m => ¬Squarefree m
  obtain ⟨ha,hab,hb,_⟩ := endpoints hn r
  have hp : (0:ℝ) < H := Nat.cast_pos.mpr (Nat.sub_pos_of_lt hab)
  have lp : 0 < L := by linarith only [lo]
  have xp : 0 < (X:ℝ) := zero_lt_one.trans ((log_pos_iff (Nat.cast_nonneg X)).mp lp)
  have zp : 1 < z := one_lt_exp_iff.mpr (mul_pos (by norm_num) lp)
  have Vp : 0 < V := Volume.sieveVolume_pos z
  have members (m : ℕ) (hm : m∈bad) : (A < m ∧ m ≤ B) ∧
      (∀ p∈m.primeFactors, z ≤ (p:ℝ)) ∧ ¬Squarefree m := by
    obtain ⟨rough, sq⟩ := mem_filter.mp hm
    obtain ⟨member, cond⟩ := mem_filter.mp rough
    exact ⟨mem_Ioc.mp member,cond,sq⟩
  have hwidth : B ≤ A+H := by
    change B ≤ A+(B-A)
    omega
  have counts := SieveSquareLoss.rough_nonsquarefree_card zp bad
    (fun m hm => ⟨ha.trans_lt (members m hm).1.1,(members m hm).1.2.trans_lt hb⟩)
    (fun m hm => ⟨(members m hm).1.1,(members m hm).1.2.trans hwidth⟩)
    (fun m hm p pp pd => (members m hm).2.1 p (pp.mem_primeFactors pd
      (Nat.ne_zero_of_lt (members m hm).1.1)))
    (fun m hm => (members m hm).2.2)
  have cut : ((n^2+2*n:ℕ):ℝ)^(1/3:ℝ) ≤ (X:ℝ)^(1/3:ℝ) :=
    rpow_le_rpow (Nat.cast_nonneg _) (Nat.cast_le.mpr hu) (by norm_num)
  have cube : (X:ℝ)^(1/3:ℝ)=sqrt (X:ℝ)*exp (-L/6) := by
    rw [sqrt_eq_rpow,rpow_def_of_pos xp,rpow_def_of_pos xp,←exp_add]
    congr 1
    change L*(1/3)=L*(1/2)+(-L/6)
    ring
  have rootLength : sqrt (X:ℝ) ≤ (100/99:ℝ)*(H:ℝ) := by linarith only [length]
  have rootBound := mul_le_mul_of_nonneg_right rootLength (exp_pos (-L/6)).le
  have divided : (bad.card:ℝ)/H ≤ 1/(z-1)+(200/99)*exp (-L/6) := by
    apply (div_le_iff₀ hp).mpr
    have r := cut.trans (cube.trans_le rootBound)
    calc
      _ ≤ (H:ℝ)/(z-1)+2*((n^2+2*n:ℕ):ℝ)^(1/3:ℝ) := counts
      _ ≤ _ := by
        rw [add_mul, div_mul_eq_mul_div, one_mul]
        apply add_le_add_right
        calc
          _ ≤ 2 * ((100/99:ℝ) * H * exp (-L/6)) :=
            mul_le_mul_of_nonneg_left r (by norm_num)
          _ = _ := by ring
  have density := ExplicitPrimeEstimates.tail_density theta lo
  have ve : 1/V ≤ L/4 := by
    have d := inv_anti₀ (by positivity : (0:ℝ) < 4/L) density.le
    simpa only [one_div,inv_div] using d
  change (bad.card:ℝ)/H/V < 0.0000002
  calc
    _ ≤ (1/(z-1)+(200/99)*exp (-L/6))/V := div_le_div_of_nonneg_right divided Vp.le
    _ = (1/V)*(1/(z-1)+(200/99)*exp (-L/6)) := by ring
    _ ≤ (L/4)*(1/(z-1)+(200/99)*exp (-L/6)) :=
      mul_le_mul_of_nonneg_right ve (by positivity)
    _ < _ := scalar_loss lo hi

/-- Actual normalized Richert mass after subtracting the nonsquarefree count. -/
def normalizedMargin (n X : ℕ) (r : Bool) : ℝ :=
  let z := zCut (log (X:ℝ))
  let A := (TailModel.ends n r).1
  let B := (TailModel.ends n r).2
  let S := TailModel.hardSupport A B z
  ((∑ m∈S,TailModel.hardWeight X m) - ((S.filter fun m => ¬Squarefree m).card:ℝ)) /
    ((B-A:ℕ):ℝ) / Volume.sieveVolume z

private theorem reference_certificate_of_main {n X : ℕ} (hn : 2 ≤ n) (hu : n^2+2*n ≤ X)
    (lo : 2490 ≤ log (X:ℝ)) (hi : log (X:ℝ) ≤ 2497)
    (score : TailEarlyRows.cutoffScore (log (X:ℝ)) ≤ 1787)
    (half : ∀ r, (X:ℝ)/2 ≤ ((TailModel.ends n r).1:ℝ))
    (length : ∀ r, (99/100:ℝ)*sqrt (X:ℝ) ≤ (((TailModel.ends n r).2-(TailModel.ends n r).1:ℕ):ℝ))
    (theta : DyadicPrimeMass.Theta4)
    (main : 0.00605 < TailA8Upstream.earlyMain (log (X:ℝ))
      (TailA8Upstream.markedPrimes (log (X:ℝ)))) :
    HoldsAt n ∧ ∀ r, 0.0000008 < normalizedMargin n X r := by
  let L := log (X:ℝ)
  let V := Volume.sieveVolume (zCut L)
  have Vp : 0 < V := Volume.sieveVolume_pos _
  have xpos : 0 < (X:ℝ) := zero_lt_one.trans ((log_pos_iff (Nat.cast_nonneg X)).mp (by linarith only [lo]))
  have one (r : Bool) :
      0.0000008 < normalizedMargin n X r ∧
        (∃ m, (TailModel.ends n r).1 < m ∧ m ≤ (TailModel.ends n r).2 ∧ IsP2 m) := by
    let A := (TailModel.ends n r).1
    let B := (TailModel.ends n r).2
    let H := B-A
    let S := TailModel.hardSupport A B (zCut L)
    obtain ⟨ha,hab,hb,_⟩ := endpoints hn r
    have hs : B ≤ X := by
      have eq : (n+1)^2=n^2+2*n+1 := by ring
      rw [eq] at hb
      exact (by omega : B ≤ n^2+2*n).trans hu
    have upB : (B:ℝ) ≤ X := Nat.cast_le.mpr hs
    have upA : (A:ℝ) ≤ X := Nat.cast_le.mpr (hab.le.trans hs)
    have left : (X:ℝ)/2 ≤ A ∧ (A:ℝ) ≤ 2*X := ⟨half r,by linarith only [upA,xpos]⟩
    have right : (X:ℝ)/2 ≤ B ∧ (B:ℝ) ≤ 2*X :=
      ⟨(half r).trans (Nat.cast_le.mpr hab.le),by linarith only [upB,xpos]⟩
    have err := TailEarlyA6.early_A6At theta left right lo score
    have mass := early_mass_of_A6At hab lo score (length r) main err
    have loss := loss_at_reference hn r hu lo hi (length r) theta
    have margin : 0.0000008 < normalizedMargin n X r := by
      unfold normalizedMargin
      dsimp only
      rw [sub_div, sub_div]
      linarith only [loss,mass]
    have hp : (0:ℝ) < H := Nat.cast_pos.mpr (Nat.sub_pos_of_lt hab)
    have sum : (((S.filter fun m => ¬Squarefree m).card):ℝ) < ∑ m∈S,TailModel.hardWeight X m :=
      (div_lt_div_iff_of_pos_right hp).mp ((div_lt_div_iff_of_pos_right Vp).mp
        (loss.trans ((by norm_num : (0.0000002:ℝ) < 0.000001).trans mass)))
    have within (m : ℕ) (hm : m∈S) := mem_Ioc.mp (mem_filter.mp hm).1
    have min : 1 < n^2 := (by decide : (1:ℕ) < 2^2).trans_le (Nat.pow_le_pow_left hn 2)
    obtain ⟨m,hm,good⟩ := TailModel.witness_of_hardWeight (X:=(X:ℝ)) S
      (fun m h => min.trans (ha.trans_lt (within m h).1))
      (fun m h => Nat.cast_le.mpr ((within m h).2.trans hs)) sum
    exact ⟨margin,m,(within m hm).1,(within m hm).2,good⟩
  obtain ⟨m,ml,mr,mp⟩ := (one false).2
  obtain ⟨k,kl,kr,kp⟩ := (one true).2
  simp only [TailModel.ends,Bool.false_eq_true,ite_true,ite_false] at ml mr kl kr
  have ep : 0 < n*(n+1) := Nat.mul_pos (by omega) (by omega)
  have eq : 0 < (n+1)^2 := pow_pos (Nat.succ_pos _) _
  exact ⟨⟨⟨m,ml,by omega,mp⟩,⟨k,kl,by omega,kp⟩⟩, fun r => (one r).1⟩

private theorem reference_certificate {n X : ℕ} (hn : 2 ≤ n) (hu : n^2+2*n ≤ X)
    (lo : 2490 ≤ log (X:ℝ)) (hi : log (X:ℝ) ≤ 2497)
    (score : TailEarlyRows.cutoffScore (log (X:ℝ)) ≤ 1787)
    (half : ∀ r, (X:ℝ)/2 ≤ ((TailModel.ends n r).1:ℝ))
    (length : ∀ r, (99/100:ℝ)*sqrt (X:ℝ) ≤ (((TailModel.ends n r).2-(TailModel.ends n r).1:ℕ):ℝ))
    (theta : DyadicPrimeMass.Theta4) (root : ExplicitPrimeEstimates.ThetaRoot) :
    HoldsAt n ∧ ∀ r, 0.0000008 < normalizedMargin n X r := by
  have low := (TailEarlyRows.score_bounds lo (hi.trans (by norm_num))).1
  exact reference_certificate_of_main hn hu lo hi score half length theta
    (TailA8Upstream.earlyActualMain_floor (TailA8Upstream.butheA8_of_thetaRoot root) theta lo low score)

/-- A fixed early reference can serve both halves whenever their actual
endpoints and lengths satisfy the stated geometric bounds. -/
theorem holdsAt_from_reference {n X : ℕ} (hn : 2 ≤ n) (hu : n^2+2*n ≤ X)
    (lo : 2490 ≤ log (X:ℝ)) (hi : log (X:ℝ) ≤ 2497)
    (score : TailEarlyRows.cutoffScore (log (X:ℝ)) ≤ 1787)
    (half : ∀ r, (X:ℝ)/2 ≤ ((TailModel.ends n r).1:ℝ))
    (length : ∀ r, (99/100:ℝ)*sqrt (X:ℝ) ≤ (((TailModel.ends n r).2-(TailModel.ends n r).1:ℕ):ℝ))
    (theta : DyadicPrimeMass.Theta4) (root : ExplicitPrimeEstimates.ThetaRoot) : HoldsAt n :=
  (reference_certificate hn hu lo hi score half length theta root).1

private theorem scale_geometry {n K : ℕ} (pK : 1 ≤ K) (lo : 4952*K ≤ n) (hi : n < 4990*K) :
    let X := (4990*K)^2
    n^2+2*n ≤ X ∧ ∀ r,
      (X:ℝ)/2 ≤ ((TailModel.ends n r).1:ℝ) ∧
      (99/100:ℝ)*sqrt (X:ℝ) ≤ (((TailModel.ends n r).2-(TailModel.ends n r).1:ℕ):ℝ) := by
  let X := (4990*K)^2
  have hn : 2 ≤ n := by
    have c := Nat.mul_le_mul_left 4952 pK
    simp only [mul_one] at c
    omega
  have next : n+1 ≤ 4990*K := Nat.succ_le_of_lt hi
  have sq := Nat.pow_le_pow_left next 2
  have eq : (n+1)^2=n^2+2*n+1 := by ring
  rw [eq] at sq
  refine ⟨(Nat.le_add_right _ 1).trans sq,?_⟩
  intro r
  obtain ⟨ha,hab,hb,hwidth⟩ := endpoints hn r
  have kpos : (0:ℝ) ≤ K := Nat.cast_nonneg _
  have kr : (1:ℝ) ≤ K := by exact_mod_cast pK
  have nlo : (4952:ℝ)*K ≤ n := by exact_mod_cast lo
  have Xcast : (X:ℝ)=((4990:ℝ)*K)^2 := by simp [X,Nat.cast_pow,Nat.cast_mul]
  have lower : (X:ℝ)/2 ≤ ((4952:ℝ)*K)^2 := by
    rw [Xcast]
    nlinarith only [sq_nonneg (K:ℝ)]
  have root : sqrt (X:ℝ)=(4990:ℝ)*K := by rw [Xcast,sqrt_sq (by positivity)]
  have al : (n:ℝ)^2 ≤ (TailModel.ends n r).1 := by exact_mod_cast ha
  have wide : (n:ℝ)-1 ≤ (((TailModel.ends n r).2-(TailModel.ends n r).1:ℕ):ℝ) := by
    have temp : ((n-1:ℕ):ℝ) ≤ (((TailModel.ends n r).2-(TailModel.ends n r).1:ℕ):ℝ) := by
      exact_mod_cast hwidth
    rwa [Nat.cast_sub (by omega : 1 ≤ n),Nat.cast_one] at temp
  refine ⟨(lower.trans (pow_le_pow_left₀ (by positivity) nlo 2)).trans al,?_⟩
  change (99/100:ℝ)*sqrt (X:ℝ) ≤ _
  rw [root]
  linarith only [wide,nlo,kr]

private theorem reference_height :
    let X := ((4990*10^537:ℕ)^2)
    2490 ≤ log (X:ℝ) ∧ log (X:ℝ) ≤ 2497 := by
  dsimp only
  simp only [Nat.cast_pow, Nat.cast_mul, Nat.cast_ofNat]
  have changeBase : (4990:ℝ)*10^537=(499:ℝ)*10^538 := by
    have powers : (10:ℝ)^538 = (10:ℝ)*10^537 := pow_succ' _ _
    rw [powers,←mul_assoc]
    norm_num
  rw [changeBase]
  refine ⟨TailEarlyA6.explicit_start,?_⟩
  have upper : (499:ℝ)*10^538 ≤ (10:ℝ)^542 := by
    calc
      _ ≤ (10:ℝ)^4*10^538 := mul_le_mul_of_nonneg_right (by norm_num) (by positivity)
      _ = _ := by rw [←pow_add]
  have h := log_le_log (by positivity) (pow_le_pow_left₀ (by positivity) upper 2)
  calc
    _ ≤ log (((10:ℝ)^542)^2) := h
    _ = 1084 * log 10 := by rw [log_pow,log_pow]; norm_num; ring
    _ ≤ 2497 := by rw [log_ten_eq]; linarith only [log_five_lt_d9,log_two_lt_d9]

theorem below_reference_certificate_of_main {n : ℕ} (theta : DyadicPrimeMass.Theta4)
    (main : ∀ {L : ℝ}, 2490≤L → 1782≤TailEarlyRows.cutoffScore L → TailEarlyRows.cutoffScore L≤1787 →
      0.00605<TailA8Upstream.earlyMain L (TailA8Upstream.markedPrimes L))
    (lo : 4952*10^537 ≤ n) (hi : n < 4990*10^537) :
    HoldsAt n ∧ ∀ r, 0.0000008 < normalizedMargin n ((4990*10^537)^2) r := by
  let K : ℕ := 10^537
  let X : ℕ := (4990*K)^2
  have pK : 1 ≤ K := Nat.one_le_pow 537 10 (by decide)
  obtain ⟨cap,geo⟩ := scale_geometry pK lo hi
  have hn : 2 ≤ n := by
    have c := Nat.mul_le_mul_left 4952 pK
    simp only [mul_one] at c
    omega
  obtain ⟨low,high⟩ := reference_height
  have score : TailEarlyRows.cutoffScore (log (X:ℝ)) ≤ 1787 := by
    unfold TailEarlyRows.cutoffScore
    apply Nat.ceil_le.mpr
    apply (div_le_iff₀ (log_pos (by norm_num : (1:ℝ) < 2))).mpr
    norm_num only [Nat.cast_ofNat]
    linarith only [high,log_two_gt_d9]
  have scoreLow := (TailEarlyRows.score_bounds low (high.trans (by norm_num))).1
  exact reference_certificate_of_main hn cap low high score (fun r => (geo r).1)
    (fun r => (geo r).2) theta (main low scoreLow score)

private theorem below_reference_certificate {n : ℕ} (theta : DyadicPrimeMass.Theta4) (root : ExplicitPrimeEstimates.ThetaRoot)
    (lo : 4952*10^537 ≤ n) (hi : n < 4990*10^537) :
    HoldsAt n ∧ ∀ r, 0.0000008 < normalizedMargin n ((4990*10^537)^2) r :=
  below_reference_certificate_of_main theta
    (fun hL lower upper => TailA8Upstream.earlyActualMain_floor
      (TailA8Upstream.butheA8_of_thetaRoot root) theta hL lower upper) lo hi

/-- Both hard-window witnesses up to the reference height. -/
theorem holdsAt_below_reference {n : ℕ} (theta : DyadicPrimeMass.Theta4) (root : ExplicitPrimeEstimates.ThetaRoot)
    (lo : 4952 * 10^537 ≤ n) (hi : n < 4990 * 10^537) : HoldsAt n :=
  (below_reference_certificate theta root lo hi).1

/-- The actual normalized margin in each half is bounded away from zero. -/
theorem band_margin {n : ℕ} (theta : DyadicPrimeMass.Theta4) (root : ExplicitPrimeEstimates.ThetaRoot)
    (lo : 4952 * 10^537 ≤ n) (hi : n < 4990 * 10^537) (r : Bool) :
    0.0000008 < normalizedMargin n ((4990 * 10^537)^2) r :=
  (below_reference_certificate theta root lo hi).2 r

/-- Both hard-window witnesses in the band strictly below the target height. -/
theorem band_holdsAt {n : ℕ} (theta : DyadicPrimeMass.Theta4) (root : ExplicitPrimeEstimates.ThetaRoot)
    (lo : 4952 * 10^537 ≤ n) (hi : n < 4954 * 10^537) : HoldsAt n :=
  holdsAt_below_reference theta root lo (hi.trans_le (Nat.mul_le_mul_right _ (by decide)))

/-- The reference band joins the six early A10 rows. -/
theorem connected_band {n : ℕ} (theta : DyadicPrimeMass.Theta4) (root : ExplicitPrimeEstimates.ThetaRoot)
    (lo : 4952 * 10^537 ≤ n) (hi : n < 10^542) : HoldsAt n := by
  by_cases h : n < 4990 * 10^537
  · exact holdsAt_below_reference theta root lo h
  · apply TailEarlyA6.explicit_band theta root _ hi
    have eq : (499 * 10^538:ℕ) = 4990 * 10^537 := by
      rw [show (10:ℕ)^538 = 10 * 10^537 from pow_succ' _ _, ←mul_assoc,
        show (499:ℕ)*10 = 4990 by decide]
    exact eq.trans_le (Nat.le_of_not_gt h)

private theorem log4954 : log (4954:ℝ) = log 5+3*log 10+log (2477/2500) := by
  rw [show (4954:ℝ)=5*10^3*(2477/2500) by norm_num,
    log_mul (by norm_num) (by norm_num), log_mul (by norm_num) (by norm_num),log_pow]
  norm_num

private theorem binary_ceiling :
    log (((4954:ℝ)*10^537)^2) < (35923/10:ℝ)*log 2 := by
  have slack : log (2477/2500:ℝ) ≤ -(23/2500:ℝ) := by
    have h := log_le_sub_one_of_pos (show (0:ℝ) < 2477/2500 by norm_num)
    linarith only [h]
  rw [log_pow,log_mul (by norm_num) (by positivity),log_pow,log4954,log_ten_eq]
  norm_num only [Nat.cast_ofNat]
  linarith only [slack,log_two_gt_d9,log_five_lt_d9]

/-- The actual upper endpoints lie strictly below binary log-height 3592.3. -/
theorem band_log2 {n : ℕ} (hn : 2 ≤ n) (hi : n < 4954*10^537) (r : Bool) :
    Real.logb 2 ((TailModel.ends n r).2:ℝ) < (35923/10:ℝ) := by
  obtain ⟨ha,hab,hb,_⟩ := endpoints hn r
  have xp : (0:ℝ) < ((TailModel.ends n r).2:ℝ) :=
    Nat.cast_pos.mpr (lt_of_le_of_lt (Nat.zero_le _) hab)
  have nup : ((n+1:ℕ):ℝ) ≤ (4954:ℝ)*10^537 := by exact_mod_cast Nat.succ_le_of_lt hi
  have xup : ((TailModel.ends n r).2:ℝ) ≤ (((n+1:ℕ):ℝ)^2) := by exact_mod_cast hb.le
  have logup := log_le_log xp (xup.trans (pow_le_pow_left₀ (by positivity) nup 2))
  exact (div_lt_iff₀ (log_pos (by norm_num))).mpr (logup.trans_lt binary_ceiling)

end

end OppermannP2.TailEarlyReference
