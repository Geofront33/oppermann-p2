import OppermannP2.Analytic.TailNestedWindow

/-! Actual open-half witnesses on the unbounded nested-sieve branch. -/

namespace OppermannP2.TailNestedFinal

open Finset Real LegendreP2 NestedConclusion NestedAssembly TailEarlyActual
open TailNestedWindow TailNestedError
open scoped Classical

noncomputable section

private theorem endpoints {n : ℕ} (hn : 2 ≤ n) (r : Bool) :
    let A := (TailModel.ends n r).1
    let B := (TailModel.ends n r).2
    n^2 ≤ A ∧ A < B ∧ B < (n+1)^2 ∧ n-1 ≤ B-A := by
  have lp : n*(n+1)=n^2+n := by ring
  have rp : (n+1)^2=n^2+2*n+1 := by ring
  cases r <;> simp only [TailModel.ends,lp,rp,Bool.false_eq_true,ite_false,ite_true] <;> omega

private theorem square_scalar {L : ℝ} (lo : 8900 ≤ L) :
    L/4*(1/(zCut L-1)+(200/99)*exp (-L/6)) < 0.000001 := by
  have lp : 0 < L := by linarith only [lo]
  let R := exp (L/9)
  have two : 2 ≤ R := (by linarith only [lo] : 2 ≤ L/9+1).trans (add_one_le_exp _)
  have zbound : R ≤ zCut L := exp_le_exp.mpr (by linarith only [lo])
  have zp : 0 < zCut L-1 := by linarith only [two,zbound]
  have a : 1/(zCut L-1) ≤ 2*exp (-L/9) := by
    rw [show -L/9= -(L/9) by ring,exp_neg,← div_eq_mul_inv]
    apply (div_le_div_iff₀ zp (exp_pos _)).mpr
    change 1*R ≤ 2*(zCut L-1)
    linarith only [two,zbound]
  have b : exp (-L/6) ≤ exp (-L/9) := exp_le_exp.mpr (by linarith only [lo])
  have growth := pow_div_factorial_le_exp (L/9) (by positivity) 5
  norm_num [Nat.factorial_succ] at growth
  have inv : exp (-L/9) ≤ ((L/9)^5/120)⁻¹ := by
    rw [show -L/9= -(L/9) by ring,exp_neg]
    exact inv_anti₀ (by positivity) growth
  have decay : L*exp (-L/9) ≤ (120*9^5:ℝ)/L^4 := calc
    _ ≤ L*((L/9)^5/120)⁻¹ := mul_le_mul_of_nonneg_left inv lp.le
    _ = _ := by field_simp [lp.ne']
  have power := pow_le_pow_left₀ (by norm_num : (0:ℝ) ≤ 8900) lo 4
  have uniform : (120*9^5:ℝ)/L^4 ≤ (120*9^5)/(8900:ℝ)^4 :=
    div_le_div_of_nonneg_left (by norm_num) (by norm_num) power
  calc
    _ ≤ L/4*(2*exp (-L/9)+(200/99)*exp (-L/9)) :=
      mul_le_mul_of_nonneg_left (add_le_add a (mul_le_mul_of_nonneg_left b (by norm_num))) (by positivity)
    _ = ((2+200/99)/4)*(L*exp (-L/9)) := by ring
    _ ≤ ((2+200/99)/4)*((120*9^5)/(8900:ℝ)^4) :=
      mul_le_mul_of_nonneg_left (decay.trans uniform) (by norm_num)
    _ < _ := by norm_num

private theorem loss_at_reference {n X : ℕ} (hn : 2 ≤ n) (r : Bool)
    (hu : n^2+2*n ≤ X) (lo : 8900 ≤ log (X:ℝ))
    (length : (99/100:ℝ)*sqrt (X:ℝ) ≤ (((TailModel.ends n r).2-(TailModel.ends n r).1:ℕ):ℝ))
    (theta : DyadicPrimeMass.Theta4) :
    let L := log (X:ℝ)
    let z := zCut L
    let A := (TailModel.ends n r).1
    let B := (TailModel.ends n r).2
    let V := Volume.sieveVolume z
    (((TailModel.hardSupport A B z).filter fun m => ¬Squarefree m).card:ℝ)/((B-A:ℕ):ℝ)/V < 0.000001 := by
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
  have density := ExplicitPrimeEstimates.tail_density theta ((by norm_num : (2490:ℝ) ≤ 8900).trans lo)
  have ve : 1/V ≤ L/4 := by
    have d := inv_anti₀ (by positivity : (0:ℝ) < 4/L) density.le
    simpa only [one_div,inv_div] using d
  change (bad.card:ℝ)/H/V < 0.000001
  calc
    _ ≤ (1/(z-1)+(200/99)*exp (-L/6))/V := div_le_div_of_nonneg_right divided Vp.le
    _ = (1/V)*(1/(z-1)+(200/99)*exp (-L/6)) := by ring
    _ ≤ (L/4)*(1/(z-1)+(200/99)*exp (-L/6)) :=
      mul_le_mul_of_nonneg_right ve (by positivity)
    _ < _ := square_scalar lo

private theorem cutoff_eq (n : ℕ) : z n = zCut (L n) := by
  unfold z
  norm_num only [NestedModel.u, Rat.cast_div, Rat.cast_ofNat]

theorem sieveVolume_eq (n : ℕ) : BlockSieve.V (sieving n) = Volume.sieveVolume (z n) := by
  rfl

/-- A lower bound on the common reference model gives actual positive
hard-sieve mass on any sufficiently long window at that reference. -/
theorem mass_at {n A B : ℕ} (hn : 2 ≤ n) (hl : 8900 ≤ L n)
    (theta : DyadicPrimeMass.Theta4) (hab : A < B)
    (left : X n/2 ≤ (A:ℝ) ∧ (A:ℝ) ≤ 2*X n)
    (right : X n/2 ≤ (B:ℝ) ∧ (B:ℝ) ≤ 2*X n)
    (length : (99/100:ℝ)*sqrt (X n) ≤ ((B-A:ℕ):ℝ))
    (mainLower : 0.000118*volume n ≤ combine n (main n)) :
    (0.000001:ℝ)*volumeAt n A B <
      ∑ m ∈ TailModel.hardSupport A B (z n), TailModel.hardWeight (X n) m := by
  let H : ℝ := ((B-A:ℕ):ℝ)
  let V := BlockSieve.V (sieving n)
  have hp : 0 < H := Nat.cast_pos.mpr (Nat.sub_pos_of_lt hab)
  have vp : 0 < V := BlockSieve.V_pos (fun p h => (Nat.mem_primesBelow.mp h).2)
  have hvol : 0 < volumeAt n A B := mul_pos hp vp
  have den : 4/L n < V := by
    rw [show V = Volume.sieveVolume (z n) from sieveVolume_eq n,cutoff_eq]
    exact ExplicitPrimeEstimates.tail_density theta ((by norm_num : (2490:ℝ) ≤ 8900).trans hl)
  have rootLength : sqrt (X n) ≤ (100/99:ℝ)*H := by linarith only [length]
  have scale : sqrt (X n)*(4/L n) ≤ (100/99:ℝ)*volumeAt n A B := by
    calc
      _ ≤ sqrt (X n)*V := mul_le_mul_of_nonneg_left den.le (sqrt_nonneg _)
      _ ≤ ((100/99:ℝ)*H)*V := mul_le_mul_of_nonneg_right rootLength vp.le
      _ = _ := by unfold volumeAt H V; ring
  have error := (error_per_root hn hl left right).trans_le (mul_le_mul_of_nonneg_left scale (by norm_num))
  have errLo := (abs_lt.mp error).1
  have weighted := main_lower_at (A:=A) (B:=B) hn mainLower
  have physical := raw_lower_at (n:=n) (A:=A) (B:=B) hl
  rw [split_at n hab.le] at physical
  simp_rw [weight_eq hl] at physical
  exact (show (0.000001:ℝ)*volumeAt n A B <
    combine n (mainAt n A B) + combine n (errorAt n A B) from by
      linarith only [weighted,errLo,hvol]).trans_le physical

/-- The two actual Oppermann halves when the common reference reaches log height 8900. -/
theorem unbounded_of_main {n : ℕ} (hn : 199 ≤ n) (hl : 8900 ≤ L n)
    (theta : DyadicPrimeMass.Theta4)
    (mainLower : 0.000118*volume n ≤ combine n (main n)) : HoldsAt n := by
  have two : 2 ≤ n := by omega
  let reference := n^2+2*n
  have xp : (0:ℝ) < X n := by unfold X; positivity
  have witnesses (r : Bool) :
      ∃ m, (TailModel.ends n r).1 < m ∧ m ≤ (TailModel.ends n r).2 ∧ IsP2 m := by
    let A := (TailModel.ends n r).1
    let B := (TailModel.ends n r).2
    let H := B-A
    let S := TailModel.hardSupport A B (z n)
    let V := Volume.sieveVolume (z n)
    obtain ⟨ha,hab,hb,hw⟩ := endpoints two r
    have Bup : B ≤ reference := by
      have next : (n+1)^2 = n^2+2*n+1 := by ring
      rw [next] at hb
      exact (Nat.lt_succ_iff.mp hb)
    have ar : (n:ℝ)^2 ≤ (A:ℝ) := by exact_mod_cast ha
    have nr : (199:ℝ) ≤ n := by exact_mod_cast hn
    have Xcast : X n = (n:ℝ)^2+2*n := by unfold X; push_cast; ring
    have leftLo : X n/2 ≤ (A:ℝ) := by
      rw [Xcast]
      nlinarith only [ar,mul_nonneg (Nat.cast_nonneg n) (by linarith only [nr] : 0 ≤ (n:ℝ)-2)]
    have nA : (A:ℝ) ≤ X n := Nat.cast_le.mpr (hab.le.trans Bup)
    have nB : (B:ℝ) ≤ X n := Nat.cast_le.mpr Bup
    have left : X n/2 ≤ (A:ℝ) ∧ (A:ℝ) ≤ 2*X n := ⟨leftLo,by linarith only [nA,xp]⟩
    have right : X n/2 ≤ (B:ℝ) ∧ (B:ℝ) ≤ 2*X n :=
      ⟨leftLo.trans (Nat.cast_le.mpr hab.le), by linarith only [nB,xp]⟩
    have root : sqrt (X n) ≤ (n:ℝ)+1 := by
      apply (sqrt_le_iff).mpr
      rw [Xcast]
      constructor <;> nlinarith only [nr]
    have width : (n:ℝ)-1 ≤ (H:ℝ) := by
      have h : ((n-1:ℕ):ℝ) ≤ (H:ℝ) := Nat.cast_le.mpr hw
      rwa [Nat.cast_sub (by omega : 1 ≤ n),Nat.cast_one] at h
    have length : (99/100:ℝ)*sqrt (X n) ≤ (H:ℝ) := by
      linarith only [root,width,nr]
    have loss := loss_at_reference two r (X:=reference) le_rfl hl length theta
    have unnorm := mass_at two hl theta hab left right length mainLower
    have hp : (0:ℝ) < H := Nat.cast_pos.mpr (Nat.sub_pos_of_lt hab)
    have vp : 0 < V := Volume.sieveVolume_pos _
    change (((TailModel.hardSupport A B (zCut (L n))).filter fun m => ¬Squarefree m).card:ℝ)/
      ((H:ℕ):ℝ)/Volume.sieveVolume (zCut (L n)) < 0.000001 at loss
    rw [←cutoff_eq] at loss
    have bad : ((S.filter fun m => ¬Squarefree m).card:ℝ) < (0.000001:ℝ)*volumeAt n A B := by
      unfold volumeAt
      rw [sieveVolume_eq]
      have loss1 := (div_lt_iff₀ vp).mp loss
      have loss2 := (div_lt_iff₀ hp).mp loss1
      exact loss2.trans_le (le_of_eq (by dsimp only [V,H];ring))
    have within (m : ℕ) (hm : m∈S) := mem_Ioc.mp (mem_filter.mp hm).1
    have hmin : 1 < n^2 := (by decide : (1:ℕ) < 2^2).trans_le (Nat.pow_le_pow_left two 2)
    obtain ⟨m,hm,good⟩ := TailModel.witness_of_hardWeight (X:=X n) S
      (fun m h => hmin.trans (ha.trans_lt (within m h).1))
      (fun m h => Nat.cast_le.mpr ((within m h).2.trans Bup)) (bad.trans unnorm)
    exact ⟨m,(within m hm).1,(within m hm).2,good⟩
  obtain ⟨m,ml,mr,mp⟩ := witnesses false
  obtain ⟨k,kl,kr,kp⟩ := witnesses true
  simp only [TailModel.ends,Bool.false_eq_true,ite_true,ite_false] at ml mr kl kr
  have ep : 0 < n*(n+1) := Nat.mul_pos (by omega) (by omega)
  have eq : 0 < (n+1)^2 := pow_pos (Nat.succ_pos _) _
  exact ⟨⟨m,ml,by omega,mp⟩,⟨k,kl,by omega,kp⟩⟩

/-- The checked unbounded branch using the explicit Dusart reciprocal estimate. -/
theorem unbounded_of_dusart {C : ℝ} (hd : Cutpoints.Dusart56 C) {n : ℕ}
    (hn : 199 ≤ n) (hl : 8900 ≤ L n) (theta : DyadicPrimeMass.Theta4) : HoldsAt n := by
  have two : 2 ≤ n := by omega
  have vp : 0 ≤ volume n := mul_nonneg (by positivity)
    (BlockSieve.V_pos (fun p h => (Nat.mem_primesBelow.mp h).2)).le
  exact unbounded_of_main hn hl theta
    ((mul_le_mul_of_nonneg_right (by norm_num : (0.000118:ℝ) ≤ 0.002196) vp).trans
      (square_main_from_dusart hd two hl))

end
end OppermannP2.TailNestedFinal
