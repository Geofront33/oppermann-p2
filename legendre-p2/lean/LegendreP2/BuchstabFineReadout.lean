module

public import LegendreP2.BuchstabFineStages

@[expose] public section

namespace LegendreP2.BuchstabTwoCut.Fine
open FiniteSieve FiniteTriangle Cutpoints Finset

def stageFee (tabs : ℕ→Table) (J Y base : ℕ) (w : ℕ→ℕ) : List ℕ → ℕ → ℕ
  | [], k => Elementary.up (cap (tabs base) (k+1)*w k) Y
  | r::rs, k => Elementary.up (cap (tabs base) (k+1)*(w k-rebate J Y r k)) Y +
      stageFee tabs J Y r (rebate J Y r) rs k

private theorem rough_zero {n z p : ℕ} (prime : p.Prime) (lt : p<z) : roughMultiples n z p=0 := by
  apply Finset.sum_eq_zero
  intro m hm
  apply if_neg
  intro dvd
  have hI := Finset.mem_Ioo.mp (Finset.mem_filter.mp hm).1
  have h := (Finset.mem_filter.mp hm).2 p (prime.mem_primeFactors dvd (by omega))
  exact lt.not_ge (Nat.cast_le.mp h)

private theorem mark_level {Q n low z top Y : ℕ} (w : ℕ→ℕ)
    (small : low≤z) (stop : ∀ k,Y≤k→w k=0) (ypos : 0<Y) (ylim : Y≤top) {t : Table}
    (sound : Sound Q n top (cut z).primesBelow t) :
    (Q:ℝ)/H n*(factorMarks n (cut z) w)/(Y:ℝ) ≤
      ∑ p∈(Nat.primesBelow ⌈edge Y⌉₊).filter (cut low≤·),
        (Elementary.up (cap t (smallScore p+1)*w (smallScore p)) Y:ℝ)/p := by
  rw [factorMarks_eq (low:=cut low) (cut_mono small) _ stop,Finset.mul_sum,Finset.sum_div]
  apply Finset.sum_le_sum
  intro p hp
  obtain ⟨el,pr⟩ := Nat.mem_primesBelow.mp (Finset.mem_filter.mp hp).1
  have sk := (score_lt_edge pr).mpr (Nat.lt_ceil.mp el)
  by_cases ok : cut z≤p
  · exact one_mark sound pr ok ypos (by omega) _
  · rw [rough_zero pr (lt_of_not_ge ok)]
    simp only [mul_zero,zero_div]
    positivity

theorem marks_all_levels {Q n low z top J Y : ℕ} (tabs : ℕ→Table) (w : ℕ→ℕ) (rs : List ℕ)
    (small : low≤z) (asc : (z::rs).Pairwise (·≤·)) (stop : ∀ k,Y≤k→w k=0)
    (bounds : ∀ r∈rs,J≤2*Y+r)
    (ypos : 0<Y) (ylim : Y≤top)
    (sound : ∀ r∈z::rs,Sound Q n top (cut r).primesBelow (tabs r)) :
    (Q:ℝ)/H n*severalMarks n J Y z w rs/Y ≤
      ∑ p∈(Nat.primesBelow ⌈edge Y⌉₊).filter (cut low≤·),
        (stageFee tabs J Y z w rs (smallScore p):ℝ)/p := by
  induction rs generalizing z w with
  | nil => exact mark_level _ small stop ypos ylim (sound z List.mem_cons_self)
  | cons r rs ih =>
    obtain ⟨first,tail⟩ := List.pairwise_cons.mp asc
    have a := mark_level (fun k=>w k-rebate J Y r k) small (fun k hk=>by simp [stop k hk])
      ypos ylim (sound z List.mem_cons_self)
    have b := ih (z:=r) (rebate J Y r) (small.trans (first r List.mem_cons_self)) tail (by
      intro k hk
      have h := ordinary_add (bounds r List.mem_cons_self) k
      omega) (fun q hq=>bounds q (List.mem_cons_of_mem _ hq))
        (fun q hq=>sound q (List.mem_cons_of_mem _ hq))
    have add := add_le_add a b
    simpa only [severalMarks,mul_add,add_div,stageFee,Nat.cast_add,Finset.sum_add_distrib] using add

def schedule : List ℕ := (List.range 22).map fun i=>2432+64*(i+1)

theorem ordered : (2432::schedule).Pairwise (·≤·) := by decide +kernel

private theorem on_schedule {s : ℕ} (h : s∈schedule) : 2432≤s ∧ s≤3840 := by
  obtain ⟨i,hi,rfl⟩ := List.mem_map.mp h
  have t := List.mem_range.mp hi
  omega

noncomputable def multiSpanNet (tabs : ℕ→Table) (low e : ℕ) (bs : List ReciprocalBin) : ℤ :=
  let Y := e-48
  let J := 2*(e+8)
  let lam := 3*Y-J
  let f := stageFee tabs J Y 2432 (fun k=>Y-k) schedule
  let baseValue := -ceilZ ((tabs 2432).neg 0*lam) Y
  baseValue - smallFee f bs - highFee (Y-2816) f -
    Elementary.up (lam*spanSquareCost Grid.Q (2^19) low e) Y

noncomputable def multiNet (tabs : ℕ→Table) (e : ℕ) (bs : List ReciprocalBin) := multiSpanNet tabs e e bs

theorem inSquare_of_spanNet {C : ℝ} (hd : Dusart56 C) {low e n : ℕ} (tabs : ℕ→Table)
    (he : 10968≤low) (order : low≤e) (width : e≤low+600) (hl : 2^low≤(n+1)^128) (hu : (n+1)^128≤2^(e+8))
    (sound : ∀ r∈2432::schedule,Sound Grid.Q n (e-48) (cut r).primesBelow (tabs r))
    (pos : 0<multiSpanNet tabs low e (SimdReciprocal.bins 19)) : InSquare n := by
  let Y := e-48
  let J := 2*(e+8)
  let lam := 3*Y-J
  let f := stageFee tabs J Y 2432 (fun k=>Y-k) schedule
  let bs := SimdReciprocal.bins 19
  have ymax : 2816≤Y := by dsimp [Y]; omega
  have yt : Y≤e-48 := le_rfl
  have yp : 0<Y := by omega
  have sizes (r : ℕ) (hr : r∈schedule) : J≤2*Y+r ∧ r≤Y := by
    obtain ⟨a,b⟩ := on_schedule hr
    dsimp only [J,Y]; omega
  have marks := marks_all_levels (J:=J) (low:=2432) tabs (fun k=>Y-k) schedule
    (le_refl _) ordered (fun _ hk => Nat.sub_eq_zero_of_le hk) (fun r hr=>(sizes r hr).1) yp yt sound
  have bkt := score_buckets hd 19 (by decide) (Y-2816) f
  rw [show 2816+(Y-2816)=Y by omega] at bkt
  have cz : cut 2432 = 2^19 := cut_bit 19
  rw [cz] at marks
  have total := marks.trans bkt
  have square := spanSquareCost_sound (Q:=Grid.Q) (z:=2^19) (by omega : 4096≤low) (by decide) hl hu
  have loss := up_real (lam*spanSquareCost Grid.Q (2^19) low e) Y yp
  push_cast only [Nat.cast_mul] at loss
  have ceil := ceilZ_bound ((tabs 2432).neg 0*lam) yp
  push_cast only [Int.cast_mul,Int.cast_natCast] at ceil
  have base := base_readout (sound 2432 List.mem_cons_self)
  rw [cz] at base
  change (0:ℤ)< -ceilZ ((tabs 2432).neg 0*lam) Y - smallFee f bs-highFee (Y-2816) f-
    Elementary.up (lam*spanSquareCost Grid.Q (2^19) low e) Y at pos
  have cash : (0:ℝ)< -(ceilZ ((tabs 2432).neg 0*lam) Y:ℝ) - smallFee f bs - highFee (Y-2816) f -
    Elementary.up (lam*spanSquareCost Grid.Q (2^19) low e) Y := by exact_mod_cast pos
  have hn : 1≤n := by
    by_contra! h
    have e0 : n=0 := by omega
    rw [e0,Nat.zero_add,one_pow] at hl
    have := Nat.pow_le_pow_right (by decide : 0<2) (show 1≤low by omega)
    omega
  have high : ((n+1)^2)^128≤2^J := calc
    _ = ((n+1)^128)^2 := by rw [←pow_mul,←pow_mul]
    _ ≤ (2^(e+8))^2 := Nat.pow_le_pow_left hu _
    _ = _ := by rw [←pow_mul]; dsimp [J]; rw [Nat.mul_comm]
  apply inSquare_of_stages (J:=J) (Y:=Y) schedule ordered sizes hn (by rw [cz];decide) yp high
  rw [cz]
  dsimp only
  let l : ℝ := (lam:ℝ)/Y
  have lpos : 0≤l := div_nonneg (Nat.cast_nonneg _) (Nat.cast_nonneg _)
  let scale := (Grid.Q:ℝ)/H n
  have sp : 0≤scale := div_nonneg (Nat.cast_nonneg _) (by unfold H; linarith only [(Nat.cast_nonneg n:0≤(n:ℝ))])
  apply lt_of_mul_lt_mul_left (a:=scale) _ sp
  have left := mul_le_mul_of_nonneg_left square lpos
  have sqcap : l*(spanSquareCost Grid.Q (2^19) low e:ℝ) ≤ Elementary.up (lam*spanSquareCost Grid.Q (2^19) low e) Y := by
    unfold l; convert loss using 1 <;> ring
  have enough : (Elementary.up (lam*spanSquareCost Grid.Q (2^19) low e) Y:ℝ) +
      (scale*severalMarks n J Y 2432 (fun k=>Y-k) schedule/Y) <
      l*(scale*∑ m∈Richert.rough n (2^19:ℕ),g n m) := calc
    _ ≤ (Elementary.up (lam*spanSquareCost Grid.Q (2^19) low e) Y:ℝ) +
      ((smallFee f bs:ℝ)+highFee (Y-2816) f) := add_le_add (le_refl _) total
    _ < -(ceilZ ((tabs 2432).neg 0*lam) Y:ℝ) := by linarith only [cash]
    _ ≤ -((tabs 2432).neg 0 * (lam:ℝ)/Y) := neg_le_neg ceil
    _ = l * -((tabs 2432).neg 0:ℝ) := by unfold l; ring
    _ ≤ _ := mul_le_mul_of_nonneg_left base lpos
  have final := lt_of_le_of_lt (left.trans sqcap) ((lt_sub_iff_add_lt).mpr enough)
  convert final using 1 <;> dsimp only [l,scale,lam] <;> ring

theorem inSquare_of_multiNet {C : ℝ} (hd : Dusart56 C) {e n : ℕ} (tabs : ℕ→Table)
    (he : 10968≤e) (hl : 2^e≤(n+1)^128) (hu : (n+1)^128≤2^(e+8))
    (sound : ∀ r∈2432::schedule,Sound Grid.Q n (e-48) (cut r).primesBelow (tabs r))
    (pos : 0<multiNet tabs e (SimdReciprocal.bins 19)) : InSquare n :=
  inSquare_of_spanNet hd tabs he le_rfl (by omega) hl hu sound pos

end LegendreP2.BuchstabTwoCut.Fine
