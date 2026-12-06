import OppermannP2.Analytic.HeadTail.PrefixCrossedMomentsAudit
import LegendreP2.FullScoreGeometry

/-! The small-area diagonal has one clipped geometric sum per long axis. -/
namespace OppermannP2.HeadTailDiagonal

open Finset Real
open LegendreP2.FullScore (sum_growing)
open PrefixCrossedMomentsAudit (dyad G)
open private dyad_pos dyad_order dyad_add pow_dyad dyad_inv G_pos from OppermannP2.Analytic.HeadTail.PrefixCrossedMomentsAudit

noncomputable section

private theorem geometric_from_top (S : Finset ℕ) {t c v : ℝ} (tp : 0 < t)
    (point : ∀ j∈S, t*(j:ℝ)+c ≤ v) :
    (∑ j∈S,dyad (t*(j:ℝ)+c)) ≤ G t*dyad v := by
  have growing : 1 < dyad t := by
    unfold dyad
    simpa using (rpow_lt_rpow_of_exponent_lt (by norm_num : (1:ℝ) < 2) tp)
  have ratio : dyad t ≤ G t*(dyad t-1) := by
    apply le_of_eq
    have gap : 1-(dyad t)⁻¹≠0 := (sub_pos.mpr ((inv_lt_one₀ (dyad_pos _)).mpr growing)).ne'
    unfold G
    rw [←dyad_inv]
    field_simp [gap,(dyad_pos t).ne']
  have read (j : ℕ) : dyad (t*(j:ℝ)+c) = dyad c*dyad t^j := by
    rw [dyad_add,pow_dyad,mul_comm]
  simp only [read]
  exact sum_growing S growing (dyad_pos c).le (dyad_pos v).le ratio (fun j hj => by
    rw [←read]
    exact dyad_order (point j hj))

/-- The upper part of the clipped geometric sum costs one term per
integer in the plateau. The lower part costs one geometric factor. -/
theorem sum_clipped (S : Finset ℕ) {t stop slack : ℝ} (tp : 0 < t)
    (slack0 : 0 ≤ slack) (cap : ∀ j∈S, (j:ℝ) ≤ stop+slack) :
    (∑ j∈S, min 1 (dyad (t*((j:ℝ)-stop)))) ≤ slack+1+G t := by
  classical
  let L : Finset ℕ := S.filter (fun j : ℕ => (j:ℝ) < stop)
  let H : Finset ℕ := S.filter (fun j : ℕ => ¬ (j:ℝ) < stop)
  have low : (∑ j∈L, min 1 (dyad (t*((j:ℝ)-stop)))) ≤ G t := by
    calc
      _ ≤ ∑ j∈L,dyad (t*(j:ℝ)+(-t*stop)) := by
        apply sum_le_sum
        intro j _
        rw [show t*(j:ℝ)+(-t*stop)=t*((j:ℝ)-stop) by ring]
        exact min_le_right _ _
      _ ≤ G t*dyad 0 := geometric_from_top L tp (fun j hj => by
        have h := (mem_filter.mp hj).2
        nlinarith only [mul_nonneg tp.le (sub_nonneg.mpr h.le)])
      _ = _ := by simp [dyad]
  have highCard : (H.card:ℝ) ≤ slack+1 := by
    rcases H.eq_empty_or_nonempty with hempty|hn
    · simp only [hempty,card_empty,Nat.cast_zero]
      linarith only [slack0]
    obtain ⟨j,hj⟩ := hn
    let first := ⌈stop⌉₊
    let last := ⌊stop+slack⌋₊+1
    have inside : H⊆Ico first last := by
      intro k hk
      obtain ⟨firstMem,top⟩ := mem_filter.mp hk
      exact mem_Ico.mpr ⟨Nat.ceil_le.mpr (le_of_not_gt top),Nat.lt_succ_of_le (Nat.le_floor (cap k firstMem))⟩
    have fL : first ≤ last := (mem_Ico.mp (inside hj)).1.trans (mem_Ico.mp (inside hj)).2.le
    have count : H.card ≤ last-first := by simpa only [Nat.card_Ico] using card_le_card inside
    have raw : (H.card:ℝ) ≤ ((last-first:ℕ):ℝ) := by exact_mod_cast count
    have low := Nat.le_ceil stop
    have hn0 : 0 ≤ stop+slack := (Nat.cast_nonneg j).trans (cap j (mem_filter.mp hj).1)
    have hi := Nat.floor_le hn0
    rw [Nat.cast_sub fL] at raw
    dsimp only [first,last] at raw
    push_cast at raw
    linarith only [raw,low,hi]
  have high : (∑ j∈H, min 1 (dyad (t*((j:ℝ)-stop)))) ≤ slack+1 :=
    (sum_le_sum (fun _ _ => min_le_left _ _)).trans (by simpa using highCard)
  rw [←sum_filter_add_sum_filter_not S (fun j => (j:ℝ) < stop)]
  linarith only [low,high]

def clip (t c r : ℝ) (k : ℕ×ℕ) : ℝ :=
  min 1 ((c*dyad ((k.1:ℝ)+k.2)/r)^t)

def plateau (c lam h area : ℝ) : ℝ :=
  max 0 (area-h/2+log (c/lam)/log 2)

/-- For real area and long-axis exponents, the small-area improvement
keeps one short-axis plateau and one geometric sum below it. -/
theorem sum_clipped_rectangle (T : Finset (ℕ×ℕ)) {t c lam h r area long : ℝ}
    (tp : 0 < t) (cp : 0 < c) (lp : 0 < lam) (radius : lam*dyad (h/2) ≤ r)
    (area_cap : ∀ k∈T, (k.1:ℝ)+k.2 ≤ area) (long_cap : ∀ k∈T, (k.1:ℝ) ≤ long) :
    (∑ k∈T,dyad ((k.1:ℝ)/2)*clip t c r k) ≤
      G (1/2)*dyad (long/2)*(plateau c lam h area+1+G t) := by
  let I := T.image Prod.fst
  let fibre (i : ℕ) := T.filter (fun k => k.1=i)
  let shorts (i : ℕ) := (fibre i).image Prod.snd
  let z := log (c/lam)/log 2
  let stop (i : ℕ) := h/2-z-(i:ℝ)
  let W := plateau c lam h area
  have rp : 0 < r := (mul_pos lp (dyad_pos _)).trans_le radius
  have logp : 0 < log (2:ℝ) := log_pos (by norm_num)
  have zExp : dyad z = c/lam := by
    unfold dyad z
    rw [rpow_def_of_pos (by norm_num : (0:ℝ) < 2),
      show log (2:ℝ)*(log (c/lam)/log 2)=log (c/lam) by field_simp [logp.ne'],
      exp_log (div_pos cp lp)]
  have term (i j : ℕ) : clip t c r (i,j) ≤ min 1 (dyad (t*((j:ℝ)-stop i))) := by
    have q : c*dyad ((i:ℝ)+j)/r ≤ dyad ((j:ℝ)-stop i) := by
      calc
        _ ≤ c*dyad ((i:ℝ)+j)/(lam*dyad (h/2)) :=
          div_le_div_of_nonneg_left (mul_nonneg cp.le (dyad_pos _).le) (mul_pos lp (dyad_pos _)) radius
        _ = _ := by
          have ex : (j:ℝ)-stop i = z+((i:ℝ)+j)+(-(h/2)) := by unfold stop; ring
          rw [ex,dyad_add (z+((i:ℝ)+j)),dyad_add z,zExp,←dyad_inv]
          field_simp [lp.ne',(dyad_pos (h/2)).ne']
    apply min_le_min_left
    refine (rpow_le_rpow (div_nonneg (mul_nonneg cp.le (dyad_pos _).le) rp.le) q tp.le).trans_eq ?_
    unfold dyad
    rw [←rpow_mul (by norm_num : (0:ℝ) ≤ 2),mul_comm ((j:ℝ)-stop i)]
  have short_cap (i : ℕ) (j : ℕ) (hj : j∈shorts i) : (j:ℝ) ≤ stop i+W := by
    obtain ⟨⟨a,b⟩,hab,rfl⟩ := mem_image.mp hj
    obtain ⟨hm,eq⟩ := mem_filter.mp hab
    change a=i at eq
    subst a
    have d := area_cap (i,b) hm
    have w : area-h/2+z ≤ W := le_max_right _ _
    dsimp only [stop]
    linarith only [d,w]
  have local_sum (i : ℕ) : (∑ j∈shorts i,clip t c r (i,j)) ≤ W+1+G t :=
    (sum_le_sum (fun j _ => term i j)).trans
      (sum_clipped (shorts i) tp (le_max_left _ _) (short_cap i))
  have per (i : ℕ) : (∑ k∈fibre i,dyad ((k.1:ℝ)/2)*clip t c r k) ≤
      dyad ((i:ℝ)/2)*(W+1+G t) := by
    have eq : (∑ k∈fibre i,dyad ((k.1:ℝ)/2)*clip t c r k) =
        dyad ((i:ℝ)/2)*(∑ j∈shorts i,clip t c r (i,j)) := by
      rw [mul_sum]
      dsimp only [shorts]
      rw [sum_image]
      · apply sum_congr rfl
        rintro ⟨a,b⟩ hk
        have e : a=i := (mem_filter.mp hk).2
        subst a
        rfl
      · intro a ha b hb eq
        exact Prod.ext ((mem_filter.mp ha).2.trans (mem_filter.mp hb).2.symm) eq
    rw [eq]
    exact mul_le_mul_of_nonneg_left (local_sum i) (dyad_pos _).le
  have i_cap (i : ℕ) (hi : i∈I) : (i:ℝ) ≤ long := by
    obtain ⟨k,hk,eq⟩ := mem_image.mp hi
    rw [←eq]
    exact long_cap k hk
  have geom : (∑ i∈I,dyad ((i:ℝ)/2)) ≤ G (1/2)*dyad (long/2) := by
    have expr (i : ℕ) : (1/2:ℝ)*(i:ℝ)+0=(i:ℝ)/2 := by ring
    simpa only [expr] using
      (geometric_from_top (t:=1/2) (c:=0) (v:=long/2) I (by norm_num) (fun i hi => by
        linarith only [i_cap i hi]))
  have w0 : 0 ≤ W := le_max_left _ _
  have g0 : 0 ≤ G (t:ℝ) := (G_pos tp).le
  rw [←sum_fiberwise_of_maps_to (t:=I) (fun k hk => mem_image_of_mem Prod.fst hk)
    (fun k : ℕ×ℕ => dyad ((k.1:ℝ)/2)*clip t c r k)]
  exact (sum_le_sum (fun i _ => per i)).trans (by
    rw [←sum_mul]
    exact mul_le_mul_of_nonneg_right geom (by linarith only [w0,g0]))


/-- Mixed diagonal price with the square-root gcd factor retained. -/
def clippedDiagonal (c eta r : ℝ) (k : ℕ×ℕ) : ℝ :=
  6.27*eta*sqrt (8+((k.2:ℝ)+1)*log 2) * sqrt (dyad (k.1:ℝ)/r)
    * clip (3/2) c r k

theorem sum_diagonal (T : Finset (ℕ×ℕ)) {c lam h r area long short eta : ℝ}
    (cp : 0 < c) (lp : 0 < lam) (eta0 : 0 ≤ eta) (radius : lam*dyad (h/2) ≤ r)
    (area_cap : ∀ k∈T, (k.1:ℝ)+k.2 ≤ area) (long_cap : ∀ k∈T, (k.1:ℝ) ≤ long)
    (short_cap : ∀ k∈T, (k.2:ℝ) ≤ short) :
    (∑ k∈T,clippedDiagonal c eta r k) ≤
      (6.27*eta*sqrt (8+(short+1)*log 2)/sqrt r)
        *(G (1/2)*dyad (long/2)*(plateau c lam h area+1+G (3/2))) := by
  have rp : 0 < r := (mul_pos lp (dyad_pos _)).trans_le radius
  let C := 6.27*eta*sqrt (8+(short+1)*log 2)/sqrt r
  have c0 : 0 ≤ C := by unfold C; positivity
  calc
    _ ≤ ∑ k∈T, C*(dyad ((k.1:ℝ)/2)*clip (3/2) c r k) := by
      apply sum_le_sum
      intro k hk
      have log0 : 0 ≤ log (2:ℝ) := log_nonneg (by norm_num)
      have weight : sqrt (8+((k.2:ℝ)+1)*log 2) ≤ sqrt (8+(short+1)*log 2) :=
        sqrt_le_sqrt (add_le_add le_rfl
          (mul_le_mul_of_nonneg_right (add_le_add (short_cap k hk) le_rfl) log0))
      have nonnegClip : 0 ≤ clip (3/2) c r k := by
        unfold clip
        exact le_min (by norm_num) (rpow_nonneg (div_nonneg (mul_nonneg cp.le (dyad_pos _).le) rp.le) _)
      have root : sqrt (dyad (k.1:ℝ)) = dyad ((k.1:ℝ)/2) := by
        rw [sqrt_eq_rpow]
        unfold dyad
        rw [←rpow_mul (by norm_num : (0:ℝ) ≤ 2)]
        congr 1
        ring
      unfold clippedDiagonal C
      rw [sqrt_div (dyad_pos _).le,root]
      calc
        _ ≤ 6.27*eta*sqrt (8+(short+1)*log 2)*(dyad ((k.1:ℝ)/2)/sqrt r)*clip (3/2) c r k :=
          mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right
            (mul_le_mul_of_nonneg_left weight (by positivity))
            (div_nonneg (dyad_pos _).le (sqrt_nonneg _))) nonnegClip
        _ = _ := by ring
    _ = C*(∑ k∈T,dyad ((k.1:ℝ)/2)*clip (3/2) c r k) := by rw [mul_sum]
    _ ≤ _ := mul_le_mul_of_nonneg_left
      (sum_clipped_rectangle T (by norm_num) cp lp radius area_cap long_cap) c0

end

end OppermannP2.HeadTailDiagonal

#print axioms OppermannP2.HeadTailDiagonal.sum_diagonal
