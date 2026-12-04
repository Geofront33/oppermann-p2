module

public import LegendreP2.FloorFourier
public import LegendreP2.FullScoreEnvelope

@[expose] public section

namespace LegendreP2.FullScore
open Bilinear Real
noncomputable section

/-- Rectangle-dependent scale with no ordinary presieve modulus. -/
def boxScale (X D P T : ℝ) := max (sqrt (D*T)) (max ((X*D^4*P)^(1/7:ℝ)) (sqrt (D^3*P/X)))

theorem scale_geometry {X D P T : ℝ} (hx : 0<X) (dp : 0<D) (pp : 0<P) (tp : 0<T) :
    let B:=boxScale X D P T
    0<B ∧ D*T≤B^2 ∧ X*D^4*P≤B^7 ∧ D^3*P≤X*B^2 := by
  let B:=boxScale X D P T
  have d : sqrt (D*T)≤B:=le_max_left .. 
  have hi : (X*D^4*P)^(1/7:ℝ)≤B:=(le_max_left ..).trans (le_max_right ..)
  have lo : sqrt (D^3*P/X)≤B:=(le_max_right ..).trans (le_max_right ..)
  have positive : 0<X*D^4*P:=by positivity
  have hp : ((X*D^4*P)^(1/7:ℝ))^7=X*D^4*P:=by
    rw [←Real.rpow_mul_natCast positive.le];norm_num
  have sq:=pow_le_pow_left₀ (sqrt_nonneg _) lo 2
  rw [Real.sq_sqrt (by positivity)] at sq
  refine ⟨(sqrt_pos.mpr (mul_pos dp tp)).trans_le d,?_,?_,?_⟩
  · simpa only [sq_sqrt (mul_pos dp tp).le] using pow_le_pow_left₀ (sqrt_nonneg _) d 2
  · rw [←hp];exact pow_le_pow_left₀ (rpow_pos_of_pos positive _).le hi 7
  · simpa only [mul_comm X] using (div_le_iff₀ hx).mp sq

private theorem lag {M L : ℕ} {B : ℝ} (hM : 0 < M) (hL : 0 < L)
    (hB : 0 < B) (hlarge : B < (M:ℝ)*L) (hbalance : ((M:ℝ)*L)*M ≤ B^2) :
    ∃ R : ℕ, 0 < R ∧ R ≤ L ∧ ((M:ℝ)*L)^2 ≤ 2*B^2*R ∧
      (R:ℝ)*B^2 ≤ ((M:ℝ)*L)^2 := by
  let D : ℝ := M*L
  let T := (D/B)^2
  have hm : 0 < (M:ℝ) := by exact_mod_cast hM
  have hl : 0 < (L:ℝ) := by exact_mod_cast hL
  have h1 : 1 ≤ D/B := (le_div_iff₀ hB).mpr (by simpa only [one_mul, D] using hlarge.le)
  have hT : 1 ≤ T := one_le_pow₀ h1
  have hT' : T*B^2 = D^2 := by dsimp [T]; rw [div_pow]; field_simp
  have hfloor := Nat.floor_le (show 0 ≤ T by linarith)
  have hpos := Nat.floor_pos.mpr hT
  have hr : (1:ℝ) ≤ ⌊T⌋₊ := by exact_mod_cast hpos
  refine ⟨⌊T⌋₊, hpos, Nat.floor_le_of_le ?_, ?_, ?_⟩
  · apply le_of_mul_le_mul_right (a := B^2) _ (by positivity)
    rw [hT']
    dsimp [D]
    nlinarith only [mul_le_mul_of_nonneg_right hbalance hl.le]
  · change D^2 ≤ _
    rw [← hT']
    have hf := Nat.lt_floor_add_one T
    have hbound : T ≤ 2*(⌊T⌋₊:ℝ) := by linarith
    linarith only [mul_le_mul_of_nonneg_right hbound (sq_nonneg B)]
  · change _ ≤ D^2
    rw [← hT']
    exact mul_le_mul_of_nonneg_right hfloor (sq_nonneg B)

/-- Every nonzero frequency through D/B has the actual bilinear estimate
26B. The floor lag is admissible for either dyadic rectangle once the larger
variable is placed first. -/
theorem frequency {M N h : ℕ} {X x : ℝ} (pn : 0<N) (nm : N≤M) (xp : 0<X)
    (xl : X/2≤x) (xu : x≤2*X) (hh : 0<h)
    (freq : (h:ℝ)*boxScale X ((M:ℝ)*N) N M≤(M:ℝ)*N)
    (a b : ℕ→ℂ) (ac : ∀m∈Finset.Ico M (2*M),‖a m‖≤1)
    (bc : ∀n∈Finset.Ico N (2*N),‖b n‖≤1) :
    ‖∑m∈Finset.Ico M (2*M),a m*∑n∈Finset.Ico N (2*N),shortRow (h*x) b m n‖≤
      26*boxScale X ((M:ℝ)*N) N M := by
  let D:ℝ:=M*N
  let B:=boxScale X D N M
  have mp:=pn.trans_le nm
  have mn : 0<(M:ℝ):=by exact_mod_cast mp
  have nn : 0<(N:ℝ):=by exact_mod_cast pn
  obtain ⟨bp,bal,hi,lo⟩:=scale_geometry xp (mul_pos mn nn) nn mn
  have r1 : 1≤D/B:=(one_le_div bp).mpr (show B≤D from
    le_trans (by simpa using mul_le_mul_of_nonneg_right (by exact_mod_cast (show 1≤h by omega) : (1:ℝ)≤h) bp.le) freq)
  by_cases small : D≤B
  · have sb (m t : ℕ) : ‖shortRow (h*x) b m t‖≤‖b t‖ := by simp [shortRow,phase_norm]
    have sc (m : ℕ) (hm : m∈Finset.Ico M (2*M)) :
        ‖a m*∑n∈Finset.Ico N (2*N),shortRow (h*x) b m n‖≤(N:ℝ) := by
      rw [norm_mul]
      have q:=(norm_sum_le ..).trans (Finset.sum_le_sum (fun n hn=>(sb m n).trans (bc n hn)))
      simp at q
      exact (mul_le_mul (ac _ hm) q (norm_nonneg _) (by norm_num)).trans_eq (by simp [show 2*N-N=N by omega])
    have q:=(norm_sum_le ..).trans (Finset.sum_le_sum sc)
    simp only [Finset.sum_const,Nat.card_Ico,nsmul_eq_mul] at q
    rw [show 2*M-M=M by omega] at q
    exact q.trans (show D≤26*B by linarith)
  · obtain ⟨R,rp,rn,rl,ru⟩:=lag mp pn bp (lt_of_not_ge small) bal
    simpa only [div_one] using
      rectangle_amplitude mp rp rn hh (e:=1) le_rfl bp xp xl xu freq rl ru hi (by simpa using lo) a b ac bc

/-- Using both active scale constraints gives a shorter Fourier range than
the estimate from the short side alone. -/
theorem cutoff_power {X D P T : ℝ} (hx : 1≤X) (dp : 0<D) (pp : 0<P) (tp : 0<T)
    (prod : D=T*P) (cap : D≤X^(11/20:ℝ)) :
    D/boxScale X D P T≤X^(13/180:ℝ) := by
  let B:=boxScale X D P T
  obtain ⟨bp,bal,high,_⟩:=scale_geometry (by linarith : 0<X) dp pp tp
  have sq : D^2≤B^2*P:=by
    have h:=mul_le_mul_of_nonneg_right bal pp.le
    calc _=D*T*P := by rw [prod];ring
         _≤_:=h
  have ninth : X*D^6≤B^9 := by
    apply le_of_mul_le_mul_right (a:=P) _ pp
    calc
      _=(X*D^4*P)*D^2 := by ring
      _≤(B^7)*(B^2*P) := mul_le_mul high sq (by positivity) (by positivity)
      _=_:=by ring
  have x0 : 0<X:=by linarith
  have xpow : (X^(13/180:ℝ))^9*X=X^(33/20:ℝ) := by
    rw [←Real.rpow_mul_natCast x0.le];nth_rw 2 [←Real.rpow_one X];rw [←Real.rpow_add x0];congr 1;norm_num
  apply le_of_pow_le_pow_left₀ (n:=9) (by decide) (rpow_pos_of_pos x0 _).le
  rw [div_pow,div_le_iff₀ (pow_pos bp 9)]
  apply le_of_mul_le_mul_left (a:=X) _ x0
  calc
    _=(X*D^6)*D^3 := by ring
    _≤B^9*(X^(11/20:ℝ))^3 := mul_le_mul ninth (pow_le_pow_left₀ dp.le cap 3) (by positivity) (by positivity)
    _=X*((X^(13/180:ℝ))^9*B^9) := by
      rw [←Real.rpow_mul_natCast x0.le,show (11/20:ℝ)*(3:ℕ)=33/20 by norm_num,←xpow];ring

end
end LegendreP2.FullScore
