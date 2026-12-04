module

public import LegendreP2.ExceptionalScale
public import LegendreP2.ExceptionalPowers

@[expose] public section

namespace LegendreP2.ExceptionalMean
open Real Set
noncomputable section

set_option exponentiation.threshold 2048

/-- The prime-power error and the loss in the varying interval length are
together below one hundred-millionth of h throughout the appendix. -/
theorem power_and_length {U n : ℝ} (hn : 2^218≤n) (hu : n≤U) (ha : U/4≤n) :
    delta U*height U n + 16*log (n+2)^2/log 2 < 0.00000001*height U n := by
  have np : 0<n := (by positivity : (0:ℝ)<2^218).trans_le hn
  have up := np.trans_le hu
  have h0 : 0.36*n≤height U n := by
    unfold height delta
    rw [div_mul_eq_mul_div,le_div_iff₀ up]
    nlinarith only [mul_le_mul_of_nonneg_right ha np.le]
  have hp : 0<height U n := (mul_pos (by norm_num) np).trans_le h0
  have b := shoulder_power_budget hn h0 (show delta U≤1.44/n from div_le_div_of_nonneg_left (by norm_num) np hu)
  have mul := mul_lt_mul_of_pos_right b hp
  have same : 16*log (n+2)^2/(height U n*log 2)*height U n=16*log (n+2)^2/log 2 := by field_simp
  rwa [add_mul,same] at mul

private theorem scale_mem {U : ℝ} {n : ℕ} (hu : 2^220≤U) (hn : n∈closedScaleSet U) :
    ¬InSquare n ∧ 2^218≤(n:ℝ) ∧ U/4≤(n:ℝ) ∧ (n:ℝ)≤U := by
  classical
  have h := Finset.mem_filter.mp hn
  have b := Finset.mem_Ico.mp h.1
  change ⌈(1/4:ℝ)*U⌉₊≤n ∧ n<⌊U⌋₊+1 at b
  have low := Nat.le_of_ceil_le b.1
  refine ⟨h.2,?_,by linarith only [low],?_⟩
  · linarith only [low,hu,show (2:ℝ)^220=4*2^218 by norm_num]
  · exact (Nat.cast_le.mpr (show n≤⌊U⌋₊ by omega)).trans (Nat.floor_le (by linarith [show (0:ℝ)≤2^220 by positivity]))

/-- The interior estimate is unconditional for each actual exceptional n. -/
theorem core_at_scale {U : ℝ} {n : ℕ} (hU : 2^220≤U) (hn : n∈closedScaleSet U)
    {t : ℝ} (ht : t∈Ioo ((n:ℝ)^2) (((n:ℝ)+1)^2/(1+delta U))) :
    0.99999999*height U n ≤ defect (delta U) t := by
  obtain ⟨bad,nh,ha,nu⟩ := scale_mem hU hn
  have n₃ : 3≤n := by exact_mod_cast (show (3:ℝ)≤n from le_trans (by norm_num : (3:ℝ)≤2^218) nh)
  have dp : 0<delta U := by have : 0<U := lt_of_lt_of_le (by positivity : (0:ℝ)<2^220) hU; unfold delta; positivity
  have tp : 0≤t := (sq_nonneg _).trans ht.1.le
  have xy : t≤(1+delta U)*t := by linarith only [mul_nonneg dp.le tp]
  have yy := (lt_div_iff₀ (show 0<1+delta U by linarith)).mp ht.2
  have powers := psi_exception_central n₃ bad ht.1.le xy (by linarith only [yy])
  have combined := power_and_length nh nu ha
  have he : 0≤height U n := by unfold height; positivity
  have longer := mul_le_mul_of_nonneg_left ht.1.le dp.le
  change height U n ≤ delta U*t at longer
  unfold defect
  linarith only [combined,powers,longer,mul_nonneg dp.le he]

def exterior (U : ℝ) (n : ℕ) := ∀ s∈Icc 0 (width U n),
    (∑ p ∈ outsidePrimes n ((n:ℝ)^2-s) ((1+delta U)*((n:ℝ)^2-s)), log p)
      ≤ 4.068*s+0.002314*height U n ∧
    (∑ p ∈ outsidePrimes n ((((n:ℝ)+1)^2+s)/(1+delta U)) (((n:ℝ)+1)^2+s), log p)
      ≤ 4.068*s+0.002314*height U n

theorem local_of_exterior {U : ℝ} {n : ℕ} (hU : 2^220≤U) (hn : n∈closedScaleSet U)
    (outside : exterior U n) : Local U n := by
  obtain ⟨bad,nh,ha,nu⟩ := scale_mem hU hn
  have np : (4:ℝ)≤n := (by norm_num : (4:ℝ)≤2^218).trans nh
  have n₃ : 3≤n := by exact_mod_cast (show (3:ℝ)≤n by linarith)
  have d : 0<delta U := by have : 0<U := lt_of_lt_of_le (by positivity : (0:ℝ)<2^220) hU; unfold delta; positivity
  have pp : 0<1+delta U := by linarith
  have hcap : height U n≤1.44*n := by
    dsimp [height,delta]; rw [div_mul_eq_mul_div,div_le_iff₀ (by linarith : 0<U)]
    nlinarith only [mul_le_mul_of_nonneg_left nu (Nat.cast_nonneg n)]
  have cap : width U n ≤ height U n/4 := by
    have hh : 0≤height U n := by unfold height; positivity
    dsimp [width,amplitude]; norm_num; linarith only [hh]
  have comb := power_and_length nh nu ha
  have c := placement np nu
  have hId : delta U*(n:ℝ)^2=height U n := rfl
  refine ⟨fun t ht => core_at_scale hU hn ht,?_,?_⟩
  · intro s hs
    let t := (n:ℝ)^2-s
    have low : ((n:ℝ)-1)^2≤t := by dsimp [t]; nlinarith only [cap,hcap,hs.2,np]
    have tp : 0≤t := (sq_nonneg _).trans low
    have endc := (le_div_iff₀ pp).mp c.2.2.1
    have top : (1+delta U)*t≤((n:ℝ)+2)^2 := by
      have letop := mul_le_mul_of_nonneg_left (show t≤(n:ℝ)^2 by dsimp [t]; linarith only [hs.1]) pp.le
      nlinarith only [letop,endc,np]
    have powers := psi_exception_interval n₃ bad low (show t≤(1+delta U)*t by linarith only [mul_nonneg d.le tp]) top
    have prime := (outside s hs).1
    have hh : 0≤height U n := by unfold height; positivity
    have len : s≤height U n := by linarith only [hs.2,cap,hh]
    have loss := mul_le_mul_of_nonneg_left len d.le
    change amplitude U n-4.068*s≤delta U*t-(Chebyshev.psi ((1+delta U)*t)-Chebyshev.psi t)
    unfold amplitude; dsimp only [t] at *
    nlinarith only [powers,prime,comb,loss,hId]
  · intro s hs
    let t := (((n:ℝ)+1)^2+s)/(1+delta U)
    have pt : (n:ℝ)^2≤t := c.2.2.1.trans (div_le_div_of_nonneg_right (by linarith only [hs.1]) pp.le)
    have tp := (sq_nonneg _).trans pt
    have id : (1+delta U)*t=((n:ℝ)+1)^2+s := by dsimp [t]; field_simp
    have low : ((n:ℝ)-1)^2≤t := by nlinarith only [pt,np]
    have hi : (1+delta U)*t≤((n:ℝ)+2)^2 := by rw [id]; nlinarith only [cap,hs.2,np,hcap]
    have powers := psi_exception_interval n₃ bad low (show t≤(1+delta U)*t by linarith only [mul_nonneg d.le tp]) hi
    rw [id] at powers
    have prime := (outside s hs).2
    have longer := mul_le_mul_of_nonneg_left pt d.le
    change amplitude U n-4.068*s≤delta U*t-(Chebyshev.psi ((1+delta U)*t)-Chebyshev.psi t)
    rw [id]; unfold amplitude
    change (∑ p∈outsidePrimes n t (((n:ℝ)+1)^2+s), log p) ≤ _ at prime
    have hh : 0≤height U n := by unfold height; positivity
    linarith only [powers,prime,comb,longer,hId,mul_nonneg d.le hh]

/-- Actual exterior prime weights plus the cited mean-square estimate suffice
for the appendix, including all higher powers and both endpoint shoulders. -/
theorem count_from_exterior_and_mean
    (out : ∀ U∈Icc (2^220:ℝ) (2^539), ∀ n∈closedScaleSet U, exterior U n)
    (ch : ∀ U∈Icc (2^220:ℝ) (2^539),
      (∫ t in 1..(U+1)^2, energy (delta U) t) ≤
        2.2258*delta U*((U+1)^2)^2*log (2.0001/delta U)^2) :
    (exceptions (2^220) (2^537)).card≤126313457 :=
  count_from_local_and_mean (fun U hU n hn => local_of_exterior hU.1 hn (out U hU n hn)) ch

/-- Montgomery–Vaughan (1.12), on the genuine real interval (M,M+m]. -/
def BrunTitchmarsh : Prop := ∀ M m : ℝ, 0<M → 1<m →
    ((intervalPrimes M (M+m)).card:ℝ) ≤ 2*m/log m

private theorem weight_of_bruntitchmarsh {n : ℕ} {M m : ℝ} (ht : BrunTitchmarsh)
    (hM : 0<M) (hm : 1<m) (S : Finset ℕ) (sub : S ⊆ intervalPrimes M (M+m))
    (ceiling : ∀ p∈S, (p:ℝ)≤((n:ℝ)+2)^2) :
    (∑ p∈S, log p) ≤ 4*log ((n:ℝ)+2)*m/log m := by
  have np : 0<(n:ℝ)+2 := by positivity
  have logpos : 0≤log ((n:ℝ)+2) := log_nonneg (by linarith only [(Nat.cast_nonneg n : (0:ℝ)≤n)])
  have value (p : ℕ) (hp : p∈S) : log p ≤ 2*log ((n:ℝ)+2) := by
    obtain ⟨pr,_,_⟩ := (mem_intervalPrimes hM.le (by linarith) p).mp (sub hp)
    simpa only [log_pow,Nat.cast_ofNat] using log_le_log (Nat.cast_pos.mpr pr.pos) (ceiling p hp)
  have sum := Finset.sum_le_sum value
  rw [Finset.sum_const,nsmul_eq_mul] at sum
  have card : (S.card:ℝ)≤2*m/log m := (Nat.cast_le.mpr (Finset.card_le_card sub)).trans (ht M m hM hm)
  calc
    _ ≤ _ := sum
    _ ≤ _ := mul_le_mul_of_nonneg_right card (by positivity)
    _ = _ := by ring

theorem exterior_of_bruntitchmarsh (bt : BrunTitchmarsh)
    (tangent : ∀ n h s : ℝ, 2^218≤n → 0.36*n≤h → 0≤s →
      4*log (n+2)*max 8 s/log (max 8 s)≤4.068*s+0.002314*h)
    {U : ℝ} {n : ℕ} (hU : 2^220≤U) (hn : n∈closedScaleSet U) : exterior U n := by
  obtain ⟨_,nh,ha,nu⟩ := scale_mem hU hn
  have np : (4:ℝ)≤n := (by norm_num : (4:ℝ)≤2^218).trans nh
  have up : 0<U := by linarith
  have dp : 0<delta U := by unfold delta; positivity
  have pp : 0<1+delta U := by linarith
  have hb : 0.36*n≤height U n := by
    dsimp [height,delta]; rw [div_mul_eq_mul_div,le_div_iff₀ up]
    nlinarith only [mul_le_mul_of_nonneg_right ha (Nat.cast_nonneg n)]
  have hg : height U n≤1.44*n := by
    dsimp [height,delta]; rw [div_mul_eq_mul_div,div_le_iff₀ up]
    nlinarith only [mul_le_mul_of_nonneg_right nu (Nat.cast_nonneg n)]
  have cap : width U n ≤ height U n/4 := by
    have : 0≤height U n := by unfold height; positivity
    dsimp [width,amplitude]; norm_num; linarith only [this]
  have ord := (le_div_iff₀ pp).mp (placement np nu).2.2.1
  intro s hs
  let m : ℝ := max 8 s
  have m8 : 8≤m := le_max_left .. 
  have sm : s≤m := le_max_right ..
  have sub {p : ℕ} (ph : p.Prime) (h : (n+1)^2≤p) : ((n:ℝ)+1)^2<(p:ℝ) := by
    exact_mod_cast (lt_of_le_of_ne h (fun eq => Nat.Prime.not_prime_pow (by decide : 2≤2) (eq ▸ ph)))
  have mleft : 0<(n:ℝ)^2-m := by
    dsimp only [m]
    apply sub_pos.mpr (max_lt _ _)
    · nlinarith only [np,mul_nonneg (show 0≤(n:ℝ)-4 by linarith) (Nat.cast_nonneg n)]
    · nlinarith only [hs.2,cap,hg,np,mul_nonneg (show 0≤(n:ℝ)-4 by linarith) (Nat.cast_nonneg n)]
  have xl : 0≤(n:ℝ)^2-s := by linarith only [sm,mleft]
  have yl : (1+delta U)*((n:ℝ)^2-s)≤((n:ℝ)+1)^2 := by
    nlinarith only [ord,mul_nonneg pp.le hs.1]
  have yr : ((n:ℝ)+1)^2+s≤((n:ℝ)+2)^2 := by nlinarith only [hs.2,cap,hg,np]
  have xr : (n:ℝ)^2≤(((n:ℝ)+1)^2+s)/(1+delta U) := (le_div_iff₀ pp).mpr (by linarith only [ord,hs.1])
  have lin := tangent _ _ _ nh hb hs.1
  constructor
  · apply le_trans _ lin
    apply weight_of_bruntitchmarsh (n:=n) (M:=(n:ℝ)^2-m) (m:=m) bt mleft (by linarith)
    · intro p hp
      obtain ⟨prime,l,r⟩ := (mem_intervalPrimes xl (mul_nonneg pp.le xl) p).mp (Finset.mem_filter.mp hp).1
      have strong : (p:ℝ)≤(n:ℝ)^2 := by
        rcases (Finset.mem_filter.mp hp).2 with lo|hi
        · exact_mod_cast lo
        · exact False.elim ((sub prime hi).not_ge (r.trans yl))
      exact (mem_intervalPrimes mleft.le (by linarith) _).mpr ⟨prime,by linarith only [l,sm],by linarith only [strong]⟩
    · intro p hp
      have pl := ((mem_intervalPrimes xl (mul_nonneg pp.le xl) p).mp (Finset.mem_filter.mp hp).1).2.2
      nlinarith only [pl,yl,np]
  · apply le_trans _ lin
    have qpos : 0<((n:ℝ)+1)^2 := by positivity
    have qend := le_trans (sq_nonneg _) xr
    apply weight_of_bruntitchmarsh (n:=n) (M:=((n:ℝ)+1)^2) (m:=m) bt qpos (by linarith)
    · intro p hp
      obtain ⟨prime,l,r⟩ := (mem_intervalPrimes qend (by linarith only [qpos,hs.1]) p).mp (Finset.mem_filter.mp hp).1
      have strong : ((n:ℝ)+1)^2<(p:ℝ) := by
        rcases (Finset.mem_filter.mp hp).2 with lo|hi
        · have : (p:ℝ)≤(n:ℝ)^2 := by exact_mod_cast lo
          exact False.elim (l.not_ge (this.trans xr))
        · exact sub prime hi
      exact (mem_intervalPrimes qpos.le (by linarith) _).mpr ⟨prime,strong,by linarith only [r,sm]⟩
    · intro p hp
      exact (((mem_intervalPrimes qend (by linarith only [qpos,hs.1]) p).mp (Finset.mem_filter.mp hp).1).2.2).trans yr

end
end LegendreP2.ExceptionalMean
