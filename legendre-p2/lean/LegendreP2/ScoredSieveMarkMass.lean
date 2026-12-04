module

public import LegendreP2.ScoredSieveDesign
public import LegendreP2.MertensProduct

@[expose] public section

namespace LegendreP2.ScoredSieve.Design
open Rosser.Groups NestedConclusion Real Finset
noncomputable section
set_option maxHeartbeats 600000

theorem rounded (m n : ℕ) (hn : 0<n) :
    ((m/n:ℕ):ℝ)≤(m:ℝ)/n ∧ (m:ℝ)/n≤(Elementary.up m n:ℝ) := by
  have p : 0<(n:ℝ) := by exact_mod_cast hn
  constructor
  · apply (le_div_iff₀ p).mpr
    exact_mod_cast Nat.div_mul_le_self m n
  · apply (div_le_iff₀ p).mpr
    have hu : m≤Elementary.up m n*n := by
      rw [mul_comm]
      exact (ceilDiv_le_iff_le_mul hn).mp (le_refl (m ⌈/⌉ n))
    exact_mod_cast hu

theorem frac_mul_up (a b : ℕ) : frac a*frac b≤frac (Elementary.up (a*b) Q) := by
  apply (le_div_iff₀ Q_pos).mpr
  have t := (rounded (a*b) Q (by decide)).2
  push_cast at t
  calc
    _ = (a:ℝ)*b/Q := by unfold frac;field_simp [Q_pos.ne']
    _ ≤ _ := t

theorem marked_spec {n p : ℕ} (hp : p∈marked n) : p.Prime ∧ z n≤p ∧ (p:ℝ)<y n := by
  simp only [marked,Finset.mem_filter,Nat.mem_primesBelow,Nat.lt_ceil] at hp
  exact ⟨hp.1.2,hp.2,hp.1.1⟩

theorem marked_time {n p : ℕ} (hn : 0<L n) (hp : p∈marked n) :
    (NestedModel.u:ℝ)≤time n p ∧ time n p<(NestedModel.v:ℝ) := by
  obtain ⟨pr,lo,hi⟩:=marked_spec hp
  have pos : (0:ℝ)<p := by exact_mod_cast pr.pos
  exact ⟨(le_div_iff₀ hn).mpr ((Real.le_log_iff_exp_le pos).2 lo),
    (div_lt_iff₀ hn).mpr ((Real.log_lt_iff_lt_exp pos).2 hi)⟩

theorem charge_eq {n : ℕ} (hn : 0<L n) (p : ℕ) :
    charge n p=(p:ℝ)⁻¹*(1-(NestedModel.b:ℝ)*time n p) := by
  unfold charge time y
  rw [Real.log_exp]
  norm_num [NestedModel.b,NestedModel.v]
  field_simp [hn.ne'] <;> ring

theorem charge_nonneg {n p : ℕ} (hn : 0<L n) (hp : p∈marked n) : 0≤charge n p := by
  have ht:=(marked_time hn hp).2
  rw [charge_eq hn]
  apply mul_nonneg (by positivity)
  norm_num [NestedModel.v,NestedModel.b] at ht ⊢
  linarith

theorem mass_bin {C : ℝ} (hd : Cutpoints.Dusart56 C) {n k : ℕ} (hn : 2500≤L n) (hk : k<1024)
    (P : Finset ℕ) (member : ∀p∈P,p∈marked n)
    (loc : ∀p∈P,scale (left k)≤time n p ∧ time n p≤scale (right k)) :
    (∑p∈P,charge n p)≤frac (massNum k) := by
  have hL : 0<L n := by linarith
  obtain ⟨ul,lr,_,lf,wl⟩:=cells hk
  have lo : (NestedModel.u:ℝ)≤scale (left k) := u_scale ▸ scale_mono ul
  have il : 0<scale (left k) := lt_of_lt_of_le (by norm_num [NestedModel.u]) lo
  have ip : 0<left k := lt_of_lt_of_le (by decide : 0<U) ul
  have dn : 0<den := by decide
  have lg : (logFloor k:ℝ)≤scale (left k)*L n := calc
    (logFloor k:ℝ)≤(left k:ℝ)*2500/den := by
      simpa only [logFloor,Nat.cast_mul,Nat.cast_ofNat] using (rounded (left k*2500) den dn).1
    _ = scale (left k)*2500 := by unfold scale;ring
    _ ≤ _ := mul_le_mul_of_nonneg_left hn il.le
  have guard : 100≤scale (left k)*L n := calc
    (100:ℝ)≤(NestedModel.u:ℝ)*2500 := by norm_num [NestedModel.u]
    _ ≤ _ := mul_le_mul lo hn (by norm_num) il.le
  have invBound:=MertensProduct.prime_bin hd P hL il (scale_mono lr.le) guard (by
    intro p hp
    have pr:=(marked_spec (member p hp)).1
    have pos : (0:ℝ)<p := by exact_mod_cast pr.pos
    have bounds:=loc p hp
    exact ⟨pr,(Real.le_log_iff_exp_le pos).1 ((le_div_iff₀ hL).1 bounds.1),
      (Real.log_le_iff_le_exp pos).1 ((div_le_iff₀ hL).1 bounds.2)⟩)
  have dpos : (0:ℝ)<left k := by exact_mod_cast ip
  have dlog : (0:ℝ)<logFloor k := by exact_mod_cast lf
  have r := (rounded (Q*(right k-left k)) (left k) ip).2
  have s := (rounded (5*Q) ((logFloor k)^3) (by positivity)).2
  simp only [Nat.cast_mul,Nat.cast_sub lr.le,Nat.cast_ofNat,Nat.cast_pow] at r s
  have reciprocal : (∑p∈P,(p:ℝ)⁻¹)≤frac (massUpper k) := by
    apply invBound.trans
    have small := div_le_div_of_nonneg_left (by norm_num : (0:ℝ)≤5) (pow_pos dlog 3)
      (pow_le_pow_left₀ dlog.le lg 3)
    calc
      _ ≤ (scale (right k)-scale (left k))/scale (left k)+5/(logFloor k:ℝ)^3 := add_le_add_right small _
      _ = ((right k:ℝ)-left k)/(left k:ℝ)+5/(logFloor k:ℝ)^3 := by
        unfold scale;field_simp [den_pos.ne',dpos.ne']
      _ ≤ _ := by
        apply (le_div_iff₀ Q_pos).mpr
        unfold massUpper
        rw [Nat.cast_add]
        calc
          _ = ((Q:ℝ)*((right k:ℝ)-left k))/(left k:ℝ)+(5*(Q:ℝ))/(logFloor k:ℝ)^3 := by ring
          _ ≤ _ := add_le_add r s
  have upper : 1-(NestedModel.b:ℝ)*scale (left k)≤frac (weightUpper k) := by
    apply (le_div_iff₀ Q_pos).mpr
    simp only [weightUpper,Nat.cast_sub wl]
    have f:=(rounded (Q*263*left k) (125*den) (by positivity)).1
    push_cast at f
    norm_num only [NestedModel.b,Rat.cast_div,Rat.cast_ofNat,scale]
    calc
      _ = (Q:ℝ)-((Q:ℝ)*263*left k/(125*den)) := by field_simp [den_pos.ne']
      _ ≤ _ := sub_le_sub_left f _
  calc
    _ ≤ ∑p∈P,(p:ℝ)⁻¹*frac (weightUpper k) := by
      apply sum_le_sum
      intro p hp
      rw [charge_eq hL]
      apply mul_le_mul_of_nonneg_left _ (by positivity)
      have bpos : (0:ℝ)≤(NestedModel.b:ℝ) := by norm_num [NestedModel.b]
      exact (sub_le_sub_left (mul_le_mul_of_nonneg_left (loc p hp).1 bpos) 1).trans upper
    _ = (∑p∈P,(p:ℝ)⁻¹)*frac (weightUpper k) := by rw [sum_mul]
    _ ≤ frac (massUpper k)*frac (weightUpper k) := mul_le_mul_of_nonneg_right reciprocal (by unfold frac;positivity)
    _ ≤ _ := by rw [mul_comm];exact frac_mul_up _ _

end
end LegendreP2.ScoredSieve.Design
