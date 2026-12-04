module

public import LegendreP2.RosserPacket

@[expose] public section

namespace LegendreP2.Rosser.Groups
open Finset BlockSieve
noncomputable section

def hNum (X upper : ℕ) := Elementary.up (upper*X) (X-1)
def rhoNum (h : ℕ) := Q+h+Elementary.up (3*h^2) (2*(3*Q-h))
def implicitPacket (X lower upper : ℕ) : Packet :=
  let a:=Elementary.enclose Q X lower upper
  ⟨fun i=>(a i).2,fun i=>min (a i).2 (((a i).2-(a (i+1)).1)+(a (i+2)).2),rhoNum (hNum X upper),true⟩

theorem qpos : 0<Q := by decide
theorem frac_nonnegative (a : ℕ) : 0≤frac a := div_nonneg (Nat.cast_nonneg _) (Nat.cast_nonneg Q)

private theorem diff_round (a b : ℕ) : (a:ℝ)-b≤((a-b:ℕ):ℝ) := by
  by_cases h:b≤a
  · rw [Nat.cast_sub h]
  · rw [Nat.sub_eq_zero_of_le (le_of_not_ge h),Nat.cast_zero]
    exact sub_nonpos.mpr (Nat.cast_le.mpr (le_of_not_ge h))

theorem implicit_sound (B : Finset ℕ) (pr : ∀p∈B,p.Prime) {X low high : ℕ}
    (xp:2≤X) (floor : ∀p∈B,X≤p) (lo:(low:ℝ)≤Q*∑p∈B,(p:ℝ)⁻¹)
    (hi:(Q:ℝ)*(∑p∈B,(p:ℝ)⁻¹)≤high) (small:high<Q) (valid:hNum X high<Q) :
    (implicitPacket X low high).Sound B := by
  let a:=Elementary.enclose Q X low high
  let h:=hNum X high
  have qp:0<(Q:ℝ):=Nat.cast_pos.mpr qpos
  have r : ∀i,((a i).1:ℝ)≤Q*coeff B i ∧ Q*coeff B i≤((a i).2:ℝ) :=
    Elementary.reciprocal_enclose B qpos (by omega) floor lo hi
  have H:(h:ℝ)<Q:=by exact_mod_cast valid
  refine ⟨pr,?_,rfl,?_,?_,?_,by simp [implicitPacket]⟩
  · have hh:(high:ℝ)<Q:=by exact_mod_cast small
    nlinarith only [hh,hi,qp]
  · intro i _;apply (le_div_iff₀ qp).mpr
    simpa [a,implicitPacket,mul_comm] using (r i).2
  · intro i _
    change remainder B i≤(min (a (i+1)).2 (((a (i+1)).2-(a (i+2)).1)+(a (i+3)).2):ℕ)/ (Q:ℝ)
    rw [Nat.cast_min,←min_div_div_right qp.le]
    have hb:=remainder_bounds B pr i
    apply le_min
    · apply (hb.trans (min_le_left ..)).trans
      apply (le_div_iff₀ qp).mpr;simpa [mul_comm] using (r (i+1)).2
    · apply (hb.trans (min_le_right ..)).trans
      apply (le_div_iff₀ qp).mpr
      rw [Nat.cast_add]
      linarith only [(r (i+1)).2,(r (i+2)).1,(r (i+3)).2,diff_round (a (i+1)).2 (a (i+2)).1]
  · have Xp:1<(X:ℝ):=by exact_mod_cast (by omega : 1<X)
    have xn:0<X-1:=by omega
    have hceil:=DyadicBlockMachine.coeff_up (high*X) (X-1) xn
    change _≤(h:ℝ) at hceil
    rw [Nat.cast_mul,Nat.cast_sub (by omega),Nat.cast_one] at hceil
    have scale : (∑p∈B,(p:ℝ)⁻¹)*X/((X:ℝ)-1)≤frac h := by
      apply (le_div_iff₀ qp).mpr
      calc
        _ = ((Q:ℝ)*(∑p∈B,(p:ℝ)⁻¹))*X/((X:ℝ)-1) := by ring
        _ ≤ _ := (div_le_div_of_nonneg_right (mul_le_mul_of_nonneg_right hi (Nat.cast_nonneg X)) (by linarith)).trans hceil
    have exactR := product_upper xp floor (frac_nonnegative _) ((div_lt_one qp).mpr H) scale
    apply exactR.trans
    change 1+frac h+3*(frac h)^2/(2*(3-frac h))≤frac (rhoNum h)
    have d0:0<2*(3*Q-h) := by change h<Q at valid;omega
    have round:=DyadicBlockMachine.coeff_up (3*h^2) (2*(3*Q-h)) d0
    push_cast [Nat.cast_sub (by change h<Q at valid;omega : h≤3*Q)] at round
    have rd:0<2*(3*(Q:ℝ)-h):=by linarith
    have adj:3*(h/Q:ℝ)^2/(2*(3-h/Q))=(3*(h:ℝ)^2/(2*(3*Q-h)))/Q := by field_simp <;>ring
    unfold frac rhoNum;push_cast
    rw [adj,add_div,add_div,div_self qp.ne'];gcongr

end
end LegendreP2.Rosser.Groups
