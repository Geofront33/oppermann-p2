module

public import LegendreP2.GreavesWheelEnvelope
public import LegendreP2.FiniteGroups

@[expose] public section

namespace LegendreP2.Greaves.Wheel.Six
open FiniteSieve FiniteTriangle
noncomputable section

/-- Two integer bounds suffice for the period-six seed. All ceilings are
directed, including the negative mass. -/
def positive (Q x : ℕ) : ℤ :=
  min (ceilZ ((Q:ℤ)*Q+12*(x:ℤ)^2) (3*Q)) (max (2*(x:ℤ)) (ceilZ Q 2))
def negative (Q x : ℕ) : ℤ :=
  min 0 (ceilZ (-(Q:ℤ)*Q+16*(x:ℤ)^2) (3*Q))
def seed (Q : ℕ) (xs : ℕ→ℕ) : Table := ⟨fun s=>positive Q (xs s),fun s=>negative Q (xs s)⟩

private theorem ceilings {Q x : ℕ} (hQ : 0<Q) {a : ℝ} (ha : 0<a) (c : ℝ)
    (hx : (Q:ℝ)≤2*a*x) :
    (Q:ℝ)*(mass 6 classes a c/a^2)≤positive Q x ∧
      -(Q:ℝ)*(mass 6 classes a c/a^2)≤negative Q x := by
  have qp : 0<(Q:ℝ) := by exact_mod_cast hQ
  have a2 := sq_pos_of_pos ha
  have rr := residual ha.le c
  obtain ⟨nn,small,large⟩ := translate_bounds ha.le c
  have sq : (Q:ℝ)/a^2 ≤ 4*(x:ℝ)^2/Q := by
    apply (div_le_div_iff₀ a2 qp).mpr
    nlinarith only [mul_self_le_mul_self qp.le hx]
  have ub : mass 6 classes a c/a^2 ≤ 1/3+1/a^2 := by
    apply (div_le_iff₀ a2).mpr
    rw [add_mul,div_mul_cancel₀ _ a2.ne'];linarith only [rr.2]
  have lb : -mass 6 classes a c/a^2 ≤ -1/3+(4/3)/a^2 := by
    apply (div_le_iff₀ a2).mpr
    rw [add_mul,div_mul_cancel₀ _ a2.ne'];linarith only [rr.1]
  have pos := ceilZ_bound ((Q:ℤ)*Q+12*(x:ℤ)^2) (show 0<3*Q by omega)
  have neg := ceilZ_bound (-(Q:ℤ)*Q+16*(x:ℤ)^2) (show 0<3*Q by omega)
  have half := ceilZ_bound (Q:ℤ) (by decide : 0<2)
  push_cast at pos neg half
  unfold positive negative
  rw [Int.cast_min,Int.cast_min,Int.cast_max,Int.cast_mul,Int.cast_ofNat,Int.cast_natCast,Int.cast_zero]
  constructor
  · apply le_min
    · apply le_trans _ pos
      have z := mul_le_mul_of_nonneg_left ub qp.le
      rw [show ((Q:ℝ)*Q+12*(x:ℝ)^2)/(3*Q)=Q/3+4*(x:ℝ)^2/Q by field_simp;ring]
      ring_nf at z sq ⊢
      linarith only [z,sq]
    · by_cases h : a≤2
      · apply le_trans _ (le_max_left _ _)
        have hy : (Q:ℝ)*(mass 6 classes a c/a^2)≤Q/a := by
          rw [mul_div_assoc',div_le_div_iff₀ a2 ha]
          nlinarith only [mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left (small h) qp.le) ha.le]
        exact hy.trans ((div_le_iff₀ ha).mpr (by linarith))
      · apply le_trans _ (le_max_right _ _)
        apply le_trans _ half
        have le : mass 6 classes a c/a^2≤1/2 := (div_le_iff₀ a2).mpr (by linarith only [large (by linarith)])
        linarith only [mul_le_mul_of_nonneg_left le qp.le]
  · apply le_min
    · exact mul_nonpos_of_nonpos_of_nonneg (neg_nonpos.mpr qp.le) (div_nonneg nn a2.le)
    · apply le_trans _ neg
      have z := mul_le_mul_of_nonneg_left lb qp.le
      rw [show (-(Q:ℝ)*Q+16*(x:ℝ)^2)/(3*Q)= -Q/3+(4/3)*(4*(x:ℝ)^2/Q) by field_simp;ring]
      ring_nf at z sq ⊢
      linarith only [z,sq]

theorem seed_sound {Q n top : ℕ} (hQ : 0<Q) (xs : ℕ→ℕ)
    (hx : ∀ d s : ℕ,0<d → s≤top → d^128≤2^s → (d:ℝ)/H n≤(xs s:ℝ)/Q) :
    Sound Q n top ({2,3}:Finset ℕ) (seed Q xs) := by
  intro d s hd hs sc cop u
  have div (p : ℕ) (hp : p∈({2,3}:Finset ℕ)) : p∣6 := by
    simp only [Finset.mem_insert,Finset.mem_singleton] at hp
    rcases hp with rfl|rfl <;> decide
  have pr (p : ℕ) (hp : p∈({2,3}:Finset ℕ)) : p.Prime := by
    simp only [Finset.mem_insert,Finset.mem_singleton] at hp
    rcases hp with rfl|rfl <;> decide
  have eq := actual_mass n hd (W:=6) (by decide) ({2,3}:Finset ℕ) div pr cop
  have r : (residues 6 ({2,3}:Finset ℕ)).image (fun r : ℕ=>(r:ℤ))=classes := by decide +kernel
  rw [r] at eq
  have dp : 0<(d:ℝ) := by exact_mod_cast hd
  have qp : 0<(Q:ℝ) := by exact_mod_cast hQ
  have den : 0<H n := by unfold H;positivity
  have e := (div_le_div_iff₀ den qp).mp (hx d s hd hs sc)
  have num : (Q:ℝ)≤2*(radius n/d)*(xs s) := by
    rw [show 2*(radius n/d)*(xs s)=H n*xs s/d by unfold radius;ring,le_div_iff₀ dp];linarith only [e]
  have out := ceilings hQ (div_pos (radius_pos n) dp) (center n/d) num
  rw [eq]
  cases u with
  | false => simpa [FiniteSieve.sign,Table.atSign,seed,neg_mul] using out.2
  | true => simpa [FiniteSieve.sign,Table.atSign,seed] using out.1

theorem row_seed_sound {e n : ℕ} (he : 4096≤e) (lo : 2^e≤(n+1)^128) :
    Sound Grid.Q n (e+127+512) ({2,3}:Finset ℕ)
      (seed Grid.Q (fun s => Grid.upper ((s:ℤ)-(e+127:ℕ)))) := by
  apply seed_sound (by decide)
  intro d s _ _ sc
  let h := e+127
  have hp : 0<Cutpoints.edge h := by unfold Cutpoints.edge;positivity
  have hg := Grid.upper_bound ((s:ℤ)-h)
  rw [Int.cast_sub,Int.cast_natCast,Int.cast_natCast,Cutpoints.edge,sub_div,Real.rpow_sub (by norm_num)] at hg
  apply (div_le_div_of_nonneg_left (Nat.cast_nonneg d) hp (row_height he lo)).trans
  apply (div_le_div_of_nonneg_right ((scored_iff d s).mp sc) hp.le).trans
  apply (le_div_iff₀ (by norm_num [Grid.Q] : 0<(Grid.Q:ℝ))).mpr
  simpa [Cutpoints.edge,mul_comm,h] using hg

end
end LegendreP2.Greaves.Wheel.Six
